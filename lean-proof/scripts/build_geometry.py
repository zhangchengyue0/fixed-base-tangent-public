"""Check the geometric interpolation input from arXiv:2610.28079v1.

Run with the pinned project's `lake` and `lean` on PATH. A pre-extracted
`anc/lean` directory can be supplied with --source. Compilation resumes
from .external/pa and admits at most --jobs compiler processes.
"""

import argparse
import concurrent.futures
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
EXTERNAL = ROOT / ".external" / "pa"
MANIFEST_HASH = "0ae40e19bcada8f1dbd3dfb35294e1bd25e5fe430dc56e9e160866c9a47d4aa2"
BUILD_STAMP = MANIFEST_HASH + ":arxiv-closure-v2"
SOURCE_URL = "https://arxiv.org/src/2610.28079v1"
STATEMENT = "QuadraticPi.SeparatedWeightPA"
PROOF = "QuadraticPi.PAUniformInterpolation"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+((?:OAI|QuadraticPi)(?:\.[\w']+)+)", re.M)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get_source():
    target = EXTERNAL / "source"
    marker = target / ".extracted"
    if marker.is_file() and marker.read_text(encoding="ascii") == MANIFEST_HASH:
        return target
    archive = EXTERNAL / "arxiv-2610.28079v1.tar"
    if not archive.is_file() or not tarfile.is_tarfile(archive):
        with tempfile.NamedTemporaryFile(dir=EXTERNAL, suffix=".download", delete=False) as out:
            temporary = Path(out.name)
        try:
            with urllib.request.urlopen(SOURCE_URL, timeout=120) as response, temporary.open("wb") as out:
                shutil.copyfileobj(response, out)
            with tarfile.open(temporary) as candidate:
                # Traverse all archive headers before making the file visible.
                candidate.getmembers()
            os.replace(temporary, archive)
        finally:
            temporary.unlink(missing_ok=True)
    with tarfile.open(archive) as tar:
        for member in tar:
            path = member.name.removeprefix("./").split("anc/lean/", 1)
            if len(path) != 2 or not member.isfile():
                continue
            rel = Path(path[1])
            if rel.is_absolute() or ".." in rel.parts:
                raise ValueError(member.name)
            if rel.name not in {"SOURCE-MANIFEST.json", "SOURCE-NOTICE.txt", "LICENSE-OAI-APACHE-2.0.txt"} and not (
                    rel.parts[0] in ("OAI", "QuadraticPi") and rel.suffix == ".lean"):
                continue
            dst = target / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as src, dst.open("wb") as out:
                shutil.copyfileobj(src, out)
    if sha((target / "SOURCE-MANIFEST.json").read_bytes()) != MANIFEST_HASH:
        raise ValueError("Extracted source manifest is not the pinned v1 manifest")
    marker.write_text(MANIFEST_HASH, encoding="ascii")
    return target


def relfile(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def free_windows_commit():
    if os.name != "nt":
        return float("inf")
    import ctypes
    from ctypes import wintypes
    class MemoryStatus(ctypes.Structure):
        _fields_ = [("length", wintypes.DWORD), ("load", wintypes.DWORD)] + [
            (field, ctypes.c_uint64) for field in ("physical", "free_physical", "commit_limit",
            "free_commit", "virtual", "free_virtual", "extended")]
    value = MemoryStatus()
    value.length = ctypes.sizeof(value)
    if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(value)) == 0:
        raise ctypes.WinError()
    return value.free_commit / 2**30


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path)
    cli.add_argument("--jobs", type=int, choices=range(1, 9), default=3)
    cli.add_argument("--jobs-file", type=Path, help="Optional live cap, from 1 up to --jobs")
    cli.add_argument("--statement-only", action="store_true")
    cli.add_argument("--bridge", action="store_true", help="Also compile the local geometry bridge")
    cli.add_argument("--final", action="store_true", help="Build the local bounds, both bridges and the final theorem")
    args = cli.parse_args()
    if args.final and args.statement_only:
        cli.error("--final requires the full geometric proof")
    EXTERNAL.mkdir(parents=True, exist_ok=True)
    source = args.source.resolve() if args.source else get_source()
    manifest_bytes = (source / "SOURCE-MANIFEST.json").read_bytes()
    if sha(manifest_bytes) != MANIFEST_HASH:
        raise ValueError("Expected the arXiv v1 source manifest")
    manifest = json.loads(manifest_bytes)["files"]
    lean = shutil.which("lean")
    if not lean or "version 4.34.1," not in subprocess.check_output([lean, "--version"], text=True):
        raise RuntimeError("Lean 4.34.1 must be on PATH")
    lib = EXTERNAL / "olean"
    local = ROOT / ".lake/build/lib/lean"
    env = os.environ.copy()
    # Local project objects are used for FixedBase, and for identical upstream
    # modules that Lake has already built. Rebuilt modules take priority.
    env["LEAN_PATH"] = os.pathsep.join(map(str, [lib, local, *sorted(
        (ROOT / ".lake/packages").glob("*/.lake/build/lib/lean"))]))
    modules = {}
    def visit(name):
        if name in modules:
            return
        path = relfile(name, ".lean")
        src = (source / path).read_bytes()
        if sha(src) != manifest[path.as_posix()]["sha256"]:
            raise ValueError(f"Source hash mismatch: {path}")
        deps = set(IMPORT.findall(src.decode("utf-8")))
        modules[name] = deps
        for dep in deps:
            visit(dep)
    visit(STATEMENT)
    statement_deps = set(modules)
    visit(PROOF)
    protected = frozenset(modules)
    if args.statement_only:
        modules = {n: deps for n, deps in modules.items() if n in statement_deps}
    from graphlib import TopologicalSorter
    graph = TopologicalSorter(modules)
    graph.prepare()
    def overlay_project_objects():
        for obj in (local / "OAI").rglob("*.olean"):
            rel = obj.relative_to(local)
            path = rel.with_suffix(".lean")
            if ".".join(path.with_suffix("").parts) in protected or not (ROOT / path).is_file():
                continue
            # Lean selects one directory for the whole OAI namespace.
            # Only local modules OUTSIDE the entire PA dependency closure may
            # fill gaps in that directory. Protected modules are source-built.
            dst = lib / rel
            if not dst.exists():
                dst.parent.mkdir(parents=True, exist_ok=True)
                for ext in (".olean", ".olean.private", ".olean.server", ".ir"):
                    companion = obj.with_suffix(ext)
                    if companion.exists():
                        shutil.copy2(companion, dst.with_suffix(ext))
    overlay_project_objects()
    # Feed long dependency chains first so a lengthy serial tail does not
    # idle the other workers near the end of a fresh build.
    depth = dict.fromkeys(modules, 0)
    for name in reversed(tuple(TopologicalSorter(modules).static_order())):
        for dep in modules[name]:
            depth[dep] = max(depth[dep], depth[name] + 1)
    logs = EXTERNAL / "logs"
    logs.mkdir(exist_ok=True)
    count = 0
    start = time.monotonic()
    def compile_one(name):
        path = relfile(name, ".lean")
        out = lib / relfile(name, ".olean")
        checked = out.with_suffix(".checked")
        if (out.is_file() and checked.is_file()
                and checked.read_text(encoding="ascii") == BUILD_STAMP):
            return
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "-j", "1", "-o", str(out), str(path)]
        if name.startswith("OAI."):
            cmd.insert(1, "-DautoImplicit=false")
        with (logs / (name + ".log")).open("wb") as stream:
            ret = subprocess.run(cmd, cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if ret.returncode:
            raise RuntimeError(f"{name}: {(logs / (name + '.log')).read_text(encoding='utf-8', errors='replace')[-2500:]}")
        checked.write_text(BUILD_STAMP, encoding="ascii")
    ready = []
    tasks = {}
    print(f"{len(modules)} pinned source modules, {args.jobs} compiler slots", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                heapq.heappush(ready, (0 if name in statement_deps else 1, -depth[name], name))
            while ready and len(tasks) < args.jobs:
                cap = args.jobs
                if args.jobs_file and args.jobs_file.is_file():
                    cap = max(1, min(cap, int(args.jobs_file.read_text(encoding="ascii").strip())))
                allowed = int(max(1, min(cap, free_windows_commit() / 1.9)))
                if len(tasks) >= allowed:
                    break
                _, _, name = heapq.heappop(ready)
                tasks[pool.submit(compile_one, name)] = name
            finished, _ = concurrent.futures.wait(tasks, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in finished:
                name = tasks.pop(task)
                task.result()
                graph.done(name)
                count += 1
                if count % 10 == 0 or name in (STATEMENT, PROOF):
                    print(f"{count}/{len(modules)} checked or reused in {time.monotonic()-start:.0f}s: {name}", flush=True)
    if args.bridge or args.final:
        targets = ["FixedBase"] if args.final else ["FixedBase.Witness"]
        subprocess.run(["lake", "build", *targets],
                       check=True, cwd=ROOT)
        overlay_project_objects()
        bridges = ["GeometryStatement"] if args.statement_only else ["GeometryStatement", "Geometry"]
        if args.final:
            bridges.append("Final")
        for name in bridges:
            subprocess.run([lean, "-j", "2", "-o", str(local / "FixedBase" / (name + ".olean")),
                            str(Path("FixedBase") / (name + ".lean"))],
                           cwd=ROOT, env=env, check=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
