"""Build the proof and check its Lean-reported transitive axioms. Python 3.9+."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "FixedBase" / "Audit.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--replay", action="store_true",
                        help="Replay the determinant certificate, lower bound, parameters and final module")
    parser.add_argument("--geometry-objects", type=Path,
                        help="Check an existing OAI + QuadraticPi build in isolation, including kernel replay")
    args = parser.parse_args()
    def run(command, **kwargs):
        try:
            return subprocess.run(command, cwd=ROOT, check=True, **kwargs)
        except subprocess.CalledProcessError as exc:
            if exc.stdout:
                sys.stderr.buffer.write(exc.stdout.encode("utf-8"))
            if exc.stderr:
                sys.stderr.buffer.write(exc.stderr.encode("utf-8"))
            raise

    run(["lake", "build", "FixedBase"])
    local = ROOT / ".lake/build/lib/lean"
    if args.geometry_objects:
        geometry = args.geometry_objects.resolve()
        if not (geometry / "QuadraticPi/PAUniformInterpolation.olean").is_file():
            raise ValueError("Missing compiled PAUniformInterpolation in " + str(geometry))
        project = ROOT / ".external/alternate-verification/lean"
        shutil.copytree(local / "FixedBase", project / "FixedBase", dirs_exist_ok=True)
        shutil.copy2(local / "FixedBase.olean", project / "FixedBase.olean")
    else:
        run([sys.executable, str(ROOT / "scripts/build_geometry.py"), "--jobs", str(args.jobs), "--final"])
        geometry = ROOT / ".external/pa/olean"
        project = local
    libs = [geometry, project,
            *sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    if args.geometry_objects:
        for name in ["GeometryStatement", "Geometry", "Final"]:
            run(["lean", "-j", "1", "-o", str(project / "FixedBase" / (name + ".olean")),
                 str(ROOT / "FixedBase" / (name + ".lean"))], env=env)
    result = run(["lean", "-j", "2", "-o", str(libs[1] / "FixedBase/Audit.olean"), str(AUDIT)],
                 env=env, capture_output=True,
                 encoding="utf-8", errors="replace")
    log = result.stdout + result.stderr
    origin = ("Isolated prebuilt OAI objects and locally compiled QuadraticPi modules"
              if args.geometry_objects else "arXiv:2610.28079v1 source build")
    log = run(["lean", "--version"], capture_output=True, text=True).stdout + origin + "\n" + log
    names = re.findall(r"^#print axioms ([\w.]+)$", AUDIT.read_text(encoding="utf-8"), re.M)
    for name in names:
        row = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if not row or {a.strip() for a in row[1].split(",")} != ALLOWED:
            raise RuntimeError("Missing or unexpected axiom report for " + name + "\n" + log)
    if args.replay or args.geometry_objects:
        replay = run(["lean", "-j", "1", "--run", str(ROOT / "scripts/ReplayProof.lean"),
                      "FixedBase.Audit", *names], env=env, capture_output=True,
                     encoding="utf-8", errors="replace")
        log += replay.stdout + replay.stderr
        implementations = run(["lean", "-j", "1", "--run", str(ROOT / "scripts/CheckImplementations.lean")],
                              env=env, capture_output=True, encoding="utf-8", errors="replace")
        log += implementations.stdout + implementations.stderr
        checkpoint = ROOT / ".external" / (
            "kernel-replay-alternate.log" if args.geometry_objects else "kernel-replay-source.log")
        checkpoint.parent.mkdir(exist_ok=True)
        checkpoint.write_text(log, encoding="utf-8")
        for module in ["FixedBase.ConcreteArithmetic", "FixedBase.Lower",
                       "FixedBase.Parameters", "FixedBase.Final"]:
            replay = run(["leanchecker", "-v", module], env=env, capture_output=True,
                         encoding="utf-8", errors="replace")
            log += replay.stdout + replay.stderr
    log_path = ROOT / ("verification-alternate.log" if args.geometry_objects else "verification.log")
    log_path.write_text(log, encoding="utf-8")
    print(f"Verified {len(names)} axiom reports. Full Lean output in {log_path}.")


if __name__ == "__main__":
    main()
