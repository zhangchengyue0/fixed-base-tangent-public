"""Stage pinned OAI cache files and build the arXiv QuadraticPi closure separately.

The existing Lean project's source and objects are used read-only. See README.md
in the same directory for prerequisites and the trust boundary.
"""

import argparse
import concurrent.futures
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import time
from graphlib import TopologicalSorter


COMMIT = '4eaee87548250b2682affda7d05d947c05554bae'
ARCHIVE_SHA = '4fee0780fe7cfa1bf7bdd9043e947b70e91ed9727bbecf08adc664d868d22f55'
MAPPING_SHA = 'cf98ed593e43bce56b945a5741506727230f75a462f2009f53f48a636d061c1b'
MANIFEST_SHA = '0ae40e19bcada8f1dbd3dfb35294e1bd25e5fe430dc56e9e160866c9a47d4aa2'
SERVICE = 'https://pub-7e3c38d28090402696f4d21cb0c6f98c.r2.dev'
SCOPE = 'openai-math/lean-4.34.1'
ROOT = 'QuadraticPi.PAUniformInterpolation'
IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\s]+)', re.M)
SEED = 1723


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def json_out(path, value):
    path.write_text(json.dumps(value, indent=2), encoding='utf-8')


def download(url, path, expected=None):
    if not path.exists():
        tmp = path.with_suffix('.download')
        subprocess.run(['curl', '-fsSL', '--retry', '4', '--retry-all-errors',
                        '--max-time', '600' if expected else '60', '-o', str(tmp), url], check=True)
        if expected and sha(tmp) != expected:
            raise ValueError(f'SHA256 mismatch for {url}')
        tmp.replace(path)
    if expected and sha(path) != expected:
        raise ValueError(f'SHA256 mismatch for {path}')


def rel(module, suffix):
    return Path(*module.split('.')).with_suffix(suffix)


def mix(left, right):
    # lean_uint64_mix_hash in the Lean 4.34.1 distribution, include/lean/lean.h.
    mask, multiplier = (1 << 64) - 1, 0xc6a4a7935bd1e995
    right = (right * multiplier) & mask
    right ^= right >> 47
    right ^= multiplier
    return ((left ^ right) * multiplier) & mask


def fold(values):
    return functools.reduce(mix, values, SEED)


def trace_hash(tree):
    if isinstance(tree, str):
        return int(tree, 16)
    return fold(trace_hash(value) for _, value in tree)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--project', required=True, type=Path)
    cli.add_argument('--dest', required=True, type=Path)
    cli.add_argument('--archive', type=Path, help='Existing matching codeload archive')
    cli.add_argument('--jobs', type=int, default=8, choices=range(1, 17))
    cli.add_argument('--prebuilt', type=Path, help='JSON of per-module archive SHA256 values from a prior run')
    cli.add_argument('--reuse-bundles', type=Path, help='Read existing verified bundle archives from this directory')
    cli.add_argument('--stage-only', action='store_true', help='Stop before the 24 native quadratic compilations')
    args = cli.parse_args()
    project, dest = args.project.resolve(), args.dest.resolve()
    if dest == project or dest.is_relative_to(project) or project.is_relative_to(dest):
        cli.error('Choose a staging directory disjoint from the project')
    dest.mkdir(parents=True, exist_ok=True)
    lean, lake, leantar = (shutil.which(s) for s in ('lean', 'lake', 'leantar'))
    if not all((lean, lake, leantar)) or 'version 4.34.1,' not in subprocess.check_output([lean, '--version'], text=True):
        cli.error('Put the pinned Lean 4.34.1 distribution on PATH')
    source = project / '.external/pa/source'
    mf = source / 'SOURCE-MANIFEST.json'
    if sha(mf) != MANIFEST_SHA:
        raise ValueError('Wrong arXiv source manifest')
    manifest = json.loads(mf.read_bytes())['files']
    oai, quad, deps = {}, {}, {}

    def visit(name):
        if name in deps:
            return
        path = rel(name, '.lean')
        data = (source / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != manifest[path.as_posix()]['sha256']:
            raise ValueError(f'Source mismatch in {name}')
        deps[name] = [n for n in IMPORT.findall(data.decode()) if n.startswith(('OAI.', 'QuadraticPi.'))]
        (oai if name.startswith('OAI.') else quad)[name] = data
        for n in deps[name]:
            visit(n)

    visit(ROOT)
    assert (len(oai), len(quad)) == (822, 24)
    archive = args.archive or dest / 'oai-cache-source.tar.gz'
    download(f'https://codeload.github.com/openai/math/tar.gz/{COMMIT}', archive, ARCHIVE_SHA)
    up = dest / 'upstream'
    wanted = {f'math-{COMMIT}/lean/{rel(n, ".lean").as_posix()}': n for n in oai}
    oai_dep, matches, import_only, found = {}, {}, {}, set()
    with tarfile.open(archive, 'r|gz') as tar:
        for member in tar:
            n = wanted.get(member.name)
            if n is None:
                continue
            data = tar.extractfile(member).read()
            out = up / rel(n, '.lean')
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(data)
            found.add(n)
            oai_dep[n] = IMPORT.findall(data.decode())
            matches[n] = data == oai[n]
            normalize = lambda b: [l for l in b.decode().splitlines() if l.strip() and not IMPORT.match(l)]
            import_only[n] = normalize(data) == normalize(oai[n])
    if found != set(oai) or not all(import_only.values()):
        raise ValueError('Missing source or unexpected non-import differences')
    assert sum(matches.values()) == 690
    json_out(dest / 'source-audit.json', {'commit': COMMIT, 'equal': matches, 'body_equal': import_only})
    for n, data in quad.items():
        path = up / rel(n, '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    revision = dest / 'map.jsonl'
    download(f'{SERVICE}/r/{SCOPE}/{COMMIT}.jsonl', revision, MAPPING_SHA)
    key_to_bundle = dict(map(json.loads, revision.read_text().splitlines()[1:]))
    tiny = dest / 'keys'
    (tiny / 'OAI').mkdir(parents=True, exist_ok=True)
    (tiny / 'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage OAI where\n'
        '  version := v!"0.1.0"\n  fixedToolchain := true\n  leanOptions := #[⟨`autoImplicit, false⟩]\n'
        '@[default_target] lean_lib OAI\n', encoding='utf-8')
    (tiny / 'OAI/Independent.lean').write_text('theorem cacheProbe : True := True.intro\n', encoding='utf-8')
    subprocess.run([lake, 'build', 'OAI.Independent'], cwd=tiny, check=True)
    t = json.loads((tiny / '.lake/build/lib/lean/OAI/Independent.trace').read_bytes())
    assert trace_hash(t['inputs']) == int(t['depHash'], 16)
    common = [trace_hash(x[1]) for x in t['inputs']]
    extra_dep = trace_hash(t['inputs'][0][1][0][1])
    f = dest / 'module-list.txt'
    f.write_text('\n'.join(rel(n, '.lean').as_posix() for n in sorted(oai)), encoding='utf-8')
    hashes = dest / 'source-hashes.tsv'
    subprocess.run([lean, '--run', str(Path(__file__).with_name('SourceHash.lean')), str(up), str(f), str(hashes)], check=True)
    source_keys = {v[0]: tuple(int(h, 16) for h in v[1:]) for v in (l.split('\t') for l in hashes.read_text().splitlines())}
    libraries = sorted((project / '.lake/packages').glob('*/.lake/build/lib/lean'))
    lib_by_prefix = {p.name: lib for lib in libraries for p in lib.iterdir() if p.is_dir()}

    @functools.cache
    def external(n):
        lib = lib_by_prefix.get(n.split('.')[0])
        if lib is None:
            return None
        trace = lib / rel(n, '.trace')
        if not trace.is_file():
            return None
        outputs = json.loads(trace.read_bytes())['outputs']
        art = outputs['o'] + ([outputs['rs'], outputs['r']] if outputs['m'] else [])
        # Read the direct-import array without loading all symbol references.
        raw = trace.with_suffix('.ilean').read_bytes().split(b'"directImports":', 1)[1]
        other = json.JSONDecoder().raw_decode(raw.split(b',"module"', 1)[0].decode().lstrip())[0]
        dep = [value for imp in other if (value := external(imp[0])) is not None]
        return fold(v for xs in dep for v in xs), fold(int(a.split('.')[0], 16) for a in art)

    assert external('Mathlib') == (0x038f1252b72fc0bc, 0xf26e275ec3461866)
    checked = json.loads(args.prebuilt.read_bytes()) if args.prebuilt else None
    olean, ir, ltar = dest / 'olean', dest / 'ir', dest / 'ltar'
    ltar.mkdir(exist_ok=True)
    completed, record = {}, {}

    def fetch(n):
        direct = [v for d in oai_dep[n] if (v := completed.get(d) or external(d)) is not None]
        tr = fold(v for ds in direct for v in ds)
        parts = common.copy()
        parts[0] = fold((extra_dep, tr))
        parts[6], parts[3] = source_keys[n]
        key = f'{fold(parts):016x}'
        bundle = key_to_bundle[key]
        art = ltar / bundle
        prior = args.reuse_bundles / bundle if args.reuse_bundles else None
        if prior is not None and prior.is_file():
            art = prior
        download(f'{SERVICE}/a/{SCOPE}/{art.stem}.art', art, checked[n]['bundle_sha256'] if checked else None)
        with art.open('rb') as stream:
            if stream.read(4) not in (b'LTR3', b'LTR4'):
                raise ValueError(f'Bad archive response: {n}')
        trace = olean / rel(n, '.trace')
        code_dir = (ir / rel(n, '.c')).parent
        trace.parent.mkdir(parents=True, exist_ok=True)
        code_dir.mkdir(parents=True, exist_ok=True)
        req = [{'file': str(art), 'base': [str(trace.parent), str(code_dir)], 'hash': key}]
        subprocess.run([leantar,'-f','-j','-x','-'], input=json.dumps(req).encode(), check=True)
        meta = json.loads(trace.read_bytes()); info = json.loads(trace.with_suffix('.ilean').read_bytes())
        assert meta['depHash'] == key and info['module'] == n
        assert [i[0] for i in info['directImports']] == oai_dep[n], n
        if checked:
            assert key == checked[n]['key'] and bundle == checked[n]['bundle'], n
            assert sha(trace.with_suffix('.olean')) == checked[n]['olean_sha256'], n
        return ((tr, mix(SEED, int(meta['outputs']['o'][0].split('.')[0], 16))),
                {'key':key, 'bundle':bundle, 'bundle_sha256':sha(art), 'olean_sha256':sha(trace.with_suffix('.olean'))})

    graph = TopologicalSorter({n:[d for d in oai_dep[n] if d.startswith('OAI.')] for n in oai})
    graph.prepare(); jobs = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph.is_active():
            for n in graph.get_ready():
                jobs[pool.submit(fetch, n)] = n
            done, _ = concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in done:
                n = jobs.pop(job); completed[n], record[n] = job.result(); graph.done(n)
                if len(completed) % 50 == 0:
                    print(f'{len(completed)}/822 bundles checked', flush=True)
    json_out(dest / 'bundle-sha256.json', record)
    binary_rows = []
    for n in sorted(record):
        meta = json.loads((olean / rel(n, '.trace')).read_bytes())['outputs']
        for suffix, artifact in (('.olean', meta['o'][0]), ('.ilean', meta['i'])):
            binary_rows.append(rel(n, suffix).as_posix() + '\t' + artifact.split('.')[0])
    binary_keys = dest / 'binary-content-keys.tsv'
    binary_keys.write_text('\n'.join(binary_rows), encoding='utf-8')
    subprocess.run([lean, '--run', str(Path(__file__).with_name('BinaryHash.lean')),
                    str(olean), str(binary_keys)], check=True)
    local = project / '.lake/build/lib/lean'
    extras = []
    for obj in (local / 'OAI').rglob('*.olean'):
        relative = obj.relative_to(local); n = '.'.join(relative.with_suffix('').parts)
        if n in oai:
            continue
        extras.append(n)
        for suffix in ('.olean','.olean.server','.olean.private','.ir','.ilean'):
            src = obj.with_suffix(suffix)
            if src.exists():
                dst = (olean / relative).with_suffix(suffix); dst.parent.mkdir(parents=True,exist_ok=True); shutil.copy2(src, dst)
    json_out(dest / 'extra-project-modules.json', sorted(extras))
    if args.stage_only:
        return
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [olean, local, *libraries])))
    logs = dest / 'quadratic-logs'; logs.mkdir(exist_ok=True); native = {}
    order = TopologicalSorter({n:[d for d in ds if d in quad] for n,ds in deps.items() if n in quad}).static_order()
    for n in order:
        dst=olean/rel(n,'.olean'); dst.parent.mkdir(parents=True,exist_ok=True); start=time.monotonic()
        with (logs/(n+'.log')).open('wb') as stream:
            subprocess.run([lean,'-j','1','-o',str(dst),str(rel(n,'.lean'))],check=True,cwd=up,env=env,stdout=stream,stderr=subprocess.STDOUT)
        native[n]={'seconds':round(time.monotonic()-start,2), 'source_sha256':sha(up/rel(n,'.lean')), 'olean_sha256':sha(dst)}
        json_out(dest/'native-quadratic.json',native)
        print(f'{len(native)}/24 source modules checked: {n}',flush=True)


if __name__ == '__main__':
    main()
