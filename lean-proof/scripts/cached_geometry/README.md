# Reproduce the isolated geometric dependency build

The target is `QuadraticPi.PAUniformInterpolation`. Its arXiv source closure comprises 822 `OAI` modules and 24 `QuadraticPi` modules. This procedure checks the identity of the sources and published dependency objects, stages the 822 objects, then compiles the 24 `QuadraticPi` modules from source. For the final result, follow the project's separate kernel-replay and final-theorem checks.

## Inputs

- Use Python 3.11 or later, `curl`, and the official Lean 4.34.1 `lean`, `lake`, and `leantar` executables. The tested environment was Windows x86-64 with the Lean distribution on `PATH`.
- `--project` points to this Lean project with its matching mathlib dependency cache installed, its local `OAI` bridge modules compiled, and the verified arXiv source extracted at `.external/pa/source`. Mathlib's installed `.trace` and `.ilean` files are needed to reproduce Lake's input keys. The source manifest is pinned inside the script.
- `--dest` must be disjoint from `--project`. Use a fresh directory with several GB free. The stage downloads the original [OpenAI source commit](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean), the matching revision map, and the 822 published objects. Bundle hosting is documented by the [cache distributor](https://github.com/nealmcb/openai-math-lean-tooling).

## Commands

In the main project, run `lake exe cache get`, then `lake build FixedBase` and
`python scripts/build_geometry.py --statement-only`. This prepares the local
proof modules and the pinned arXiv source tree needed by the commands below.

In PowerShell, run these commands from the directory holding this README, `SourceHash.lean`, `BinaryHash.lean`, `fetch_verified_oai.py`, and `bundle-sha256.json`. Set `PATH` to include the pinned Lean tools first.

```powershell
$project = (Resolve-Path .).Path  # Run from lean-proof/
$stage = Join-Path $env:TEMP 'fixed-base-geometry-reproduction'
python -u ./fetch_verified_oai.py --project $project --dest $stage --prebuilt ./bundle-sha256.json
```

An existing matching source archive can be passed with `--archive PATH`. `--reuse-bundles DIRECTORY` reads a previous run's `.ltar` files and checks their SHA-256 before extraction. `--stage-only` stops after the 822 OAI modules and local bridge objects. `--jobs` sets bundle concurrency. Quadratic modules compile sequentially.

The output directory contains `olean/` for `LEAN_PATH`, `upstream/` for the audited sources, `source-audit.json` for the comparisons, and `bundle-sha256.json` for the 822 verified objects. `quadratic-logs/` and `native-quadratic.json` record the native compilation results. Add `olean/` before all project and mathlib library roots when checking downstream modules.

## What is checked

The script computes actual Lake source and Lean name hashes, reconstructs dependency and build keys from pinned caches, checks the revision map against a fixed SHA-256, selects each package by its expected key, and checks its archive SHA-256 against the supplied recorded manifest. It also checks each unpacked `.trace` key, `.ilean` module name, ordered direct imports and `.olean` SHA-256. Lean's `Lake.computeBinFileHash` rehashes the bytes of all 1,644 `.olean` and `.ilean` outputs against their Lake traces. The source tarball and its arXiv source manifest each have a fixed SHA-256 in the script.

For 690 of 822 modules the original GitHub and arXiv source text agrees byte for byte. In each of the other 132 files, removing import lines and blank lines makes the remaining lines identical. The OAI objects use the import lists in the original GitHub commit. The 24 `QuadraticPi` sources are copied from arXiv with SHA-256 verification and compiled locally against those original OAI objects. Additional already-built local `OAI` bridge modules are included for the downstream application. File-hash verification identifies the chosen inputs and objects. The project's separate Lean kernel proof replay supplies the independent logical check.
