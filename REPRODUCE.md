# Reproduction

Use a clean checkout or an extracted archive. Run from the top directory with Python ≥ 3.10, Git and [elan](https://github.com/leanprover/elan) on PATH, including the Lean and Lake shims. No Python packages are needed.

```sh
python3 verify.py
```

The [driver](verify.py) checks the [hash manifest](SHA256SUMS), module and theorem lists, [compiler pin](lean/lean-toolchain), [Lake file](lean/lakefile.toml) and [lockfile](lean/lake-manifest.json). By default it runs `lake +leanprover/lean4:v4.33.1 --keep-toolchain exe cache get` in `lean` to obtain dependencies. The first online run needs network access and disk space for Mathlib. Keep the supplied lockfile. The driver checks that the compiler is Lean 4.33.1 and verifies all nine Git revisions, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

For offline use, set `MATHLIB_PACKAGES` to the absolute path of a Lake packages directory containing the nine pinned repositories and their compiled libraries. The [reference environment](logs/environment.txt) used this mode on Linux x86-64. Compiler and dependency objects are trusted. The reference run covers rebuilding all project objects from source. It does not test installation on an empty machine or fetching the remote cache.

The driver clears any inherited Lean search path. It compiles in [import order](lean/modules.txt) with warnings treated as errors, placing project objects in a fresh temporary directory. [Inspect.lean](checks/Inspect.lean) visits every project constant and checks transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. It rejects even unused project axioms. [Statements.lean](checks/Statements.lean) displays the named statements and definitions. Fresh inspection and axiom reports must match the recorded ones exactly. Statement displays must agree up to whitespace. The driver checks that the guide mentions each name. Mathematical correspondence still requires reading the guide and paper.

Eight temporary faults test rejection of a changed source, a changed dependency pin, a missing axiom report, an unexpected axiom in a report, a missing module, a placeholder, an invalid proof and an unused project axiom. Successful output includes

```text
All 8 negative tests passed.
PASS 22 modules, 140 entries, 140 distinct names, 136 theorem entries
98 theorem types and axiom reports, 4 definition displays.
```

The 136 count includes compiler-generated theorem entries. For a quick check of file integrity, inventory, pins and saved reports only, run `python3 verify.py --audit`. This mode performs no Lean build. The manifest covers every tracked file except itself. Its role is consistency checking. Verify the archive or Git identity separately to establish provenance.
