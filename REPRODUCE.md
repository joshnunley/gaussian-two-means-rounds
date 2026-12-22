# Reproduction

Use a clean checkout or an extracted archive. Run from the top directory with Python ≥ 3.10, Git and [elan](https://github.com/leanprover/elan) on PATH, including the Lean and Lake shims. No Python packages are needed.

```sh
python3 verify.py
```

The [driver](verify.py) does the following.

1. It checks the [hash manifest](SHA256SUMS), the [module list](lean/modules.txt), the [compiler pin](lean/lean-toolchain), the [Lake file](lean/lakefile.toml) and the [lockfile](lean/lake-manifest.json).
2. It runs `lake +leanprover/lean4:v4.33.1 --keep-toolchain exe cache get` in `lean` to obtain Mathlib, and checks the compiler version and all nine Git revisions, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The first run needs network access and disk space for Mathlib.
3. It clones the two companion repositories, [projection-access](https://github.com/joshnunley/projection-access) and [gaussian-projection-pursuit](https://github.com/joshnunley/gaussian-projection-pursuit), at the commits pinned in [companions.py](lean/companions.py). It copies the modules that are needed, with a prefix `Access` or `Pursuit` because some module names agree. Only import lines change.
4. It gives eight faulty inputs to its own checks, all of which must be rejected. They are a changed source, a changed dependency pin, a missing axiom report, an unexpected axiom, a missing module, a placeholder, an invalid proof and an unused project axiom.
5. It compiles all modules in a temporary directory with warnings treated as errors, several at once. `--jobs` sets their number.
6. [Inspect.lean](checks/Inspect.lean) visits every constant of the library and of the companion modules. It rejects any project axiom, and it collects the axioms of all dependencies, including those in Mathlib. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
7. [Main.lean](checks/Main.lean) displays the main results with the definitions in their statements, and [Statements.lean](checks/Statements.lean) displays the separate reductions. Fresh reports must agree with the recorded ones, and statement displays must agree up to whitespace.

Successful output ends with

```text
PASS 553 modules, 13103 entries, 9688 theorem entries, axioms #[propext, Classical.choice, Quot.sound]
1236 axiom reports, all with allowed axioms only.
```

For offline use, set `MATHLIB_PACKAGES` to the absolute path of a Lake packages directory with the nine pinned repositories and their compiled libraries, and `COMPANIONS` to a directory with clones of the two companion repositories under their own names. The [reference environment](logs/environment.txt) used this mode on Linux x86-64. Compiler and Mathlib objects are trusted. The reference run rebuilds all project and companion objects from source. It does not test installation on an empty machine or fetching the remote cache.

For a quick check of file integrity, inventory, pins and saved reports only, run `python3 verify.py --audit`. This mode performs no Lean build. The manifest covers every tracked file except itself. Its role is consistency checking. Verify the archive or Git identity separately to establish provenance. The proofs establish the statements as written in Lean. Their agreement with the paper requires reading the [guide](SCOPE.md).
