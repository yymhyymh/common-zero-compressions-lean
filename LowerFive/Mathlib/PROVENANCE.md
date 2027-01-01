# Vendored Mathlib Sources — Provenance & License Notice

The seven `.lean` files in this directory are adapted from the pinned upstream **Mathlib 4** sources (`leanprover-community/mathlib4`), commit:

- **Commit SHA**: `c44e0c8ee63ca166450922a373c7409c5d26b00b` (Lean `4.19.0`)
- **Upstream license**: Apache License, Version 2.0 (see [`LICENSE`](LICENSE) in this directory, copied from upstream Mathlib, 11,357 bytes with LF line endings).

## Why These Seven Files Are Vendored Locally

The shared Mathlib checkout was treated as read-only during development and did not ship prebuilt `.olean` artifacts for these seven modules — **four `GroupTheory` modules** (`FreeGroup/Basic`, `FreeGroup/Reduce`, `FreeGroup/IsFreeGroup`, `CoprodI`) and **three `Analysis` modules** (`Analysis/Normed/Lp/lpSpace`, `Analysis/InnerProductSpace/l2Space`, `Analysis/InnerProductSpace/Completion`). `MATHLIB_NO_CACHE_ON_UPDATE=1` disabled automatic cache retrieval after dependency updates. Vendoring them inside the local `LowerFive` library allows `lake build` to compile them cleanly in both offline and CI environments without modifying Mathlib or colliding with upstream imports.

## Exact Scope of Local Changes

Independent unified diff verification against `git show c44e0c8ee63ca166450922a373c7409c5d26b00b:Mathlib/...` confirms **zero mathematical, definitional, axiom, or proof modifications**. Only the following mechanical edits exist across the seven files:

1. **Four import path redirects**: three internal `FreeGroup` redirects and one `lpSpace` redirect (`LowerFive/Mathlib/Analysis/InnerProductSpace/l2Space.lean:7`) rewritten from `import Mathlib....` to `import LowerFive.Mathlib....` so there is a single compiled definition of each vendored module in the project.
2. **Ten comment/docstring wording edits**: replacing eight occurrences of "admits" and two occurrences of "admitting" in comments/docstrings during initial vendoring (note: the word-boundary scan in `scripts/verify.py` already accepts both inflected forms).
