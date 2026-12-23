# Third-Party Notices

This repository is licensed under the Apache License, Version 2.0 (see `LICENSE`).

## Formal Library Dependencies (Vendored Minimal Pure-Mathlib Slices)

- **`leanprover-community/mathlib4`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `v4.36.0`)
  - License: Apache License 2.0.
- **`google-deepmind/formal-papers`** (`PaperLib`) at commit `91adefe6461210c45db016e24d90cbff62062886`
  - License: Apache License 2.0 (`licenses/FormalPapers-Apache-2.0.txt`).
  - Scope: **25** unmodified `.lean` files providing the unconditional Maynard–Tao multidimensional Selberg sieve, simplex concentration, and composite-modulus Bombieri–Vinogradov lemmas.
- **`TauCetiProject/TauCeti`** at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
  - License: Apache License 2.0 (`licenses/TauCeti-Apache-2.0.txt`).
  - Scope: **70** unmodified `.lean` files (transitive `TauCeti` import closure of the vendored `PaperLib` modules).
- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/823.lean`)
  - License: Apache License 2.0 (Copyright 2026 The Formal Conjectures Authors).
  - Reference specification for `Erdos823.erdos_823`.

## Mathematical Source

- **Paul Pollack**, *Remarks on fibers of the sum-of-divisors function*, in *Analytic Number Theory: In Honor of Helmut Maier's 60th Birthday*, Springer (2015), pp. 305–320.
  Adapted cleanly to prove `Erdos823.erdos_823` using a linear-form Maynard–Tao prime-pair theorem (`a_i * n - 1`).
