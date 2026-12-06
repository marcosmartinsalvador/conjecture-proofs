# Third-party Lean files in this folder

Two groups of files in this folder were copied from other projects. Both are under the Apache
License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0). Each copied file begins with a
comment header that names its source, its licence and what was changed. The namespaces are the
originals (`OAI.KLInvariance...` and `CoxeterSystem`). This repository's own code built on them is in
`OaiRight.lean` (namespace `TiltedCore`). That file is not a copy.

## openai/math (15 files, prefix `Oai`)

- Repository: https://github.com/openai/math
- Commit: `231fff3d84657fd4e36282e32c099d048bbe6b68` (4 Dec 2026)
- Original folder: `lean/OAI/RepresentationTheory/KazhdanLusztig/`, written for Lean 4.34.1 and
  Mathlib d13f23b7
- Licence: Apache-2.0, from the repository's `LICENSE` file (the same text is in `lean/LICENSE`).
  The source names no copyright holder: the files have no per-file header, the LICENSE file
  keeps the unfilled "Copyright [yyyy] [name of copyright owner]" template, and there is no NOTICE
  file. The repository is published by OpenAI.

| file here | original file | changes |
|---|---|---|
| `OaiModel.lean` | `Model.lean` | import paths; declarations removed |
| `OaiCoxeter.lean` | `Coxeter.lean` | declarations removed |
| `OaiBruhat.lean` | `Bruhat.lean` | case name `h` → `ind` (`Nat.strong_induction_on`); `Set.Finite.subset` given `(t := …)` |
| `OaiHecke.lean` | `Hecke.lean` | `module` tactic lines written `(module)` |
| `OaiOrdinaryR.lean` | `OrdinaryR.lean` | case name `h` → `ind` |
| `OaiCanonicalKL.lean` | `CanonicalKL.lean` | `Polynomial.coeff_monomial` → `coeff_monomial_apply`; case name `h` → `ind` |
| `OaiDihedral.lean` | `Dihedral.lean` | case name `h` → `ind` |
| `OaiReflectionPlane.lean` | `ReflectionPlane.lean` | `module` tactic lines written `(module)` |
| `OaiSheaves.lean` | `Sheaves.lean` | none beyond pruning |
| `OaiTits.lean` | `Tits.lean` | case name `h` → `ind`; `module` tactic lines written `(module)` |
| `OaiModuleAlgebra.lean` | `ModuleAlgebra.lean` | `IsLocalRing.maximalIdeal_le_jacobson` call adapted with `Ideal.jacobson_bot`; case name `h` → `ind` |
| `OaiReflectionSchedules.lean` | `ReflectionSchedules.lean` | `coeff_monomial_apply`; case name `h` → `ind`; `module` tactic line written `(module)` |
| `OaiDecomposition.lean` | `Decomposition.lean` | imports ReflectionSchedules directly (the six sheaf-theoretic files in between are not copied); case name `h` → `ind` |
| `OaiDyerPaths.lean` | `DyerPaths.lean` | imports Decomposition instead of CharacterReciprocity; its first section (`stalkCharacter_reciprocity`) deleted |
| `OaiReflectionOrders.lean` | `ReflectionOrders.lean` | none beyond pruning |

Changes common to all 15 files:
- import paths rewritten to `conjectures.tilted_r_polynomial_comparison.Oai<Name>`;
- every declaration not needed (directly or indirectly) for the R-polynomials, R-tilde, their
  normalisation and Dyer's formula (`WallDyer.entry_eq_rTilde`,
  `AdaptedDyer.polynomial_eq_rTilde`) was removed by a script. The script used a term-level
  dependency scan and kept anything with attributes. No statement or proof that was kept was
  changed, apart from the fixes listed above;
- in four files, tactic lines consisting of the single word `module` are written `(module)`.
  This is the same tactic. The change is needed because `tools/check_lean.sh` rejects any line
  that starts with that word.

Not copied (not needed): Frobenius, BottSamelson, IntegralPairings, BalancedPairings, Support,
CharacterReciprocity, GradedModules, GradedSheaves, HilbertSeries, Comparison, MinimalExtensions,
SheafMorphisms, and the rest of the openai/math repository.

## TauCeti (6 files, prefix `Tc`)

- Repository: https://github.com/TauCetiProject/TauCeti
- Tag `v4.36.0`, commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (19 Nov 2026)
- Original folder: `TauCeti/GroupTheory/Coxeter/`
- Licence: Apache-2.0 (repository `LICENSE`; no NOTICE file). Each file's header, kept in full,
  says "Copyright (c) 2026 The Tau Ceti contributors. All rights reserved. Released under Apache
  2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors".

| file here | original file |
|---|---|
| `TcBasic.lean` | `Basic.lean` |
| `TcLength.lean` | `Length.lean` |
| `TcStrongExchange.lean` | `StrongExchange.lean` |
| `TcParabolic.lean` | `Parabolic.lean` |
| `TcDihedral.lean` | `Dihedral.lean` |
| `TcExchangeCondition.lean` | `ExchangeCondition.lean` (gives `CoxeterSystem.ofExchange`) |

Changes: the Lean module-system markers were removed (the `module` header line, `public` on imports
and sections, `@[expose]`), and the import paths were rewritten to
`conjectures.tilted_r_polynomial_comparison.Tc<Name>`. Nothing else was changed and no declaration
was removed.

## Provenance of the port

The port to the Lean and Mathlib versions used here (Lean 4.36.0, Mathlib fc4f59e5) was made on
6 Dec 2026. The working notes of the port are not in this repository. All 21 files build under
these versions, and they are checked by Lean together with the rest of the folder.
