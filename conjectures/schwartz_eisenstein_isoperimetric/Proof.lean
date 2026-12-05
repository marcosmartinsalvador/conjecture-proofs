import Mathlib
import conjectures.schwartz_eisenstein_isoperimetric.Statement
import conjectures.schwartz_eisenstein_isoperimetric.Main
import conjectures.schwartz_eisenstein_isoperimetric.FaceCount
import conjectures.schwartz_eisenstein_isoperimetric.Parity
import conjectures.schwartz_eisenstein_isoperimetric.Equality
import conjectures.schwartz_eisenstein_isoperimetric.Attain
import conjectures.schwartz_eisenstein_isoperimetric.Thm2

/-!
# Proof of `Claim`: the bound and the rest of `PROOF.md`, in six parts

* `BoundClaim` (`Main.lean`, `Schwartz.claim_holds`): `f ≥ 3 h(β)`, hence `f² ≥ 9 N(β)`. The
  route replaces the plane topology of `PROOF.md` (Lemmas 2 to 4) by a finite holonomy
  argument and the Euler trail by a counting lemma on even multigraphs.
* `FaceCountClaim` (`FaceCount.lean`): `2 N(β)` faces, by counting the faces of `𝒯` modulo
  the translation lattice of `G_β` and the free action of the rotations.
* `ParityClaim` (`Parity.lean`): `f ≡ N (mod 2)`, by signed areas of the folded faces on
  lattice classes (with a developing map, `Develop.lean`, `ParityDev.lean`) and a count on
  faces and edges (`ParityCount.lean`).
* `EqualityClaim` (`Equality.lean`) and `AttainClaim` (`Attain.lean`, the two-sided
  colouring of `𝒯(n)`).
* `Theorem2Claim` (`Thm2.lean`): a developing map with values in lattice isometries, a
  coordinate description of the bands about the cone points (`RingDef`, `Ring`, `Embed`,
  `SumDist2`, `SumDist`, `Mult`, `Rays`) and an abstract counting lemma (`Count.lean`).
-/

theorem result : Claim :=
  ⟨Schwartz.claim_holds, Schwartz.face_count_claim, Schwartz.parity_claim,
    Schwartz.equality_claim, Schwartz.attain_claim, Schwartz.theorem2_claim⟩
