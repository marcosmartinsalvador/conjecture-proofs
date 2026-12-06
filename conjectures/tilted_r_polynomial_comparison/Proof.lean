import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.Main
import conjectures.tilted_r_polynomial_comparison.Marked
import conjectures.tilted_r_polynomial_comparison.MarkedInvProof
import conjectures.tilted_r_polynomial_comparison.PtMain
import conjectures.tilted_r_polynomial_comparison.AfMain
import conjectures.tilted_r_polynomial_comparison.AfConventions

/-!
# Proof of `Claim`: Theorems A and B of PROOF.md

Theorem A of `PROOF.md` (GGG Conj. 6.23), machine-checked with no hypothesis:
* `main_of_lemma3` (`Main.lean`): the core, given `Lemma3 n`;
* `markedInv_holds` (`MarkedInvProof.lean`): the invariance of the marked-path counts, for
  every `n`;
* `lemma3_of_markedInv` (`Marked.lean`): `Lemma3 n` from `MarkedInv n`.
* `pointCount_holds` (`PtMain.lean`, with the files `Pt*.lean`): the point count of the open
  tilted Richardson variety over a finite field, which gives GGG Conj. 6.23 itself.

Theorem B of `PROOF.md` (He-Yu Conj. 4.15):
* `theoremB_holds`, `theoremBPoints_holds` (`AfMain.lean`, with the files `Af*.lean`, the
  ported Coxeter-group library `Oai*.lean`, `Tc*.lean`, and `AfTube1.lean` … `AfTube5.lean`
  for He-Yu's Prop. 2.2 and Prop. 4.12 on the tube elements `w_{μ,x}(z)`);
* `theoremBExists` (`AfBridge.lean`): He-Yu's rules are satisfiable for every `n`.
* `AfConventions.lean`: pointwise checks (by `decide`) of the conventions of the Theorem B
  definitions; imported only so that they are checked.
File map in `LEAN.md`.
-/

theorem result : Claim :=
  ⟨fun n => main_of_lemma3 n
      (TiltedCore.lemma3_of_markedInv n (TiltedCore.markedInv_holds n)),
    TiltedCore.markedInv_holds,
    fun n => TiltedCore.lemma3_of_markedInv n (TiltedCore.markedInv_holds n),
    pointCount_holds,
    TiltedCore.theoremB_holds,
    TiltedCore.theoremBExists,
    TiltedCore.theoremBPoints_holds⟩
