import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.Main
import conjectures.tilted_r_polynomial_comparison.Marked
import conjectures.tilted_r_polynomial_comparison.MarkedInvProof
import conjectures.tilted_r_polynomial_comparison.PtMain

/-!
# Proof of `Claim`: the path formula of GGG Conjecture 6.23

Theorem A of `PROOF.md` (GGG Conj. 6.23), machine-checked with no hypothesis:
* `main_of_lemma3` (`Main.lean`): the core, given `Lemma3 n`;
* `markedInv_holds` (`MarkedInvProof.lean`): the invariance of the marked-path counts, for
  every `n`;
* `lemma3_of_markedInv` (`Marked.lean`): `Lemma3 n` from `MarkedInv n`.
* `pointCount_holds` (`PtMain.lean`, with the files `Pt*.lean`): the point count of the open
  tilted Richardson variety over a finite field, which gives GGG Conj. 6.23 itself.
File map in `LEAN.md`.
-/

theorem result : Claim :=
  ⟨fun n => main_of_lemma3 n
      (TiltedCore.lemma3_of_markedInv n (TiltedCore.markedInv_holds n)),
    TiltedCore.markedInv_holds,
    fun n => TiltedCore.lemma3_of_markedInv n (TiltedCore.markedInv_holds n),
    pointCount_holds⟩
