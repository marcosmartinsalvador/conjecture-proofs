import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.Main
import conjectures.tilted_r_polynomial_comparison.Marked
import conjectures.tilted_r_polynomial_comparison.MarkedInvProof

/-!
# Proof of `Claim`: GGG's four rules determine the path formula of Conjecture 6.23

The combinatorial core of Theorem A of `PROOF.md`, machine-checked with no hypothesis:
* `main_of_lemma3` (`Main.lean`): the core, given `Lemma3 n`;
* `markedInv_holds` (`MarkedInvProof.lean`): the invariance of the marked-path counts, for
  every `n`;
* `lemma3_of_markedInv` (`Marked.lean`): `Lemma3 n` from `MarkedInv n`.
File map in `LEAN.md`.
-/

theorem result : Claim :=
  ⟨fun n => main_of_lemma3 n
      (TiltedCore.lemma3_of_markedInv n (TiltedCore.markedInv_holds n)),
    TiltedCore.markedInv_holds,
    fun n => TiltedCore.lemma3_of_markedInv n (TiltedCore.markedInv_holds n)⟩
