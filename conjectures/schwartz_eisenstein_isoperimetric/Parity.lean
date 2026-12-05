import conjectures.schwartz_eisenstein_isoperimetric.ParityDev
import conjectures.schwartz_eisenstein_isoperimetric.FaceCount

/-!
# Theorem 1 of `PROOF.md`, second sentence: `f ≡ N (mod 2)`

From `parity_signed` (signed areas of the folded faces), `pc_signed_zero` (they add up to
`0`), so black and white faces are equally many (`pc_black_white`), hence `N` each
(`face_count_claim`); and `f ≡ #black (mod 2)` (`pc_fold_parity`).
-/

namespace Schwartz

theorem parity_claim : ParityClaim := by
  intro β hβ c hc
  obtain ⟨Fv, σ, hσ, hinv, htri⟩ := parity_signed hβ hc
  have hsum := pc_signed_zero hβ Fv hinv (fun q => σ * colSign (c q)) (fun f => (htri f).symm)
  have hbw := pc_black_white hβ c σ hσ hsum
  have htot := pc_total hβ c
  have hfc := face_count_claim β hβ
  have hpar := pc_fold_parity hβ c
  have hB : (blackCount β c : ℤ) = normSq β := by
    have h1 : ((blackCount β c + whiteCount β c : ℕ) : ℤ) = 2 * normSq β := by
      rw [htot]; exact hfc
    rw [hbw] at h1
    push_cast at h1
    rw [hbw]
    linarith
  rw [hB] at hpar
  exact hpar

end Schwartz
