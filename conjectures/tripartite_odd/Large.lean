import conjectures.tripartite_odd.Estimate
import conjectures.tripartite_odd.Transfer
import conjectures.tripartite_odd.Split

/-!
# Theorem 1: large parts (PROOF.md, sections 5 to 7, the assembly)

The product vector `Dw` of the weights is realised by simple turning words: `JK` pure A
packets with the correction vector (section 5, by the transfer lemma and the estimate of
section 7), the pure B and C packets, and the mixed words. The splitting lemma then gives the
decomposition.
-/

open Finset

namespace TripartiteOdd

/-- The vector of products of the weights is realised by simple turning words. -/
theorem real_Dw {k r s t : ℕ} (h : Hyp k r s t) :
    Real sig1 (k + 1) (2 * k + 1) (Dw k r s t) := by
  classical
  have hk := h.hk
  -- the mixed words
  have hY0 : ∀ v : Lab (k + 1), ∃ w : ℕ → Lab (k + 1), lp v = 0 → Mixed k v 2 1 3 w := by
    intro v
    by_cases hv : lp v = 0
    · obtain ⟨w, hw⟩ := mixed_Y k hk v hv
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => v, fun h' => absurd h' hv⟩
  choose wY hY using hY0
  have hv₀ : lp ((0, 0) : Lab (k + 1)) = 0 := by
    simp [lp, tp]
  obtain ⟨wZ, hZ⟩ := mixed_Z k hk (0, 0) hv₀
  -- the correction vector and the pure A packets
  have hleg : Legal k (Ebulk k r s t wY wZ (0, 0)) := bulk_legal h hv₀ hY hZ
  have hnrm := bulk_nrm h hv₀ hY hZ
  have hG : Gen (2 * k + 1) (WA k) (JK k r s t) (Ebulk k r s t wY wZ (0, 0)) :=
    (transfer k hk _ hleg).mono (le_trans (Nat.mul_le_mul_left _ hnrm) (estimate h))
  have hA : Real sig1 (k + 1) (2 * k + 1)
      (fun x y => (JK k r s t : ℤ) * Uv (cA k) x y + Ebulk k r s t wY wZ (0, 0) x y) :=
    realize (extA k) (extAr k) (extA_tab k hk) (extAr_tab k hk) (Nat.le_succ k) (JK k r s t)
      (JK k r s t) _ hG le_rfl
  -- the pure B and C packets
  have hB : Real sig1 (k + 1) (2 * k + 1) (fun x y => (bK k r s t : ℤ) * Uv (cB k) x y) :=
    (packet_real (extB k) (extB_tab k hk) (Nat.le_succ k)).nsmul _
  have hC : Real sig1 (k + 1) (2 * k + 1) (fun x y => (cK k r s t : ℤ) * Uv (cC k) x y) :=
    (packet_real (extC k) (extC_tab k hk) (Nat.le_succ k)).nsmul _
  -- the mixed words
  have hYr : ∀ v, lp v = 0 → Real sig1 (k + 1) (2 * k + 1) (cntZ (2 * k + 1) (wY v)) :=
    fun v hv => real_word (wY v) (hY v hv).per (hY v hv).inj (hY v hv).turn
  have hM1 : Real sig1 (k + 1) (2 * k + 1) (fun x y => ∑ v ∈ (univ : Finset (Lab (k + 1))),
      (if lp v = 0 then (DvK k r s t v : ℤ) * cntZ (2 * k + 1) (wY v) x y else 0)) := by
    refine Real.sum univ (fun v x y =>
      if lp v = 0 then (DvK k r s t v : ℤ) * cntZ (2 * k + 1) (wY v) x y else 0) ?_
    intro v _
    by_cases hv : lp v = 0
    · exact ((hYr v hv).nsmul (DvK k r s t v)).congr (fun x y _ => by simp [hv])
    · exact Real.zero.congr (fun x y _ => by simp [hv])
  have hM2 : Real sig1 (k + 1) (2 * k + 1) (fun x y => (z0K k r s t : ℤ) *
      (cntZ (2 * k + 1) (wY (0, 0)) x y + cntZ (2 * k + 1) wZ x y)) :=
    ((hYr (0, 0) hv₀).add (real_word wZ hZ.per hZ.inj hZ.turn)).nsmul _
  -- everything together
  refine ((((hA.add hB).add hC).add hM1).add hM2).congr (fun x y _ => ?_)
  simp only [Ebulk, Mmix]
  ring

/-- Theorem 1, sufficiency: for large parts the conditions give a decomposition. -/
theorem large_parts (k r s t : ℕ) (h : Hyp k r s t) :
    HasCycleDecomposition (2 * k + 1) r s t := by
  classical
  obtain ⟨ι, hι, w, hper, hinj, hturn, hcount⟩ := real_Dw h
  have hk := h.hk
  refine splitting_seq (L := 2 * k + 1) (by omega) lp (wgt k r s t) (lsig sig1) w hper hinj
    hturn ?_ (wgt_sum k r s t 0) (wgt_sum k r s t 1) (wgt_sum k r s t 2)
  intro g g' hgg
  have h1 := hcount g g' hgg
  simp only [Dw, if_neg hgg] at h1
  exact_mod_cast h1

end TripartiteOdd
