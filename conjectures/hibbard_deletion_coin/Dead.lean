import conjectures.hibbard_deletion_coin.Step3

/-! Two of the three walkers meet in one update: this is rare if they are far from each other. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- Two of the walkers are near each other, one way round the circle or the other. -/
def Nr (n M : ℕ) (L : ℝ) (s : Fin 3 → Walker) : Prop :=
  ((s 1).loc : ℝ) - (s 0).loc < 2 * L * M ∨ ((s 2).loc : ℝ) - (s 1).loc < 2 * L * M ∨
    (n : ℝ) * M - 2 * L * M < ((s 2).loc : ℝ) - (s 0).loc

open Classical in
noncomputable def nr (n M : ℕ) (L : ℝ) (s : Fin 3 → Walker) : ℝ := if Nr n M L s then 1 else 0

lemma nr_nonneg (L : ℝ) (s : Fin 3 → Walker) : 0 ≤ nr n M L s := by
  unfold nr; split_ifs <;> norm_num

omit [NeZero n] [NeZero M] in
lemma sep_lt {L : ℝ} {x y : ℤ} (hL : 0 ≤ L) (h1 : L * M ≤ (y : ℝ) - x)
    (h2 : (y : ℝ) - x ≤ n * M - L * M) : Sep n M L x y := by
  intro t
  have hLM : 0 ≤ L * M := by positivity
  have hnM : (0 : ℝ) ≤ n * M := by positivity
  push_cast
  rcases le_or_gt t 0 with ht | ht
  · have h3 : (n : ℝ) * M * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnM (by exact_mod_cast ht)
    rw [abs_of_nonpos (by linarith)]; linarith
  · have h3 : (n : ℝ) * M * 1 ≤ n * M * t := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      gcongr
    rw [abs_of_nonneg (by linarith)]; linarith

lemma sep_far {L : ℝ} (hL : 0 ≤ L) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s)
    (ha : Al n s) (hf : ¬ Nr n M L s) : ∀ a b, a ≠ b →
      slot n (s a).loc ≠ slot n (s b).loc ∧ Sep n M (2 * L) (s a).loc (s b).loc := by
  unfold Nr at hf
  push Not at hf
  obtain ⟨h1, h2, h3⟩ := hf
  have hLM : 0 ≤ 2 * L * M := by positivity
  have a1 : Sep n M (2 * L) (s 0).loc (s 1).loc := sep_lt (by linarith) h1 (by linarith)
  have a2 : Sep n M (2 * L) (s 1).loc (s 2).loc := sep_lt (by linarith) h2 (by linarith)
  have a3 : Sep n M (2 * L) (s 0).loc (s 2).loc := sep_lt (by linarith) (by linarith) (by linarith)
  intro a b hab
  refine ⟨ha.ne a b hab, ?_⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | assumption | exact Sep.symm (by assumption)

/-- If two walkers meet, one of them has hopped to the other. -/
lemma meet_far {L : ℝ} (hL : 0 < L) {A A' : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s)
    (ha : Al n s) (hf : ¬ Nr n M L s) (o : ℤ → Bool) {a : Fin 3} {b : Bool} {z : ℕ}
    (hl : Leaf (s a).loc b A A' z) (hd : ¬ Al n (mv o (slot n (s a).loc) (sg b * z) s)) :
    2 * L * M ≤ z := by
  have hsep := sep_far hL.le h ha hf
  have key : ∀ i k, i ≠ k → slot n (mv o (slot n (s a).loc) (sg b * z) s i).loc =
      slot n (mv o (slot n (s a).loc) (sg b * z) s k).loc → 2 * L * M ≤ z := by
    have key2 : ∀ i k, slot n (s i).loc = slot n (s a).loc → slot n (s k).loc ≠ slot n (s a).loc →
        slot n ((s i).loc + sg b * z) = slot n (s k).loc → 2 * L * M ≤ z := by
      intro i k h1 h2 h3
      have h4 : slot n ((s a).loc + sg b * z) = slot n (s k).loc := by
        rw [← h3]
        rw [slot_eq_iff] at h1 ⊢
        have : (s a).loc + sg b * z - ((s i).loc + sg b * z) = -((s i).loc - (s a).loc) := by ring
        rw [this]; exact (dvd_neg).2 h1
      have h5 : A' (slot n ((s a).loc + sg b * z)) = {lev n M (s k).loc} := by
        refine sub_singleton (hl.sub _) ?_ (hl.ne _)
        rw [h4]; exact h.ok.occ k
      rw [hl.land, singleton_inj] at h5
      obtain ⟨t, ht⟩ := dvd_of_slot_lev h4 h5
      have h6 := (hsep a k (fun hh => h2 (by rw [hh]))).2 (-t)
      have h7 : (((s a).loc + n * M * -t : ℤ) : ℝ) - (s k).loc = -((sg b * z : ℤ) : ℝ) := by
        have : (s a).loc + n * M * -t - (s k).loc = -(sg b * z) := by linarith
        exact_mod_cast this
      rw [h7, abs_neg] at h6
      push_cast at h6
      rw [abs_mul, abs_sg, one_mul, Nat.abs_cast] at h6
      exact h6
    intro i k hik he
    by_cases h1 : slot n (s i).loc = slot n (s a).loc
    · by_cases h2 : slot n (s k).loc = slot n (s a).loc
      · exact absurd (h1.trans h2.symm) (ha.ne i k hik)
      · rw [mv_loc_eq o _ h1, mv_loc_ne o _ h2] at he
        exact key2 i k h1 h2 he
    · by_cases h2 : slot n (s k).loc = slot n (s a).loc
      · rw [mv_loc_ne o _ h1, mv_loc_eq o _ h2] at he
        exact key2 k i h2 h1 he.symm
      · rw [mv_loc_ne o _ h1, mv_loc_ne o _ h2] at he
        exact absurd he (ha.ne i k hik)
  unfold Al at hd
  by_contra hc
  refine hd ⟨fun hh => hc (key 0 1 (by decide) hh), fun hh => hc (key 1 2 (by decide) hh),
    fun hh => hc (key 0 2 (by decide) hh)⟩

lemma one_sub_al (s : Fin 3 → Walker) : 0 ≤ 1 - al n s ∧ 1 - al n s ≤ 1 := by
  have h1 := al_nonneg (n := n) s
  have h2 := al_le (n := n) s
  constructor <;> linarith

/-- The mean loss when two of the walkers meet. -/
lemma T_dead_le {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 6) (hn : 8 ≤ n) (hnM : n ≤ M) (o : Way) {L : ℝ}
    (hL : 1 ≤ L) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) (ha : Al n s) :
    T o (fun A s => (1 - al n s) * (zz M s * Real.exp (κ * DD A s))) A s ≤
      12 * (1 + 1 / κ) ^ 2 * Ks (3 * κ) (Fin 3) * (zz M s * (1 / L + nr n M L s)) *
        Real.exp (6 * κ * DD A s) / n := by
  have hM := M_pos' (M := M)
  have hz := h.zz_ge
  have hnr := nr_nonneg (n := n) (M := M) L s
  have hL0 : 0 < L := by linarith
  set η := 1 / L + nr n M L s with hη
  have hη0 : 0 ≤ η := by positivity
  set C := 12 * (1 + 1 / κ) ^ 2 * (zz M s * η) with hC
  have hC0 : 0 ≤ C := by positivity
  have hsm : Sm (3 * κ) C A s o (fun A s => (1 - al n s) * (zz M s * Real.exp (κ * DD A s))) := by
    refine ⟨fun j hj => ?_, fun a b A' z hl => ?_⟩
    · rw [al_one ha, sub_self, zero_mul, abs_zero]
      have := cj_add_nonneg A j
      positivity
    · have h2 := (abs_le.1 (zz_hop hn hnM o hl)).2
      have h3 := DD_hop h.ok o hl
      have h4 := hop_len hnM (by simpa using hn) hl
      set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' with hd
      have hd0 : 0 ≤ d := D_nonneg _ _
      obtain ⟨q0, q1⟩ := one_sub_al (n := n) (mv o (slot n (s a).loc) (sg b * z) s)
      have h5 : 1 - al n (mv o (slot n (s a).loc) (sg b * z) s) ≤ η * (1 + 2 * d) := by
        by_cases hal : Al n (mv o (slot n (s a).loc) (sg b * z) s)
        · rw [al_one hal, sub_self]; positivity
        · refine q1.trans ?_
          by_cases hf : Nr n M L s
          · have : nr n M L s = 1 := by unfold nr; rw [ite_eq_left hf]
            have h6 : 1 ≤ η := by rw [hη, this]; have : 0 ≤ 1 / L := by positivity
                                  linarith
            nlinarith
          · have h6 := meet_far hL0 h ha hf o hl hal
            have h7 : 2 * L ≤ 1 + 2 * d := by
              refine le_trans ?_ h4
              rwa [le_div_iff₀ hM]
            calc (1 : ℝ) = 1 / L * L := by field_simp
              _ ≤ η * (1 + 2 * d) := by
                gcongr
                · rw [hη]; linarith
                · linarith
      have h6 : 0 < zz M (mv o (slot n (s a).loc) (sg b * z) s) := by
        have := ((tr_closed (n := n) (M := M) o).hop h a b A' z hl).zz_ge; linarith
      have h7 : zz M (mv o (slot n (s a).loc) (sg b * z) s) ≤ zz M s * (3 + 4 * d) := by
        nlinarith [mul_nonneg hd0 (by linarith : 0 ≤ zz M s - 1)]
      have h8 : Real.exp (κ * DD (update A' (slot n (s a).loc) univ)
          (mv o (slot n (s a).loc) (sg b * z) s)) ≤ Real.exp (κ * d) := by
        have := mul_le_mul_of_nonneg_left h3 h0.le
        gcongr
      have h9 := one_add_le_fx h0 hd0
      rw [abs_of_nonneg (by positivity)]
      have e3 : Real.exp (3 * κ * d) = Real.exp (κ * d) * Real.exp (κ * d) * Real.exp (κ * d) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [e3]
      set e := Real.exp (κ * d) with he
      have he0 : 0 < e := Real.exp_pos _
      calc _ ≤ (η * (1 + 2 * d)) * (zz M s * (3 + 4 * d) * e) := by gcongr
        _ ≤ (η * (2 * (1 + d))) * (zz M s * (6 * (1 + d)) * e) := by gcongr <;> linarith
        _ ≤ (η * (2 * ((1 + 1 / κ) * e))) * (zz M s * (6 * ((1 + 1 / κ) * e)) * e) := by gcongr
        _ = _ := by rw [hC]; ring
  have h2 := (abs_le.1 (hsm.T_le (by omega) h.ok (by linarith) (by linarith) hC0)).2
  refine h2.trans (le_of_eq ?_)
  rw [hC]
  ring_nf

end

end Coin
