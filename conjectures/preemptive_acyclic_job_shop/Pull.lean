import conjectures.preemptive_acyclic_job_shop.Signs

/-!
# The way back, and the signs

The second half of Lemma 1.4 of Karingula and Lovett (arXiv:2609.20979).
-/

namespace JobShop

open Function

variable {G : Type} [AddCommGroup G]

/-- Weights on the split are moved back to where `P` is not zero, and pay one sign for it. -/
theorem pull {L : Type} {P : G × L → ℝ} (h0 : ∀ p, 0 ≤ P p) (hP : (support P).Finite) (v : G)
    {R : G × (L × Bool) → ℝ} (r0 : ∀ p, 0 ≤ R p) (rP : ∀ p, half P (3 • v) p = 0 → R p = 0)
    {β : ℝ} (hβ : 1 / 3 ≤ β) (ht : ∑' p : G × L, R (p.1, p.2, true) = β)
    (hf : ∑' p : G × L, R (p.1, p.2, false) = 1 - β) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ S : G × L → ℝ, (∀ p, 0 ≤ S p) ∧ (∀ p, P p = 0 → S p = 0) ∧
      ∀ (φ : G →+ ℝ) (ψ : L → ℝ), ∑' p, S p * (φ p.1 + ψ p.2) =
        ∑' p, R p * (φ p.1 + ψ p.2.1) + e * φ v := by
  classical
  set w : G := 3 • v with hw
  have hR : (support R).Finite := fin_of_le (half_fin hP w) rP
  have hF := fin_half hR false
  have hT := fin_half hR true
  set F : G × L → ℝ := fun p => R (p.1, p.2, false) with hFd
  set T : G × L → ℝ := fun p => R (p.1, p.2, true) with hTd
  let c : G × L → ℝ := fun p => if P (p.1 + w, p.2) = 0 then -1 else 1
  have hc : ∀ p, c p = -1 ∨ c p = 1 := fun p => by
    by_cases h : P (p.1 + w, p.2) = 0 <;> simp [c, h]
  have hFc := fin_mul hF c
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * ∑' p, F p * c p := ⟨_, rfl⟩
  have a1 : a ≤ 2 := by
    have : ∑' p, F p * c p ≤ ∑' p, F p := by
      refine Summable.tsum_le_tsum ?_ (summable_of_fin hFc) (summable_of_fin hF)
      intro p
      have := r0 (p.1, p.2, false)
      rcases hc p with h | h <;> rw [h] <;> simp only [hFd] <;> linarith
    rw [ha]; linarith
  have a2 : -2 ≤ a := by
    have : ∑' p, -F p ≤ ∑' p, F p * c p := by
      refine Summable.tsum_le_tsum ?_ (summable_of_fin hF).neg (summable_of_fin hFc)
      intro p
      have := r0 (p.1, p.2, false)
      rcases hc p with h | h <;> rw [h] <;> simp only [hFd] <;> linarith
    rw [tsum_neg] at this
    rw [ha]; linarith
  obtain ⟨e, he, e1, e2⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ -1 ≤ e - a ∧ e - a ≤ 1 := by
    rcases le_total 0 a with h | h
    · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
  obtain ⟨t, htd⟩ : ∃ t, t = 1 / 2 + (e - a) / (6 * β) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by linarith
  have t1 : 3 * (2 * t - 1) * β = e - a := by rw [htd]; field_simp; ring
  have t2 : 0 ≤ t := by nlinarith
  have t3 : t ≤ 1 := by nlinarith
  let g : G × L → ℝ := fun p => F p * ((1 + c p) / 2) + t * T p
  let g' : G × L → ℝ := fun p => F p * ((1 - c p) / 2) + (1 - t) * T p
  have hg : (support g).Finite := fin_add (fin_mul hF _) (fin_mul' hT _)
  have hg' : (support g').Finite := fin_add (fin_mul hF _) (fin_mul' hT _)
  have g0 : ∀ p, 0 ≤ g p := by
    intro p
    have h1 := r0 (p.1, p.2, false)
    have h2 := r0 (p.1, p.2, true)
    refine add_nonneg (mul_nonneg h1 ?_) (mul_nonneg t2 h2)
    rcases hc p with h | h <;> rw [h] <;> norm_num
  have g0' : ∀ p, 0 ≤ g' p := by
    intro p
    have h1 := r0 (p.1, p.2, false)
    have h2 := r0 (p.1, p.2, true)
    refine add_nonneg (mul_nonneg h1 ?_) (mul_nonneg (by linarith) h2)
    rcases hc p with h | h <;> rw [h] <;> norm_num
  refine ⟨e, he, fun p => sh w g p + sh (-w) g' p, fun p => add_nonneg (g0 _) (g0' _), ?_, ?_⟩
  · -- nothing lands where `P` vanishes
    intro p hp
    have h1 : g (p.1 - w, p.2) = 0 := by
      have h2 : c (p.1 - w, p.2) = -1 := by simp [c, hp]
      have h3 : T (p.1 - w, p.2) = 0 := by
        apply rP
        have := h0 (p.1 - w - w, p.2)
        simp [half, hp, this]
      simp only [g, h2, h3]; norm_num
    have h1' : g' (p.1 + w, p.2) = 0 := by
      have h3 : T (p.1 + w, p.2) = 0 := by
        apply rP
        have := h0 (p.1 + w + w, p.2)
        simp [half, hp, this]
      by_cases h4 : P (p.1 + w + w, p.2) = 0
      · have h5 : F (p.1 + w, p.2) = 0 := by
          apply rP
          simp [half, hp, h4]
        simp only [g', h3, h5]; norm_num
      · have h2 : c (p.1 + w, p.2) = 1 := by simp [c, h4]
        simp only [g', h2, h3]; norm_num
    simp only [sh, sub_neg_eq_add, h1, h1', add_zero]
  · intro φ ψ
    have hφ : φ w = 3 * φ v := by rw [hw, map_nsmul]; simp
    simp only [add_mul]
    rw [Summable.tsum_add (summable_of_fin (fin_mul (fin_sh _ hg) _))
      (summable_of_fin (fin_mul (fin_sh _ hg') _)), tsum_sh_mul, tsum_sh_mul,
      ← Summable.tsum_add (summable_of_fin (fin_mul hg _)) (summable_of_fin (fin_mul hg' _)),
      tsum_split (fin_mul hR _)]
    have e3 : ∀ p : G × L, g p * (φ (p.1 + w) + ψ p.2) + g' p * (φ (p.1 + -w) + ψ p.2) =
        (F p * (φ p.1 + ψ p.2) + T p * (φ p.1 + ψ p.2)) +
          (φ w * (F p * c p) + φ w * (2 * t - 1) * T p) := by
      intro p
      simp only [g, g', map_add, map_neg]; ring
    simp only [e3]
    rw [Summable.tsum_add (summable_of_fin (fin_add (fin_mul hF _) (fin_mul hT _)))
      (summable_of_fin (fin_add (fin_mul' hFc _) (fin_mul' hT _))),
      Summable.tsum_add (summable_of_fin (fin_mul' hFc _)) (summable_of_fin (fin_mul' hT _)),
      tsum_mul_left, tsum_mul_left, ht, hφ]
    congr 1
    have : 3 * φ v * ∑' p, F p * c p + 3 * φ v * (2 * t - 1) * β = φ v * (a + 3 * (2 * t - 1) * β) := by
      rw [ha]; ring
    rw [this, t1]; ring

/-- **Signs from nearly invariant weights** (Karingula and Lovett, Lemma 1.4). -/
theorem signs (n : ℕ) : ∀ (L : Type) (P : G × L → ℝ), (∀ p, 0 ≤ P p) → (support P).Finite →
    ∑' p, P p = 1 → ∀ v : Fin n → G,
    (∀ j, 2 / 3 ≤ ∑' p : G × L, min (P p) (P (p.1 - 6 • v j, p.2))) →
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∃ R : G × L → ℝ, (∀ p, 0 ≤ R p) ∧
      (∀ p, P p = 0 → R p = 0) ∧ ∀ (φ : G →+ ℝ) (ψ : L → ℝ), ∑' p, R p * (φ p.1 + ψ p.2) =
        ∑' p, P p * (φ p.1 + ψ p.2) + ∑ j, ε j * φ (v j) := by
  induction n with
  | zero =>
    intro L P h0 hP h1 v hv
    exact ⟨fun _ => 1, fun j => j.elim0, P, h0, fun p h => h, fun φ ψ => by simp⟩
  | succ n ih =>
    intro L P h0 hP h1 v hv
    have hQ := half_fin hP (3 • v 0)
    have q1 := half_mean hP (3 • v 0)
    obtain ⟨ε, hε, R, r0, rP, hR⟩ := ih (L × Bool) (half P (3 • v 0)) (half_nonneg h0 _) hQ
      (by have := q1 0 1; simpa [h1] using this) (fun j => v j.succ)
      (fun j => (hv j.succ).trans (half_near h0 hP _ _))
    have hRf : (support R).Finite := fin_of_le hQ rP
    have hβ := half_true (P := P) (3 • v 0)
    set β := ∑' p : G × L, half P (3 • v 0) (p.1, p.2, true) with hβd
    have hβ1 : 1 / 3 ≤ β := by
      have := hv 0
      rw [show (6 : ℕ) • v 0 = 3 • v 0 + 3 • v 0 by rw [← add_nsmul]] at this
      rw [hβ]; linarith
    have ht : ∑' p : G × L, R (p.1, p.2, true) = β := by
      have := hR 0 fun q => if q.2 then 1 else 0
      rw [tsum_split (fin_mul hRf _), tsum_split (fin_mul hQ _)] at this
      simpa using this
    have hf : ∑' p : G × L, R (p.1, p.2, false) = 1 - β := by
      have := hR 0 1
      rw [tsum_split (fin_mul hRf _)] at this
      simp only [AddMonoidHom.zero_apply, Pi.one_apply, zero_add, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero] at this
      rw [Summable.tsum_add (summable_of_fin (fin_half hRf false))
        (summable_of_fin (fin_half hRf true)), ht] at this
      have h2 := q1 0 1
      simp only [AddMonoidHom.zero_apply, Pi.one_apply, zero_add, mul_one, h1] at h2
      linarith
    obtain ⟨e, he, S, s0, sP, hS⟩ := pull h0 hP (v 0) r0 rP hβ1 ht hf
    refine ⟨Fin.cons e ε, ?_, S, s0, sP, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using he
      · simpa using hε j
    · intro φ ψ
      rw [hS, hR φ fun q => ψ q.1, q1, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

end JobShop
