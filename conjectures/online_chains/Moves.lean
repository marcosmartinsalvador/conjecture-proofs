import conjectures.online_chains.Potential
import conjectures.online_chains.Flow

/-! Lemma 3: every move from a good state has a good answer. -/

namespace OnlineChains
open Finset
open scoped Classical

variable {n : ℕ}

namespace Par
variable (p : Par n)

theorem floor_sum₁ {x : Fin n → ℝ} (_hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i) - n ≤ ((∑ i, ⌊x i⌋₊ : ℕ) : ℝ) := by
  have : ∑ i : Fin n, (x i - 1) ≤ ∑ i, (⌊x i⌋₊ : ℝ) :=
    Finset.sum_le_sum fun i _ => (Nat.sub_one_lt_floor (x i)).le
  rw [Finset.sum_sub_distrib] at this
  simpa using this

theorem floor_sum₂ {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ((∑ i, ⌊x i⌋₊ : ℕ) : ℝ) ≤ ∑ i, x i := by
  push_cast
  exact Finset.sum_le_sum fun i _ => Nat.floor_le (hx i)

theorem slack : (n : ℝ) ≤ 2 * n ^ 2 * p.B + n := by
  have : (0:ℝ) ≤ 2 * n ^ 2 * p.B := by positivity
  linarith

theorem up_nonneg (c : Fin n → Fin n → ℕ) (a b : Fin n) : 0 ≤ up c a b := Nat.cast_nonneg _

theorem R_big (G : Rel n) (c) : 1 < p.R G c := by
  have := p.N_le_R G c
  have := p.hN
  linarith

/-- Case 1: both sides shrink. -/
theorem case_both {H G₁ G₂ : Rel n} {c : Fin n → Fin n → ℕ} (h1 : IsCore G₁) (h2 : IsCore G₂)
    (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hg : p.Good H c) (s1 : sz G₁ < sz H)
    (s2 : sz G₂ < sz H) : p.Answer H G₁ G₂ c := by
  obtain ⟨x, hx, v1, v2⟩ := divisible h1 h2 hc hg.val (up_nonneg c) one_pos (p.R_big H c)
  have x0 := fun l m t => Routings.nonneg hx l m t
  have hle : ∀ l t, ∑ m, ⌊x l m t⌋₊ ≤ c l t := fun l t => by
    exact (Nat.cast_le (α := ℝ)).1 ((floor_sum₂ fun m => x0 l m t).trans (hx.2.2 l t))
  refine ⟨fun l m t => ⌊x l m t⌋₊, fun l m t h => ?_, hle, Good.inv p ?_, Good.inv p ?_⟩
  · by_contra h'
    simp [hx.2.1 l m t h'] at h
  · refine p.good_drop h1 s1 (fun l m h => ?_) (p.tot₁ hg.tot hle) v1 fun l m _ => ?_
    · refine Finset.sum_eq_zero fun t _ => ?_
      simp only [hx.2.1 l m t (fun h' => h h'.1), Nat.floor_zero]
    · have := floor_sum₁ fun t => x0 l m t
      have := p.slack
      linarith
  · refine p.good_drop h2 s2 (fun m t h => ?_) (p.tot₂ hg.tot hle) v2 fun m t _ => ?_
    · refine Finset.sum_eq_zero fun l _ => ?_
      simp only [hx.2.1 l m t (fun h' => h h'.2), Nat.floor_zero]
    · have := floor_sum₁ fun l => x0 l m t
      have := p.slack
      linarith

/-- Case 2: the first side keeps its size, the second one shrinks. -/
theorem case_left {H G₁ G₂ : Rel n} {c : Fin n → Fin n → ℕ} (hH : IsCore H) (h1 : IsCore G₁)
    (h2 : IsCore G₂) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hg : p.Good H c)
    (s1 : sz G₁ = sz H) (s2 : sz G₂ < sz H) : p.Answer H G₁ G₂ c := by
  obtain ⟨D, hD, hDpos, v2⟩ := spread hH h2 s1 hc hg.val (up_nonneg c) one_pos (p.R_big H c)
  have K0 : (0:ℝ) < p.K := by exact_mod_cast p.hKpos
  have CK : ∀ t, ∑ l, up c l t ≤ p.K := by
    intro t
    have e1 : ∑ l, c l t ≤ ∑ l, ∑ t, c l t := Finset.sum_le_sum fun l _ =>
      Finset.single_le_sum (f := c l) (fun _ _ => Nat.zero_le _) (mem_univ t)
    have := e1.trans hg.tot
    unfold up
    exact_mod_cast this
  have C0 : ∀ t, 0 ≤ ∑ l, up c l t := fun t => Finset.sum_nonneg fun l _ => up_nonneg c l t
  have Dbig : ∀ m t, G₂ m t → p.N / (2 * p.K) ≤ D m t := by
    intro m t h
    have e1 := v2.le_entry h2 h
    have e2 := mul_le_mul_of_nonneg_left (CK t) (hD.nonneg m t)
    have e3 := p.N_le_R H c
    have e4 := p.hN
    rw [div_le_iff₀ (by positivity)]
    linarith
  by_cases hB : ∀ l m t t', G₂ m t → G₂ m t' → |(c l t : ℝ) - c l t'| ≤ p.B
  · -- the colours hardly vary: an exact copy on the first side
    obtain ⟨σ, hσ⟩ := h2.pm
    choose y y1 y2 y3 y4 using fun l => row_flow hD hσ (c l) p.B (hB l)
    have hcp := copy_iff s1 hc hσ
    have supp : ∀ l m t, y l m t ≠ 0 → G₁ l m ∧ G₂ m t := by
      intro l m t h
      have g2 := y1 l m t h
      refine ⟨(col_iff s1 h2 hc g2 l).2 ?_, g2⟩
      by_contra h'
      have := Finset.single_le_sum (f := fun m => y l m t) (fun _ _ => Nat.zero_le _) (mem_univ m)
      have := this.trans (y3 l t)
      rw [hg.off _ _ h'] at this
      exact h (Nat.le_zero.1 this)
    refine ⟨y, supp, y3, Good.inv p ?_, Good.inv p ?_⟩
    · simp only [y2]
      exact p.good_copy σ hcp s1 hg
    · refine p.good_drop h2 s2 (fun m t h => ?_) (p.tot₂ hg.tot y3) v2 fun m t _ => ?_
      · refine Finset.sum_eq_zero fun l _ => ?_
        by_contra h'
        exact h (y1 l m t h')
      · have e1 := Finset.sum_le_sum fun l (_ : l ∈ univ) => y4 l m t
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at e1
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at e1
        have e2 : (n:ℝ) * (2 * n * p.B * D m t) ≤ 2 * n ^ 2 * p.B := by
          have := mul_le_mul_of_nonneg_left (hD.le_one m t)
            (show (0:ℝ) ≤ 2 * n ^ 2 * p.B by positivity)
          linarith
        push_cast
        simp only [up]
        linarith
  · -- the colours vary: the sum of squares falls
    push Not at hB
    obtain ⟨l₀, m₀, t₀, t₁, g0, g1, hB⟩ := hB
    have x0 : ∀ l m t, 0 ≤ up c l t * D m t := fun l m t =>
      mul_nonneg (up_nonneg c l t) (hD.nonneg m t)
    have hle : ∀ l t, ∑ m, ⌊up c l t * D m t⌋₊ ≤ c l t := fun l t => by
      have := floor_sum₂ fun m => x0 l m t
      rw [← Finset.mul_sum, hD.col, mul_one] at this
      exact (Nat.cast_le (α := ℝ)).1 this
    have supp : ∀ l m t, ⌊up c l t * D m t⌋₊ ≠ 0 → G₁ l m ∧ G₂ m t := by
      intro l m t h
      have g2 : G₂ m t := by
        by_contra h'
        simp [hD.supp _ _ h'] at h
      refine ⟨(col_iff s1 h2 hc g2 l).2 ?_, g2⟩
      by_contra h'
      simp [up, hg.off _ _ h'] at h
    have v1 := averaged hc hg.val (up_nonneg c) hD
    refine ⟨fun l m t => ⌊up c l t * D m t⌋₊, supp, hle, Good.inv p ?_, Good.inv p ?_⟩
    · have off : ∀ l m, ¬ G₁ l m → ∑ t, ⌊up c l t * D m t⌋₊ = 0 := fun l m h =>
        Finset.sum_eq_zero fun t _ => by
          by_contra h'
          exact h (supp l m t h').1
      have hR : p.R G₁ (fun l m => ∑ t, ⌊up c l t * D m t⌋₊) ≤ p.R H c - n := by
        have a1 := averaged_sq_gain hD (up c) (l := l₀) (d := p.N / (2 * p.K)) (B := p.B)
          (div_nonneg (by linarith [p.hN]) (by positivity)) (by exact_mod_cast p.hBpos)
          (Dbig _ _ g0) (Dbig _ _ g1) hB.le
        have a2 : psi (fun l m => ∑ t, ⌊up c l t * D m t⌋₊) ≤
            ∑ l, ∑ m, (∑ t, up c l t * D m t) ^ 2 :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (floor_sum₂ fun t => x0 l m t) 2
        have a3 : ∑ l, ∑ t, up c l t ^ 2 = psi c := rfl
        rw [a3] at a1
        have a4 := mul_le_mul_of_nonneg_left (a2.trans a1) p.hq
        have a5 := p.hgain
        have a6 : 2 * (n:ℝ) * stage G₁ (fun l m => ∑ t, ⌊up c l t * D m t⌋₊) ≤ 2 * n * 2 :=
          mul_le_mul_of_nonneg_left (stage_le _ _) (by positivity)
        have a7 : 0 ≤ 2 * (n:ℝ) * stage H c := mul_nonneg (by positivity) (stage_nonneg H c)
        unfold R
        rw [s1]
        linarith
      have hp := p.R_pos G₁ (fun l m => ∑ t, ⌊up c l t * D m t⌋₊)
      refine ⟨off, p.tot₁ hg.tot hle, (v1.sub h1 (δ := n) (by positivity) (by linarith)
        fun l m _ => ?_).mono_M hp hR⟩
      exact floor_sum₁ fun t => x0 l m t
    · refine p.good_drop h2 s2 (fun m t h => ?_) (p.tot₂ hg.tot hle) v2 fun m t _ => ?_
      · refine Finset.sum_eq_zero fun l _ => ?_
        by_contra h'
        exact h (supp l m t h').2
      · have a1 := floor_sum₁ fun l => x0 l m t
        rw [← Finset.sum_mul] at a1
        have := p.slack
        linarith

end Par
end OnlineChains
