import conjectures.angular_resolution.Geometry

/-!
Counting coarse places. A place is a pair `(i, k)` in `Fin N × Fin N`; the point stands at
`t = i / N`, `h = δ k / N`.
-/

open Finset

namespace AngRes

/-- A set of numbers below `N` whose members differ by at most `m` has at most `m + 1` members. -/
theorem card_le_of_diff {N : ℕ} (s : Finset (Fin N)) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i ∈ s, ∀ j ∈ s, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ m) : (#s : ℝ) ≤ m + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have h1 : s ⊆ Finset.Icc (s.min' hne) (s.max' hne) := fun x hx =>
    Finset.mem_Icc.2 ⟨s.min'_le x hx, s.le_max' x hx⟩
  have h2 := Finset.card_le_card h1
  rw [Fin.card_Icc] at h2
  have h3 := h _ (s.max'_mem hne) _ (s.min'_mem hne)
  have h4 : ((s.min' hne : Fin N) : ℕ) ≤ ((s.max' hne : Fin N) : ℕ) := s.min'_le _ (s.max'_mem hne)
  have h5 := (abs_le.1 h3).2
  have h6 : (#s : ℝ) ≤ (((s.max' hne : Fin N) : ℕ) + 1 - ((s.min' hne : Fin N) : ℕ) : ℕ) := by
    exact_mod_cast h2
  rw [Nat.cast_sub (by omega)] at h6
  push_cast at h6
  linarith

variable {N : ℕ} {δ γ : ℝ}

/-- Horizontal place. -/
noncomputable def tt (p : Fin N × Fin N) : ℝ := ((p.1 : ℕ) : ℝ) / N

/-- Height above the parabola. -/
noncomputable def hh (δ : ℝ) (p : Fin N × Fin N) : ℝ := δ * ((p.2 : ℕ) : ℝ) / N

theorem tt_nonneg (p : Fin N × Fin N) : 0 ≤ tt p := by unfold tt; positivity

theorem tt_lt_one (p : Fin N × Fin N) : tt p < 1 := by
  have h : (0 : ℝ) < N := by exact_mod_cast p.1.pos
  unfold tt; rw [div_lt_one h]; exact_mod_cast p.1.isLt

theorem hh_nonneg (hδ : 0 ≤ δ) (p : Fin N × Fin N) : 0 ≤ hh δ p := by unfold hh; positivity

theorem hh_le (hδ : 0 ≤ δ) (p : Fin N × Fin N) : hh δ p ≤ δ := by
  have h : (0 : ℝ) < N := by exact_mod_cast p.1.pos
  unfold hh; rw [div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast p.2.isLt.le) hδ

theorem hh_sub_le (hδ : 0 ≤ δ) (p q : Fin N × Fin N) : |hh δ p - hh δ q| ≤ δ := by
  rw [abs_le]
  constructor <;> linarith [hh_nonneg hδ p, hh_nonneg hδ q, hh_le hδ p, hh_le hδ q]

theorem tt_sub_le (p q : Fin N × Fin N) : |tt p - tt q| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [tt_nonneg p, tt_nonneg q, tt_lt_one p, tt_lt_one q]

/-- `(a, b | c)` is active: `c` is far from `a` and `b`, and sees them in nearly one direction. -/
def Act (δ γ : ℝ) (a b c : Fin N × Fin N) : Prop :=
  γ / 2 ≤ |tt a - tt c| ∧ γ / 2 ≤ |tt b - tt c| ∧
    |G (tt a) (hh δ a) (tt b) (hh δ b) (tt c) (hh δ c)| ≤ 4 / N

theorem Act.symm {a b c : Fin N × Fin N} (h : Act δ γ a b c) : Act δ γ b a c := by
  refine ⟨h.2.1, h.1, ?_⟩
  have e : G (tt b) (hh δ b) (tt a) (hh δ a) (tt c) (hh δ c)
      = -G (tt a) (hh δ a) (tt b) (hh δ b) (tt c) (hh δ c) := by unfold G; ring
  rw [e, abs_neg]; exact h.2.2

/-- With `a`, `c` and the height of `b` given, there are at most 17 places for `b`. -/
theorem count_b (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ : 384 * δ ≤ γ ^ 2) (a c : Fin N × Fin N)
    (k : Fin N) (s : Finset (Fin N)) (hs : ∀ i ∈ s, Act δ γ a (i, k) c) : (#s : ℝ) ≤ 17 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  have := card_le_of_diff s (m := 16) (by norm_num) (by
    intro i hi j hj
    obtain ⟨-, h2, h3⟩ := hs i hi
    obtain ⟨-, h2', h3'⟩ := hs j hj
    have h4 := phi_lower (δ := δ) (by linarith : 0 < γ / 2) (by nlinarith)
      (hh_sub_le hδ0 (i, k) c) h2 (show γ / 2 ≤ |tt (j, k) - tt c| from h2')
    have h5 : phi (tt (i, k)) (hh δ (i, k)) (tt c) (hh δ c) -
        phi (tt (j, k)) (hh δ (i, k)) (tt c) (hh δ c) =
        G (tt a) (hh δ a) (tt (j, k)) (hh δ (j, k)) (tt c) (hh δ c) -
        G (tt a) (hh δ a) (tt (i, k)) (hh δ (i, k)) (tt c) (hh δ c) := by
      have : hh δ (i, k) = hh δ (j, k) := rfl
      unfold G; rw [this]; ring
    rw [h5] at h4
    have h6 := abs_sub (G (tt a) (hh δ a) (tt (j, k)) (hh δ (j, k)) (tt c) (hh δ c))
      (G (tt a) (hh δ a) (tt (i, k)) (hh δ (i, k)) (tt c) (hh δ c))
    have h7 : |tt (i, k) - tt (j, k)| = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / N := by
      unfold tt; rw [← sub_div, abs_div, abs_of_pos hN]
    rw [h7, div_le_iff₀ hN] at h4
    have h8 : 2 * |G (tt a) (hh δ a) (tt (j, k)) (hh δ (j, k)) (tt c) (hh δ c) -
        G (tt a) (hh δ a) (tt (i, k)) (hh δ (i, k)) (tt c) (hh δ c)| * N ≤ 2 * (4 / N + 4 / N) * N :=
      mul_le_mul_of_nonneg_right (by linarith) hN.le
    have h9 : 2 * (4 / (N : ℝ) + 4 / N) * N = 16 := by field_simp; norm_num
    linarith)
  linarith

/-- The share of places for `c`, given `a` and `b` at heights number `k` and `k'`. -/
noncomputable def wt (δ : ℝ) (k k' : Fin N) : ℝ :=
  if k = k' then 1 else 17 / (δ * |((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)|)

theorem wt_nonneg (hδ : 0 ≤ δ) (k k' : Fin N) : 0 ≤ wt δ k k' := by
  unfold wt; split_ifs
  · norm_num
  · positivity

/-- With `a`, `b` and the height of `c` given, `c` has at most the share `wt` of all places. -/
theorem count_c (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ) (hδ : 384 * δ ≤ γ ^ 2)
    (a b : Fin N × Fin N)
    (k : Fin N) (s : Finset (Fin N)) (hs : ∀ i ∈ s, Act δ γ a b (i, k)) :
    (#s : ℝ) ≤ N * wt δ a.2 b.2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  have hsN : (#s : ℝ) ≤ N := by
    have := Finset.card_le_univ s
    rw [Fintype.card_fin] at this; exact_mod_cast this
  unfold wt
  split_ifs with hk
  · linarith
  set K : ℝ := |((a.2 : ℕ) : ℝ) - ((b.2 : ℕ) : ℝ)| with hK
  have hKpos : 0 < K := by
    rw [hK, abs_pos, sub_ne_zero]
    intro h; exact hk (Fin.ext (by exact_mod_cast h))
  have hKN : K ≤ N := by
    rw [hK, abs_le]
    have h1 : ((a.2 : ℕ) : ℝ) < N := by exact_mod_cast a.2.isLt
    have h2 : ((b.2 : ℕ) : ℝ) < N := by exact_mod_cast b.2.isLt
    have h3 : (0 : ℝ) ≤ ((a.2 : ℕ) : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ ((b.2 : ℕ) : ℝ) := by positivity
    constructor <;> linarith
  have hδ1 : δ ≤ 1 := by nlinarith
  rcases lt_or_ge (δ * K) 4 with h4 | h4
  · refine hsN.trans ?_
    have : 1 ≤ 17 / (δ * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hhk : |hh δ a - hh δ b| = δ * K / N := by
    unfold hh
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hδ0, abs_of_pos hN]
  have := card_le_of_diff s (m := 16 * N / (δ * K)) (by positivity) (by
    intro i hi j hj
    obtain ⟨h1, h2, h3⟩ := hs i hi
    obtain ⟨h1', h2', h3'⟩ := hs j hj
    have hG : |G (tt a) (hh δ a) (tt b) (hh δ b) (tt (i, k)) (hh δ (i, k))| ≤
        |hh δ a - hh δ b| := by
      rw [hhk]; refine h3.trans ?_
      exact div_le_div_of_nonneg_right h4 hN.le
    have h5 := move_lower (δ := δ) (g := γ / 2) (tc' := tt (j, k)) (by linarith) (by linarith)
      (by nlinarith) (hh_sub_le hδ0.le b (i, k)) (hh_sub_le hδ0.le a b) h1 h2 h1' h2'
      (tt_sub_le _ _) (tt_sub_le _ _) hG
    have h6 := abs_sub (G (tt a) (hh δ a) (tt b) (hh δ b) (tt (i, k)) (hh δ (i, k)))
      (G (tt a) (hh δ a) (tt b) (hh δ b) (tt (j, k)) (hh δ (i, k)))
    have h3'' : |G (tt a) (hh δ a) (tt b) (hh δ b) (tt (j, k)) (hh δ (i, k))| ≤ 4 / N := h3'
    have h7 : |tt (i, k) - tt (j, k)| = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / N := by
      unfold tt; rw [← sub_div, abs_div, abs_of_pos hN]
    rw [h7, hhk] at h5
    have h8 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / N * (δ * K / N) ≤ 16 / N := by
      have : 16 / (N : ℝ) = 2 * (4 / N + 4 / N) := by ring
      rw [this]; linarith
    rw [le_div_iff₀ (by positivity)]
    have h9 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / N * (δ * K / N) * N ^ 2 ≤ 16 / N * N ^ 2 :=
      mul_le_mul_of_nonneg_right h8 (by positivity)
    have e1 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / N * (δ * K / N) * (N : ℝ) ^ 2 =
        |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * (δ * K) := by field_simp
    have e2 : 16 / (N : ℝ) * N ^ 2 = 16 * N := by field_simp
    linarith)
  refine this.trans ?_
  have h1 : (1 : ℝ) ≤ N / (δ * K) := by
    rw [le_div_iff₀ (by positivity)]
    have : δ * K ≤ 1 * K := mul_le_mul_of_nonneg_right hδ1 hKpos.le
    linarith
  have e : (N : ℝ) * (17 / (δ * K)) = 16 * N / (δ * K) + N / (δ * K) := by ring
  rw [e]; linarith

end AngRes
