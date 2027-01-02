import conjectures.cone_fixed_point_growth.Records
import Mathlib.Algebra.BigOperators.Field

/-! In a group of exponential growth there is a bounded function that can be cut into finitely many
pieces whose right translates add up to `q > 1` times the function. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

open Classical in
/-- The weight of `x`: `q ^ |x|` times the share of the sphere of radius `n` that descends from `x`. -/
noncomputable def wt (T : Finset G) (q : ℝ) (n : ℕ) (x : G) : ℝ :=
  if x ∈ sph T (len T x) ∧ len T x ≤ n then q ^ len T x * cnt T n x / (sph T n).card else 0

open Classical in
/-- The part of `f` on the points whose last letter is `t`. -/
noncomputable def piece (T : Finset G) (f : G → ℝ) (t x : G) : ℝ :=
  if x ∈ sph T (len T x) ∧ x ≠ 1 ∧ letter T x = t then f x else 0

variable {T : Finset G} {q : ℝ}

theorem wt_of_mem {k n : ℕ} {x : G} (hx : x ∈ sph T k) (hk : k ≤ n) :
    wt T q n x = q ^ k * cnt T n x / (sph T n).card := by
  have h := (mem_sph.1 hx).2
  unfold wt
  rw [ite_eq_left ⟨by rwa [h], by rwa [h]⟩, h]

theorem wt_nonneg (hq : 1 < q) (n : ℕ) (x : G) : 0 ≤ wt T q n x := by
  unfold wt; split_ifs <;> positivity

theorem wt_le_one (hq : 1 < q) {n : ℕ}
    (hn : ∀ k ≤ n, ((sph T k).card : ℝ) / q ^ k ≤ (sph T n).card / q ^ n) (x : G) :
    wt T q n x ≤ 1 := by
  by_cases h : x ∈ sph T (len T x) ∧ len T x ≤ n
  · rw [wt_of_mem h.1 h.2]
    set k := len T x
    have hq0 : 0 < q := by linarith
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have h1 : (cnt T n x : ℝ) ≤ (sph T (n - k)).card := by exact_mod_cast cnt_le h.2 h.1
    have h2 := hn (n - k) (Nat.sub_le _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    have h3 : q ^ n = q ^ k * q ^ (n - k) := by rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    have h4 : q ^ k * ((sph T (n - k)).card : ℝ) ≤ (sph T n).card := by
      have h5 : 0 < q ^ (n - k) := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h4
  · unfold wt; rw [ite_eq_right h]; exact zero_le_one

theorem sph_card_pos (hq : 1 < q) {n : ℕ}
    (hn : ∀ k ≤ n, ((sph T k).card : ℝ) / q ^ k ≤ (sph T n).card / q ^ n) :
    0 < ((sph T n).card : ℝ) := by
  have h := hn 0 (Nat.zero_le _)
  have h1 : 0 < q ^ n := by positivity
  simp only [sph_zero, Finset.card_singleton, Nat.cast_one, pow_zero, div_one] at h
  rw [le_div_iff₀ h1] at h
  linarith

theorem one_mem_sph : (1 : G) ∈ sph T 0 := by simp [sph_zero]

theorem wt_one (hq : 1 < q) {n : ℕ}
    (hn : ∀ k ≤ n, ((sph T k).card : ℝ) / q ^ k ≤ (sph T n).card / q ^ n) : wt T q n 1 = 1 := by
  rw [wt_of_mem one_mem_sph (Nat.zero_le _), cnt_one, pow_zero, one_mul]
  exact div_self (sph_card_pos hq hn).ne'

/-- The pieces of `f`, moved by right translations, add up to the sum of `f` over the children. -/
theorem sum_piece (f : G → ℝ) {k : ℕ} {x : G} (hx : x ∈ sph T k) :
    ∑ t ∈ T, piece T f t (x * t) = ∑ z ∈ (sph T (k + 1)).filter fun z => par T z = x, f z := by
  classical
  unfold piece
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => x * t) ?_ (fun a _ b _ h => mul_left_cancel h) ?_
    fun _ _ => rfl
  · intro t ht
    obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 ht
    have h4 : par T (x * t) = x := by rw [par, h3, mul_inv_cancel_right]
    obtain ⟨m, hm⟩ : ∃ m, len T (x * t) = m + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => h2 ?_
      rw [h, sph_zero] at h1
      simpa using h1
    rw [hm] at h1
    have h5 := (letter_spec h1).2
    rw [h4] at h5
    rw [sph_disj hx h5]
    exact Finset.mem_filter.2 ⟨h1, h4⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    have h3 : x * letter T z = z := by rw [← h2, par, inv_mul_cancel_right]
    refine ⟨letter T z, Finset.mem_filter.2 ⟨(letter_spec h1).1, ?_⟩, h3⟩
    rw [h3]
    refine ⟨by rwa [(mem_sph.1 h1).2], ?_, rfl⟩
    rintro rfl
    exact absurd (sph_disj h1 one_mem_sph) (Nat.succ_ne_zero k)

theorem sum_piece_wt {k n : ℕ} (hk : k < n) {x : G} (hx : x ∈ sph T k) :
    ∑ t ∈ T, piece T (wt T q n) t (x * t) = q * wt T q n x := by
  rw [sum_piece _ hx, wt_of_mem hx hk.le, cnt_eq_sum hk hx]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [wt_of_mem (Finset.mem_filter.1 hz).1 hk, pow_succ]
  ring

theorem exists_paradox (h : ¬ Subexponential G) :
    ∃ (T : Finset G) (q : ℝ) (f : G → ℝ) (c : G → G → ℝ), 1 < q ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      f 1 = 1 ∧ (∀ t x, 0 ≤ c t x) ∧ (∀ x, ∑ t ∈ T, c t x ≤ f x) ∧
      ∀ x, ∑ t ∈ T, c t (x * t) = q * f x := by
  classical
  obtain ⟨T, q, h1T, hinv, hq, hrec⟩ := exists_records h
  obtain ⟨φ, hφ, hr⟩ := extraction_of_frequently_atTop hrec
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : ∀ x, ∃ a ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun i => wt T q (φ i) x) U (𝓝 a) := by
    intro x
    have h1 : ∀ i, wt T q (φ i) x ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨wt_nonneg hq _ _, wt_le_one hq (hr i) _⟩
    exact isCompact_Icc.ultrafilter_le_nhds (U.map fun i => wt T q (φ i) x)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' h1)))
  choose f hf hft using hlim
  have hpt : ∀ t x, Tendsto (fun i => piece T (wt T q (φ i)) t x) U (𝓝 (piece T f t x)) := by
    intro t x
    unfold piece
    split_ifs
    · exact hft x
    · exact tendsto_const_nhds
  refine ⟨T, q, f, piece T f, hq, fun x => (hf x).1, fun x => (hf x).2, ?_, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hft 1) ?_
    simp only [wt_one hq (hr _)]
    exact tendsto_const_nhds
  · intro t x
    unfold piece; split_ifs
    exacts [(hf x).1, le_rfl]
  · intro x
    unfold piece
    by_cases h1 : x ∈ sph T (len T x) ∧ x ≠ 1
    · simp only [h1, ne_eq, not_false_eq_true, true_and]
      rw [Finset.sum_ite_eq]
      split_ifs
      exacts [le_rfl, (hf x).1]
    · rw [Finset.sum_eq_zero fun t _ => ite_eq_right fun h2 => h1 ⟨h2.1, h2.2.1⟩]
      exact (hf x).1
  · intro x
    by_cases hx : x ∈ sph T (len T x)
    · refine tendsto_nhds_unique (tendsto_finsetSum _ fun t _ => hpt t (x * t)) ?_
      refine ((hft x).const_mul q).congr' ?_
      have : ∀ᶠ i in atTop, len T x < φ i := hφ.tendsto_atTop.eventually_gt_atTop _
      filter_upwards [hU this] with i hi
      exact (sum_piece_wt hi hx).symm
    · have h0 : f x = 0 := by
        refine tendsto_nhds_unique (hft x) ?_
        have : ∀ i, wt T q (φ i) x = 0 := fun i => ite_eq_right fun h => hx h.1
        simp only [this]; exact tendsto_const_nhds
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun t ht => ite_eq_right fun h2 => hx ?_
      have h3 : x ∈ T ^ (len T (x * t) + 1) := by
        rw [pow_succ, Finset.mem_mul]
        exact ⟨_, (mem_sph.1 h2.1).1, t⁻¹, hinv t ht, mul_inv_cancel_right x t⟩
      exact mem_sph_len h3

end ConeFixedPoint
