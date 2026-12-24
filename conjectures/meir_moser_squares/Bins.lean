import Mathlib

/-!
Sizes in bins. Bin `j` is the interval `(b (j+1), b j]` with `b j = 4096 / j^3`; `b (2^15) = 2^(-33)`.
The labels `n` with `1/n` in bin `k` are those from `L k` to `L (k+1) - 1`.
-/

namespace MeirMoser

open Finset

/-- The upper end of bin `j`. -/
noncomputable def b (j : ℕ) : ℝ := 4096 / (j : ℝ) ^ 3

/-- The first label whose square is in bin `k` or a later one. -/
def L (k : ℕ) : ℕ := (k ^ 3 + 4095) / 4096

/-- The bin of a height. -/
noncomputable def bin (H : ℝ) : ℕ := sInf {j | b (j + 1) < H}

theorem b_pos {j : ℕ} (hj : 1 ≤ j) : 0 < b j := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  unfold b; positivity

theorem b_anti {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : b j ≤ b i := by
  have : (0 : ℝ) < i := by exact_mod_cast hi
  have h' : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold b; gcongr

theorem b_lt {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : b j < b i := by
  have : (0 : ℝ) < i := by exact_mod_cast hi
  have h' : (i : ℝ) < j := by exact_mod_cast h
  unfold b; gcongr

theorem exists_b_lt {H : ℝ} (hH : 0 < H) : ∃ j, b (j + 1) < H := by
  obtain ⟨j, hj⟩ := exists_nat_gt (4096 / H)
  refine ⟨j, ?_⟩
  have h1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 j
  have h2 : (0 : ℝ) < (j + 1 : ℕ) := by linarith
  have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 3 := le_self_pow₀ h1 (by norm_num)
  rw [b, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hH] at hj
  push_cast at h3 ⊢
  nlinarith

theorem bin_lt {H : ℝ} (hH : 0 < H) {K : ℕ} (hK : 1 ≤ K) : bin H < K ↔ b K < H := by
  have hne : {j | b (j + 1) < H}.Nonempty := exists_b_lt hH
  constructor
  · intro h
    have h1 : b (bin H + 1) < H := Nat.sInf_mem hne
    exact (b_anti (by omega) h).trans_lt h1
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    exact Nat.lt_succ_of_le (Nat.sInf_le h)

theorem le_bin {H : ℝ} (hH : 0 < H) {K : ℕ} (hK : 1 ≤ K) : K ≤ bin H ↔ H ≤ b K := by
  rw [← not_lt, bin_lt hH hK, not_lt]

theorem b_bin_lt {H : ℝ} (hH : 0 < H) : b (bin H + 1) < H := (bin_lt hH (by omega)).1 (Nat.lt_succ_self _)

theorem le_b_bin {H : ℝ} (hH : 0 < H) (h : 1 ≤ bin H) : H ≤ b (bin H) := (le_bin hH h).1 le_rfl

theorem L_mono : Monotone L := fun i j h => by
  unfold L; exact Nat.div_le_div_right (by have := Nat.pow_le_pow_left h 3; omega)

theorem L_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : L k ≤ n ↔ 1 / (n : ℝ) ≤ b k := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [b, div_le_div_iff₀ h2 (by positivity), one_mul]
  have : L k ≤ n ↔ k ^ 3 ≤ 4096 * n := by unfold L; omega
  rw [this]; exact_mod_cast Iff.rfl

theorem lt_L {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : n < L k ↔ b k < 1 / (n : ℝ) := by
  rw [← not_le, L_le hk hn, not_le]

theorem L_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ L k := by
  have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  unfold L; omega

theorem L_ge (k : ℕ) : (k : ℝ) ^ 3 / 4096 ≤ L k := by
  have : k ^ 3 ≤ 4096 * L k := by unfold L; omega
  rw [div_le_iff₀ (by norm_num), mul_comm]; exact_mod_cast this

theorem L_lt (k : ℕ) : (L k : ℝ) < (k : ℝ) ^ 3 / 4096 + 1 := by
  have : 4096 * L k ≤ k ^ 3 + 4095 := by unfold L; omega
  have h : (4096 : ℝ) * L k ≤ (k : ℝ) ^ 3 + 4095 := by exact_mod_cast this
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by norm_num)]; linarith

theorem L_start : L (2 ^ 15) = 2 ^ 33 := by norm_num [L]

/-- The bin of a label. -/
theorem bin_label {n k : ℕ} (hk : 1 ≤ k) (h1 : L k ≤ n) (h2 : n < L (k + 1)) : bin (1 / (n : ℝ)) = k := by
  have hn : 1 ≤ n := (L_pos hk).trans h1
  have hp : (0 : ℝ) < 1 / n := by have : (0 : ℝ) < n := by exact_mod_cast hn
                                  positivity
  have a1 := (le_bin hp hk).2 ((L_le hk hn).1 h1)
  have a2 := (bin_lt hp (by omega : 1 ≤ k + 1)).2 ((lt_L (by omega) hn).1 h2)
  omega

/-- The number of labels in the bins from `u` to `v - 1`. -/
theorem card_labels {u v : ℕ} (h : u ≤ v) :
    ((v : ℝ) ^ 3 - (u : ℝ) ^ 3) / 4096 - 1 ≤ ((L v - L u : ℕ) : ℝ) ∧ ((L v - L u : ℕ) : ℝ) ≤ ((v : ℝ) ^ 3 - (u : ℝ) ^ 3) / 4096 + 1 := by
  rw [Nat.cast_sub (L_mono h)]
  have := L_ge u; have := L_ge v; have := L_lt u; have := L_lt v
  rw [sub_div]
  constructor <;> linarith

/-- Numbers in `(x, z]` that are pairwise at least `δ` apart are at most `(z - x) / δ + 1`. -/
theorem card_separated {α : Type*} (s : Finset α) (f : α → ℝ) {x z δ : ℝ} (hδ : 0 < δ) (hxz : x ≤ z) (h : ∀ a ∈ s, x < f a ∧ f a ≤ z)
    (hs : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → δ ≤ |f a - f c|) : (s.card : ℝ) ≤ (z - x) / δ + 1 := by
  have hz : 0 ≤ (z - x) / δ := div_nonneg (by linarith) hδ.le
  have h1 : s.card ≤ (range (⌊(z - x) / δ⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun a => ⌊(f a - x) / δ⌋₊) (fun a ha => ?_) fun a ha c hc hac => ?_
    · have := h a ha
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr; exact this.2))
    · by_contra hne
      have h2 := hs a ha c hc hne
      have p1 : 0 ≤ (f a - x) / δ := div_nonneg (by linarith [(h a ha).1]) hδ.le
      have p2 : 0 ≤ (f c - x) / δ := div_nonneg (by linarith [(h c hc).1]) hδ.le
      have a1 := Nat.floor_le p1; have a2 := Nat.lt_floor_add_one ((f a - x) / δ)
      have c1 := Nat.floor_le p2; have c2 := Nat.lt_floor_add_one ((f c - x) / δ)
      simp only at hac
      rw [hac] at a1 a2
      have h3 : |(f a - x) / δ - (f c - x) / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h3
      have : f a - x - (f c - x) = f a - f c := by ring
      rw [this] at h3; linarith
  rw [card_range] at h1
  calc (s.card : ℝ) ≤ (⌊(z - x) / δ⌋₊ + 1 : ℕ) := by exact_mod_cast h1
    _ ≤ (z - x) / δ + 1 := by push_cast; linarith [Nat.floor_le hz]

/-- The first bins of the stages. -/
def q : ℕ → ℕ
  | 0 => 2 ^ 15
  | i + 1 => q i + (q i + 24) / 25

theorem q_ge (i : ℕ) : 2 ^ 15 ≤ q i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [q]; omega

theorem q_succ (i : ℕ) : 26 * q i ≤ 25 * q (i + 1) ∧ 25 * q (i + 1) ≤ 26 * q i + 24 := by
  simp only [q]; omega

end MeirMoser
