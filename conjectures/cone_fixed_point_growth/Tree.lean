import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A geodesic tree in a group, and the number of descendants of a point in it. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- The word length with respect to `T`. -/
noncomputable def len (T : Finset G) (x : G) : ℕ := sInf {n | x ∈ T ^ n}

/-- The sphere of radius `n`. -/
noncomputable def sph (T : Finset G) (n : ℕ) : Finset G := (T ^ n).filter fun x => len T x = n

variable {T : Finset G}

theorem mem_sph {n : ℕ} {x : G} : x ∈ sph T n ↔ x ∈ T ^ n ∧ len T x = n := by
  simp [sph]

theorem len_le {n : ℕ} {x : G} (h : x ∈ T ^ n) : len T x ≤ n := Nat.sInf_le h

theorem mem_sph_len {n : ℕ} {x : G} (h : x ∈ T ^ n) : x ∈ sph T (len T x) :=
  mem_sph.2 ⟨Nat.sInf_mem (s := {n | x ∈ T ^ n}) ⟨n, h⟩, rfl⟩

theorem sph_zero : sph T 0 = {1} := by
  ext x
  simp only [mem_sph, pow_zero, Finset.mem_one, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.le_zero.1 (len_le (by simp [h]))⟩⟩

theorem sph_disj {m n : ℕ} {x : G} (h : x ∈ sph T m) (h' : x ∈ sph T n) : m = n :=
  (mem_sph.1 h).2.symm.trans (mem_sph.1 h').2

theorem exists_parent {m : ℕ} {x : G} (h : x ∈ sph T (m + 1)) :
    ∃ t ∈ T, x * t⁻¹ ∈ sph T m := by
  obtain ⟨h1, h2⟩ := mem_sph.1 h
  rw [pow_succ, Finset.mem_mul] at h1
  obtain ⟨y, hy, t, ht, rfl⟩ := h1
  refine ⟨t, ht, ?_⟩
  rw [mul_inv_cancel_right]
  refine mem_sph.2 ⟨hy, le_antisymm (len_le hy) ?_⟩
  have h3 := (mem_sph.1 (mem_sph_len hy)).1
  have h4 : y * t ∈ T ^ (len T y + 1) := by rw [pow_succ]; exact Finset.mul_mem_mul h3 ht
  have := len_le h4
  omega

open Classical in
/-- The last letter of a shortest word for `x`. -/
noncomputable def letter (T : Finset G) (x : G) : G :=
  if h : ∃ t ∈ T, x * t⁻¹ ∈ sph T (len T x - 1) then h.choose else 1

/-- The parent of `x`. -/
noncomputable def par (T : Finset G) (x : G) : G := x * (letter T x)⁻¹

theorem letter_spec {m : ℕ} {x : G} (h : x ∈ sph T (m + 1)) :
    letter T x ∈ T ∧ par T x ∈ sph T m := by
  have h1 : ∃ t ∈ T, x * t⁻¹ ∈ sph T (len T x - 1) := by
    rw [(mem_sph.1 h).2]; exact exists_parent h
  have h2 : letter T x ∈ T ∧ x * (letter T x)⁻¹ ∈ sph T (len T x - 1) := by
    unfold letter
    rw [dite_eq_left h1]
    exact h1.choose_spec
  rw [(mem_sph.1 h).2] at h2
  exact h2

theorem iterate_par {k : ℕ} : ∀ (j : ℕ) {y : G}, y ∈ sph T (k + j) →
    (par T)^[j] y ∈ sph T k ∧ ((par T)^[j] y)⁻¹ * y ∈ T ^ j
  | 0, y, h => by simpa using h
  | j + 1, y, h => by
    obtain ⟨h1, h2⟩ := letter_spec (m := k + j) h
    obtain ⟨h3, h4⟩ := iterate_par j h2
    rw [Function.iterate_succ_apply]
    refine ⟨h3, ?_⟩
    rw [pow_succ, Finset.mem_mul]
    exact ⟨_, h4, _, h1, by simp [par, mul_assoc]⟩

/-- The number of descendants of `x` in the sphere of radius `n`. -/
noncomputable def cnt (T : Finset G) (n : ℕ) (x : G) : ℕ :=
  ((sph T n).filter fun y => (par T)^[n - len T x] y = x).card

theorem cnt_le {k n : ℕ} (hk : k ≤ n) {x : G} (hx : x ∈ sph T k) :
    cnt T n x ≤ (sph T (n - k)).card := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold cnt
  rw [(mem_sph.1 hx).2, Nat.add_sub_cancel_left]
  refine Finset.card_le_card_of_injOn (fun y => x⁻¹ * y) ?_ fun a _ b _ h => mul_left_cancel h
  intro y hy
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
  have h3 := (iterate_par j h1).2
  rw [h2] at h3
  refine Finset.mem_coe.2 (mem_sph.2 ⟨h3, le_antisymm (len_le h3) ?_⟩)
  have h4 : y ∈ T ^ (k + len T (x⁻¹ * y)) := by
    rw [pow_add, Finset.mem_mul]
    exact ⟨x, (mem_sph.1 hx).1, _, (mem_sph.1 (mem_sph_len h3)).1, by simp⟩
  have h5 := len_le h4
  rw [(mem_sph.1 h1).2] at h5
  show j ≤ len T (x⁻¹ * y)
  omega

theorem cnt_one (n : ℕ) : cnt T n 1 = (sph T n).card := by
  have h0 : (1 : G) ∈ sph T 0 := by simp [sph_zero]
  unfold cnt
  rw [(mem_sph.1 h0).2, Nat.sub_zero, Finset.filter_true_of_mem]
  intro y hy
  have := (iterate_par (k := 0) n (by simpa using hy)).1
  simpa [sph_zero] using this

theorem cnt_eq_sum {k n : ℕ} (hk : k < n) {x : G} (hx : x ∈ sph T k) :
    cnt T n x = ∑ z ∈ (sph T (k + 1)).filter fun z => par T z = x, cnt T n z := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  have e1 : k + 1 + j - k = j + 1 := by omega
  unfold cnt
  rw [(mem_sph.1 hx).2, e1]
  rw [Finset.card_eq_sum_card_fiberwise (f := (par T)^[j])
    (t := (sph T (k + 1)).filter fun z => par T z = x)]
  · refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    rw [(mem_sph.1 hz1).2, Nat.add_sub_cancel_left, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    rw [Function.iterate_succ_apply']
    exact ⟨fun h => h.2, fun h => ⟨by rw [h, hz2], h⟩⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    rw [Function.iterate_succ_apply'] at h2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(iterate_par j h1).1, h2⟩)

end ConeFixedPoint
