import Mathlib
import conjectures.tripartite_odd.Statement

/-!
# Closed walks as periodic sequences

A closed walk of length `ℓ` is a sequence `w : ℕ → α` of period `ℓ` (`Per ℓ w`); its sides
are the pairs `w i, w (i + 1)` for `i < ℓ`. `ecnt` counts the sides on a given unordered
pair, `vis` the visits to a given point. `Turning` is the test of PROOF.md, sections 1 and 2:
consecutive points lie in different parts, and at every visit the two neighbours have
opposite signs. Three operations: rotation, reversal and joining two closed walks at a
common point.
-/

namespace TripartiteOdd

open Finset

/-- The twelve types: four in each of the three parts (types 0-3 in part 0, and so on). -/
abbrev Ty : Type := Fin 12

/-- The part of a type. -/
def tp (a : Ty) : Fin 3 := ⟨a.val / 4, by omega⟩

/-- For two types in different parts: the number of the part that neither lies in. So the
pair of parts 1, 2 has index 0, the pair 0, 2 has index 1 and the pair 0, 1 has index 2. -/
def pairIdx (a b : Ty) : Fin 3 := ⟨(6 - a.val / 4 - b.val / 4) % 3, Nat.mod_lt _ (by norm_num)⟩

section General

variable {α : Type}

/-- `w` has period `ℓ`. -/
def Per (ℓ : ℕ) (w : ℕ → α) : Prop := ∀ i, w (i + ℓ) = w i

/-- 1 if the side `x y` is the unordered pair `a b`, else 0. -/
def edge [DecidableEq α] (x y a b : α) : ℕ := if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0

/-- The number of sides of the closed walk `w` (of length `ℓ`) on the pair `a b`. -/
def ecnt [DecidableEq α] (ℓ : ℕ) (w : ℕ → α) (a b : α) : ℕ :=
  ∑ i ∈ range ℓ, edge (w i) (w (i + 1)) a b

/-- The number of visits of the closed walk `w` (of length `ℓ`) to `x`. -/
def vis [DecidableEq α] (ℓ : ℕ) (w : ℕ → α) (x : α) : ℕ :=
  ∑ i ∈ range ℓ, if w i = x then 1 else 0

/-- Consecutive points lie in different parts, and at each visit the two neighbours have
opposite signs. -/
def Turning (gp : α → Fin 3) (σ : α → α → Bool) (w : ℕ → α) : Prop :=
  ∀ i, gp (w i) ≠ gp (w (i + 1)) ∧ σ (w (i + 1)) (w i) ≠ σ (w (i + 1)) (w (i + 2))

/-- Rotation: start `d` steps later. -/
def rot (d : ℕ) (w : ℕ → α) : ℕ → α := fun i => w (i + d)

/-- Reversal of a closed walk of length `ℓ` (keeps the point at position 0). -/
def rv (ℓ : ℕ) (w : ℕ → α) : ℕ → α := fun i => w ((ℓ - 1) * i)

/-- Two closed walks `u` (length `ℓ₁`) and `q` (length `ℓ₂`) with `u 0 = q 0`, joined at that
point: first all of `u`, then all of `q`. -/
def cat (ℓ₁ ℓ₂ : ℕ) (u q : ℕ → α) : ℕ → α :=
  fun i => if i % (ℓ₁ + ℓ₂) < ℓ₁ then u (i % (ℓ₁ + ℓ₂)) else q (i % (ℓ₁ + ℓ₂) - ℓ₁)

theorem Per.add_mul {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (i c : ℕ) : w (i + c * ℓ) = w i := by
  induction c with
  | zero => simp
  | succ c ih => rw [show i + (c + 1) * ℓ = (i + c * ℓ) + ℓ by ring, h, ih]

theorem Per.mod {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (i : ℕ) : w (i % ℓ) = w i := by
  rw [← h.add_mul (i % ℓ) (i / ℓ), Nat.mod_add_div']

private theorem walks_sum_shift_one {M : Type} [AddCommMonoid M] {ℓ : ℕ} (f : ℕ → M)
    (hf : ∀ i, f (i + ℓ) = f i) :
    ∑ i ∈ range ℓ, f (i + 1) = ∑ i ∈ range ℓ, f i := by
  cases ℓ with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ (fun i => f (i + 1)), Finset.sum_range_succ' (fun i => f i)]
    have := hf 0
    rw [Nat.zero_add] at this
    rw [this]

/-- A sum of a periodic function over one period does not depend on where it starts. -/
theorem sum_range_shift {M : Type} [AddCommMonoid M] {ℓ : ℕ} (f : ℕ → M)
    (hf : ∀ i, f (i + ℓ) = f i) (d : ℕ) :
    ∑ i ∈ range ℓ, f (i + d) = ∑ i ∈ range ℓ, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := walks_sum_shift_one (ℓ := ℓ) (fun i => f (i + d))
      (fun i => by simp only [Nat.add_right_comm i ℓ d, hf])
    rw [← ih, ← h1]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_right_comm, Nat.add_assoc]

private theorem walks_edge_swap [DecidableEq α] (x y a b : α) :
    edge x y a b = edge y x a b := by
  unfold edge
  by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rw [if_pos h1, if_pos (by tauto)]
  · rw [if_neg h1, if_neg (by tauto)]

private theorem walks_edge_comm [DecidableEq α] (x y a b : α) :
    edge x y a b = edge x y b a := by
  unfold edge
  by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rw [if_pos h1, if_pos (by tauto)]
  · rw [if_neg h1, if_neg (by tauto)]

theorem ecnt_comm [DecidableEq α] (ℓ : ℕ) (w : ℕ → α) (a b : α) :
    ecnt ℓ w a b = ecnt ℓ w b a := by
  unfold ecnt
  exact Finset.sum_congr rfl (fun i _ => walks_edge_comm _ _ _ _)

/-- A point that the walk passes is visited at least once in a period. -/
theorem vis_pos [DecidableEq α] {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (hℓ : 0 < ℓ) (i : ℕ) :
    0 < vis ℓ w (w i) := by
  unfold vis
  have hm : i % ℓ ∈ range ℓ := Finset.mem_range.2 (Nat.mod_lt _ hℓ)
  have := Finset.single_le_sum (f := fun j => if w j = w i then 1 else 0)
    (fun j _ => Nat.zero_le _) hm
  simp only [h.mod, if_true] at this
  omega

/-- A visited point occurs at some position of the period. -/
theorem exists_of_vis_pos [DecidableEq α] {ℓ : ℕ} {w : ℕ → α} {x : α} (h : 0 < vis ℓ w x) :
    ∃ i, i < ℓ ∧ w i = x := by
  by_contra hne
  push_neg at hne
  unfold vis at h
  rw [Finset.sum_eq_zero] at h
  · exact lt_irrefl _ h
  · intro i hi
    rw [if_neg (hne i (Finset.mem_range.1 hi))]

/-! ### Rotation -/

theorem rot_per {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (d : ℕ) : Per ℓ (rot d w) := by
  intro i
  show w (i + ℓ + d) = w (i + d)
  rw [Nat.add_right_comm, h]

theorem rot_turning {gp : α → Fin 3} {σ : α → α → Bool} {w : ℕ → α} (h : Turning gp σ w)
    (d : ℕ) : Turning gp σ (rot d w) := by
  intro i
  have := h (i + d)
  show gp (w (i + d)) ≠ gp (w (i + 1 + d)) ∧
    σ (w (i + 1 + d)) (w (i + d)) ≠ σ (w (i + 1 + d)) (w (i + 2 + d))
  rw [show i + 1 + d = i + d + 1 by omega, show i + 2 + d = i + d + 2 by omega]
  exact this

theorem ecnt_rot [DecidableEq α] {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (d : ℕ) (a b : α) :
    ecnt ℓ (rot d w) a b = ecnt ℓ w a b := by
  unfold ecnt rot
  have := sum_range_shift (ℓ := ℓ) (fun i => edge (w i) (w (i + 1)) a b)
    (fun i => by rw [Nat.add_right_comm i ℓ 1, h, h]) d
  rw [← this]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_right_comm]

theorem vis_rot [DecidableEq α] {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (d : ℕ) (x : α) :
    vis ℓ (rot d w) x = vis ℓ w x := by
  unfold vis rot
  exact sum_range_shift (ℓ := ℓ) (fun i => if w i = x then 1 else 0)
    (fun i => by rw [h]) d

/-! ### Reversal -/

theorem rv_zero (ℓ : ℕ) (w : ℕ → α) : rv ℓ w 0 = w 0 := by
  simp [rv]

theorem rv_one (ℓ : ℕ) (w : ℕ → α) : rv ℓ w 1 = w (ℓ - 1) := by
  simp [rv]

theorem rv_per {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) : Per ℓ (rv ℓ w) := by
  intro i
  show w ((ℓ - 1) * (i + ℓ)) = w ((ℓ - 1) * i)
  rw [mul_add]
  exact h.add_mul _ _

theorem rv_turning {gp : α → Fin 3} {σ : α → α → Bool} {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w)
    (hℓ : 2 ≤ ℓ) (ht : Turning gp σ w) : Turning gp σ (rv ℓ w) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  intro i
  set y := (n + 1) * i + n with hy
  have e0 : rv (n + 2) w i = w (y + 2) := by
    show w ((n + 2 - 1) * i) = w (y + 2)
    rw [show n + 2 - 1 = n + 1 by omega, hy, show (n + 1) * i + n + 2 = (n + 1) * i + (n + 2) by ring,
      h]
  have e1 : rv (n + 2) w (i + 1) = w (y + 1) := by
    show w ((n + 2 - 1) * (i + 1)) = w (y + 1)
    rw [show n + 2 - 1 = n + 1 by omega, hy]
    congr 1
  have e2 : rv (n + 2) w (i + 2) = w y := by
    show w ((n + 2 - 1) * (i + 2)) = w y
    rw [show n + 2 - 1 = n + 1 by omega, show (n + 1) * (i + 2) = y + (n + 2) by rw [hy]; ring, h]
  rw [e0, e1, e2]
  exact ⟨(ht (y + 1)).1.symm, (ht y).2.symm⟩

private theorem walks_rv_val {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) {i : ℕ} (hi : i < ℓ) :
    rv ℓ w i = w (ℓ - 1 - i + 1) ∧ rv ℓ w (i + 1) = w (ℓ - 1 - i) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = i + k + 1 := ⟨ℓ - i - 1, by omega⟩
  have hk : i + k + 1 - 1 - i = k := by omega
  rw [hk]
  constructor
  · show w ((i + k + 1 - 1) * i) = w (k + 1)
    rw [show i + k + 1 - 1 = i + k by omega, ← h, ← h.add_mul (k + 1) i]
    congr 1
    ring
  · show w ((i + k + 1 - 1) * (i + 1)) = w k
    rw [show i + k + 1 - 1 = i + k by omega, ← h.add_mul k i]
    congr 1
    ring

theorem ecnt_rv [DecidableEq α] {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (hℓ : 1 ≤ ℓ) (a b : α) :
    ecnt ℓ (rv ℓ w) a b = ecnt ℓ w a b := by
  unfold ecnt
  rw [← Finset.sum_range_reflect (fun j => edge (w j) (w (j + 1)) a b) ℓ]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨e0, e1⟩ := walks_rv_val h (Finset.mem_range.1 hi)
  rw [e0, e1, walks_edge_swap]

theorem vis_rv [DecidableEq α] {ℓ : ℕ} {w : ℕ → α} (h : Per ℓ w) (hℓ : 1 ≤ ℓ) (x : α) :
    vis ℓ (rv ℓ w) x = vis ℓ w x := by
  unfold vis
  rw [← sum_range_shift (ℓ := ℓ) (fun i => if w i = x then 1 else 0) (fun i => by rw [h]) 1,
    ← Finset.sum_range_reflect (fun j => if w (j + 1) = x then 1 else 0) ℓ]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨e0, _⟩ := walks_rv_val h (Finset.mem_range.1 hi)
  rw [e0]

/-! ### Joining two closed walks at a common point -/

theorem cat_per (ℓ₁ ℓ₂ : ℕ) (u q : ℕ → α) : Per (ℓ₁ + ℓ₂) (cat ℓ₁ ℓ₂ u q) := by
  intro i
  simp only [cat, Nat.add_mod_right]

private theorem walks_cat_lt {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α} {p : ℕ} (hp : p < ℓ₁) :
    cat ℓ₁ ℓ₂ u q p = u p := by
  have : p % (ℓ₁ + ℓ₂) = p := Nat.mod_eq_of_lt (by omega)
  simp only [cat, this, if_pos hp]

private theorem walks_cat_ge {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α} {p : ℕ} (hp : p < ℓ₂) :
    cat ℓ₁ ℓ₂ u q (ℓ₁ + p) = q p := by
  have : (ℓ₁ + p) % (ℓ₁ + ℓ₂) = ℓ₁ + p := Nat.mod_eq_of_lt (by omega)
  simp only [cat, this, if_neg (show ¬ (ℓ₁ + p < ℓ₁) by omega), Nat.add_sub_cancel_left]

private theorem walks_cat_le {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α} (hu : Per ℓ₁ u) (h2 : 1 ≤ ℓ₂)
    (h0 : u 0 = q 0) {p : ℕ} (hp : p ≤ ℓ₁) : cat ℓ₁ ℓ₂ u q p = u p := by
  rcases Nat.lt_or_ge p ℓ₁ with hlt | hge
  · exact walks_cat_lt hlt
  · obtain rfl : p = ℓ₁ := by omega
    have := walks_cat_ge (ℓ₁ := p) (ℓ₂ := ℓ₂) (u := u) (q := q) (p := 0) (by omega)
    rw [Nat.add_zero] at this
    rw [this, ← h0, ← hu 0, Nat.zero_add]

private theorem walks_cat_top {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α} (h1 : 1 ≤ ℓ₁) (k : ℕ) (hk : k < ℓ₁) :
    cat ℓ₁ ℓ₂ u q (ℓ₁ + ℓ₂ + k) = u k := by
  rw [show ℓ₁ + ℓ₂ + k = k + (ℓ₁ + ℓ₂) by omega, cat_per]
  exact walks_cat_lt hk

private theorem walks_cat_ge_le {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α} (hq : Per ℓ₂ q) (h1 : 1 ≤ ℓ₁)
    (h0 : u 0 = q 0) {p : ℕ} (hp : p ≤ ℓ₂) : cat ℓ₁ ℓ₂ u q (ℓ₁ + p) = q p := by
  rcases Nat.lt_or_ge p ℓ₂ with hlt | hge
  · exact walks_cat_ge hlt
  · obtain rfl : p = ℓ₂ := by omega
    have := walks_cat_top (ℓ₂ := p) (u := u) (q := q) h1 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, h0, ← hq 0, Nat.zero_add]

private theorem walks_turning_of_lt {gp : α → Fin 3} {σ : α → α → Bool} {ℓ : ℕ} {w : ℕ → α}
    (hw : Per ℓ w) (hℓ : 0 < ℓ)
    (H : ∀ i, i < ℓ → gp (w i) ≠ gp (w (i + 1)) ∧ σ (w (i + 1)) (w i) ≠ σ (w (i + 1)) (w (i + 2))) :
    Turning gp σ w := by
  intro i
  have key : ∀ k, w (i % ℓ + k) = w (i + k) := by
    intro k
    rw [← hw.mod (i % ℓ + k), Nat.mod_add_mod, hw.mod]
  have := H (i % ℓ) (Nat.mod_lt _ hℓ)
  rw [key 1, key 2, hw.mod] at this
  exact this

/-- The joined walk turns everywhere if both walks do and the two walks leave the common
point on opposite sides: the last point of `u` and the second point of `q` have opposite
signs at the common point. -/
theorem cat_turning {gp : α → Fin 3} {σ : α → α → Bool} {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α}
    (hu : Per ℓ₁ u) (hq : Per ℓ₂ q) (h1 : 2 ≤ ℓ₁) (h2 : 2 ≤ ℓ₂) (h0 : u 0 = q 0)
    (tu : Turning gp σ u) (tq : Turning gp σ q)
    (hx : σ (u 0) (u (ℓ₁ - 1)) ≠ σ (u 0) (q 1)) : Turning gp σ (cat ℓ₁ ℓ₂ u q) := by
  apply walks_turning_of_lt (cat_per ℓ₁ ℓ₂ u q) (by omega)
  intro p hp
  have hl : ∀ x, x ≤ ℓ₁ → cat ℓ₁ ℓ₂ u q x = u x :=
    fun x hx => walks_cat_le hu (by omega) h0 hx
  have hr : ∀ x, x ≤ ℓ₂ → cat ℓ₁ ℓ₂ u q (ℓ₁ + x) = q x :=
    fun x hx => walks_cat_ge_le hq (by omega) h0 hx
  have huℓ : u ℓ₁ = u 0 := by rw [← hu 0, Nat.zero_add]
  have hu1 : u (ℓ₁ + 1) = u 1 := by rw [Nat.add_comm, hu 1]
  have hqℓ : q ℓ₂ = q 0 := by rw [← hq 0, Nat.zero_add]
  have hq1 : q (ℓ₂ + 1) = q 1 := by rw [Nat.add_comm, hq 1]
  rcases Nat.lt_or_ge (p + 1) ℓ₁ with hA | hA
  · -- p + 2 ≤ ℓ₁
    rw [hl p (by omega), hl (p + 1) (by omega), hl (p + 2) (by omega)]
    exact tu p
  rcases Nat.eq_or_lt_of_le hA with hB | hB
  · -- p + 1 = ℓ₁
    have e2 : cat ℓ₁ ℓ₂ u q (p + 2) = q 1 := by
      rw [show p + 2 = ℓ₁ + 1 by omega]; exact hr 1 (by omega)
    rw [hl p (by omega), hl (p + 1) (by omega), e2]
    refine ⟨(tu p).1, ?_⟩
    rw [← hB, huℓ, show p = ℓ₁ - 1 by omega]
    exact hx
  · -- ℓ₁ ≤ p
    obtain ⟨j, rfl⟩ : ∃ j, p = ℓ₁ + j := ⟨p - ℓ₁, by omega⟩
    rcases Nat.lt_or_ge (j + 1) ℓ₂ with hC | hC
    · rw [hr j (by omega), show ℓ₁ + j + 1 = ℓ₁ + (j + 1) by omega, hr (j + 1) (by omega),
        show ℓ₁ + j + 2 = ℓ₁ + (j + 2) by omega, hr (j + 2) (by omega)]
      exact tq j
    · obtain rfl : ℓ₂ = j + 1 := by omega
      have e2 : cat ℓ₁ (j + 1) u q (ℓ₁ + j + 2) = u 1 := by
        rw [show ℓ₁ + j + 2 = ℓ₁ + (j + 1) + 1 by omega]
        exact walks_cat_top (by omega) 1 (by omega)
      rw [hr j (by omega), show ℓ₁ + j + 1 = ℓ₁ + (j + 1) by omega, hr (j + 1) (by omega), e2]
      refine ⟨(tq j).1, ?_⟩
      have tA := (tu (ℓ₁ - 1)).2
      rw [show ℓ₁ - 1 + 1 = ℓ₁ by omega, show ℓ₁ - 1 + 2 = ℓ₁ + 1 by omega, huℓ, hu1] at tA
      have tC := (tq j).2
      rw [show j + 2 = j + 1 + 1 by omega, hq1, hqℓ] at tC
      rw [hqℓ]
      rw [← h0] at tC ⊢
      rw [show ℓ₁ - 1 = ℓ₁ - 1 from rfl] at hx
      revert tA tC hx
      generalize σ (u 0) (u (ℓ₁ - 1)) = A
      generalize σ (u 0) (u 1) = B
      generalize σ (u 0) (q j) = C
      generalize σ (u 0) (q 1) = D
      decide +revert

theorem ecnt_cat [DecidableEq α] {ℓ₁ ℓ₂ : ℕ} {u q : ℕ → α} (hu : Per ℓ₁ u) (hq : Per ℓ₂ q)
    (h1 : 1 ≤ ℓ₁) (h2 : 1 ≤ ℓ₂) (h0 : u 0 = q 0) (a b : α) :
    ecnt (ℓ₁ + ℓ₂) (cat ℓ₁ ℓ₂ u q) a b = ecnt ℓ₁ u a b + ecnt ℓ₂ q a b := by
  unfold ecnt
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [walks_cat_le hu h2 h0 (by omega), walks_cat_le hu h2 h0 (by omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [walks_cat_ge_le hq h1 h0 (by omega), show ℓ₁ + i + 1 = ℓ₁ + (i + 1) by omega,
      walks_cat_ge_le hq h1 h0 (by omega)]

theorem vis_cat [DecidableEq α] (ℓ₁ ℓ₂ : ℕ) (u q : ℕ → α) (x : α) :
    vis (ℓ₁ + ℓ₂) (cat ℓ₁ ℓ₂ u q) x = vis ℓ₁ u x + vis ℓ₂ q x := by
  unfold vis
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [walks_cat_lt (Finset.mem_range.1 hi)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [walks_cat_ge (Finset.mem_range.1 hi)]

end General

end TripartiteOdd
