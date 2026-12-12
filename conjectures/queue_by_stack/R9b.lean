import conjectures.queue_by_stack.R9a

/-!
# Estimate (9), part b: one list

A finite set `S` of points ordered by an injective `Y`, cut into cells by a map
`c : Pt m → Fin N` that is monotone along `Y` on `S`, and functions `u, v` that are constant
on the cells. Then the double sum of `kappa` over `S` is `|S|` times the pairing of the
relative cell sizes (steps (a) and (b) of the brief).
-/

namespace QueueByStack.Analysis

open Finset

namespace R9b

variable {m : ℕ}

/-- Rank of `x` among the points of `S`, in the order of `Y`. -/
def rk (Y : Pt m → ℕ) (S : Finset (Pt m)) (x : Pt m) : ℕ :=
  (S.filter fun y => Y y < Y x).card

/-- Number of points of `S` in the cells before the `k`-th: the `k`-th integer edge. -/
def edge {N : ℕ} (S : Finset (Pt m)) (c : Pt m → Fin N) (k : ℕ) : ℕ :=
  (S.filter fun y => (c y).val < k).card

theorem rk_lt (Y : Pt m → ℕ) {S : Finset (Pt m)} {x : Pt m} (hx : x ∈ S) :
    rk Y S x < S.card := by
  unfold rk
  refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
  have := h hx
  simp at this

theorem rk_strict (Y : Pt m → ℕ) {S : Finset (Pt m)} {x y : Pt m} (hy : y ∈ S)
    (h : Y y < Y x) : rk Y S y < rk Y S x := by
  unfold rk
  refine card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 h⟩
  · have := hs (mem_filter.2 ⟨hy, h⟩)
    simp at this

theorem image_rk (Y : Pt m → ℕ) (hY : Function.Injective Y) (S : Finset (Pt m)) :
    S.image (rk Y S) = range S.card := by
  have hinj : Set.InjOn (rk Y S) S := by
    intro x hx y hy hxy
    by_contra hne
    have : Y x ≠ Y y := fun h => hne (hY h)
    rcases lt_or_gt_of_ne this with h | h
    · exact absurd hxy (rk_strict Y hx h).ne
    · exact absurd hxy (rk_strict Y hy h).ne'
  refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    exact mem_range.2 (rk_lt Y hx)
  · rw [card_image_of_injOn hinj, card_range]

theorem sum_rk {β : Type} [AddCommMonoid β] (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (S : Finset (Pt m)) (g : ℕ → β) :
    ∑ x ∈ S, g (rk Y S x) = ∑ i ∈ range S.card, g i := by
  have hinj : Set.InjOn (rk Y S) S := by
    intro x hx y hy hxy
    by_contra hne
    have : Y x ≠ Y y := fun h => hne (hY h)
    rcases lt_or_gt_of_ne this with h | h
    · exact absurd hxy (rk_strict Y hx h).ne
    · exact absurd hxy (rk_strict Y hy h).ne'
  rw [← image_rk Y hY S, sum_image hinj]

/-- Monotonicity of the cell map along `Y` on `S`. -/
def CellMono {N : ℕ} (Y : Pt m → ℕ) (S : Finset (Pt m)) (c : Pt m → Fin N) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Y x ≤ Y y → c x ≤ c y

theorem edge_le_rk_iff {N : ℕ} (Y : Pt m → ℕ) {S : Finset (Pt m)} {c : Pt m → Fin N}
    (hc : CellMono Y S c) {x : Pt m} (hx : x ∈ S) (k : ℕ) :
    edge S c k ≤ rk Y S x ↔ k ≤ (c x).val := by
  constructor
  · intro h
    by_contra hk
    push_neg at hk
    have : rk Y S x < edge S c k := by
      unfold rk edge
      refine card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
      · simp only [mem_filter] at hz ⊢
        have := hc z hz.1 x hx hz.2.le
        exact ⟨hz.1, lt_of_le_of_lt (Fin.le_def.1 this) hk⟩
      · have := hs (mem_filter.2 ⟨hx, hk⟩)
        simp at this
    omega
  · intro h
    unfold rk edge
    refine card_le_card fun z hz => ?_
    simp only [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    by_contra hz2
    push_neg at hz2
    have := Fin.le_def.1 (hc x hx z hz.1 hz2)
    omega

theorem edge_le_card {N : ℕ} (S : Finset (Pt m)) (c : Pt m → Fin N) (k : ℕ) :
    edge S c k ≤ S.card := card_le_card (filter_subset _ _)

theorem swap4 {α : Type} (S : Finset α) {N : ℕ} (f : α → α → Fin N → Fin N → ℂ) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ k, ∑ l, f x y k l = ∑ k, ∑ l, ∑ x ∈ S, ∑ y ∈ S, f x y k l := by
  calc _ = ∑ x ∈ S, ∑ k, ∑ y ∈ S, ∑ l, f x y k l := sum_congr rfl fun x _ => sum_comm
    _ = ∑ x ∈ S, ∑ k, ∑ l, ∑ y ∈ S, f x y k l :=
        sum_congr rfl fun x _ => sum_congr rfl fun k _ => sum_comm
    _ = ∑ k, ∑ x ∈ S, ∑ l, ∑ y ∈ S, f x y k l := sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_comm

theorem sum_sum_zero_left {N : ℕ} (a b : Fin N → ℂ) (g : Fin N → ℂ) (ha : ∑ k, a k = 0) :
    ∑ k, ∑ l, a k * b l * g l = 0 := by
  rw [sum_comm]
  have : ∀ l, ∑ k, a k * b l * g l = (∑ k, a k) * (b l * g l) := by
    intro l; rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  simp [this, ha]

theorem sum_sum_zero_right {N : ℕ} (a b : Fin N → ℂ) (g : Fin N → ℂ) (hb : ∑ l, b l = 0) :
    ∑ k, ∑ l, a k * b l * g k = 0 := by
  have : ∀ k, ∑ l, a k * b l * g k = (∑ l, b l) * (a k * g k) := by
    intro k; rw [sum_mul]; exact sum_congr rfl fun l _ => by ring
  simp [this, hb]

/-- Step (a): the double sum of `kappa` over one list, in jump form. -/
theorem list_sum {N : ℕ} (Y : Pt m → ℕ) (hY : Function.Injective Y) (S : Finset (Pt m))
    (c : Pt m → Fin N) (hc : CellMono Y S c) (uu vv : Fin N → ℂ) (u v : Pt m → ℂ)
    (hu : ∀ x ∈ S, u x = uu (c x)) (hv : ∀ x ∈ S, v x = vv (c x)) :
    ∑ x ∈ S, ∑ y ∈ S, (starRingEnd ℂ) (v x) *
        ((kappa ((rk Y S x : ℤ) - (rk Y S y : ℤ)) : ℝ) : ℂ) * u y =
      -((1 / Real.pi : ℝ) : ℂ) * ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
        (starRingEnd ℂ) (jump vv k) * jump uu l *
          ((Phi ((edge S c k.val : ℝ) - (edge S c l.val : ℝ)) : ℝ) : ℂ) := by
  set E : ℕ → ℕ := fun k => edge S c k with hE
  set M := S.card
  have hu' : ∀ y ∈ S, u y = ∑ l : Fin (N + 1),
      jump uu l * (if E l.val ≤ rk Y S y then 1 else 0) := by
    intro y hy
    rw [hu y hy, ← R9a.sum_jump_le uu (c y)]
    refine sum_congr rfl fun l _ => ?_
    simp only [E, edge_le_rk_iff Y hc hy]
  have hv' : ∀ x ∈ S, (starRingEnd ℂ) (v x) = ∑ k : Fin (N + 1),
      (starRingEnd ℂ) (jump vv k) * (if E k.val ≤ rk Y S x then 1 else 0) := by
    intro x hx
    rw [hv x hx, ← R9a.sum_jump_le vv (c x), map_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [E, edge_le_rk_iff Y hc hx, map_mul]
    split_ifs <;> simp
  have hin : ∀ k l : Fin (N + 1), ∑ x ∈ S, ∑ y ∈ S,
      (if E k.val ≤ rk Y S x ∧ E l.val ≤ rk Y S y then
        ((kappa ((rk Y S x : ℤ) - (rk Y S y : ℤ)) : ℝ) : ℂ) else 0) =
      (((Phi ((M : ℝ) - E l.val) - Phi ((E k.val : ℝ) - E l.val) +
        Phi ((E k.val : ℝ) - M)) / Real.pi : ℝ) : ℂ) := by
    intro k l
    rw [← R9a.double_kappa (edge_le_card S c k.val) (edge_le_card S c l.val)]
    push_cast
    rw [sum_rk Y hY S (fun i => ∑ y ∈ S, if E k.val ≤ i ∧ E l.val ≤ rk Y S y then
        ((kappa ((i : ℤ) - (rk Y S y : ℤ)) : ℝ) : ℂ) else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_rk Y hY S (fun j => if E k.val ≤ i ∧ E l.val ≤ j then
        ((kappa ((i : ℤ) - (j : ℤ)) : ℝ) : ℂ) else 0)]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  calc _ = ∑ x ∈ S, ∑ y ∈ S, ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
        (starRingEnd ℂ) (jump vv k) * jump uu l *
          (if E k.val ≤ rk Y S x ∧ E l.val ≤ rk Y S y then
            ((kappa ((rk Y S x : ℤ) - (rk Y S y : ℤ)) : ℝ) : ℂ) else 0) := by
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        rw [hv' x hx, hu' y hy, sum_mul, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        by_cases h1 : E k.val ≤ rk Y S x <;> by_cases h2 : E l.val ≤ rk Y S y <;>
          simp [h1, h2] <;> ring
    _ = ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
        (starRingEnd ℂ) (jump vv k) * jump uu l *
          (((Phi ((M : ℝ) - E l.val) - Phi ((E k.val : ℝ) - E l.val) +
            Phi ((E k.val : ℝ) - M)) / Real.pi : ℝ) : ℂ) := by
        rw [swap4]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [← hin k l, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
    _ = _ := by
        have hv0 : ∑ k, (starRingEnd ℂ) (jump vv k) = 0 := by
          rw [← map_sum, R9a.sum_jump, map_zero]
        have z1 := sum_sum_zero_left (fun k => (starRingEnd ℂ) (jump vv k)) (jump uu)
          (fun l => ((Phi ((M : ℝ) - E l.val) / Real.pi : ℝ) : ℂ)) hv0
        have z2 := sum_sum_zero_right (fun k => (starRingEnd ℂ) (jump vv k)) (jump uu)
          (fun k => ((Phi ((E k.val : ℝ) - M) / Real.pi : ℝ) : ℂ)) (R9a.sum_jump uu)
        rw [mul_sum]
        have e : ∀ k l : Fin (N + 1), (starRingEnd ℂ) (jump vv k) * jump uu l *
            (((Phi ((M : ℝ) - E l.val) - Phi ((E k.val : ℝ) - E l.val) +
              Phi ((E k.val : ℝ) - M)) / Real.pi : ℝ) : ℂ) =
            (starRingEnd ℂ) (jump vv k) * jump uu l *
              ((Phi ((M : ℝ) - E l.val) / Real.pi : ℝ) : ℂ) +
            (starRingEnd ℂ) (jump vv k) * jump uu l *
              ((Phi ((E k.val : ℝ) - M) / Real.pi : ℝ) : ℂ) +
            -((1 / Real.pi : ℝ) : ℂ) * ((starRingEnd ℂ) (jump vv k) * jump uu l *
              ((Phi ((E k.val : ℝ) - (E l.val : ℝ)) : ℝ) : ℂ)) := by
          intro k l; push_cast; ring
        simp only [e, sum_add_distrib]
        rw [z1, z2, zero_add, zero_add]
        exact sum_congr rfl fun k _ => by rw [mul_sum]

/-- The integer edges are `|S|` times the edges of the relative cell sizes. -/
theorem edge_eq {N : ℕ} (S : Finset (Pt m)) (c : Pt m → Fin N) (k : Fin (N + 1)) :
    (edge S c k.val : ℝ) = (S.card : ℝ) *
      edgesOf (fun j => ((S.filter fun y => c y = j).card : ℝ) / S.card) k := by
  unfold edgesOf edge
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [card_eq_zero] at h0; subst h0; simp
  have hM : (S.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [mul_sum]
  have e : ∀ j : Fin N, (S.card : ℝ) *
      (if j.val < k.val then ((S.filter fun y => c y = j).card : ℝ) / S.card else 0) =
      (if j.val < k.val then ((S.filter fun y => c y = j).card : ℝ) else 0) := by
    intro j; split_ifs
    · field_simp
    · simp
  rw [sum_congr rfl fun j _ => e j]
  rw [card_filter, ← sum_fiberwise S c]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have : ∀ x ∈ S.filter (fun y => c y = j),
      (if (c x).val < k.val then (1 : ℝ) else 0) = if j.val < k.val then 1 else 0 := by
    intro x hx
    rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  split_ifs <;> simp

/-- Steps (a) and (b): one list gives `|S|` times the pairing of its relative cell sizes. -/
theorem list_pairing {N : ℕ} (Y : Pt m → ℕ) (hY : Function.Injective Y) (S : Finset (Pt m))
    (hS : S.Nonempty) (c : Pt m → Fin N) (hc : CellMono Y S c) (uu vv : Fin N → ℂ)
    (u v : Pt m → ℂ) (hu : ∀ x ∈ S, u x = uu (c x)) (hv : ∀ x ∈ S, v x = vv (c x)) :
    ∑ x ∈ S, ∑ y ∈ S, (starRingEnd ℂ) (v x) *
        ((kappa ((rk Y S x : ℤ) - (rk Y S y : ℤ)) : ℝ) : ℂ) * u y =
      (S.card : ℂ) *
        pairing (fun j => ((S.filter fun y => c y = j).card : ℝ) / S.card) uu vv := by
  rw [list_sum Y hY S c hc uu vv u v hu hv]
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  simp only [edge_eq S c]
  rw [R9a.jump_form_dilate uu vv _ hpos]
  unfold pairing
  push_cast
  ring

end R9b

end QueueByStack.Analysis
