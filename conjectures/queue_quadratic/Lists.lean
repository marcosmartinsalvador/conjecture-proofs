import conjectures.queue_quadratic.Intervals
import conjectures.queue_quadratic.Count

namespace Packets

open Finset
noncomputable section
open scoped Classical

variable {X : Type} {D k H M U : ℕ} {a : Arena X k M H}

abbrev Packet (D : ℕ) (X : Type) := Slots D → X

def rows (p : Packet D X) : Finset X := univ.image p
def pack (z : X) (s : Fin (draws D) → X) : Packet D X := Sum.elim (fun _ => z) s

theorem mem_rows (p : Packet D X) (i : Slots D) : p i ∈ rows p :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem rows_size (p : Packet D X) : (rows p).card ≤ Fintype.card (Slots D) :=
  card_image_le.trans (card_univ.le)

theorem rows_sub {p : Packet D X} {B : Finset X} (h : ∀ i, p i ∈ B) :
    rows p ⊆ B := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h i

theorem mem_pack (hd : 1 ≤ D) (z : X) (s : Fin (draws D) → X) :
    z ∈ rows (pack z s) :=
  mem_rows (pack z s) (.inl ⟨0, by unfold copies; positivity⟩)

namespace Paint
variable (o : Paint a U)

def seen (A : Set X) (x : X) : Prop := ∃ y ∈ A, ∃ c, o.edge x y c
def cost (A : Set X) (x : X) : ℝ := if o.seen A x then 0 else 1
def miss (p : Packet D X) (A : Set X) : ℝ := ∑ i, o.cost A (p i)

theorem cost_nn (A : Set X) (x : X) : 0 ≤ o.cost A x := by
  unfold cost
  split <;> norm_num

theorem miss_nn (p : Packet D X) (A : Set X) : 0 ≤ o.miss p A :=
  sum_nonneg (fun _ _ => o.cost_nn _ _)

theorem split_miss (z : X) (s : Fin (draws D) → X) (A : Set X) :
    o.miss (pack z s) A = copies D * o.cost A z + ∑ j, o.cost A (s j) := by
  unfold miss
  rw [Fintype.sum_sum_type]
  simp [pack]

theorem spare {z : X} {s : Fin (draws D) → X} {A : Set X}
    (low : o.miss (pack z s) A < copies D) : o.seen A z := by
  by_contra hn
  rw [o.split_miss, show o.cost A z = 1 by simp [cost,hn], mul_one] at low
  exact (not_lt_of_ge (le_add_of_nonneg_right
    (sum_nonneg (fun _ _ => o.cost_nn _ _)))) low

theorem spare_leaf (hd : 1 ≤ D) {z x : X} {A : Set X}
    (low : o.miss (pack (D := D) z (fun _ => x)) A < copies D) : o.seen A x := by
  by_contra hn
  rw [o.split_miss, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show o.cost A x = 1 by simp [cost,hn], mul_one] at low
  have he : (copies D : ℝ) ≤ draws D := by exact_mod_cast enough hd
  exact (not_lt_of_ge (he.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (o.cost_nn _ _))))) low

theorem compress (hd : 1 ≤ D) (small : U ≤ 2^D) (l r : Packet D X) (z : X) :
    ∃ s : Fin (draws D) → X, (∀ j, s j ∈ rows l ∪ rows r) ∧
      ∀ c A, A ⊆ o.span (a.below z) z c →
        beta D * (o.miss l (o.span (a.below z) z c) +
          o.miss r (o.span (a.below z) z c))/2 ≤ o.miss (pack z s) A + err D := by
  let I := o.span (a.below z) z
  let p : Pool D → X := Sum.elim l r
  let f (c : Fin U) (i : Pool D) := o.cost (I c) (p i)
  have bits : ∀ c i, f c i = 0 ∨ f c i = 1 := by
    intro c i
    unfold f cost
    split <;> simp
  obtain ⟨g,hg⟩ := sampling hd small f bits
  refine ⟨fun j => p (g j), ?_, ?_⟩
  · intro j
    change p (g j) ∈ rows l ∪ rows r
    cases g j with
    | inl i => exact mem_union_left _ (mem_rows l i)
    | inr i => exact mem_union_right _ (mem_rows r i)
  intro c A sub
  have est := hg c
  rw [Fintype.sum_sum_type] at est
  refine le_trans est (add_le_add_left ?_ _)
  rw [o.split_miss]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (o.cost_nn _ _)))
  apply sum_le_sum
  intro j _
  change o.cost (I c) (p (g j)) ≤ o.cost A (p (g j))
  by_cases h : o.seen A (p (g j))
  · obtain ⟨y,hy,e⟩ := h
    have hh : o.seen (I c) (p (g j)) := ⟨y,sub hy,e⟩
    rw [show o.cost (I c) (p (g j)) = 0 by simp [cost,hh]]
    exact o.cost_nn _ _
  · rw [show o.cost A (p (g j)) = 1 by simp [cost,h]]
    unfold cost
    split <;> norm_num

end Paint
end
end Packets
