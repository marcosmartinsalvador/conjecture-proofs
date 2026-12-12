import conjectures.bipartite_thickness.Dual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace BT
open Finset

abbrev Link := Bool × Pixel
def box (n : ℕ) := range (n+1) ×ˢ range (n+1)
def links (n : ℕ) := (univ : Finset Bool) ×ˢ (range n ×ˢ range (n+1))

def atXY (b : Bool) (x y : ℕ) : Pixel := if b then (x,y) else (y,x)
def start (e : Link) := atXY e.1 e.2.1 e.2.2
def finish (e : Link) := atXY e.1 (e.2.1+1) e.2.2

theorem in_box {n : ℕ} {e : Link} (h : e ∈ links n) :
    start e ∈ box n ∧ finish e ∈ box n := by
  rcases e with ⟨b,x,y⟩
  cases b <;> simp [box,links,start,finish,atXY] at * <;> omega

/-- Two incident squares, with a single label (n,n) for the exterior. -/
def above (n : ℕ) (e : Link) :=
  if e.2.2 < n then start e else (n,n)
def below (n : ℕ) (e : Link) :=
  if e.2.2 = 0 then (n,n) else atXY e.1 e.2.1 (e.2.2-1)

private theorem strip (n : ℕ) (f g : ℕ → ℤ) (z : ℤ) :
    ∑ y ∈ range (n+1), ((if y < n then f y else z) -
      (if y = 0 then z else f (y-1))) * g y =
    ∑ y ∈ range n, (f y - z) * (g y - g (y+1)) := by
  have eq (y : ℕ) :
      ((if y < n then f y else z) - (if y = 0 then z else f (y-1))) * g y =
      (if y < n then f y - z else 0) * g y -
      (if y = 0 then 0 else f (y-1) - z) * g y := by
    split_ifs <;> ring
  simp_rw [eq,sum_sub_distrib]
  rw [sum_range_succ, sum_range_succ' (fun y => (if y = 0 then 0 else f (y-1)-z) * g y)]
  simp only [lt_self_iff_false, ↓reduceIte,zero_mul,add_zero,Nat.succ_ne_zero,
    Nat.add_sub_cancel]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_left (mem_range.mp hi)]
  ring

private theorem grid_balance (n : ℕ) (f g : Pixel → ℤ) :
    ∑ e ∈ links n, (f (if e.1 then above n e else below n e) -
      f (if e.1 then below n e else above n e)) * (g (start e) - g (finish e)) = 0 := by
  have eq (b : Bool) (x : ℕ) :
      ∑ y ∈ range (n+1), (f (above n (b,x,y)) - f (below n (b,x,y))) *
        (g (start (b,x,y)) - g (finish (b,x,y))) =
      ∑ y ∈ range n, (f (atXY b x y) - f (n,n)) *
        ((g (atXY b x y) - g (atXY b (x+1) y)) -
         (g (atXY b x (y+1)) - g (atXY b (x+1) (y+1)))) := by
    simpa only [above,below,start,finish,apply_ite f] using
      strip n (fun y => f (atXY b x y))
        (fun y => g (atXY b x y) - g (atXY b (x+1) y)) (f (n,n))
  unfold links
  rw [sum_product, Fintype.sum_bool]
  simp only [sum_product, Bool.false_eq_true, ↓reduceIte]
  simp_rw [← neg_sub (f (above n (false,_,_))) (f (below n (false,_,_))),
    neg_mul, sum_neg_distrib, eq]
  rw [sum_comm (s := range n) (t := range n), ← sub_eq_add_neg, ← sum_sub_distrib]
  apply sum_eq_zero
  intro x _
  rw [← sum_sub_distrib]
  apply sum_eq_zero
  intro y _
  simp only [atXY, Bool.false_eq_true, ↓reduceIte]
  ring

theorem grid_dual (n : ℕ) : Dual (links n) start finish (box n).card := by
  let F := range n ×ˢ range n
  refine ⟨insert (n,n) F, fun e => if e.1 then above n e else below n e,
    fun e => if e.1 then below n e else above n e,?_,grid_balance n,?_⟩
  · rw [card_insert_of_notMem (by simp [F])]
    simp only [links,box,F,card_product,card_range,card_univ,Fintype.card_bool]
    exact le_of_eq (by ring)
  · intro f hf
    have same : ∀ a ∈ insert (n,n) F, f a = f (n,n) := by
      rintro ⟨x,y⟩ h
      replace h := mem_insert.mp h
      rcases h with h|h
      · rw [h]
      simp only [F,mem_product,mem_range] at h
      obtain ⟨hx,hy⟩ := h
      induction y with
      | zero =>
        simpa [above,below,start,atXY,hy] using
          hf (true,x,0) (by simp [links,hx])
      | succ y ih =>
        have e := hf (true,x,y+1) (by simp [links,hx]; omega)
        simp [above,below,start,atXY,hy] at e
        exact e.trans (ih (by omega))
    exact fun a ha b hb => (same a ha).trans (same b hb).symm

end BT
