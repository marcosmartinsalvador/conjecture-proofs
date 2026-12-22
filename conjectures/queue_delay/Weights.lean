import conjectures.queue_delay.Bank
import conjectures.queue_delay.Sampling

noncomputable section
namespace Delay
open Finset Real
open scoped Classical

variable {X : Type} {D : ℕ}

abbrev Tests (X : Type) := List (Finset X × ℝ)

def pot : Tests X → ℝ
  | [] => 0
  | (_,z) :: t => exp z + pot t

theorem pot_nonneg (t : Tests X) : 0 ≤ pot t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih => exact add_nonneg (exp_pos a.2).le ih

theorem pot_mem {A : Finset X} {z : ℝ} {t : Tests X} (h : (A,z) ∈ t) :
    exp z ≤ pot t := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    rcases List.mem_cons.mp h with e|e
    · subst a
      exact le_add_of_nonneg_right (pot_nonneg _)
    · exact (ih e).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem pot_add (t s : Tests X) : pot (t ++ s) = pot t + pot s := by
  induction t with
  | nil => simp [pot]
  | cons a t ih => simp [pot,ih,add_assoc]

def record (F : Bank X) : Tests X := F.toList.map (fun x => (x,0))

theorem pot_record (F : Bank X) : pot (record F) = F.card := by
  have aux (l : List (Finset X)) :
      pot (l.map (fun x => (x,0))) = (l.length : ℝ) := by
    induction l with
    | nil => simp [pot]
    | cons a t ih => simp [pot,ih,add_comm]
  simpa [record] using aux F.toList

def delta (p r s : Packet D X) (A : Finset X) : ℝ :=
  (1/(2*(D:ℝ))) * (2 * hits s A - hits p A - hits r A) - 1

def tilt (p r s : Packet D X) (t : Tests X) : Tests X :=
  t.map fun e => (e.1,e.2 + delta p r s e.1)

theorem expected (hd : 1 ≤ D) (p r : Packet D X) (t : Tests X) :
    ∑ a, pot (tilt p r (draw p r a) t) ≤ 2^slots D * pot t := by
  induction t with
  | nil => simp [pot,tilt]
  | cons e t ih =>
    obtain ⟨A,z⟩ := e
    simp only [tilt, List.map_cons, pot, sum_add_distrib, mul_add]
    refine add_le_add ?_ ih
    let u : ℝ := 1/(2*(D:ℝ))
    have sc : (slots D : ℝ) * (u^2/2) = 1 := by
      unfold slots u
      push_cast
      have dp : (0:ℝ) < D := by exact_mod_cast hd
      field_simp
      ring
    let f (a : Fin (slots D) → Bool) :=
      exp (u * (2 * hits (draw p r a) A - hits p A - hits r A))
    calc
      _ = exp (z-1) * ∑ a, f a := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        unfold delta f u
        rw [← exp_add]
        congr 1
        ring
      _ ≤ exp (z-1) * (2 * exp (u^2/2))^slots D :=
        mul_le_mul_of_nonneg_left (moment p r A u) (exp_pos _).le
      _ = _ := by
        rw [mul_pow, ← exp_nat_mul, sc, mul_left_comm, ← exp_add, sub_add_cancel]

theorem select (hd : 1 ≤ D) (p r : Packet D X) (t s : Tests X) :
    ∃ q : Packet D X, rows q ⊆ rows p ∪ rows r ∧
      pot (tilt p r q t) + pot (tilt p r q s) ≤ pot t + pot s := by
  by_contra! h
  have bad (a : Fin (slots D) → Bool) : pot t + pot s <
      pot (tilt p r (draw p r a) t) + pot (tilt p r (draw p r a) s) := by
    apply h
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    unfold draw
    split
    · exact mem_union_left _ (mem_rows _ _)
    · exact mem_union_right _ (mem_rows _ _)
  have strict := sum_lt_sum_of_nonempty univ_nonempty fun a _ => bad a
  conv_rhs at strict => rw [sum_add_distrib]
  have wrong := lt_of_lt_of_le strict (add_le_add (expected hd p r t) (expected hd p r s))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,mul_add,lt_self_iff_false] at wrong

end Delay
