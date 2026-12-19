import conjectures.queue_power.Bags
import conjectures.queue_power.Layout
import conjectures.queue_power.Induction
import Mathlib.Tactic.Linarith

namespace QueuePower
open Finset

private def base (g : ℕ) :
    Decomp (fun (_ : Empty) (_ : Unit) => False) (2*g) where
  Node := Unit
  finite := inferInstance
  root := ()
  parent := id
  depth := fun _ => 0
  rootParent := rfl
  down := by rintro ⟨⟩ h; exact (h rfl).elim
  rows := fun _ => ∅
  cols := fun _ => {()}
  bound := by simp
  cover := by rintro x; cases x
  rowTree := by rintro x; cases x
  colTree := by
    rintro ⟨⟩
    refine ⟨(), by simp, ?_⟩
    rintro ⟨⟩ _ h
    exact (h rfl).elim

theorem construct (g a U : ℕ) (pg : 0 < g) (big : U < 2^a) (d : ℕ) :
    ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C) (E : R → C → Prop),
      Nonempty (Decomp E (2*g+d*(a+1))) ∧ Rich E U (d*g) := by
  induction d with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ _ => False, ⟨base g⟩,
      fun _ _ _ => ⟨(), ∅, le_rfl, by simp⟩⟩
  | succ d ih =>
    obtain ⟨R,C,fR,fC,E,⟨D⟩,rich⟩ := ih
    let b := 2*(2*g+1)*U^2+1
    rw [Nat.succ_mul d g, Nat.succ_mul d (a+1), ← Nat.add_assoc]
    exact ⟨Rows g a b R, Cols g a b C, inferInstance, inferInstance,
      extend g a b E, ⟨extendBags D g a b (by omega)⟩, enrich rich pg big (by unfold b; omega)⟩

private theorem estimates {k m : ℕ} (hm : 2 ≤ m) (hk : 20 ≤ k)
    (wide : 4*(2*m+2) ≤ k) (pow : k ≤ 2^m) :
    let a := 2*m+1
    let g := k/4
    let d := k/(2*(a+1))
    k*k < 2^a ∧ 2*g + d*(a+1) ≤ k ∧ d*g ≤ k*k ∧ k*k ≤ 60*m*(d*g) := by
  intro a g d
  have p : 0 < 2*(a+1) := by omega
  have dl : d*(2*(a+1)) ≤ k := Nat.div_mul_le_self ..
  have du : k < (d+1)*(2*(a+1)) := by
    have := Nat.mod_add_div k (2*(a+1))
    have := Nat.mod_lt k p
    rw [Nat.add_mul, one_mul, Nat.mul_comm d]
    unfold d
    omega
  have dg : d*g ≤ k*k := Nat.mul_le_mul (Nat.div_le_self ..) (Nat.div_le_self ..)
  have size : 2*g + d*(a+1) ≤ k := by
    have gg : 4*g ≤ k := by unfold g; omega
    nlinarith only [dl,gg]
  have dd : k ≤ 12*m*d := by
    unfold a at du
    nlinarith only [du, wide, Nat.mul_le_mul_right d hm]
  have gg : k ≤ 5*g := by unfold g; omega
  have sq : k*k < 2^a := by
    have l := Nat.mul_le_mul pow pow
    have kp : 0 < k*k := Nat.mul_pos (by omega) (by omega)
    rw [← pow_add] at l
    unfold a
    rw [pow_succ, two_mul]
    omega
  exact ⟨sq, size, dg, by nlinarith only [Nat.mul_le_mul dd gg]⟩

theorem goal : Bound := by
  intro k m hm hk wide hp
  let a := 2*m+1
  let g := k/4
  let d := k/(2*(a+1))
  obtain ⟨big, size, cap, gain⟩ := estimates hm hk wide hp
  obtain ⟨R,C,fR,fC,E,⟨D⟩,rich⟩ := construct g a (k*k) (by unfold g; omega) big d
  have grow : Nonempty (Decomp E k) := by
    exact ⟨{ D with bound := fun i =>
      (D.bound i).trans (Nat.add_le_add_right size 1) }⟩
  refine ⟨R,C,inferInstance,inferInstance,E,grow,?_⟩
  intro q hq
  have cost := lower rich (Nat.mul_pos (by omega) (by omega)) cap hq
  apply le_trans gain
  change 60*m*(d*g) ≤ 120*m*q
  nlinarith only [Nat.mul_le_mul_left (60*m) cost]

/-- For k ≥ 2^32 choose m with 2^(m-1) < k ≤ 2^m. -/
private theorem dyadic (k : ℕ) (large : 2^32 ≤ k) :
    ∃ m : ℕ, 32 ≤ m ∧ 2^(m-1) < k ∧ k ≤ 2^m := by
  induction k, large using Nat.le_induction with
  | base => exact ⟨32, le_rfl, by decide, le_rfl⟩
  | succ k h ih =>
    obtain ⟨m,hm,lo,hi⟩ := ih
    rcases hi.eq_or_lt with rfl | lt
    · exact ⟨m+1, by omega, by rw [Nat.add_sub_cancel]; omega,
        by rw [pow_succ]; omega⟩
    exact ⟨m,hm,by omega,lt⟩

private theorem scale (m : ℕ) (hm : 32 ≤ m) : (120*m)^2 ≤ 2^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have step : (120*(m+1))^2 ≤ (120*m)^2*2 := by nlinarith
    rw [show m+1-1 = (m-1)+1 by omega, pow_succ]
    exact step.trans (Nat.mul_le_mul_right 2 ih)

theorem power : Power := by
  intro k large
  obtain ⟨m,hm,lo,hi⟩ := dyadic k large
  have sq : (120*m)^2 ≤ k := (scale m hm).trans lo.le
  have wide : 4*(2*m+2) ≤ k := by nlinarith
  obtain ⟨R,C,fR,fC,E,D,lower⟩ := goal k m (by omega) (by omega) wide hi
  refine ⟨R,C,fR,fC,E,D,?_⟩
  intro q hq
  have gain := lower q hq
  have key := Nat.mul_le_mul gain gain
  have bound := Nat.mul_le_mul_right (q*q) sq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  nlinarith only [key, bound]

end QueuePower

theorem result : Claim := ⟨QueuePower.goal, QueuePower.power⟩
