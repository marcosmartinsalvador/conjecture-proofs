import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The count

Sums over `x ∈ [1, m-2]`, `y ∈ [1, n-2]` of the red-blue, blue-blue and red-red incidences of one
copy of the subdivided `K_{3,3}`, rewritten as weighted sums over the relative positions
`(d, h) ∈ ZMod m × ZMod n`, and the bound on the weights.
-/

namespace TorusGridCrossing

open Finset

section ops

variable {N : ℕ} [NeZero N]

/-- weight of `d` in `∑ x ∈ [1, N-2], ∑ i ≤ x` -/
def U (d : ZMod N) : ℤ := if d.val = 0 then 0 else (N : ℤ) - 1 - d.val
/-- weight of `d` in `∑ x ∈ [1, N-2], ∑ i > x` -/
def V (d : ZMod N) : ℤ := if d.val = 0 then 0 else (d.val : ℤ) - 1
/-- weight of `d` in `∑ x ∈ [1, N-2]` -/
def W (d : ZMod N) : ℤ := if d.val = 0 ∨ d.val = N - 1 then 0 else 1
/-- weight of `d` when only `e` counts, for each `x ∈ [1, N-2]` -/
def E (e d : ZMod N) : ℤ := if d = e then (N : ℤ) - 2 else 0

/-- `F` is a family of linear forms whose sum over `x ∈ [1, N-2]` has weights `w`. -/
def IsOp (F : ℕ → (ZMod N → ℤ) → ℤ) (w : ZMod N → ℤ) : Prop :=
  ∃ k : ℕ → ZMod N → ℤ, (∀ x ∈ Icc 1 (N - 2), ∀ G, F x G = ∑ d, k x d * G d) ∧
    ∀ d, ∑ x ∈ Icc 1 (N - 2), k x d = w d

lemma sum_cast (s : Finset ℕ) (hs : ∀ i ∈ s, i < N) (G : ZMod N → ℤ) :
    ∑ i ∈ s, G (i : ZMod N) = ∑ d : ZMod N, (if d.val ∈ s then 1 else 0) * G d := by
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i => (i : ZMod N)) (fun d => d.val) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp [ZMod.val_natCast_of_lt (hs i hi), hi]
  · intro d hd; simpa using hd
  · intro i hi; exact ZMod.val_natCast_of_lt (hs i hi)
  · intro d _; simp
  · intro i _; rfl

lemma opLe : IsOp (N := N) (fun x G => ∑ i ∈ Icc 1 x, G (i : ZMod N)) U := by
  refine ⟨fun x d => if d.val ∈ Icc 1 x then 1 else 0, fun x hx G => ?_, fun d => ?_⟩
  · rw [mem_Icc] at hx
    exact sum_cast _ (fun i hi => by rw [mem_Icc] at hi; omega) G
  · have hd := ZMod.val_lt d
    unfold U
    split_ifs with h
    · simp [h]
    · have : (Icc 1 (N - 2)).filter (fun x => d.val ∈ Icc 1 x) = Icc d.val (N - 2) := by
        ext x; simp only [mem_filter, mem_Icc]; omega
      rw [Finset.sum_boole, this, Nat.card_Icc]
      omega

lemma opGt : IsOp (N := N) (fun x G => ∑ i ∈ Icc (x + 1) (N - 1), G (i : ZMod N)) V := by
  refine ⟨fun x d => if d.val ∈ Icc (x + 1) (N - 1) then 1 else 0, fun x hx G => ?_, fun d => ?_⟩
  · rw [mem_Icc] at hx
    exact sum_cast _ (fun i hi => by rw [mem_Icc] at hi; omega) G
  · have hd := ZMod.val_lt d
    unfold V
    split_ifs with h
    · simp [h]
    · have : (Icc 1 (N - 2)).filter (fun x => d.val ∈ Icc (x + 1) (N - 1)) =
          Icc 1 (d.val - 1) := by
        ext x; simp only [mem_filter, mem_Icc]; omega
      rw [Finset.sum_boole, this, Nat.card_Icc]
      omega

lemma opEq : IsOp (N := N) (fun x G => G (x : ZMod N)) W := by
  refine ⟨fun x d => if d.val ∈ ({x} : Finset ℕ) then 1 else 0, fun x hx G => ?_, fun d => ?_⟩
  · rw [mem_Icc] at hx
    have := sum_cast {x} (fun i hi => by rw [mem_singleton] at hi; omega) G
    simpa using this
  · have hd := ZMod.val_lt d
    unfold W
    simp only [mem_singleton]
    rw [Finset.sum_ite_eq]
    split_ifs with h1 h2 h2 <;> simp only [mem_Icc] at h1 <;> omega

lemma opConst (hN : 3 ≤ N) (e : ZMod N) : IsOp (N := N) (fun _ G => G e) (E e) := by
  refine ⟨fun _ d => if d = e then 1 else 0, fun x hx G => by simp, fun d => ?_⟩
  unfold E
  by_cases h : d = e
  · simp only [h, ite_true, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; omega
  · simp [h]

end ops

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Summing a product of two families over `x` and `y`. -/
lemma term {Fx : ℕ → (ZMod m → ℤ) → ℤ} {wx : ZMod m → ℤ} {Fy : ℕ → (ZMod n → ℤ) → ℤ}
    {wy : ZMod n → ℤ} (hx : IsOp Fx wx) (hy : IsOp Fy wy) (C : ZMod m → ZMod n → ℤ)
    (e : ZMod m ≃ ZMod m) (e' : ZMod n ≃ ZMod n) :
    ∑ x ∈ Icc 1 (m - 2), ∑ y ∈ Icc 1 (n - 2), Fx x (fun d => Fy y (fun h => C (e d) (e' h))) =
      ∑ d, ∑ h, wx (e.symm d) * wy (e'.symm h) * C d h := by
  obtain ⟨k, hk, hkw⟩ := hx
  obtain ⟨l, hl, hlw⟩ := hy
  calc _ = ∑ x ∈ Icc 1 (m - 2), ∑ y ∈ Icc 1 (n - 2), ∑ d, ∑ h,
        k x d * l y h * C (e d) (e' h) := by
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        rw [hk x hx]
        refine sum_congr rfl fun d _ => ?_
        rw [hl y hy, mul_sum]
        exact sum_congr rfl fun h _ => by ring
    _ = ∑ d, ∑ h, wx d * wy h * C (e d) (e' h) := by
        have : ∀ x ∈ Icc 1 (m - 2), ∑ y ∈ Icc 1 (n - 2), ∑ d, ∑ h,
            k x d * l y h * C (e d) (e' h) = ∑ d, ∑ h, k x d * wy h * C (e d) (e' h) := by
          intro x _
          rw [sum_comm]
          refine sum_congr rfl fun d _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [← hlw, mul_sum, sum_mul]
        rw [sum_congr rfl this, sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [← hkw, sum_mul, sum_mul]
    _ = _ := by
        rw [← Equiv.sum_comp e (fun d => ∑ h, wx (e.symm d) * wy (e'.symm h) * C d h)]
        refine sum_congr rfl fun d _ => ?_
        rw [← Equiv.sum_comp e' (fun h => wx (e.symm (e d)) * wy (e'.symm h) * C (e d) h)]
        exact sum_congr rfl fun h _ => by simp only [Equiv.symm_apply_apply]

/-- Red-blue incidences of one copy. -/
def TC (C : ZMod m → ZMod n → ℤ) (x y : ℕ) : ℤ :=
  (∑ i ∈ Icc (x + 1) (m - 1), C i 1)
  + C 0 (1 + y)
  + (∑ i ∈ Icc 1 x, C i (1 + y))
  + (∑ k ∈ Icc 1 y, C 0 (-k))
  + (∑ k ∈ Icc 1 y, C (-x) (-k))
  + C (-x) 1
  + (∑ i ∈ Icc 1 x, C (1 + i) 0)
  + (∑ i ∈ Icc 1 x, ∑ k ∈ Icc 1 y, C i (-k))
  + (∑ i ∈ Icc 1 x, ∑ k ∈ Icc (y + 1) (n - 1), C (1 + i) (-k))
  + C (-x) (1 + y)
  + (∑ k ∈ Icc (y + 1) (n - 1), C 1 (1 - k))
  + (∑ k ∈ Icc 1 y, C (-x) (1 - k))
  + (∑ i ∈ Icc 1 x, C (1 + i) (1 + y))
  + (∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc 1 y, C i (1 - k))
  + (∑ i ∈ Icc (x + 1) (m - 1), ∑ k ∈ Icc (y + 1) (n - 1), C (1 + i) (1 - k))

/-- Blue-blue incidences of one copy. -/
def TB (B : ZMod m → ZMod n → ℤ) (x y : ℕ) : ℤ :=
  B 1 0
  + (∑ k ∈ Icc (y + 1) (n - 1), B 1 k)
  + (∑ k ∈ Icc 1 y, B (-x) k)
  + B (1 + x) 0
  + (∑ k ∈ Icc 1 y, B x k)
  + (∑ k ∈ Icc (y + 1) (n - 1), B (1 + x) k)
  + (∑ k ∈ Icc 1 y, B (-1) k)
  + (∑ k ∈ Icc 1 y, B (-1 - x) k)

/-- Red-red incidences of one copy. -/
def TR (R : ZMod m → ZMod n → ℤ) (x y : ℕ) : ℤ :=
  R 0 1
  + (∑ i ∈ Icc (x + 1) (m - 1), R (-i) 1)
  + (∑ i ∈ Icc 1 x, R (-i) (1 + y))
  + (∑ i ∈ Icc 1 x, R i 1)
  + (∑ i ∈ Icc 1 x, R i (1 + y))
  + R 0 y
  + (∑ i ∈ Icc 1 x, R (-i) y)
  + (∑ i ∈ Icc (x + 1) (m - 1), R i y)

/-- Weights of the red-blue positions. -/
def KC (d : ZMod m) (h : ZMod n) : ℤ :=
  V d * E 1 h + E 0 d * W (h - 1) + U d * W (h - 1) + E 0 d * U (-h) + W (-d) * U (-h)
  + W (-d) * E 1 h + U (d - 1) * E 0 h + U d * U (-h) + U (d - 1) * V (-h)
  + W (-d) * W (h - 1) + E 1 d * V (1 - h) + W (-d) * U (1 - h) + U (d - 1) * W (h - 1)
  + V d * U (1 - h) + V (d - 1) * V (1 - h)

/-- Weights of the blue-blue positions. -/
def KB (d : ZMod m) (h : ZMod n) : ℤ :=
  E 1 d * E 0 h + E 1 d * V h + W (-d) * U h + W (d - 1) * E 0 h + W d * U h
  + W (d - 1) * V h + E (-1) d * U h + W (-1 - d) * U h

/-- Weights of the red-red positions. -/
def KR (d : ZMod m) (h : ZMod n) : ℤ :=
  E 0 d * E 1 h + V (-d) * E 1 h + U (-d) * W (h - 1) + U d * E 1 h + U d * W (h - 1)
  + E 0 d * W h + U (-d) * W h + V d * W h

lemma sum_TC (hm : 3 ≤ m) (hn : 3 ≤ n) (C : ZMod m → ZMod n → ℤ) :
    ∑ x ∈ Icc 1 (m - 2), ∑ y ∈ Icc 1 (n - 2), TC C x y = ∑ d, ∑ h, KC d h * C d h := by
  have c := fun e => opConst (N := m) hm e
  have c' := fun e => opConst (N := n) hn e
  let i : ZMod m ≃ ZMod m := Equiv.refl _
  let i' : ZMod n ≃ ZMod n := Equiv.refl _
  have t1 := term (m := m) (n := n) opGt (c' 1) C i i'
  have t2 := term (m := m) (n := n) (c 0) opEq C i (Equiv.addLeft 1)
  have t3 := term (m := m) (n := n) opLe opEq C i (Equiv.addLeft 1)
  have t4 := term (m := m) (n := n) (c 0) opLe C i (Equiv.neg _)
  have t5 := term (m := m) (n := n) opEq opLe C (Equiv.neg _) (Equiv.neg _)
  have t6 := term (m := m) (n := n) opEq (c' 1) C (Equiv.neg _) i'
  have t7 := term (m := m) (n := n) opLe (c' 0) C (Equiv.addLeft 1) i'
  have t8 := term (m := m) (n := n) opLe opLe C i (Equiv.neg _)
  have t9 := term (m := m) (n := n) opLe opGt C (Equiv.addLeft 1) (Equiv.neg _)
  have t10 := term (m := m) (n := n) opEq opEq C (Equiv.neg _) (Equiv.addLeft 1)
  have t11 := term (m := m) (n := n) (c 1) opGt C i (Equiv.subLeft 1)
  have t12 := term (m := m) (n := n) opEq opLe C (Equiv.neg _) (Equiv.subLeft 1)
  have t13 := term (m := m) (n := n) opLe opEq C (Equiv.addLeft 1) (Equiv.addLeft 1)
  have t14 := term (m := m) (n := n) opGt opLe C i (Equiv.subLeft 1)
  have t15 := term (m := m) (n := n) opGt opGt C (Equiv.addLeft 1) (Equiv.subLeft 1)
  simp only [i, i', Equiv.refl_apply, Equiv.refl_symm, Equiv.neg_apply, Equiv.neg_symm,
    Equiv.coe_addLeft, Equiv.addLeft_symm, Equiv.subLeft_apply, Equiv.subLeft_symm_apply]
    at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  simp only [TC, sum_add_distrib]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  simp only [KC, sub_eq_neg_add]
  ring

lemma sum_TB (hm : 3 ≤ m) (hn : 3 ≤ n) (B : ZMod m → ZMod n → ℤ) :
    ∑ x ∈ Icc 1 (m - 2), ∑ y ∈ Icc 1 (n - 2), TB B x y = ∑ d, ∑ h, KB d h * B d h := by
  have c := fun e => opConst (N := m) hm e
  have c' := fun e => opConst (N := n) hn e
  let i : ZMod m ≃ ZMod m := Equiv.refl _
  let i' : ZMod n ≃ ZMod n := Equiv.refl _
  have t1 := term (m := m) (n := n) (c 1) (c' 0) B i i'
  have t2 := term (m := m) (n := n) (c 1) opGt B i i'
  have t3 := term (m := m) (n := n) opEq opLe B (Equiv.neg _) i'
  have t4 := term (m := m) (n := n) opEq (c' 0) B (Equiv.addLeft 1) i'
  have t5 := term (m := m) (n := n) opEq opLe B i i'
  have t6 := term (m := m) (n := n) opEq opGt B (Equiv.addLeft 1) i'
  have t7 := term (m := m) (n := n) (c (-1)) opLe B i i'
  have t8 := term (m := m) (n := n) opEq opLe B (Equiv.subLeft (-1)) i'
  simp only [i, i', Equiv.refl_apply, Equiv.refl_symm, Equiv.neg_apply, Equiv.neg_symm,
    Equiv.coe_addLeft, Equiv.addLeft_symm, Equiv.subLeft_apply, Equiv.subLeft_symm_apply]
    at t1 t2 t3 t4 t5 t6 t7 t8
  simp only [TB, sum_add_distrib]
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  simp only [KB, sub_eq_neg_add]
  ring

lemma sum_TR (hm : 3 ≤ m) (hn : 3 ≤ n) (R : ZMod m → ZMod n → ℤ) :
    ∑ x ∈ Icc 1 (m - 2), ∑ y ∈ Icc 1 (n - 2), TR R x y = ∑ d, ∑ h, KR d h * R d h := by
  have c := fun e => opConst (N := m) hm e
  have c' := fun e => opConst (N := n) hn e
  let i : ZMod m ≃ ZMod m := Equiv.refl _
  let i' : ZMod n ≃ ZMod n := Equiv.refl _
  have t1 := term (m := m) (n := n) (c 0) (c' 1) R i i'
  have t2 := term (m := m) (n := n) opGt (c' 1) R (Equiv.neg _) i'
  have t3 := term (m := m) (n := n) opLe opEq R (Equiv.neg _) (Equiv.addLeft 1)
  have t4 := term (m := m) (n := n) opLe (c' 1) R i i'
  have t5 := term (m := m) (n := n) opLe opEq R i (Equiv.addLeft 1)
  have t6 := term (m := m) (n := n) (c 0) opEq R i i'
  have t7 := term (m := m) (n := n) opLe opEq R (Equiv.neg _) i'
  have t8 := term (m := m) (n := n) opGt opEq R i i'
  simp only [i, i', Equiv.refl_apply, Equiv.refl_symm, Equiv.neg_apply, Equiv.neg_symm,
    Equiv.coe_addLeft, Equiv.addLeft_symm]
    at t1 t2 t3 t4 t5 t6 t7 t8
  simp only [TR, sum_add_distrib]
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  simp only [KR, sub_eq_neg_add]
  ring

end TorusGridCrossing
