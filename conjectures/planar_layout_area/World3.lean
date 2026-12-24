import conjectures.planar_layout_area.Tree

/-! The coarse world: every quadtree of tiles fits, with a loss that does not depend on the number of levels. -/

noncomputable section

namespace PlanarLayout

open Reg Classical

/-- the constants of a coarse world; `C` is the loss -/
structure Wld (c A eps Kf k δ C : ℝ) : Prop extends Par c 10 A eps Kf k where
  c2 : c ≤ 1 / 100
  A2 : 77 / 10 ≤ A ^ 2
  A3 : A ≤ 4
  δ0 : 0 ≤ δ
  δ1 : δ ≤ eps / (2 * 10 ^ 5)
  hC : C = 10 ^ 6 / c
  k3 : C * k ≤ 1 / 1000
  k4 : k ≤ c ^ 2 / 10 ^ 6
  K2 : 16 * (C * k) ≤ Kf * eps ^ 2

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {mk : Sym2 N → Mark} {c A eps Kf k δ C : ℝ}

namespace QT

/-- a tree whose tiles fit, with few wires on all borders -/
def Ok (G : Net N E) (mk : Sym2 N → Mark) (c A k δ : ℝ) : QT N → Sq → Prop
  | tile S y, Q => Bor G mk A k Q S ∧ Fits G c 10 10 ∅ S y ∧ |y - Q.L ^ 2| ≤ δ * Q.L ^ 2
  | node f, Q => Bor G mk A k Q (node f).set ∧ (∀ i j : Bool × Bool, i ≠ j → Disjoint (f i.1 i.2).set (f j.1 j.2).set) ∧ ∀ r u, (f r u).Ok G mk c A k δ (Q.kid r u)

theorem Ok.bor {T : QT N} {Q : Sq} (h : T.Ok G mk c A k δ Q) : Bor G mk A k Q T.set := by
  cases T <;> exact h.1

theorem Ok.near {T : QT N} : ∀ {Q : Sq}, T.Ok G mk c A k δ Q → T.Near δ Q.L := by
  induction T with
  | tile S y => intro Q h; exact h.2.2
  | node f ih => intro Q h r u; exact ih r u (h.2.2 r u)

/-- the need of the tree in the units of the world -/
def nd' (Kf : ℝ) (T : QT N) (L : ℝ) : ℝ := T.nd (2 * 10 ^ 8 * Kf) L

end QT

open QT

theorem Wld.need (W : Wld c A eps Kf k δ C) {T : QT N} {Q : Sq} (h : T.Ok G mk c A k δ Q) (hL : 0 < Q.L) : |T.nd' Kf Q.L - Q.L ^ 2| ≤ 2 * δ * Q.L ^ 2 ∧ T.nd' Kf Q.L ≤ T.sum + Kf * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) := by
  have K0 := W.K0
  have K1 := W.K1
  have d0 := W.δ0
  have d1 : δ ≤ 1 / 100 := W.δ1.trans (by have := W.eps_le; have := W.e0; linarith)
  obtain ⟨h1, h2, h3, h4⟩ := T.nd_bounds (K := 2 * 10 ^ 8 * Kf) (by positivity) (by linarith) W.δ0 d1 Q.L hL h.near
  have L2 : 0 < Q.L ^ 2 := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (T.nd (2 * 10 ^ 8 * Kf) Q.L - Q.L ^ 2) ^ 2 / Q.L ^ 2 := ⟨_, rfl⟩
  have h5 : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at h4
  have h6 : 2 * (2 * 10 ^ 8 * Kf) * T.en Q.L ≤ 2 * (2 * 10 ^ 8 * Kf) * (δ ^ 2 * Q.L ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h7 : 0 ≤ 2 * (2 * 10 ^ 8 * Kf) * q := by positivity
  have h8 : T.nd' Kf Q.L ≤ T.sum + Kf * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) := by unfold nd'; linarith
  refine ⟨?_, h8⟩
  have h9 : Kf * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) ≤ δ * Q.L ^ 2 := by
    calc Kf * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) ≤ 1 / 10 ^ 11 * (4 * 10 ^ 8 * δ ^ 2 * Q.L ^ 2) := mul_le_mul_of_nonneg_right K1 (by positivity)
      _ = (4 / 1000 * δ) * (δ * Q.L ^ 2) := by ring
      _ ≤ 1 * (δ * Q.L ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  rw [abs_le] at h1 ⊢
  unfold nd' at h8 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem Wld.siz (W : Wld c A eps Kf k δ C) {Q : Sq} {S : Finset N} (B : Bor G mk A k Q S) (hL : 0 < Q.L) : Siz c Q.L k (800 / c * k * Q.L ^ 2) := by
  have c0 := W.c0
  have k0 := W.k0
  refine ⟨c0, W.c2, hL, ?_, W.k4, rfl, ?_⟩
  · have := B.crd; have : (0 : ℝ) ≤ (cut G S).card := Nat.cast_nonneg _; linarith
  · have h1 := W.k3
    rw [W.hC] at h1
    have h2 : 800 / c * k = 800 / 10 ^ 6 * (10 ^ 6 / c * k) := by ring
    rw [h2, div_eq_mul_one_div (Q.L ^ 2), mul_comm (Q.L ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem Bor.crd' {Q : Sq} {S : Finset N} (B : Bor G mk A k Q S) : ((cut G S).card : ℝ) ≤ k * Q.L := by linarith [B.crd]

/-- the set of a tree fits with loss `x` -/
def FB (G : Net N E) (c Kf k : ℝ) (T : QT N) (Q : Sq) (x : ℝ) : Prop := Fits G c 10 10 ∅ T.set (T.nd' Kf Q.L + x * k * Q.L ^ 2)

theorem nd'_node (Kf : ℝ) (f : Bool → Bool → QT N) (L : ℝ) : su (fun r u => (f r u).nd' Kf (L / 2)) ≤ (node f).nd' Kf L ∨ Kf < 0 := by
  rcases lt_or_ge Kf 0 with h | h
  · exact Or.inr h
  · left
    unfold nd'; simp only [nd]
    have := pr_nonneg fun r u => (f r u).nd (2 * 10 ^ 8 * Kf) (L / 2)
    have : 0 ≤ 2 * 10 ^ 8 * Kf * (pr (fun r u => (f r u).nd (2 * 10 ^ 8 * Kf) (L / 2)) / L ^ 2) := by positivity
    linarith

theorem Wld.nd_node (W : Wld c A eps Kf k δ C) (f : Bool → Bool → QT N) (L : ℝ) :
    (f false false).nd' Kf (L / 2) + (f false true).nd' Kf (L / 2) + (f true false).nd' Kf (L / 2) + (f true true).nd' Kf (L / 2) ≤ (node f).nd' Kf L := by
  rcases nd'_node Kf f L with h | h
  · exact h
  · exact absurd W.K0 (by linarith)

/-- the size of a need with loss -/
theorem Wld.size (W : Wld c A eps Kf k δ C) {T : QT N} {Q : Sq} (h : T.Ok G mk c A k δ Q) (hL : 0 < Q.L) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ C) :
    98 / 100 * Q.L ^ 2 ≤ T.nd' Kf Q.L + x * k * Q.L ^ 2 ∧ T.nd' Kf Q.L + x * k * Q.L ^ 2 ≤ 102 / 100 * Q.L ^ 2 := by
  have h1 := abs_le.1 (W.need h hL).1
  have d1 : δ ≤ 1 / 1000 := W.δ1.trans (by have := W.eps_le; have := W.e0; linarith)
  have L2 : 0 < Q.L ^ 2 := by positivity
  have k0 := W.k0
  have h2 : δ * Q.L ^ 2 ≤ 1 / 1000 * Q.L ^ 2 := mul_le_mul_of_nonneg_right d1 L2.le
  have h3 : x * k * Q.L ^ 2 ≤ 1 / 1000 * Q.L ^ 2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hx k0).trans W.k3) L2.le
  have h4 : 0 ≤ x * k * Q.L ^ 2 := by positivity
  constructor <;> linarith [h1.1, h1.2]

/-- four quarters, with their losses -/
theorem Wld.four (W : Wld c A eps Kf k δ C) {f : Bool → Bool → QT N} {Q : Sq} (h : (node f).Ok G mk c A k δ Q) (hL : 0 < Q.L) {x : Bool → Bool → ℝ} (h0 : ∀ r u, 0 ≤ x r u) (hx : ∀ r u, x r u ≤ C)
    (hF : ∀ r u, FB G c Kf k (f r u) (Q.kid r u) (x r u)) : FB G c Kf k (node f) Q (su x / 4 + 2400 / c) := by
  have B := h.1
  have hd := h.2.1
  have hk := h.2.2
  have L' : 0 < Q.L / 2 := by linarith
  have b := fun r u => W.size (hk r u) (Q := Q.kid r u) L' (h0 r u) (hx r u)
  have cr := fun r u => (hk r u).bor.crd'
  have eL : ∀ r u, (Q.kid r u).L = Q.L / 2 := fun _ _ => rfl
  simp only [eL] at b cr
  have L2 : 0 < Q.L ^ 2 := by positivity
  have b' : ∀ r u, 9 / 10 * (Q.L ^ 2 / 4) ≤ (f r u).nd' Kf (Q.L / 2) + x r u * k * (Q.L / 2) ^ 2 ∧ (f r u).nd' Kf (Q.L / 2) + x r u * k * (Q.L / 2) ^ 2 ≤ 11 / 10 * (Q.L ^ 2 / 4) := by
    intro r u
    have := b r u
    have e : (Q.L / 2) ^ 2 = Q.L ^ 2 / 4 := by ring
    rw [e] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have cr' : ∀ r u, ((cut G (f r u).set).card : ℝ) ≤ k * Q.L / 2 := fun r u => (cr r u).trans (by linarith)
  have d := fun (i j : Bool × Bool) (h : i ≠ j) => hd i j h
  have := quad4 (W.siz B hL) (d (false, false) (false, true) (by simp)) (d (true, false) (true, true) (by simp))
    (by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨d (false, false) (true, false) (by simp), d (false, false) (true, true) (by simp)⟩, ⟨d (false, true) (true, false) (by simp), d (false, true) (true, true) (by simp)⟩⟩)
    (hF false false) (hF false true) (hF true false) (hF true true) (b' _ _) (b' _ _) (b' _ _) (b' _ _) (cr' _ _) (cr' _ _) (cr' _ _) (cr' _ _)
  refine Fits.up this ?_
  have n := W.nd_node f Q.L
  simp only [eL]
  have e : (su x / 4 + 2400 / c) * k * Q.L ^ 2 = su x * k * (Q.L / 2) ^ 2 + 3 * (800 / c * k * Q.L ^ 2) := by ring
  rw [e]; unfold su
  linarith

end PlanarLayout
