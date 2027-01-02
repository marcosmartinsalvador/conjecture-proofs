import conjectures.boolean_dimension_planar.Draw
import conjectures.boolean_dimension_planar.Arc

/-!
From a drawing with straight edges to a plane map, second part: the sweep along an edge.
-/

namespace BDP

open Classical

variable {V : Type*}

/-- slope -/
noncomputable def sl (X Y : V → ℝ) (a b : V) : ℝ := (Y b - Y a) / (X b - X a)

/-- the line through `a` and `b` -/
noncomputable def ln (X Y : V → ℝ) (a b : V) (x : ℝ) : ℝ := Y a + sl X Y a b * (x - X a)

theorem sl_symm (X Y : V → ℝ) (a b : V) : sl X Y a b = sl X Y b a := by
  unfold sl; rw [← neg_sub (Y a), ← neg_sub (X a), neg_div_neg_eq]

theorem ln_l (X Y : V → ℝ) (a b : V) : ln X Y a b (X a) = Y a := by unfold ln; ring

theorem ln_r {X : V → ℝ} (Y : V → ℝ) {a b : V} (h : X a ≠ X b) : ln X Y a b (X b) = Y b := by
  unfold ln sl; have : X b - X a ≠ 0 := sub_ne_zero.2 h.symm
  field_simp; ring

/-- a drawing with straight edges: two edges meet at most in a common end -/
structure Dr (adj : V → V → Prop) (X Y : V → ℝ) : Prop where
  symm : ∀ a b, adj a b → adj b a
  irr : ∀ a, ¬ adj a a
  inj : ∀ a b, X a = X b → a = b
  nc : ∀ a b c d, adj a b → adj c d → X a < X b → X c < X d → ¬ (a = c ∧ b = d) →
    ∀ x, X a ≤ x → x ≤ X b → X c ≤ x → x ≤ X d → ln X Y a b x = ln X Y c d x →
      (x = X a ∨ x = X b) ∧ (x = X c ∨ x = X d)

variable {adj : V → V → Prop} {X Y : V → ℝ}

theorem ind_or {p q : Prop} (h : ¬ (p ∧ q)) : ind p + ind q = ind (p ∨ q) := by
  unfold ind; by_cases p <;> by_cases q <;> simp_all

theorem ind_zero {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [ite_eq_right h]

theorem ind_one {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [ite_eq_left h]

/-- one edge `ab` against the edge `vc` -/
theorem Dr.point (D : Dr adj X Y) {v c : V} (hvc : adj v c) (h : X v < X c) {a b : V}
    (hab : adj a b) :
    (ind (X a < X v ∧ X v < X b ∧ ln X Y a b (X v) < Y v) +
        ind (a = v ∧ X v < X b ∧ sl X Y v b ≤ sl X Y v c)) +
      (ind (X a < X c ∧ X c < X b ∧ ln X Y a b (X c) < Y c) +
        ind (b = c ∧ X a < X c ∧ sl X Y c v ≤ sl X Y c a)) +
      (ind (X a < X b ∧ X v < X a ∧ X a < X c ∧ Y a < ln X Y v c (X a)) +
        ind (X a < X b ∧ X v < X b ∧ X b < X c ∧ Y b < ln X Y v c (X b))) = 0 := by
  have all0 : ∀ {p1 p2 p3 p4 p5 p6 : Prop}, ¬ p1 → ¬ p2 → ¬ p3 → ¬ p4 → ¬ p5 → ¬ p6 →
      (ind p1 + ind p2) + (ind p3 + ind p4) + (ind p5 + ind p6) = 0 := by
    intro p1 p2 p3 p4 p5 p6 h1 h2 h3 h4 h5 h6
    rw [ind_zero h1, ind_zero h2, ind_zero h3, ind_zero h4, ind_zero h5, ind_zero h6]; simp
  by_cases hl : X a < X b
  swap
  · apply all0
    · rintro ⟨q1, q2, -⟩; linarith
    · rintro ⟨q1, q2, -⟩; rw [q1] at hl; exact hl q2
    · rintro ⟨q1, q2, -⟩; linarith
    · rintro ⟨q1, q2, -⟩; rw [q1] at hl; exact hl q2
    · exact fun q => hl q.1
    · exact fun q => hl q.1
  by_cases hs : a = v ∧ b = c
  · obtain ⟨rfl, rfl⟩ := hs
    rw [ind_zero (p := X a < X a ∧ _) (fun q => lt_irrefl _ q.1), ind_one ⟨rfl, hl, le_rfl⟩,
      ind_zero (p := X a < X b ∧ X b < X b ∧ _) (fun q => lt_irrefl _ q.2.1), ind_one ⟨rfl, hl, le_rfl⟩,
      ind_zero (p := X a < X b ∧ X a < X a ∧ _) (fun q => lt_irrefl _ q.2.1),
      ind_zero (p := X a < X b ∧ X a < X b ∧ X b < X b ∧ _) (fun q => lt_irrefl _ q.2.2.1)]
    decide
  by_cases o1 : X b ≤ X v
  · apply all0
    · rintro ⟨-, q2, -⟩; linarith
    · rintro ⟨-, q2, -⟩; linarith
    · rintro ⟨-, q2, -⟩; linarith
    · rintro ⟨q1, -⟩; rw [q1] at o1; linarith
    · rintro ⟨-, q2, -⟩; linarith
    · rintro ⟨-, q2, -⟩; linarith
  by_cases o2 : X c ≤ X a
  · apply all0
    · rintro ⟨q2, -⟩; linarith
    · rintro ⟨q1, -⟩; rw [q1] at o2; linarith
    · rintro ⟨q2, -⟩; linarith
    · rintro ⟨-, q2, -⟩; linarith
    · rintro ⟨-, -, q2, -⟩; linarith
    · rintro ⟨-, -, q2, -⟩; linarith
  have o1 := not_le.1 o1
  have o2 := not_le.1 o2
  set q := sl X Y a b - sl X Y v c with hq
  set p := Y a - sl X Y a b * X a - Y v + sl X Y v c * X v with hp
  have hx : ∀ x, p + q * x = ln X Y a b x - ln X Y v c x := by
    intro x; rw [hp, hq]; unfold ln; ring
  have ea := ln_l X Y a b
  have eb := ln_r Y hl.ne
  have ev := ln_l X Y v c
  have ec := ln_r Y h.ne
  have st := strip (p := p) (q := q) hl h
    (fun x a1 a2 a3 a4 a5 => D.nc a b v c hab hvc hl h hs x a1 a2 a3 a4 (by rw [hx] at a5; linarith))
    (fun e => by rw [hx, ea, e, ev, D.inj _ _ e]; ring)
    (fun e => by rw [hx, eb, e, ec, D.inj _ _ e]; ring)
    (fun e => hs ⟨D.inj _ _ e.1, D.inj _ _ e.2⟩)
    (max_lt (lt_min hl o2) (lt_min o1 h))
  rw [hx, hx, hx, hx, ea, eb, ev, ec] at st
  have s1 : (X a < X v ∧ X v < X b ∧ ln X Y a b (X v) < Y v) ↔
      (X a < X v ∧ ln X Y a b (X v) - Y v < 0) := by
    rw [sub_neg]; exact ⟨fun w => ⟨w.1, w.2.2⟩, fun w => ⟨w.1, o1, w.2⟩⟩
  have s2 : (a = v ∧ X v < X b ∧ sl X Y v b ≤ sl X Y v c) ↔ (X a = X v ∧ q ≤ 0) := by
    constructor
    · rintro ⟨rfl, -, w⟩; exact ⟨rfl, by rw [hq]; linarith⟩
    · rintro ⟨w1, w2⟩; have := D.inj _ _ w1; subst this
      exact ⟨rfl, hl, by rw [hq] at w2; linarith⟩
  have s3 : (X a < X b ∧ X v < X a ∧ X a < X c ∧ Y a < ln X Y v c (X a)) ↔
      (X v < X a ∧ Y a - ln X Y v c (X a) < 0) := by
    rw [sub_neg]; exact ⟨fun w => ⟨w.2.1, w.2.2.2⟩, fun w => ⟨hl, w.1, o2, w.2⟩⟩
  have t1 : (X a < X c ∧ X c < X b ∧ ln X Y a b (X c) < Y c) ↔
      (X c < X b ∧ ln X Y a b (X c) - Y c < 0) := by
    rw [sub_neg]; exact ⟨fun w => ⟨w.2.1, w.2.2⟩, fun w => ⟨o2, w.1, w.2⟩⟩
  have t2 : (b = c ∧ X a < X c ∧ sl X Y c v ≤ sl X Y c a) ↔ (X b = X c ∧ 0 ≤ q) := by
    constructor
    · rintro ⟨rfl, -, w⟩
      rw [sl_symm X Y b v, sl_symm X Y b a] at w
      exact ⟨rfl, by rw [hq]; linarith⟩
    · rintro ⟨w1, w2⟩; have := D.inj _ _ w1; subst this
      rw [sl_symm X Y b v, sl_symm X Y b a]
      exact ⟨rfl, hl, by rw [hq] at w2; linarith⟩
  have t3 : (X a < X b ∧ X v < X b ∧ X b < X c ∧ Y b < ln X Y v c (X b)) ↔
      (X b < X c ∧ Y b - ln X Y v c (X b) < 0) := by
    rw [sub_neg]; exact ⟨fun w => ⟨w.2.2.1, w.2.2.2⟩, fun w => ⟨hl, o1, w.1, w.2⟩⟩
  rw [ind_congr s1, ind_congr s2, ind_congr s3, ind_congr t1, ind_congr t2, ind_congr t3]
  have g1 := ind_congr st
  rw [← ind_or, ← ind_or, ← ind_or, ← ind_or] at g1
  · have : ∀ a b c d e f : ZMod 2, a + (b + c) = d + (e + f) → (a + b) + (d + e) + (c + f) = 0 := by
      decide
    exact this _ _ _ _ _ _ g1
  · rintro ⟨⟨w1, -⟩, ⟨w2, -⟩⟩; linarith
  · rintro ⟨⟨w1, -⟩, ⟨w2, -⟩ | ⟨w2, -⟩⟩ <;> linarith
  · rintro ⟨⟨w1, -⟩, ⟨w2, -⟩⟩; linarith
  · rintro ⟨⟨w1, -⟩, ⟨w2, -⟩ | ⟨w2, -⟩⟩ <;> linarith

variable [Fintype V]

/-- the edges of `F` below the vertex `v` -/
noncomputable def BB (X Y : V → ℝ) (F : V → V → ZMod 2) (v : V) : ZMod 2 :=
  ∑ a, ∑ b, ind (X a < X v ∧ X v < X b ∧ ln X Y a b (X v) < Y v) * F a b

/-- the sweep along the edge `v c` -/
theorem Dr.sweep (D : Dr adj X Y) {v c : V} (hvc : adj v c) (h : X v < X c) {F : V → V → ZMod 2}
    (h1 : ∀ v c, F v c = F c v) (h2 : ∀ v c, ¬ adj v c → F v c = 0) (h3 : ∀ v, ∑ c, F v c = 0) :
    BB X Y F v + ∑ d, ind (X v < X d ∧ sl X Y v d ≤ sl X Y v c) * F v d =
      BB X Y F c + ∑ d, ind (X d < X c ∧ sl X Y c v ≤ sl X Y c d) * F c d := by
  have e1 : ∑ d, ind (X v < X d ∧ sl X Y v d ≤ sl X Y v c) * F v d =
      ∑ a, ∑ b, ind (a = v ∧ X v < X b ∧ sl X Y v b ≤ sl X Y v c) * F a b := by
    symm
    rw [Finset.sum_eq_single v]
    · simp
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      rw [ind_zero (fun q => ha q.1), zero_mul]
    · intro q; exact absurd (Finset.mem_univ _) q
  have e2 : ∑ d, ind (X d < X c ∧ sl X Y c v ≤ sl X Y c d) * F c d =
      ∑ a, ∑ b, ind (b = c ∧ X a < X c ∧ sl X Y c v ≤ sl X Y c a) * F a b := by
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single c]
    · simp [h1 a c]
    · intro b _ hb
      rw [ind_zero (fun q => hb q.1), zero_mul]
    · intro q; exact absurd (Finset.mem_univ _) q
  have e3 : ∑ a, ∑ b, (ind (X a < X b ∧ X v < X a ∧ X a < X c ∧ Y a < ln X Y v c (X a)) +
        ind (X a < X b ∧ X v < X b ∧ X b < X c ∧ Y b < ln X Y v c (X b))) * F a b = 0 := by
    have f1 : ∑ a, ind (X v < X a ∧ X a < X c ∧ Y a < ln X Y v c (X a)) * ∑ b, F a b = 0 := by
      apply Finset.sum_eq_zero; intro a _; rw [h3, mul_zero]
    have f2 : ∑ a, ∑ b, ind (X a < X b ∧ X v < X b ∧ X b < X c ∧ Y b < ln X Y v c (X b)) * F a b =
        ∑ a, ∑ b, ind (X b < X a ∧ X v < X a ∧ X a < X c ∧ Y a < ln X Y v c (X a)) * F a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [h1 b a]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [f2, ← f1]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    by_cases hab : adj a b
    · have : X a ≠ X b := fun e => by rw [D.inj _ _ e] at hab; exact D.irr _ hab
      rw [← add_mul, ind_or (fun q => lt_asymm q.1.1 q.2.1)]
      congr 1
      apply ind_congr
      constructor
      · rintro (q | q) <;> exact q.2
      · intro q
        rcases lt_or_gt_of_ne this with w | w
        · exact Or.inl ⟨w, q⟩
        · exact Or.inr ⟨w, q⟩
    · rw [h2 a b hab]; simp
  rw [← sub_eq_zero, CharTwo.sub_eq_add, e1, e2]
  refine Eq.trans ?_ e3
  rw [← sub_eq_zero, CharTwo.sub_eq_add]
  unfold BB
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
  by_cases hab : adj a b
  · simp only [← add_mul]
    rw [D.point hvc h hab, zero_mul]
  · rw [h2 a b hab]; simp

end BDP
