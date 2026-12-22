import conjectures.steinitz_polynomial_grid.Tutte

/-! (8.2) of `PROOF.md`: in the drawing no corner lies in an inner triangle of which it is not a corner. -/

namespace PolyhedraGrid

open Finset Classical

/-- signed crossing of an edge with a half line; `p`, `q` are the sides of the ends, `C` the side of the point -/
noncomputable def ch (p q C : ℝ) : ℝ := if p < 0 ∧ 0 ≤ q ∧ 0 < C then 1 else if q < 0 ∧ 0 ≤ p ∧ C < 0 then -1 else 0

theorem ch_anti (p q C : ℝ) : ch q p (-C) = -ch p q C := by
  unfold ch
  by_cases h1 : p < 0 ∧ 0 ≤ q ∧ 0 < C
  · rw [if_pos h1, if_neg (fun h => by linarith [h.1, h1.2.1]), if_pos ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩]
  · rw [if_neg h1]
    by_cases h2 : q < 0 ∧ 0 ≤ p ∧ C < 0
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, by linarith [h2.2.2]⟩, neg_neg]
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.1, h.2.1, by linarith [h.2.2]⟩),
        if_neg (fun h => h1 ⟨h.1, h.2.1, by linarith [h.2.2]⟩), neg_zero]

theorem ch_same {p q : ℝ} (C : ℝ) (h : p < 0 ∧ q < 0 ∨ 0 ≤ p ∧ 0 ≤ q) : ch p q C = 0 := by
  unfold ch
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_neg (fun h => by linarith [h.2.1]), if_neg (fun h => by linarith [h.2.1])]
  · rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]

theorem ch_up {p q : ℝ} (C : ℝ) (h1 : p < 0) (h2 : 0 ≤ q) : ch p q C = if 0 < C then 1 else 0 := by
  unfold ch
  by_cases h : 0 < C
  · rw [if_pos ⟨h1, h2, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2.2), if_neg h, if_neg (fun h' => by linarith [h'.1])]

theorem ch_down {p q : ℝ} (C : ℝ) (h1 : 0 ≤ p) (h2 : q < 0) : ch p q C = if C < 0 then -1 else 0 := by
  unfold ch
  rw [if_neg (fun h' => by linarith [h'.1])]
  by_cases h : C < 0
  · rw [if_pos ⟨h2, h1, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2.2), if_neg h]

/-- a triangle and a half line -/
theorem tri {p q r A B C : ℝ} (hs : 0 < A + B + C) (hl : A * p + B * q + C * r = 0) :
    (0 ≤ ch p q C + ch q r A + ch r p B) ∧ (ch p q C + ch q r A + ch r p B ≤ 1) ∧
      (0 < A → 0 < B → 0 < C → ¬(p = 0 ∧ q = 0 ∧ r = 0) → ch p q C + ch q r A + ch r p B = 1) := by
  -- one below, two above
  have k1 : ∀ p q r A B C : ℝ, 0 < A + B + C → A * p + B * q + C * r = 0 → p < 0 → 0 ≤ q → 0 ≤ r →
      (0 ≤ ch p q C + ch q r A + ch r p B) ∧ (ch p q C + ch q r A + ch r p B ≤ 1) ∧
      (0 < A → 0 < B → 0 < C → ch p q C + ch q r A + ch r p B = 1) := by
    intro p q r A B C hs hl hp hq hr
    rw [ch_up C hp hq, ch_same A (Or.inr ⟨hq, hr⟩), ch_down B hr hp]
    refine ⟨?_, by split_ifs <;> norm_num, fun _ h2 h3 => by rw [if_pos h3, if_neg (not_lt.2 h2.le)]; norm_num⟩
    by_cases h3 : 0 < C
    · rw [if_pos h3]; split_ifs <;> norm_num
    · rw [if_neg h3, if_neg]; · norm_num
      intro hB
      have h4 : A ≤ 0 := by
        by_contra hA
        have := mul_neg_of_pos_of_neg (not_le.1 hA) hp
        have := mul_nonpos_of_nonpos_of_nonneg hB.le hq
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) hr
        linarith
      linarith [not_lt.1 h3]
  -- two below, one above
  have k2 : ∀ p q r A B C : ℝ, 0 < A + B + C → A * p + B * q + C * r = 0 → p < 0 → q < 0 → 0 ≤ r →
      (0 ≤ ch p q C + ch q r A + ch r p B) ∧ (ch p q C + ch q r A + ch r p B ≤ 1) ∧
      (0 < A → 0 < B → 0 < C → ch p q C + ch q r A + ch r p B = 1) := by
    intro p q r A B C hs hl hp hq hr
    rw [ch_same C (Or.inl ⟨hp, hq⟩), ch_up A hq hr, ch_down B hr hp]
    refine ⟨?_, by split_ifs <;> norm_num, fun h1 h2 _ => by rw [if_pos h1, if_neg (not_lt.2 h2.le)]; norm_num⟩
    by_cases h3 : 0 < A
    · rw [if_pos h3]; split_ifs <;> norm_num
    · rw [if_neg h3, if_neg]; · norm_num
      intro hB
      have h4 : C ≤ 0 := by
        by_contra hC
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h3) hp.le
        have := mul_pos_of_neg_of_neg hB hq
        have := mul_nonneg (not_le.1 hC).le hr
        linarith
      linarith [not_lt.1 h3]
  rcases lt_or_ge p 0 with hp | hp <;> rcases lt_or_ge q 0 with hq | hq <;> rcases lt_or_ge r 0 with hr | hr
  · rw [ch_same C (Or.inl ⟨hp, hq⟩), ch_same A (Or.inl ⟨hq, hr⟩), ch_same B (Or.inl ⟨hr, hp⟩)]
    refine ⟨by norm_num, by norm_num, fun h1 h2 h3 _ => ?_⟩
    have := mul_neg_of_pos_of_neg h1 hp; have := mul_neg_of_pos_of_neg h2 hq; have := mul_neg_of_pos_of_neg h3 hr
    linarith
  · obtain ⟨e1, e2, e3⟩ := k2 p q r A B C hs hl hp hq hr
    exact ⟨e1, e2, fun h1 h2 h3 _ => e3 h1 h2 h3⟩
  · obtain ⟨e1, e2, e3⟩ := k2 r p q C A B (by linarith) (by linarith) hr hp hq
    exact ⟨by linarith, by linarith, fun h1 h2 h3 _ => by linarith [e3 h3 h1 h2]⟩
  · obtain ⟨e1, e2, e3⟩ := k1 p q r A B C hs hl hp hq hr
    exact ⟨e1, e2, fun h1 h2 h3 _ => e3 h1 h2 h3⟩
  · obtain ⟨e1, e2, e3⟩ := k2 q r p B C A (by linarith) (by linarith) hq hr hp
    exact ⟨by linarith, by linarith, fun h1 h2 h3 _ => by linarith [e3 h2 h3 h1]⟩
  · obtain ⟨e1, e2, e3⟩ := k1 q r p B C A (by linarith) (by linarith) hq hr hp
    exact ⟨by linarith, by linarith, fun h1 h2 h3 _ => by linarith [e3 h2 h3 h1]⟩
  · obtain ⟨e1, e2, e3⟩ := k1 r p q C A B (by linarith) (by linarith) hr hp hq
    exact ⟨by linarith, by linarith, fun h1 h2 h3 _ => by linarith [e3 h3 h1 h2]⟩
  · rw [ch_same C (Or.inr ⟨hp, hq⟩), ch_same A (Or.inr ⟨hq, hr⟩), ch_same B (Or.inr ⟨hr, hp⟩)]
    refine ⟨by norm_num, by norm_num, fun h1 h2 h3 h0 => absurd ?_ h0⟩
    have e1 := mul_nonneg h1.le hp; have e2 := mul_nonneg h2.le hq; have e3 := mul_nonneg h3.le hr
    exact ⟨(mul_eq_zero.1 (by linarith : A * p = 0)).resolve_left h1.ne', (mul_eq_zero.1 (by linarith : B * q = 0)).resolve_left h2.ne',
      (mul_eq_zero.1 (by linarith : C * r = 0)).resolve_left h3.ne'⟩

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V}

/-- a drawing with positive triangles, in the coordinates of the outer triangle -/
structure Draw (S : Sphere V) (a : Fin 3 → V) (c : V → V → ℝ) (X : Fin 3 → V → ℝ) : Prop where
  wt : S.Wt c
  hT : S.T (a 0) (a 1) (a 2)
  sum : ∀ x, X 0 x + X 1 x + X 2 x = 1
  nn : ∀ b x, 0 ≤ X b x
  del : ∀ b i, X b (a i) = if i = b then 1 else 0
  harm : ∀ b x, Inn a x → lap c (X b) x = 0
  pos : ∀ x y z, InF S a x y z → 0 < Ar X y x z

theorem draw_B {c : V → V → ℝ} (hc : S.Wt c) (hT : S.T (a 0) (a 1) (a 2))
    (hp : ∀ x y z, InF S a x y z → 0 < Ar (B c (base a)) y x z) : Draw S a c (B c (base a)) := by
  have hU := base_U hT
  have hinj := a_inj hT
  have hdel : ∀ b i, B c (base a) b (a i) = if i = b then 1 else 0 := fun b i => by
    rw [(B_spec hc hU b).1 (a i) (by show base a (a i) ≠ none; rw [base_a hinj]; simp)]; simp [bd, base_a hinj]
  have hharm : ∀ b x, Inn a x → lap c (B c (base a) b) x = 0 := fun b x hx =>
    (B_spec hc hU b).2 x (by show ¬(base a x ≠ none); rw [base_none hx]; simp)
  have hout : ∀ x, x ∉ (base a).U → Inn a x := fun x hx k hk => hx (by
    show base a x ≠ none; rw [hk, base_a hinj]; simp)
  refine ⟨hc, hT, ?_, ?_, hdel, hharm, hp⟩
  · have : (fun z => (B c (base a) 0 z + B c (base a) 1 z) + B c (base a) 2 z) = fun _ => 1 := by
      refine harm_unique hc hU (fun x hx => ?_) (fun x _ => by simp [lap]) (fun x hx => ?_)
      · rw [lap_add, lap_add, hharm 0 x (hout x hx), hharm 1 x (hout x hx), hharm 2 x (hout x hx)]; ring
      · obtain ⟨i, rfl⟩ := base_ne hx
        rw [hdel, hdel, hdel]; fin_cases i <;> simp
    exact fun x => congrFun this x
  · intro b x
    have := max_principle hc hU (X := fun z => -1 * B c (base a) b z) (m := 0)
      (fun x hx => by rw [lap_mul, hharm b x (hout x hx), mul_zero])
      (fun x hx => by obtain ⟨i, rfl⟩ := base_ne hx; rw [hdel]; split_ifs <;> norm_num) x
    linarith

/-- the side of the point `Q` for the edge `u v` -/
def lin (X : Fin 3 → V → ℝ) (u v : V) (Q : Fin 3 → ℝ) : ℝ := (X 0 u * X 1 v - X 1 u * X 0 v) * Q 2 +
  (X 2 u * X 0 v - X 0 u * X 2 v) * Q 1 + (X 1 u * X 2 v - X 2 u * X 1 v) * Q 0

theorem lin_pt (X : Fin 3 → V → ℝ) (u v w : V) : lin X u v (fun b => X b w) = Ar X u v w := by unfold lin Ar; ring

theorem lin_swap (X : Fin 3 → V → ℝ) (u v : V) (Q : Fin 3 → ℝ) : lin X v u Q = -lin X u v Q := by unfold lin; ring

/-- a linear function on the plane -/
def lf (X : Fin 3 → V → ℝ) (l : Fin 3 → ℝ) (y : V) : ℝ := l 0 * X 0 y + l 1 * X 1 y + l 2 * X 2 y

theorem lf_rel (X : Fin 3 → V → ℝ) (l Q : Fin 3 → ℝ) (u v w : V) : lin X v w Q * lf X l u + lin X w u Q * lf X l v +
    lin X u v Q * lf X l w = Ar X u v w * (l 0 * Q 0 + l 1 * Q 1 + l 2 * Q 2) := by unfold lin lf Ar; ring

theorem sum_edges (g : V → V → ℝ) (hg : ∀ u v, g v u = -g u v) :
    ∑ x, ∑ y, ∑ z, (if S.T x y z then g y x + g x z + g z y else 0) = 0 := by
  have h1 : ∑ x, ∑ y, ∑ z, (if S.T x y z then g y x else 0) = 0 := by
    have h2 : ∀ x y, ∑ z, (if S.T x y z then g y x else 0) = if S.Adj x y then g y x else 0 := by
      intro x y
      by_cases h : S.Adj x y
      · obtain ⟨z, hz⟩ := id h
        rw [if_pos h, sum_eq_single z]
        · rw [if_pos hz]
        · intro w _ hw; rw [if_neg fun h' => hw (S.uniq h' hz)]
        · simp
      · rw [if_neg h]; exact sum_eq_zero fun z _ => if_neg fun h' => h h'.adj
    simp only [h2]
    have h3 : ∑ x, ∑ y, (if S.Adj x y then g y x else 0) = -∑ x, ∑ y, (if S.Adj x y then g y x else 0) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : S.Adj x y
      · rw [if_pos h, if_pos h.symm, hg]
      · rw [if_neg h, if_neg fun h' => h h'.symm, neg_zero]
    linarith
  have hcyc : ∀ x y z, S.T x y z ↔ S.T y z x := fun x y z => ⟨S.cyc, fun h => cyc' h⟩
  have h2 : ∑ x, ∑ y, ∑ z, (if S.T x y z then g z y else 0) = 0 := by
    refine Eq.trans ?_ h1
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [hcyc x y z]
  have h3 : ∑ x, ∑ y, ∑ z, (if S.T x y z then g x z else 0) = 0 := by
    refine Eq.trans ?_ h2
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [hcyc x y z]
  have h4 : ∀ x y z, (if S.T x y z then g y x + g x z + g z y else 0) = (if S.T x y z then g y x else 0) +
      (if S.T x y z then g x z else 0) + (if S.T x y z then g z y else 0) := by
    intro x y z; split_ifs <;> ring
  simp only [h4, sum_add_distrib]; rw [h1, h2, h3]; ring

namespace Draw

variable {c : V → V → ℝ} {X : Fin 3 → V → ℝ} (H : Draw S a c X)
include H

theorem lin_sum (u v w : V) {Q : Fin 3 → ℝ} (hQ : Q 0 + Q 1 + Q 2 = 1) :
    lin X v w Q + lin X w u Q + lin X u v Q = Ar X u v w := by
  have h := lf_rel X (fun _ => 1) Q u v w
  unfold lf at h
  have e : ∀ y, 1 * X 0 y + 1 * X 1 y + 1 * X 2 y = 1 := fun y => by linarith [H.sum y]
  rw [e, e, e, show 1 * Q 0 + 1 * Q 1 + 1 * Q 2 = 1 by linarith] at h; linarith

/-- the outer triangle has area one -/
theorem out_area (i : Fin 3) : Ar X (a i) (a (i + 1)) (a (i + 2)) = 1 := by
  unfold Ar; simp only [H.del]; fin_cases i <;> simp

/-- no point is inside two inner triangles -/
theorem two_tri {x y z u v w : V} (hg : InF S a x y z) (hf : InF S a u v w) (h1 : x ≠ u) (h2 : x ≠ v) (h3 : x ≠ w)
    {Q l : Fin 3 → ℝ} (hQ : Q 0 + Q 1 + Q 2 = 1) (hl : l 0 * Q 0 + l 1 * Q 1 + l 2 * Q 2 = 0)
    (kg : ch (lf X l y) (lf X l x) (lin X y x Q) + ch (lf X l x) (lf X l z) (lin X x z Q) +
      ch (lf X l z) (lf X l y) (lin X z y Q) = 1)
    (kf : ch (lf X l v) (lf X l u) (lin X v u Q) + ch (lf X l u) (lf X l w) (lin X u w Q) +
      ch (lf X l w) (lf X l v) (lin X w v Q) = 1) : False := by
  set g : V → V → ℝ := fun u v => ch (lf X l u) (lf X l v) (lin X u v Q) with hgdef
  have hanti : ∀ u v, g v u = -g u v := fun u v => by
    simp only [hgdef]; rw [lin_swap X u v]; exact ch_anti _ _ _
  have hsum := sum_edges (S := S) g hanti
  let Φ : V × V × V → ℝ := fun t => if S.T t.1 t.2.1 t.2.2 then
    g t.2.1 t.1 + g t.1 t.2.2 + g t.2.2 t.2.1 + (if ∃ i, t.1 = a i ∧ t.2.1 = a (i + 1) ∧ t.2.2 = a (i + 2) then 1 else 0) else 0
  have hΦ : ∑ t, Φ t = 3 := by
    have e1 : ∀ x y z, Φ (x, y, z) = (if S.T x y z then g y x + g x z + g z y else 0) +
        ∑ i, if x = a i then if y = a (i + 1) then if z = a (i + 2) then (1 : ℝ) else 0 else 0 else 0 := by
      intro x y z
      have hinj := a_inj H.hT
      by_cases ho : ∃ i, x = a i ∧ y = a (i + 1) ∧ z = a (i + 2)
      · obtain ⟨i, rfl, rfl, rfl⟩ := id ho
        have hT := outT H.hT i
        simp only [Φ]
        rw [if_pos hT, if_pos hT, if_pos ho, sum_eq_single i]
        · simp
        · intro j _ hj; rw [if_neg fun h => hj (hinj h).symm]
        · simp
      · have e2 : ∑ i, (if x = a i then if y = a (i + 1) then if z = a (i + 2) then (1 : ℝ) else 0 else 0 else 0) = 0 := by
          refine sum_eq_zero fun i _ => ?_
          split_ifs with k1 k2 k3
          · exact absurd ⟨i, k1, k2, k3⟩ ho
          · rfl
          · rfl
          · rfl
        rw [e2]; simp only [Φ]; rw [if_neg ho]; simp
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, e1, sum_add_distrib]
    rw [hsum, zero_add]
    have e3 : ∀ i : Fin 3, ∑ x, ∑ y, ∑ z, (if x = a i then if y = a (i + 1) then if z = a (i + 2) then (1 : ℝ) else 0 else 0 else 0) = 1 := by
      intro i; simp
    have e4 : ∑ x, ∑ y, ∑ z, ∑ i, (if x = a i then if y = a (i + 1) then if z = a (i + 2) then (1 : ℝ) else 0 else 0 else 0) =
        ∑ i : Fin 3, ∑ x, ∑ y, ∑ z, (if x = a i then if y = a (i + 1) then if z = a (i + 2) then (1 : ℝ) else 0 else 0 else 0) := by
      rw [sum_congr rfl fun x _ => (sum_congr rfl fun y _ => sum_comm).trans sum_comm, sum_comm]
    rw [e4]; simp only [e3]; simp
  have htri : ∀ x y z, InF S a x y z → (0 ≤ g y x + g x z + g z y) := by
    intro x y z h
    have e1 := H.lin_sum y x z hQ
    have e2 := lf_rel X l Q y x z
    rw [hl, mul_zero] at e2
    exact (tri (by rw [e1]; exact H.pos x y z h) e2).1
  have hΦ0 : ∀ t, 0 ≤ Φ t := by
    rintro ⟨x, y, z⟩
    simp only [Φ]
    by_cases hT : S.T x y z
    · rw [if_pos hT]
      by_cases ho : ∃ i, x = a i ∧ y = a (i + 1) ∧ z = a (i + 2)
      · rw [if_pos ho]
        obtain ⟨i, rfl, rfl, rfl⟩ := ho
        have e1 := H.lin_sum (a i) (a (i + 1)) (a (i + 2)) hQ
        have e2 := lf_rel X l Q (a i) (a (i + 1)) (a (i + 2))
        rw [hl, mul_zero] at e2
        have := (tri (by rw [e1, H.out_area]; norm_num) e2).2.1
        have h1 := hanti (a i) (a (i + 1)); have h2 := hanti (a (i + 1)) (a (i + 2)); have h3 := hanti (a (i + 2)) (a i)
        change g (a i) (a (i + 1)) + g (a (i + 1)) (a (i + 2)) + g (a (i + 2)) (a i) ≤ 1 at this
        linarith
      · rw [if_neg ho, add_zero]; exact htri x y z ⟨hT, ho⟩
    · rw [if_neg hT]
  have hone : ∀ x y z, InF S a x y z → g y x + g x z + g z y = 1 → Φ (x, y, z) = 1 ∧ Φ (y, z, x) = 1 ∧ Φ (z, x, y) = 1 := by
    intro x y z h h1
    refine ⟨?_, ?_, ?_⟩
    · simp only [Φ]; rw [if_pos h.1, if_neg h.2]; linarith
    · simp only [Φ]; rw [if_pos h.cyc.1, if_neg h.cyc.2]; linarith
    · simp only [Φ]; rw [if_pos h.cyc.cyc.1, if_neg h.cyc.cyc.2]; linarith
  obtain ⟨g1, g2, g3⟩ := hone x y z hg kg
  obtain ⟨f1, f2, f3⟩ := hone u v w hf kf
  have nxy := S.irr hg.1; have nyz := irr₂ hg.1; have nzx := irr₃ hg.1
  have nuv := S.irr hf.1; have nvw := irr₂ hf.1; have nwu := irr₃ hf.1
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ({(x, y, z), (y, z, x), (z, x, y), (u, v, w), (v, w, u), (w, u, v)} :
    Finset (V × V × V))) (f := Φ) fun t _ _ => hΦ0 t
  rw [hΦ, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton, g1, g2, g3, f1, f2, f3] at hle
  · norm_num at hle
  all_goals simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
  · intro h; exact absurd h nvw
  · exact ⟨fun h => absurd h nuv, fun h => absurd h.symm nwu⟩
  · exact ⟨fun _ h => absurd h h2, fun _ h => absurd h h3, fun _ h => absurd h h1⟩
  · exact ⟨fun h => absurd h nyz, fun _ _ h => absurd h h3, fun _ _ h => absurd h h1, fun _ _ h => absurd h h2⟩
  · exact ⟨fun h => absurd h nxy, fun h => absurd h.symm nzx, fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h3⟩

/-- (8.2) -/
theorem embed {u v w x : V} (hf : InF S a u v w) (h1 : x ≠ u) (h2 : x ≠ v) (h3 : x ≠ w) (hC : 0 ≤ Ar X v u x)
    (hA : 0 ≤ Ar X u w x) (hB : 0 ≤ Ar X w v x) : False := by
  have hD := H.pos u v w hf
  have hABC : Ar X u w x + Ar X w v x + Ar X v u x = Ar X v u w := by
    have := H.lin_sum v u w (Q := fun b => X b x) (H.sum x)
    rwa [lin_pt, lin_pt, lin_pt] at this
  -- a point inside, not at `x`
  obtain ⟨s1, s2, s3, p1, p2, p3, hs, hne⟩ : ∃ s1 s2 s3 : ℝ, 0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ s1 + s2 + s3 = 1 ∧
      ¬(s3 * Ar X u w x - s2 * Ar X v u x = 0 ∧ s1 * Ar X v u x - s3 * Ar X w v x = 0 ∧
        s2 * Ar X w v x - s1 * Ar X u w x = 0) := by
    by_cases h : Ar X u w x = Ar X v u x ∧ Ar X v u x = Ar X w v x
    · refine ⟨1 / 2, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, fun ⟨_, h5, _⟩ => ?_⟩
      rw [← h.2] at h5; rw [h.1, ← h.2] at hABC; linarith
    · refine ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, fun ⟨h4, h5, _⟩ => ?_⟩
      exact h ⟨by linarith, by linarith⟩
  let b : Fin 3 → ℝ := fun j => s1 * X j u + s2 * X j v + s3 * X j w
  have hb : b 0 + b 1 + b 2 = 1 := by
    simp only [b]
    have e1 := H.sum u; have e2 := H.sum v; have e3 := H.sum w
    calc _ = s1 * (X 0 u + X 1 u + X 2 u) + s2 * (X 0 v + X 1 v + X 2 v) + s3 * (X 0 w + X 1 w + X 2 w) := by ring
      _ = 1 := by rw [e1, e2, e3]; linarith
  -- the line through `x` and `b`
  let l : Fin 3 → ℝ := fun j => if j = 0 then b 1 * X 2 x - b 2 * X 1 x else if j = 1 then b 2 * X 0 x - b 0 * X 2 x
    else b 0 * X 1 x - b 1 * X 0 x
  have hL : ∀ y, lf X l y = lin X x y b := fun y => by
    simp only [lf, l, lin]; simp; ring
  have hLx : lf X l x = 0 := by rw [hL]; unfold lin; ring
  have hLu : lf X l u = s3 * Ar X u w x - s2 * Ar X v u x := by rw [hL]; simp only [lin, b, Ar]; ring
  have hLv : lf X l v = s1 * Ar X v u x - s3 * Ar X w v x := by rw [hL]; simp only [lin, b, Ar]; ring
  have hLw : lf X l w = s2 * Ar X w v x - s1 * Ar X u w x := by rw [hL]; simp only [lin, b, Ar]; ring
  have hbpos : ∀ j, 0 < b j := by
    intro j
    have e1 := mul_nonneg p1.le (H.nn j u); have e2 := mul_nonneg p2.le (H.nn j v); have e3 := mul_nonneg p3.le (H.nn j w)
    rcases (show 0 ≤ b j by simp only [b]; linarith).lt_or_eq with h | h
    · exact h
    · exfalso
      have h4 : s1 * X j u + s2 * X j v + s3 * X j w = 0 := h.symm
      have z1 := (mul_eq_zero.1 (by linarith : s1 * X j u = 0)).resolve_left p1.ne'
      have z2 := (mul_eq_zero.1 (by linarith : s2 * X j v = 0)).resolve_left p2.ne'
      have z3 := (mul_eq_zero.1 (by linarith : s3 * X j w = 0)).resolve_left p3.ne'
      have : Ar X v u w = 0 := by
        unfold Ar; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at z1 z2 z3 <;> rw [z1, z2, z3] <;> ring
      linarith
  -- a triangle at `x` in the direction of `b`
  obtain ⟨y, z, hg, hy, hz⟩ : ∃ y z, InF S a x y z ∧ lf X l y < 0 ∧ 0 ≤ lf X l z := by
    have hcross : (∃ y, S.Adj x y ∧ lf X l y < 0) → (∃ y, S.Adj x y ∧ 0 ≤ lf X l y) → ∃ y z, S.T x y z ∧ lf X l y < 0 ∧ 0 ≤ lf X l z := by
      rintro ⟨y, ⟨z, hz⟩, hy⟩ ⟨y', ⟨z', hz'⟩, hy'⟩
      by_contra hcon
      push Not at hcon
      exact absurd (S.link x {y | lf X l y < 0} ⟨y, z, hy, hz⟩ (fun p q h hp => hcon p q h hp) y' z' hz') (not_lt.2 hy')
    by_cases hx : Inn a x
    · have hharm : lap c (lf X l) x = 0 := by
        have : lf X l = fun y => (l 0 * X 0 y + l 1 * X 1 y) + l 2 * X 2 y := rfl
        rw [this, lap_add, lap_add, lap_mul, lap_mul, lap_mul, H.harm 0 x hx, H.harm 1 x hx, H.harm 2 x hx]; ring
      obtain ⟨y, hy, hy0⟩ : ∃ y, S.Adj x y ∧ lf X l y ≠ 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨y, ⟨z, hz⟩⟩ : ∃ y, S.Adj x y := by
          by_contra hno
          have := S.conn {t | t = x} ⟨x, rfl⟩ (fun p q r h hp => absurd ⟨q, hp ▸ h.adj⟩ hno) u
          exact h1 (Eq.symm this)
        have hg := InF.of_inn hz (Or.inl hx)
        have hD' := H.pos x y z hg
        have hall : ∀ p, lf X l p = 0 := fun p => by
          have := lf_rel X l (fun j => X j p) y x z
          rw [hcon y hz.adj, hcon z hz.adj₃, hLx] at this
          have h5 : Ar X y x z * lf X l p = 0 := by unfold lf; linarith
          exact (mul_eq_zero.1 h5).resolve_left hD'.ne'
        exact hne ⟨hLu ▸ hall u, hLv ▸ hall v, hLw ▸ hall w⟩
      obtain ⟨y, z, h4, h5, h6⟩ : ∃ y z, S.T x y z ∧ lf X l y < 0 ∧ 0 ≤ lf X l z := by
        rcases lt_or_gt_of_ne hy0 with h | h
        · obtain ⟨z, hz, hz'⟩ := lap_neg H.wt hharm hy (by rw [hLx]; exact h)
          rw [hLx] at hz'
          exact hcross ⟨y, hy, h⟩ ⟨z, hz, hz'.le⟩
        · obtain ⟨z, hz, hz'⟩ := lap_pos H.wt hharm hy (by rw [hLx]; exact h)
          rw [hLx] at hz'
          exact hcross ⟨z, hz, hz'⟩ ⟨y, hy, h.le⟩
      exact ⟨y, z, InF.of_inn h4 (Or.inl hx), h5, h6⟩
    · obtain ⟨i, rfl⟩ := not_inn hx
      have ho := outT H.hT i
      have e1 : lf X l (a (i + 1)) = b (i + 2) := by
        rw [hL]; unfold lin; simp only [H.del]; fin_cases i <;> simp
      have e2 : lf X l (a (i + 2)) = -b (i + 1) := by
        rw [hL]; unfold lin; simp only [H.del]; fin_cases i <;> simp
      obtain ⟨y, z, h4, h5, h6⟩ := hcross ⟨_, ho.adj₃, by rw [e2]; linarith [hbpos (i + 1)]⟩ ⟨_, ho.adj, by rw [e1]; exact (hbpos _).le⟩
      refine ⟨y, z, ⟨h4, fun ⟨j, k1, k2, k3⟩ => ?_⟩, h5, h6⟩
      have := a_inj H.hT k1; subst this
      rw [k2, e1] at h5; linarith [hbpos (i + 2)]
  -- a point between `x` and `b`, close to `x`
  have hDg := H.pos x y z hg
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 0 ≤ (1 - ε) * Ar X z y x + ε * lin X z y b := by
    have h4 : Ar X z y x = Ar X y x z := Ar_cyc X z y x |>.symm
    rw [h4]
    set K := lin X z y b
    have hp : 0 < Ar X y x z + |K| + 1 := by have := abs_nonneg K; linarith
    refine ⟨Ar X y x z / (Ar X y x z + |K| + 1), by positivity, (div_lt_one hp).2 (by have := abs_nonneg K; linarith), ?_⟩
    have h5 : (1 - Ar X y x z / (Ar X y x z + |K| + 1)) * Ar X y x z + Ar X y x z / (Ar X y x z + |K| + 1) * K =
        Ar X y x z * (|K| + 1 + K) / (Ar X y x z + |K| + 1) := by field_simp; ring
    rw [h5]
    have := neg_abs_le K
    exact div_nonneg (mul_nonneg hDg.le (by linarith)) hp.le
  let Q : Fin 3 → ℝ := fun j => (1 - ε) * X j x + ε * b j
  have hQl : ∀ p q, lin X p q Q = (1 - ε) * Ar X p q x + ε * lin X p q b := fun p q => by simp only [lin, Q, Ar]; ring
  have hQ : Q 0 + Q 1 + Q 2 = 1 := by
    simp only [Q]; have := H.sum x
    calc _ = (1 - ε) * (X 0 x + X 1 x + X 2 x) + ε * (b 0 + b 1 + b 2) := by ring
      _ = 1 := by rw [this, hb]; ring
  have hlQ : l 0 * Q 0 + l 1 * Q 1 + l 2 * Q 2 = 0 := by simp only [Q, l]; simp; ring
  refine H.two_tri hg hf h1 h2 h3 hQ hlQ ?_ ?_
  · rw [hLx, ch_up _ hy le_rfl, ch_same _ (Or.inr ⟨le_rfl, hz⟩), ch_down _ hz hy]
    rw [if_pos, if_neg]
    · ring
    · rw [hQl]; exact not_lt.2 e2
    · rw [hQl, show Ar X y x x = 0 by unfold Ar; ring, mul_zero, zero_add, lin_swap X x y, ← hL]
      exact mul_pos e0 (by linarith)
  · have k1 : lin X v u b = s3 * Ar X v u w := by simp only [lin, b, Ar]; ring
    have k2 : lin X u w b = s2 * Ar X v u w := by simp only [lin, b, Ar]; ring
    have k3 : lin X w v b = s1 * Ar X v u w := by simp only [lin, b, Ar]; ring
    have r := lf_rel X l Q v u w
    rw [hlQ, mul_zero] at r
    have r2 := H.lin_sum v u w hQ
    refine (tri (by rw [r2]; exact hD) r).2.2 ?_ ?_ ?_ ?_
    · rw [hQl, k2]; have := mul_nonneg (sub_nonneg.2 e1.le) hA; positivity
    · rw [hQl, k3]; have := mul_nonneg (sub_nonneg.2 e1.le) hB; positivity
    · rw [hQl, k1]; have := mul_nonneg (sub_nonneg.2 e1.le) hC; positivity
    · rintro ⟨q1, q2, q3⟩; exact hne ⟨hLu ▸ q2, hLv ▸ q1, hLw ▸ q3⟩

end Draw

end Sphere

end PolyhedraGrid
