import conjectures.dirac_motzkin_explicit.Patch
import conjectures.dirac_motzkin_explicit.Types

/-! Five consecutive lines through a point are different; the fifteen points are different. -/

namespace DME

open Classical

variable {P : Finset V}

/-- different gaps at `x` -/
def Nsame (P : Finset V) (x : V) (A B : Finset V) : Prop :=
  (∃ p ∈ P, p ≠ x ∧ sg A p = sg B p) ∧ (∃ p ∈ P, p ≠ x ∧ sg A p = - sg B p)

lemma Nsame.symm {x : V} {A B : Finset V} (h : Nsame P x A B) : Nsame P x B A := by
  obtain ⟨⟨p, h1, h2, h3⟩, ⟨q, h4, h5, h6⟩⟩ := h
  exact ⟨⟨p, h1, h2, h3.symm⟩, ⟨q, h4, h5, by rw [h6]; ring⟩⟩

lemma fourth (hP : 4 ≤ P.card) (x q p : V) : ∃ r ∈ P, r ≠ x ∧ r ≠ q ∧ r ≠ p := by
  by_contra hc
  push Not at hc
  have : P ⊆ {x, q, p} := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : r = x
    · exact Or.inl h1
    by_cases h2 : r = q
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hc r hr h1 h2))
  have := Finset.card_le_card this
  have := Finset.card_le_three (a := x) (b := q) (c := p)
  omega

lemma nsame1 (hP : 4 ≤ P.card) {x p q : V} (hp : p ∈ P) (hpx : p ≠ x) (hpq : p ≠ q) (A : Finset V) :
    Nsame P x A (flip (flip A q) p) := by
  obtain ⟨r, hr, h1, h2, h3⟩ := fourth hP x q p
  refine ⟨⟨r, hr, h1, by rw [sg_flip_ne h3, sg_flip_ne h2]⟩, ⟨p, hp, hpx, ?_⟩⟩
  rw [sg_flip_self, sg_flip_ne hpq]; ring

lemma nsame2 (hP : 4 ≤ P.card) {x p q : V} (hp : p ∈ P) (hpx : p ≠ x) (hpq : p ≠ q) (A : Finset V) :
    Nsame P x A (flip (flip (flip A x) q) p) := by
  obtain ⟨r, hr, h1, h2, h3⟩ := fourth hP x q p
  refine ⟨⟨r, hr, h1, by rw [sg_flip_ne h3, sg_flip_ne h2, sg_flip_ne h1]⟩, ⟨p, hp, hpx, ?_⟩⟩
  rw [sg_flip_self, sg_flip_ne hpq, sg_flip_ne hpx]; ring

lemma gap_ne (h : Cfg P) {x : V} (hx : x ∈ P) {A B : Finset V} {m m' : ℝ} (hA : Gap P x A m)
    (hB : Gap P x B m') (hn : Nsame P x A B) : m ≠ m' := by
  rintro rfl
  obtain ⟨⟨p, h1, h2, h3⟩, ⟨q, h4, h5, h6⟩⟩ := hn
  rcases gap_same h hx hA hB with h7 | h7
  · have := h7 q h4 h5
    have h8 := sg_ne A q
    rw [← this] at h6
    apply h8; linarith
  · have := h7 p h1 h2
    have h8 := sg_ne A p
    rw [← h3] at this
    apply h8; linarith

/-- a face with two corners at `x` -/
structure Edge (P : Finset V) (x : V) (A : Finset V) (y z : V) : Prop where
  cy : Cor P A x y
  cz : Cor P A x z
  ne : sl x y ≠ sl x z

lemma Edge.symm {x : V} {A : Finset V} {y z : V} (e : Edge P x A y z) : Edge P x A z y :=
  ⟨e.cz, e.cy, e.ne.symm⟩

lemma Edge.gap (h : Cfg P) {x : V} {A : Finset V} {y z : V} (e : Edge P x A y z) :
    ∃ m, Gap P x A m ∧ ((sl x y = m ∧ sl x z = nx (Sl P x) m) ∨ (sl x y = nx (Sl P x) m ∧ sl x z = m)) := by
  have hx := hull_sub e.cy.hx
  have hy := hull_sub e.cy.hy
  have hz := hull_sub e.cz.hy
  obtain ⟨m, hm⟩ := exists_gap h e.cy.cut e.cy.hx ⟨y, hy, e.cy.ne.symm⟩
  refine ⟨m, hm, ?_⟩
  have h1 := gap_ends h hx hy e.cy.ne.symm hm e.cy.side
  have h2 := gap_ends h hx hz e.cz.ne.symm hm e.cz.side
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) e.ne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) e.ne

/-- the five lines are `s`, `nx s`, ..., in one of the two directions -/
def Ch (M : Finset ℝ) (r0 r1 r2 r3 r4 : ℝ) : Prop :=
  r0 ∈ M ∧ r1 = nx M r0 ∧ r2 = nx M r1 ∧ r3 = nx M r2 ∧ r4 = nx M r3

lemma Ch.ne {M : Finset ℝ} {r0 r1 r2 r3 r4 : ℝ} (c : Ch M r0 r1 r2 r3 r4) (hK : 5 ≤ M.card) :
    (r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r0 ≠ r4) ∧ (r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r4) ∧ (r2 ≠ r3 ∧ r2 ≠ r4) ∧
      r3 ≠ r4 := by
  obtain ⟨hs, h1, h2, h3, h4⟩ := c
  have k : ∀ i j : ℕ, i < j → j < 5 → (nx M)^[i] r0 ≠ (nx M)^[j] r0 := fun i j hij hj =>
    nx_iter_ne' hs hij (by omega)
  have e1 : r1 = (nx M)^[1] r0 := h1
  have e2 : r2 = (nx M)^[2] r0 := by rw [h2, h1]; rfl
  have e3 : r3 = (nx M)^[3] r0 := by rw [h3, h2, h1]; rfl
  have e4 : r4 = (nx M)^[4] r0 := by rw [h4, h3, h2, h1]; rfl
  rw [e1, e2, e3, e4]
  exact ⟨⟨k 0 1 (by omega) (by omega), k 0 2 (by omega) (by omega), k 0 3 (by omega) (by omega),
    k 0 4 (by omega) (by omega)⟩, ⟨k 1 2 (by omega) (by omega), k 1 3 (by omega) (by omega),
    k 1 4 (by omega) (by omega)⟩, ⟨k 2 3 (by omega) (by omega), k 2 4 (by omega) (by omega)⟩,
    k 3 4 (by omega) (by omega)⟩

lemma Ch.all {M : Finset ℝ} {r0 r1 r2 r3 r4 : ℝ} (c : Ch M r0 r1 r2 r3 r4) (hK : M.card < 5) :
    ∀ m ∈ M, m = r0 ∨ m = r1 ∨ m = r2 ∨ m = r3 ∨ m = r4 := by
  obtain ⟨hs, h1, h2, h3, h4⟩ := c
  have mem : ∀ i, (nx M)^[i] r0 ∈ M := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih => rw [Function.iterate_succ_apply']; exact nx_mem ih
  have hinj : Set.InjOn (fun i => (nx M)^[i] r0) (Finset.range M.card : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (nx_iter_ne' hs h hj)
    · exact h
    · exact absurd hij.symm (nx_iter_ne' hs h hi)
  have himg : (Finset.range M.card).image (fun i => (nx M)^[i] r0) = M := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
      exact mem i
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  intro m hm
  rw [← himg] at hm
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_range] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h1.symm)
  · exact Or.inr (Or.inr (Or.inl (by rw [h2, h1]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h3, h2, h1]; rfl))))

lemma chain (h : Cfg P) {x : V} (hx : x ∈ P) {A0 A1 A2 A3 : Finset V}
    {y0 y1 y2 y3 y4 : V} (e0 : Edge P x A0 y0 y1) (e1 : Edge P x A1 y1 y2) (e2 : Edge P x A2 y2 y3)
    (e3 : Edge P x A3 y3 y4) (n0 : Nsame P x A0 A1) (n1 : Nsame P x A1 A2) (n2 : Nsame P x A2 A3) :
    Ch (Sl P x) (sl x y0) (sl x y1) (sl x y2) (sl x y3) (sl x y4) ∨
    Ch (Sl P x) (sl x y4) (sl x y3) (sl x y2) (sl x y1) (sl x y0) := by
  obtain ⟨m0, g0, o0⟩ := e0.gap h
  obtain ⟨m1, g1, o1⟩ := e1.gap h
  obtain ⟨m2, g2, o2⟩ := e2.gap h
  obtain ⟨m3, g3, o3⟩ := e3.gap h
  have d0 := gap_ne h hx g0 g1 n0
  have d1 := gap_ne h hx g1 g2 n1
  have d2 := gap_ne h hx g2 g3 n2
  have M0 := g0.1
  have M1 := g1.1
  have M2 := g2.1
  have M3 := g3.1
  set N := nx (Sl P x) with hN
  have inj : ∀ {a b}, a ∈ Sl P x → b ∈ Sl P x → N a = N b → a = b := fun ha hb e => nx_inj ha hb e
  rcases o0 with ⟨a0, b0⟩ | ⟨a0, b0⟩
  · left
    have a1 : sl x y1 = m1 ∧ sl x y2 = N m1 := by
      rcases o1 with o | o
      · exact o
      · exact absurd (inj M0 M1 (b0.symm.trans o.1)) d0
    have a2 : sl x y2 = m2 ∧ sl x y3 = N m2 := by
      rcases o2 with o | o
      · exact o
      · exact absurd (inj M1 M2 (a1.2.symm.trans o.1)) d1
    have a3 : sl x y3 = m3 ∧ sl x y4 = N m3 := by
      rcases o3 with o | o
      · exact o
      · exact absurd (inj M2 M3 (a2.2.symm.trans o.1)) d2
    exact ⟨by rw [a0]; exact M0, by rw [b0, a0], by rw [a1.2, a1.1], by rw [a2.2, a2.1], by rw [a3.2, a3.1]⟩
  · right
    have a1 : sl x y1 = N m1 ∧ sl x y2 = m1 := by
      rcases o1 with o | o
      · exact absurd (b0.symm.trans o.1) d0
      · exact o
    have a2 : sl x y2 = N m2 ∧ sl x y3 = m2 := by
      rcases o2 with o | o
      · exact absurd (a1.2.symm.trans o.1) d1
      · exact o
    have a3 : sl x y3 = N m3 ∧ sl x y4 = m3 := by
      rcases o3 with o | o
      · exact absurd (a2.2.symm.trans o.1) d2
      · exact o
    exact ⟨by rw [a3.2]; exact M3, by rw [a3.1, a3.2], by rw [a2.1, a2.2], by rw [a1.1, a1.2], by rw [a0, b0]⟩

/-- **Five consecutive lines through `x`.** -/
lemma five (h : Cfg P) (hP : 16 ≤ P.card) {x : V} (hx : x ∈ P) {A0 A1 A2 A3 : Finset V}
    {y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : V} (e0 : Edge P x A0 y0 y1) (e1 : Edge P x A1 y1 y2)
    (e2 : Edge P x A2 y2 y3)
    (e3 : Edge P x A3 y3 y4) (n0 : Nsame P x A0 A1) (n1 : Nsame P x A1 A2) (n2 : Nsame P x A2 A3)
    (l0 : L3 P x y0 z0) (l1 : L3 P x y1 z1) (l2 : L3 P x y2 z2) (l3 : L3 P x y3 z3) (l4 : L3 P x y4 z4) :
    (sl x y0 ≠ sl x y1 ∧ sl x y0 ≠ sl x y2 ∧ sl x y0 ≠ sl x y3 ∧ sl x y0 ≠ sl x y4) ∧
    (sl x y1 ≠ sl x y2 ∧ sl x y1 ≠ sl x y3 ∧ sl x y1 ≠ sl x y4) ∧
    (sl x y2 ≠ sl x y3 ∧ sl x y2 ≠ sl x y4) ∧ sl x y3 ≠ sl x y4 := by
  have hc := chain h hx e0 e1 e2 e3 n0 n1 n2
  have hK : 5 ≤ (Sl P x).card := by
    by_contra hK
    push Not at hK
    have key : ∀ m ∈ Sl P x, m = sl x y0 ∨ m = sl x y1 ∨ m = sl x y2 ∨ m = sl x y3 ∨ m = sl x y4 := by
      intro m hm
      rcases hc with c | c <;> have := c.all hK m hm <;> tauto
    have hsub : P ⊆ ln P x y0 ∪ ln P x y1 ∪ ln P x y2 ∪ ln P x y3 ∪ ln P x y4 := by
      intro p hp
      by_cases hpx : p = x
      · subst hpx
        simp only [Finset.mem_union]
        exact Or.inr (ln_self_left hp)
      have aux : ∀ {y z}, L3 P x y z → sl x p = sl x y → p ∈ ln P x y := by
        intro y z l e
        exact mem_ln.mpr ⟨hp, (h.sl_eq_iff hx l.mem.2.1 hp l.xy.symm hpx).mp e⟩
      simp only [Finset.mem_union]
      rcases key (sl x p) (mem_Sl hp hpx) with e | e | e | e | e
      · exact Or.inl (Or.inl (Or.inl (Or.inl (aux l0 e))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (aux l1 e))))
      · exact Or.inl (Or.inl (Or.inr (aux l2 e)))
      · exact Or.inl (Or.inr (aux l3 e))
      · exact Or.inr (aux l4 e)
    have c1 := Finset.card_le_card hsub
    have u1 := Finset.card_union_le (ln P x y0 ∪ ln P x y1 ∪ ln P x y2 ∪ ln P x y3) (ln P x y4)
    have u2 := Finset.card_union_le (ln P x y0 ∪ ln P x y1 ∪ ln P x y2) (ln P x y3)
    have u3 := Finset.card_union_le (ln P x y0 ∪ ln P x y1) (ln P x y2)
    have u4 := Finset.card_union_le (ln P x y0) (ln P x y1)
    rw [l0.card] at u4
    rw [l1.card] at u4
    rw [l2.card] at u3
    rw [l3.card] at u2
    rw [l4.card] at u1
    omega
  rcases hc with c | c
  · exact c.ne hK
  · obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := c.ne hK
    exact ⟨⟨h10.symm, h9.symm, h7.symm, h4.symm⟩, ⟨h8.symm, h6.symm, h3.symm⟩, ⟨h5.symm, h2.symm⟩, h1.symm⟩

lemma Tri.edge (h : Cfg P) {A : Finset V} {x y z : V} (T : Tri P A x y z) : Edge P x A y z := by
  refine ⟨T.cor h, T.rot.rot.swap.cor h, ?_⟩
  intro e
  exact T.nc h ((h.sl_eq_iff T.mem.1 T.mem.2.1 T.mem.2.2 T.xy.symm T.xz.symm).mp e.symm)

/-- the nineteen lines -/
structure Pat (P : Finset V) (a b c : ℤ → V) : Prop where
  l : ∀ i j k, R i → R j → R k → i + j + k = 0 → L3 P (a i) (b j) (c k)
  sa : ∀ i j, R i → R j → i ≠ j → sl (b 0) (a i) ≠ sl (b 0) (a j)
  sb : ∀ i j, R i → R j → i ≠ j → sl (c 0) (b i) ≠ sl (c 0) (b j)
  sc : ∀ i j, R i → R j → i ≠ j → sl (a 0) (c i) ≠ sl (a 0) (c j)
  fc : ∀ s, s = 1 ∨ s = -1 → ∃ A, Tri P A (a 0) (b 0) (c s)
  fa : ∀ s, s = 1 ∨ s = -1 → ∃ A, Tri P A (b 0) (c 0) (a s)
  fb : ∀ s, s = 1 ∨ s = -1 → ∃ A, Tri P A (c 0) (a 0) (b s)
  f : ∀ i j k, R i → R j → R k → (i + j + k = 1 ∧ -1 ≤ i ∧ -1 ≤ j ∧ -1 ≤ k) ∨
    (i + j + k = -1 ∧ i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1) → ∃ A, Tri P A (a i) (b j) (c k)

lemma L3.sl_eq (h : Cfg P) {x y z : V} (l : L3 P x y z) : sl x y = sl x z :=
  ((h.sl_eq_iff l.mem.1 l.mem.2.1 l.mem.2.2.1 l.xy.symm l.xz.symm).mpr l.mem.2.2.2).symm

lemma Pat.hex (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) : Hex a b c := by
  have r0 : R 0 := by unfold R; omega
  have mem : ∀ i, R i → a i ∈ P ∧ b i ∈ P ∧ c i ∈ P := by
    intro i hi
    have h1 := p.l i (-i) 0 hi (R_neg hi) r0 (by omega)
    have h2 := p.l (-i) i 0 (R_neg hi) hi r0 (by omega)
    have h3 := p.l (-i) 0 i (R_neg hi) r0 hi (by omega)
    exact ⟨h1.mem.1, h2.mem.2.1, h3.mem.2.2.1⟩
  have na : ∀ i j, R i → R j → i ≠ j → a i ≠ a j := fun i j hi hj hne e => p.sa i j hi hj hne (by rw [e])
  have nb : ∀ i j, R i → R j → i ≠ j → b i ≠ b j := fun i j hi hj hne e => p.sb i j hi hj hne (by rw [e])
  have nc : ∀ i j, R i → R j → i ≠ j → c i ≠ c j := fun i j hi hj hne e => p.sc i j hi hj hne (by rw [e])
  have nab : ∀ i j, R i → R j → a i ≠ b j := by
    intro i j hi hj e
    by_cases hij : i = -j
    · exact (p.l i j 0 hi hj r0 (by omega)).xy e
    · -- seen from c 0
      have h1 := (((p.l i (-i) 0 hi (R_neg hi) r0 (by omega)).rot h).rot h).sl_eq h
      exact p.sb (-i) j (R_neg hi) hj (by omega) (by rw [← h1, e])
  have nbc : ∀ i j, R i → R j → b i ≠ c j := by
    intro i j hi hj e
    by_cases hij : i = -j
    · exact (p.l 0 i j r0 hi hj (by omega)).yz e
    · have h1 := (p.l 0 i (-i) r0 hi (R_neg hi) (by omega)).sl_eq h
      exact p.sc (-i) j (R_neg hi) hj (by omega) (by rw [← h1, e])
  have nca : ∀ i j, R i → R j → c i ≠ a j := by
    intro i j hi hj e
    by_cases hij : i = -j
    · exact (p.l j 0 i hj r0 hi (by omega)).xz e.symm
    · have h1 := ((p.l (-i) 0 i (R_neg hi) r0 hi (by omega)).rot h).sl_eq h
      exact p.sa (-i) j (R_neg hi) hj (by omega) (by rw [← h1, e])
  have off : ∀ i j k q, R i → R j → R k → i + j + k = 0 → q ∈ P → q ≠ a i → q ≠ b j → q ≠ c k →
      D (a i) (b j) q ≠ 0 := by
    intro i j k q hi hj hk e hq h1 h2 h3 h0
    have : q ∈ ln P (a i) (b j) := mem_ln.mpr ⟨hq, h0⟩
    rw [(p.l i j k hi hj hk e).ln] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  exact
  { aa := fun i j hi hj hne => h.cr_ne (mem i hi).1 (mem j hj).1 (na i j hi hj hne)
    bb := fun i j hi hj hne => h.cr_ne (mem i hi).2.1 (mem j hj).2.1 (nb i j hi hj hne)
    cc := fun i j hi hj hne => h.cr_ne (mem i hi).2.2 (mem j hj).2.2 (nc i j hi hj hne)
    ab := fun i j hi hj => h.cr_ne (mem i hi).1 (mem j hj).2.1 (nab i j hi hj)
    bc := fun i j hi hj => h.cr_ne (mem i hi).2.1 (mem j hj).2.2 (nbc i j hi hj)
    ca := fun i j hi hj => h.cr_ne (mem i hi).2.2 (mem j hj).1 (nca i j hi hj)
    col := fun i j k hi hj hk e => (p.l i j k hi hj hk e).mem.2.2.2
    oa := fun i j k l hi hj hk hl e hne => off i j k _ hi hj hk e (mem l hl).1 (na _ _ hl hi hne)
      (nab _ _ hl hj) (nca _ _ hk hl).symm
    ob := fun i j k l hi hj hk hl e hne => off i j k _ hi hj hk e (mem l hl).2.1 (nab _ _ hi hl).symm
      (nb _ _ hl hj hne) (nbc _ _ hl hk)
    oc := fun i j k l hi hj hk hl e hne => off i j k _ hi hj hk e (mem l hl).2.2 (nca _ _ hl hi)
      (nbc _ _ hj hl).symm (nc _ _ hl hk hne) }

/-- a function with five given values -/
def v5 (m2 m1 z p1 p2 : V) : ℤ → V := fun i =>
  if i = -2 then m2 else if i = -1 then m1 else if i = 0 then z else if i = 1 then p1 else p2

lemma R_cases {p : ℤ → Prop} (h1 : p (-2)) (h2 : p (-1)) (h3 : p 0) (h4 : p 1) (h5 : p 2) :
    ∀ i, R i → p i := by
  intro i hi
  unfold R at hi
  have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

end DME
