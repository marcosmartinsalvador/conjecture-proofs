import conjectures.dirac_motzkin_explicit.Star

/-! The cubic of a line that is full twice does not depend on the choices, and neighbours have the same one. -/

namespace DME

open Classical

variable {P : Finset V}

lemma Pat.rot (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) : Pat P b c a where
  l := fun i j k hi hj hk e => (p.l k i j hk hi hj (by omega)).rot h
  sa := p.sb
  sb := p.sc
  sc := p.sa
  fc := p.fa
  fa := p.fb
  fb := p.fc
  f := fun i j k hi hj hk e => by obtain ⟨A, T⟩ := p.f k i j hk hi hj (by omega); exact ⟨A, T.rot⟩

lemma R0 : R 0 := by unfold R; omega

lemma Pat.sls (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) (i : ℤ) (hi : R i) :
    sl (a 0) (b i) = sl (a 0) (c (-i)) ∧ sl (b 0) (c i) = sl (b 0) (a (-i)) ∧ sl (c 0) (a i) = sl (c 0) (b (-i)) :=
  ⟨(p.l 0 i (-i) R0 hi (R_neg hi) (by omega)).sl_eq h, ((p.l (-i) 0 i (R_neg hi) R0 hi (by omega)).rot h).sl_eq h,
    (((p.l i (-i) 0 hi (R_neg hi) R0 (by omega)).rot h).rot h).sl_eq h⟩

lemma Pat.swap (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) : Pat P b a c where
  l := fun i j k hi hj hk e => (p.l j i k hj hi hk (by omega)).swap
  sa := fun i j hi hj hne => by
    rw [(p.sls h i hi).1, (p.sls h j hj).1]; exact p.sc _ _ (R_neg hi) (R_neg hj) (by omega)
  sb := fun i j hi hj hne => by
    rw [(p.sls h i hi).2.2, (p.sls h j hj).2.2]; exact p.sb _ _ (R_neg hi) (R_neg hj) (by omega)
  sc := fun i j hi hj hne => by
    rw [(p.sls h i hi).2.1, (p.sls h j hj).2.1]; exact p.sa _ _ (R_neg hi) (R_neg hj) (by omega)
  fc := fun s hs => by obtain ⟨A, T⟩ := p.fc s hs; exact ⟨A, T.swap⟩
  fa := fun s hs => by obtain ⟨A, T⟩ := p.fb s hs; exact ⟨A, T.swap⟩
  fb := fun s hs => by obtain ⟨A, T⟩ := p.fa s hs; exact ⟨A, T.swap⟩
  f := fun i j k hi hj hk e => by obtain ⟨A, T⟩ := p.f j i k hj hi hk (by omega); exact ⟨A, T.swap⟩

lemma Pat.neg {a b c : ℤ → V} (p : Pat P a b c) :
    Pat P (fun i => a (-i)) (fun i => b (-i)) (fun i => c (-i)) where
  l := fun i j k hi hj hk e => p.l _ _ _ (R_neg hi) (R_neg hj) (R_neg hk) (by omega)
  sa := fun i j hi hj hne => p.sa _ _ (R_neg hi) (R_neg hj) (by omega)
  sb := fun i j hi hj hne => p.sb _ _ (R_neg hi) (R_neg hj) (by omega)
  sc := fun i j hi hj hne => p.sc _ _ (R_neg hi) (R_neg hj) (by omega)
  fc := fun s hs => p.fc (-s) (by omega)
  fa := fun s hs => p.fa (-s) (by omega)
  fb := fun s hs => p.fb (-s) (by omega)
  f := fun i j k hi hj hk e => p.f _ _ _ (R_neg hi) (R_neg hj) (R_neg hk) (by omega)

lemma Van.swap {F : V → ℝ} {a b c : ℤ → V} (v : Van F a b c) : Van F b a c :=
  fun i hi => ⟨(v i hi).2.1, (v i hi).1, (v i hi).2.2⟩
lemma Van.neg {F : V → ℝ} {a b c : ℤ → V} (v : Van F a b c) :
    Van F (fun i => a (-i)) (fun i => b (-i)) (fun i => c (-i)) :=
  fun i hi => v (-i) (R_neg hi)

/-- ten points of a patch are known from three -/
lemma Pat.trans (h : Cfg P) {a b c α β γ : ℤ → V} (p : Pat P a b c) {F : V → ℝ} (hF : F ∈ M 3)
    (hl : ∀ i j k, -1 ≤ i → i ≤ 2 → -1 ≤ j → j ≤ 1 → -1 ≤ k → k ≤ 1 → i + j + k = 0 → L3 P (α i) (β j) (γ k))
    (va : ∀ i, -1 ≤ i → i ≤ 2 → F (α i) = 0) (vb : ∀ i, -1 ≤ i → i ≤ 1 → F (β i) = 0)
    (vc : ∀ i, -1 ≤ i → i ≤ 1 → F (γ i) = 0) (a0 : α 0 = a 0) (b0 : β 0 = b 0) (c1 : γ 1 = c 1) :
    Van F a b c := by
  have L : ∀ i j k, -1 ≤ i → i ≤ 2 → -1 ≤ j → j ≤ 1 → -1 ≤ k → k ≤ 1 → i + j + k = 0 →
      L3 P (a i) (b j) (c k) := fun i j k h1 h2 h3 h4 h5 h6 e =>
    p.l i j k ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
  have uc : ∀ i j k, -1 ≤ i → i ≤ 2 → -1 ≤ j → j ≤ 1 → -1 ≤ k → k ≤ 1 → i + j + k = 0 → α i = a i → β j = b j →
      γ k = c k := by
    intro i j k h1 h2 h3 h4 h5 h6 e e1 e2
    have l1 := hl i j k h1 h2 h3 h4 h5 h6 e
    rw [e1, e2] at l1
    exact l1.uniq (L i j k h1 h2 h3 h4 h5 h6 e)
  have ub : ∀ i j k, -1 ≤ i → i ≤ 2 → -1 ≤ j → j ≤ 1 → -1 ≤ k → k ≤ 1 → i + j + k = 0 → α i = a i → γ k = c k →
      β j = b j := by
    intro i j k h1 h2 h3 h4 h5 h6 e e1 e2
    have l1 := (hl i j k h1 h2 h3 h4 h5 h6 e).flip h
    rw [e1, e2] at l1
    exact l1.uniq ((L i j k h1 h2 h3 h4 h5 h6 e).flip h)
  have ua : ∀ i j k, -1 ≤ i → i ≤ 2 → -1 ≤ j → j ≤ 1 → -1 ≤ k → k ≤ 1 → i + j + k = 0 → β j = b j → γ k = c k →
      α i = a i := by
    intro i j k h1 h2 h3 h4 h5 h6 e e1 e2
    have l1 := (hl i j k h1 h2 h3 h4 h5 h6 e).rot h
    rw [e1, e2] at l1
    exact l1.uniq ((L i j k h1 h2 h3 h4 h5 h6 e).rot h)
  have c0 := uc 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a0 b0
  have bm := ub 0 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a0 c1
  have am := ua (-1) 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b0 c1
  have a1 := ua 1 (-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) bm c0
  have b1 := ub (-1) 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) am c0
  have cm := uc 1 0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a1 b0
  have a2 := ua 2 (-1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) bm cm
  apply (p.hex h).spread hF
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have e : α i = a i := by rcases this with rfl | rfl | rfl | rfl <;> assumption
    rw [← e]; exact va i h1 h2
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have e : β i = b i := by rcases this with rfl | rfl | rfl <;> assumption
    rw [← e]; exact vb i h1 h2
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have e : γ i = c i := by rcases this with rfl | rfl | rfl <;> assumption
    rw [← e]; exact vc i h1 h2

lemma sg_eq_compl {A B : Finset V} {x : V} (hx : x ∈ P) (hA : A ⊆ P) (hB : B ⊆ P)
    (e : (∀ p ∈ P, p ≠ x → sg A p = sg B p) ∨ (∀ p ∈ P, p ≠ x → sg A p = - sg B p)) :
    A = B ∨ A = flip B x ∨ A = P \ B ∨ A = P \ flip B x := by
  have hfB := flip_sub hB hx
  have sgs : ∀ C : Finset V, sg A x = sg C x ∨ sg A x = - sg C x := by
    intro C; unfold sg; split_ifs <;> norm_num
  rcases e with e | e
  · rcases sgs B with e1 | e1
    · left; apply ext_sg hA hB
      intro p hp; by_cases hpx : p = x
      · subst hpx; exact e1
      · exact e p hp hpx
    · right; left; apply ext_sg hA hfB
      intro p hp; by_cases hpx : p = x
      · subst hpx; rw [sg_flip_self]; exact e1
      · rw [sg_flip_ne hpx]; exact e p hp hpx
  · rcases sgs B with e1 | e1
    · right; right; right; apply ext_sg hA Finset.sdiff_subset
      intro p hp; rw [sg_sdiff hp]; by_cases hpx : p = x
      · subst hpx; rw [sg_flip_self, neg_neg]; exact e1
      · rw [sg_flip_ne hpx]; exact e p hp hpx
    · right; right; left; apply ext_sg hA Finset.sdiff_subset
      intro p hp; rw [sg_sdiff hp]; by_cases hpx : p = x
      · subst hpx; exact e1
      · exact e p hp hpx

/-- two triangles with the same corner in the same gap have the same walls -/
lemma tri_same (h : Cfg P) {A B : Finset V} {x y z w t : V} {m : ℝ} (S : Tri P A x y z) (T : Tri P B x y w)
    (l : L3 P x y t) (gA : Gap P x A m) (gB : Gap P x B m) : z = w := by
  have hx := S.mem.1
  have hy := S.mem.2.1
  have key : hull P A = hull P B := by
    have nB : y ∉ hull P (flip B x) := (turn h (T.cor h) l.ln l.xz.symm l.yz.symm).2
    have yA : y ∈ hull P A := by rw [S.hull]; simp
    rcases sg_eq_compl hx S.cut.1 T.cut.1 (gap_same h hx gA gB) with e | e | e | e
    · rw [e]
    · rw [e] at yA; exact absurd yA nB
    · rw [e, hull_compl T.cut.1]
    · rw [e, hull_compl (flip_sub T.cut.1 hx)] at yA; exact absurd yA nB
  have : z ∈ hull P A := by rw [S.hull]; simp
  rw [key, T.hull] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e | e
  · exact absurd e S.xz.symm
  · exact absurd e S.yz.symm
  · exact e

lemma Tri.gap (h : Cfg P) {A : Finset V} {x y z : V} (S : Tri P A x y z) :
    ∃ m, Gap P x A m ∧ (sl x y = m ∨ sl x y = nx (Sl P x) m) := by
  obtain ⟨m, hm⟩ := exists_gap h S.cut (S.cor h).hx ⟨y, S.mem.2.1, S.xy.symm⟩
  exact ⟨m, hm, gap_ends h S.mem.1 S.mem.2.1 S.xy.symm hm (S.cor h).side⟩

/-- a corner at a line with three points has only two triangles -/
lemma tri_two (h : Cfg P) {A B C : Finset V} {x y z w v t : V} (S : Tri P A x y z) (T : Tri P B x y w)
    (hzw : z ≠ w) (l : L3 P x y t) (U : Tri P C x y v) : v = z ∨ v = w := by
  obtain ⟨m1, g1, o1⟩ := S.gap h
  obtain ⟨m2, g2, o2⟩ := T.gap h
  obtain ⟨m3, g3, o3⟩ := U.gap h
  have hne : m1 ≠ m2 := by rintro rfl; exact hzw (tri_same h S T l g1 g2)
  have k1 : m3 = m1 → v = z := by rintro rfl; exact tri_same h U S l g3 g1
  have k2 : m3 = m2 → v = w := by rintro rfl; exact tri_same h U T l g3 g2
  rcases o3 with o3 | o3 <;> rcases o1 with o1 | o1 <;> rcases o2 with o2 | o2
  · exact absurd (o1.symm.trans o2) hne
  · exact Or.inl (k1 (o3.symm.trans o1))
  · exact Or.inr (k2 (o3.symm.trans o2))
  · exact absurd (nx_inj g1.1 g2.1 (o1.symm.trans o2)) hne
  · exact absurd (o1.symm.trans o2) hne
  · exact Or.inr (k2 (nx_inj g3.1 g2.1 (o3.symm.trans o2)))
  · exact Or.inl (k1 (nx_inj g3.1 g1.1 (o3.symm.trans o1)))
  · exact absurd (nx_inj g1.1 g2.1 (o1.symm.trans o2)) hne

lemma Pat.van_of_eq (h : Cfg P) {a b c a' b' c' : ℤ → V} (p : Pat P a b c) (p' : Pat P a' b' c') {F : V → ℝ}
    (hF : F ∈ M 3) (v : Van F a b c) (ha : a 0 = a' 0) (hb : b 0 = b' 0) : Van F a' b' c' := by
  have r1 : R 1 := by unfold R; omega
  have rm : R (-1) := by unfold R; omega
  obtain ⟨A, S⟩ := p.fc 1 (Or.inl rfl)
  obtain ⟨B, T⟩ := p.fc (-1) (Or.inr rfl)
  obtain ⟨C, U⟩ := p'.fc 1 (Or.inl rfl)
  rw [← ha, ← hb] at U
  have hne : c 1 ≠ c (-1) := by
    intro e; exact p.sc 1 (-1) r1 rm (by omega) (by rw [e])
  have key : ∀ {a b c : ℤ → V}, Pat P a b c → Van F a b c → a 0 = a' 0 → b 0 = b' 0 → c 1 = c' 1 →
      Van F a' b' c' := by
    intro a b c p v ha hb hc
    refine p'.trans h hF (α := a) (β := b) (γ := c) ?_ ?_ ?_ ?_ ha hb hc
    · intro i j k h1 h2 h3 h4 h5 h6 e
      exact p.l i j k ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    · intro i h1 h2; exact (v i ⟨by omega, by omega⟩).1
    · intro i h1 h2; exact (v i ⟨by omega, by omega⟩).2.1
    · intro i h1 h2; exact (v i ⟨by omega, by omega⟩).2.2
  rcases tri_two h S T hne (p.l 0 0 0 R0 R0 R0 (by omega)) U with e | e
  · exact key p v ha hb e.symm
  · exact key p.neg v.neg ha hb e.symm

/-- **The cubic depends on the line only.** -/
lemma Pat.van_same (h : Cfg P) {a b c a' b' c' : ℤ → V} (p : Pat P a b c) (p' : Pat P a' b' c') {F : V → ℝ}
    (hF : F ∈ M 3) (v : Van F a b c) (e : ln P (a 0) (b 0) = ln P (a' 0) (b' 0)) : Van F a' b' c' := by
  have l := p.l 0 0 0 R0 R0 R0 (by omega)
  have l' := p'.l 0 0 0 R0 R0 R0 (by omega)
  have h1 : a' 0 ∈ ln P (a 0) (b 0) := by rw [e]; exact ln_self_left l'.mem.1
  have h2 : b' 0 ∈ ln P (a 0) (b 0) := by rw [e]; exact ln_self_right l'.mem.2.1
  have hne := l'.xy
  rw [l.ln] at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact p.van_of_eq h p' hF v h1.symm h2.symm
  · exact ((p.rot h).rot h |>.swap h).van_of_eq h p' hF (v.rot.rot.swap) h1.symm h2.symm
  · exact (p.swap h).van_of_eq h p' hF v.swap h1.symm h2.symm
  · exact absurd (h1.trans h2.symm) hne
  · exact (p.rot h).van_of_eq h p' hF v.rot h1.symm h2.symm
  · exact ((p.rot h).rot h).van_of_eq h p' hF v.rot.rot h1.symm h2.symm
  · exact ((p.rot h).swap h).van_of_eq h p' hF v.rot.swap h1.symm h2.symm
  · exact absurd (h1.trans h2.symm) hne

/-- a cubic for every line -/
lemma cub_ex (h : Cfg P) (u : Finset V) : ∃ F ∈ M 3, F ≠ 0 ∧
    ∀ a b c, Pat P a b c → ln P (a 0) (b 0) = u → Van F a b c := by
  by_cases hu : ∃ a b c, Pat P a b c ∧ ln P (a 0) (b 0) = u
  · obtain ⟨a, b, c, p, e⟩ := hu
    obtain ⟨F, hF, F0, v⟩ := (p.hex h).exists_cubic
    exact ⟨F, hF, F0, fun a' b' c' p' e' => p.van_same h p' hF v (e.trans e'.symm)⟩
  · obtain ⟨F, hF, F0, -⟩ := exists_form' (d := 3) ∅ (by rw [fr3]; simp)
    exact ⟨F, hF, F0, fun a' b' c' p' e' => absurd ⟨a', b', c', p', e'⟩ hu⟩

/-- the cubic of a line -/
noncomputable def cub (h : Cfg P) (u : Finset V) : V → ℝ := (cub_ex h u).choose

lemma cub_mem (h : Cfg P) (u : Finset V) : cub h u ∈ M 3 := (cub_ex h u).choose_spec.1
lemma cub_ne (h : Cfg P) (u : Finset V) : cub h u ≠ 0 := (cub_ex h u).choose_spec.2.1
lemma cub_van (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) : Van (cub h (ln P (a 0) (b 0))) a b c :=
  (cub_ex h _).choose_spec.2.2 a b c p rfl

/-- **Neighbours have the same cubic.** -/
theorem cub_adj (h : Cfg P) (hP : 16 ≤ P.card) {A : Finset V} {x y z : V} (T : Tri P A x y z)
    (F1 : Full2 P (ln P x y)) (F2 : Full2 P (ln P x z)) :
    ∃ r : ℝ, cub h (ln P x z) = r • cub h (ln P x y) := by
  obtain ⟨a, b, c, p, a0, b0, S⟩ := F1.pat h hP (T.cor h)
  obtain ⟨a', b', c', p', a0', b0', S'⟩ := F2.pat h hP (T.flp.cor h)
  have w1 : ∀ {z z'}, Tri P A x y z → Tri P A x y z' → z = z' := by
    intro z z' S S'
    have : z ∈ hull P A := by rw [S.hull]; simp
    rw [S'.hull] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact absurd e S.xz.symm
    · exact absurd e S.yz.symm
    · exact e
  have ec : c 1 = z := w1 S T
  have ec' : c' 1 = y := by
    have : c' 1 ∈ hull P A := by rw [S'.hull]; simp
    rw [T.hull] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact absurd e S'.xz.symm
    · exact e
    · exact absurd e S'.yz.symm
  have v1 := cub_van h p
  have v2 := cub_van h p'
  rw [a0, b0] at v1
  rw [a0', b0'] at v2
  have v3 : Van (cub h (ln P x y)) a' b' c' := by
    refine p'.trans h (cub_mem h _) (α := a) (β := fun j => c (j + 1)) (γ := fun k => b (k - 1)) ?_ ?_ ?_ ?_
      (a0.trans a0'.symm) ?_ ?_
    · intro i j k h1 h2 h3 h4 h5 h6 e
      exact (p.l i (k - 1) (j + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)).flip h
    · intro i h1 h2; exact (v1 i ⟨by omega, by omega⟩).1
    · intro i h1 h2; exact (v1 (i + 1) ⟨by omega, by omega⟩).2.2
    · intro i h1 h2; exact (v1 (i - 1) ⟨by omega, by omega⟩).2.1
    · simp only [zero_add]; rw [ec, b0']
    · simp only [sub_self]; rw [ec', b0]
  exact (p'.hex h).uniq (cub_mem h _) (cub_ne h _) (cub_mem h _) v3 v2

end DME
