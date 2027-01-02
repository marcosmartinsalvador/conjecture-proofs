import conjectures.boolean_dimension_planar.Cover

/-!
PROOF.md, C7: numbers for the corners in the walk round the tree.
A *contact* is an edge `t → a` from a set `B` of vertices to a vertex outside; `B` is closed backwards.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {rk : V → V → ℕ} {root : V} {T : SData V}

/-- the last vertex seen before the corner at `t` after the edge to `a` -/
noncomputable def kq (T : SData V) (rk : V → V → ℕ) (t a : V) : ℕ :=
  (Finset.univ.filter fun b => b = t ∨ (An T t b ∧ rk t (T.ch t b) < rk t a)).sup T.pre

/-- the last vertex of the subtree -/
noncomputable def kl (T : SData V) (t : V) : ℕ := (Finset.univ.filter fun b => AE T t b).sup T.pre

theorem kq_mem (rk : V → V → ℕ) (t a : V) : ∃ w, (w = t ∨ (An T t w ∧ rk t (T.ch t w) < rk t a)) ∧
    kq T rk t a = T.pre w := by
  have hne : (Finset.univ.filter fun b => b = t ∨ (An T t b ∧ rk t (T.ch t b) < rk t a)).Nonempty :=
    ⟨t, by simp⟩
  obtain ⟨w, h1, h2⟩ := Finset.exists_mem_eq_sup _ hne T.pre
  exact ⟨w, (Finset.mem_filter.1 h1).2, h2⟩

theorem le_kq {t a b : V} (h : b = t ∨ (An T t b ∧ rk t (T.ch t b) < rk t a)) : T.pre b ≤ kq T rk t a :=
  Finset.le_sup (f := T.pre) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem kl_mem (S : STree0 E rk root T) (t : V) : ∃ w, AE T t w ∧ kl T t = T.pre w := by
  have hne : (Finset.univ.filter fun b => AE T t b).Nonempty :=
    ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, S.le t⟩⟩
  obtain ⟨w, h1, h2⟩ := Finset.exists_mem_eq_sup _ hne T.pre
  exact ⟨w, (Finset.mem_filter.1 h1).2, h2⟩

theorem le_kl {t b : V} (h : AE T t b) : T.pre b ≤ kl T t :=
  Finset.le_sup (f := T.pre) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem kq_bd (S : STree0 E rk root T) (t a : V) : T.pre t ≤ kq T rk t a ∧ kq T rk t a ≤ T.lst t := by
  refine ⟨le_kq (Or.inl rfl), ?_⟩
  obtain ⟨w, h, e⟩ := kq_mem (T := T) rk t a
  rw [e]
  rcases h with rfl | h
  · exact S.le w
  · exact h.1.2

/-- `b` is seen after the corner -/
theorem kq_iff (S : STree0 E rk root T) (t a b : V) :
    kq T rk t a < T.pre b ↔ T.lst t < T.pre b ∨ (An T t b ∧ rk t a ≤ rk t (T.ch t b)) := by
  obtain ⟨w, h, e⟩ := kq_mem (T := T) rk t a
  have l := kq_bd S t a
  constructor
  · intro h1
    by_contra q
    push Not at q
    have b1 : An T t b := ⟨by omega, q.1⟩
    have := le_kq (T := T) (rk := rk) (a := a) (Or.inr ⟨b1, q.2 b1⟩)
    omega
  · rintro (h1 | ⟨h1, h2⟩)
    · omega
    · by_contra q
      rw [e] at q
      rcases h with rfl | ⟨h3, h4⟩
      · have := h1.1; omega
      · have := S.mono t b w h1.1 (by omega) h3.2; omega

/-- numbers -/
structure Nb (E : V → V → Prop) (rk : V → V → ℕ) (T : SData V) (M L : ℤ) : Prop where
  rk : ∀ t a, E t a → 0 < (rk t a : ℤ) ∧ (rk t a : ℤ) < M
  pre : ∀ t, (T.pre t : ℤ) < L

noncomputable def key (T : SData V) (rk : V → V → ℕ) (M L : ℤ) (t a : V) : ℤ :=
  (kq T rk t a : ℤ) * (2 * M * (L + 1)) + ((L - T.pre t) * (2 * M) + rk t a)

noncomputable def fkey (T : SData V) (M L : ℤ) (b : V) : ℤ := (T.pre b : ℤ) * (2 * M * (L + 1))

/-- the right end of the subtree -/
noncomputable def rkey (T : SData V) (rk : V → V → ℕ) (M L : ℤ) (t a : V) : ℤ :=
  (kl T t : ℤ) * (2 * M * (L + 1)) + ((L - T.pre t) * (2 * M) + (2 * M - rk t a))

/-- the left end of the subtree -/
noncomputable def lkey' (T : SData V) (rk : V → V → ℕ) (M L : ℤ) (t a : V) : ℤ :=
  (T.pre t : ℤ) * (2 * M * (L + 1)) - rk t a

theorem blk {H x x' y y' : ℤ} (h : x < x') (hy : y < H) (hy' : 0 ≤ y') (hH : 0 ≤ H) :
    x * H + y < x' * H + y' := by
  have := mul_le_mul_of_nonneg_right (show x + 1 ≤ x' by omega) hH
  linarith [add_mul x 1 H]

variable {M L : ℤ}

/-- the small part of a number -/
theorem Nb.small (N : Nb E rk T M L) {t a : V} (h : E t a) (t' : V) :
    0 < M ∧ 0 ≤ 2 * M * (L + 1) ∧ 2 * M ≤ (L - T.pre t') * (2 * M) ∧
      (L - T.pre t') * (2 * M) + 2 * M ≤ 2 * M * (L + 1) := by
  have h1 := N.rk t a h
  have h2 := N.pre t'
  have h0 : 0 < M := by omega
  have h3 : (0 : ℤ) ≤ T.pre t' := Int.natCast_nonneg _
  refine ⟨h0, by nlinarith, by nlinarith, by nlinarith⟩

/-- the contacts -/
def Con (E : V → V → Prop) (B : V → Prop) (t a : V) : Prop := E t a ∧ B t ∧ ¬ B a

theorem closed_up {B : V → Prop} (hB : ∀ u v, E u v → B v → B u) {a b : V} (r : Reach E a b) (hb : B b) :
    B a := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head h _ ih => exact hB _ _ h ih

theorem rk_con (S : STree0 E rk root T) {B : V → Prop} (hB : ∀ u v, E u v → B v → B u) {t a b : V}
    (h : Con E B t a) (hb : B b) (hab : An T t b) : rk t a ≠ rk t (T.ch t b) := by
  intro e
  obtain ⟨h1, h2, h3, h4⟩ := S.child _ _ hab.1 hab.2
  have := S.rkinj _ _ _ h.1 h1 e
  rw [← this] at h3 h4
  exact h.2.2 (closed_up hB (S.reach _ _ h3 h4) hb)

theorem key_lt (S : STree0 E rk root T) (N : Nb E rk T M L) {t a t' a' : V} (h : E t a) (h' : E t' a')
    (hc : Cle T rk t' a' t a) (hne : ¬ (t' = t ∧ a' = a)) : key T rk M L t' a' < key T rk M L t a := by
  have n := N.small h t
  have n' := N.small h t'
  have r := N.rk _ _ h
  have r' := N.rk _ _ h'
  have q := kq_bd S t a
  have q' := kq_bd S t' a'
  have gap : T.pre t < T.pre t' → (L - T.pre t') * (2 * M) + 2 * M ≤ (L - T.pre t) * (2 * M) := by
    intro g
    have : (T.pre t : ℤ) + 1 ≤ T.pre t' := by omega
    nlinarith
  unfold key
  have far : kq T rk t' a' < kq T rk t a → (kq T rk t' a' : ℤ) * (2 * M * (L + 1)) +
      ((L - T.pre t') * (2 * M) + rk t' a') < (kq T rk t a : ℤ) * (2 * M * (L + 1)) +
      ((L - T.pre t) * (2 * M) + rk t a) := fun g => blk (by exact_mod_cast g) (by omega) (by omega) n.2.1
  rcases hc with c | c | ⟨c1, c2⟩ | ⟨rfl, c⟩
  · exact far (by omega)
  · exact far (lt_of_lt_of_le ((kq_iff S t' a' t).2 (Or.inr ⟨c.1, c.2.le⟩)) q.1)
  · obtain ⟨w, hw, e⟩ := kq_mem (T := T) rk t' a'
    have aw : AE T t' w := by
      rcases hw with rfl | hw
      · exact ⟨le_rfl, S.le w⟩
      · exact ⟨hw.1.1.le, hw.1.2⟩
    have l := S.lam _ _ c1.1.le c1.2
    have aw' : An T t w := ⟨by have := aw.1; have := c1.1; omega, by have := aw.2; omega⟩
    have := le_kq (T := T) (rk := rk) (a := a) (Or.inr ⟨aw', by
      rw [← S.ch_eq c1.1 aw.1 aw.2 aw'.2]; exact c2⟩)
    rw [← e] at this
    rcases Nat.lt_or_ge (kq T rk t' a') (kq T rk t a) with g | g
    · exact far g
    · have : kq T rk t' a' = kq T rk t a := by omega
      have g2 := gap c1.1
      rw [this]; omega
  · have c' : rk t a' < rk t a := lt_of_le_of_ne c fun e => hne ⟨rfl, S.rkinj _ _ _ h' h e⟩
    obtain ⟨w, hw, e⟩ := kq_mem (T := T) rk t a'
    have := le_kq (T := T) (rk := rk) (a := a) (hw.imp_right fun z => ⟨z.1, by have := z.2; omega⟩)
    rw [← e] at this
    rcases Nat.lt_or_ge (kq T rk t a') (kq T rk t a) with g | g
    · exact far g
    · have : kq T rk t a' = kq T rk t a := by omega
      rw [this]; omega

theorem Cle_total (S : STree0 E rk root T) {B : V → Prop} (hB : ∀ u v, E u v → B v → B u)
    {t a t' a' : V} (h : Con E B t a) (h' : Con E B t' a') :
    Cle T rk t' a' t a ∨ Cle T rk t a t' a' := by
  have l1 := S.lam t t'
  have l2 := S.lam t' t
  unfold Cle
  by_cases c1 : T.lst t' < T.pre t
  · exact Or.inl (Or.inl c1)
  by_cases c2 : T.lst t < T.pre t'
  · exact Or.inr (Or.inl c2)
  rcases lt_trichotomy (T.pre t) (T.pre t') with c | c | c
  · have a1 : An T t t' := ⟨c, by omega⟩
    rcases lt_or_gt_of_ne (rk_con S hB h h'.2.1 a1) with r | r
    · exact Or.inr (Or.inr (Or.inl ⟨a1, r⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨a1, r⟩)))
  · have := S.inj _ _ c
    subst this
    rcases Nat.le_total (rk t a') (rk t a) with r | r
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, r⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r⟩)))
  · have a1 : An T t' t := ⟨c, by omega⟩
    rcases lt_or_gt_of_ne (rk_con S hB h' h.2.1 a1) with r | r
    · exact Or.inl (Or.inr (Or.inl ⟨a1, r⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, r⟩)))

theorem key_iff (S : STree0 E rk root T) (N : Nb E rk T M L) {B : V → Prop}
    (hB : ∀ u v, E u v → B v → B u) {t a t' a' : V} (h : Con E B t a) (h' : Con E B t' a') :
    Cle T rk t' a' t a ↔ key T rk M L t' a' ≤ key T rk M L t a := by
  by_cases e : t' = t ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := e
    exact iff_of_true (Or.inr (Or.inr (Or.inr ⟨rfl, le_rfl⟩))) le_rfl
  constructor
  · intro hc; exact (key_lt S N h.1 h'.1 hc e).le
  · intro hk
    by_contra hc
    have := key_lt S N h'.1 h.1 ((Cle_total S hB h h').resolve_left hc) (fun q => e ⟨q.1.symm, q.2.symm⟩)
    omega

theorem key_inj (S : STree0 E rk root T) (N : Nb E rk T M L) {B : V → Prop}
    (hB : ∀ u v, E u v → B v → B u) {t a t' a' : V} (h : Con E B t a) (h' : Con E B t' a')
    (e : key T rk M L t' a' = key T rk M L t a) : t' = t ∧ a' = a := by
  by_contra q
  rcases Cle_total S hB h h' with c | c
  · have := key_lt S N h.1 h'.1 c q; omega
  · have := key_lt S N h'.1 h.1 c (fun q' => q ⟨q'.1.symm, q'.2.symm⟩); omega

/-- the corner lies before the first corner of `b` -/
theorem key_fkey (S : STree0 E rk root T) (N : Nb E rk T M L) {t a : V} (h : E t a) (b : V) :
    (key T rk M L t a < fkey T M L b ↔ kq T rk t a < T.pre b) ∧ key T rk M L t a ≠ fkey T M L b := by
  have n := N.small h t
  have r := N.rk _ _ h
  unfold key fkey
  have g1 : kq T rk t a < T.pre b → (kq T rk t a : ℤ) * (2 * M * (L + 1)) +
      ((L - T.pre t) * (2 * M) + rk t a) < (T.pre b : ℤ) * (2 * M * (L + 1)) + 0 := fun g =>
    blk (by exact_mod_cast g) (by omega) le_rfl n.2.1
  have g2 : ¬ kq T rk t a < T.pre b → (T.pre b : ℤ) * (2 * M * (L + 1)) < (kq T rk t a : ℤ) * (2 * M * (L + 1)) +
      ((L - T.pre t) * (2 * M) + rk t a) := by
    intro g
    have : (T.pre b : ℤ) ≤ kq T rk t a := by omega
    have := mul_le_mul_of_nonneg_right this n.2.1
    omega
  by_cases g : kq T rk t a < T.pre b
  · have := g1 g; exact ⟨iff_of_true (by omega) g, by omega⟩
  · have := g2 g; exact ⟨iff_of_false (by omega) g, by omega⟩

/-- the right arm of a contact: the vertices below `t` after the corner -/
theorem right_arm (S : STree0 E rk root T) (N : Nb E rk T M L) {t a : V} (h : E t a) (b : V) :
    (key T rk M L t a < fkey T M L b ∧ fkey T M L b < rkey T rk M L t a ↔
      An T t b ∧ rk t a ≤ rk t (T.ch t b)) ∧ fkey T M L b ≠ rkey T rk M L t a := by
  have n := N.small h t
  have r := N.rk _ _ h
  rw [(key_fkey S N h b).1, kq_iff S]
  obtain ⟨w, w1, w2⟩ := kl_mem S t
  have key' : (fkey T M L b < rkey T rk M L t a ↔ T.pre b ≤ kl T t) ∧ fkey T M L b ≠ rkey T rk M L t a := by
    unfold fkey rkey
    by_cases g : T.pre b ≤ kl T t
    · have : (T.pre b : ℤ) ≤ kl T t := by omega
      have := mul_le_mul_of_nonneg_right this n.2.1
      exact ⟨iff_of_true (by omega) g, by omega⟩
    · have := blk (x := kl T t) (x' := T.pre b) (y := (L - T.pre t) * (2 * M) + (2 * M - rk t a)) (y' := 0)
        (by omega) (by omega) le_rfl n.2.1
      exact ⟨iff_of_false (by omega) g, by omega⟩
  refine ⟨?_, key'.2⟩
  rw [key'.1]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · have := w1.2; omega
    · exact h1
  · intro h1; exact ⟨Or.inr h1, le_kl ⟨h1.1.1.le, h1.1.2⟩⟩

/-- the left arm of a contact: `t` and the vertices below `t` before the corner -/
theorem left_arm (S : STree0 E rk root T) (N : Nb E rk T M L) {t a : V} (h : E t a) (b : V) :
    (lkey' T rk M L t a < fkey T M L b ∧ fkey T M L b < key T rk M L t a ↔
      AE T t b ∧ ¬ (An T t b ∧ rk t a ≤ rk t (T.ch t b))) ∧ fkey T M L b ≠ lkey' T rk M L t a := by
  have n := N.small h t
  have r := N.rk _ _ h
  have e1 := key_fkey S N h b
  have e2 := kq_iff S t a b
  have key' : (lkey' T rk M L t a < fkey T M L b ↔ T.pre t ≤ T.pre b) ∧ fkey T M L b ≠ lkey' T rk M L t a := by
    unfold fkey lkey'
    by_cases g : T.pre t ≤ T.pre b
    · have : (T.pre t : ℤ) ≤ T.pre b := by omega
      have := mul_le_mul_of_nonneg_right this n.2.1
      exact ⟨iff_of_true (by omega) g, by omega⟩
    · have := blk (x := T.pre b) (x' := T.pre t) (y := rk t a) (y' := 0)
        (H := 2 * M * (L + 1)) (by omega) (by omega) le_rfl n.2.1
      exact ⟨iff_of_false (by omega) g, by omega⟩
  refine ⟨?_, key'.2⟩
  have e3 : fkey T M L b < key T rk M L t a ↔ ¬ (T.lst t < T.pre b ∨ (An T t b ∧ rk t a ≤ rk t (T.ch t b))) := by
    rw [← e2, ← e1.1]; have := e1.2; omega
  rw [key'.1, e3]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    exact ⟨⟨h1, h2.1⟩, fun q => by have := h2.2 q.1; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, ?_⟩
    rintro (q | q)
    · have := h1.2; omega
    · exact h2 q

/-- right arms are nested or disjoint -/
theorem right_lam (S : STree0 E rk root T) (N : Nb E rk T M L) {B : V → Prop}
    (hB : ∀ u v, E u v → B v → B u) {t a t' a' : V} (h : Con E B t a) (h' : Con E B t' a') :
    key T rk M L t a < rkey T rk M L t a ∧ (key T rk M L t a < key T rk M L t' a' →
      rkey T rk M L t a < key T rk M L t' a' ∨ rkey T rk M L t' a' < rkey T rk M L t a) := by
  have n := N.small h.1 t
  have n' := N.small h.1 t'
  have r := N.rk _ _ h.1
  have r' := N.rk _ _ h'.1
  have q := kq_bd S t a
  have q' := kq_bd S t' a'
  have gap : ∀ {u v : V}, T.pre u < T.pre v → (L - T.pre v) * (2 * M) + 2 * M ≤ (L - T.pre u) * (2 * M) := by
    intro u v g
    have : (T.pre u : ℤ) + 1 ≤ T.pre v := by omega
    nlinarith
  obtain ⟨w, w1, w2⟩ := kl_mem S t
  obtain ⟨w', w1', w2'⟩ := kl_mem S t'
  constructor
  · obtain ⟨z, z1, z2⟩ := kq_mem (T := T) rk t a
    have : kq T rk t a ≤ kl T t := by
      rw [z2]; apply le_kl
      rcases z1 with rfl | z1
      · exact ⟨le_rfl, S.le z⟩
      · exact ⟨z1.1.1.le, z1.1.2⟩
    have : (kq T rk t a : ℤ) ≤ kl T t := by omega
    have := mul_le_mul_of_nonneg_right this n.2.1
    unfold key rkey; omega
  intro hk
  have hc := (key_iff S N hB h' h).2 hk.le
  have hne : ¬ (t = t' ∧ a = a') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hk
  unfold key rkey
  rcases hc with c | c | ⟨c1, c2⟩ | ⟨rfl, c⟩
  · left; exact blk (by have := w1.2; omega) (by omega) (by omega) n.2.1
  · right
    have l := S.lam _ _ c.1.1.le c.1.2
    have : kl T t' ≤ kl T t := by
      rw [w2']; exact le_kl ⟨by have := c.1.1; have := w1'.1; omega, by have := w1'.2; omega⟩
    have : (kl T t' : ℤ) ≤ kl T t := by omega
    have := mul_le_mul_of_nonneg_right this n.2.1
    have := gap c.1.1
    omega
  · left
    have l := S.lam _ _ c1.1.le c1.2
    have aw' : An T t' w := ⟨by have := w1.1; have := c1.1; omega, by have := w1.2; omega⟩
    have := le_kq (T := T) (rk := rk) (a := a') (Or.inr ⟨aw', by
      rw [← S.ch_eq c1.1 w1.1 w1.2 aw'.2]; exact c2⟩)
    rw [← w2] at this
    have : (kl T t : ℤ) ≤ kq T rk t' a' := by omega
    have := mul_le_mul_of_nonneg_right this n.2.1
    have := gap c1.1
    omega
  · right
    have : rk t' a < rk t' a' := lt_of_le_of_ne c fun e => hne ⟨rfl, S.rkinj _ _ _ h.1 h'.1 e⟩
    omega

/-- left arms are nested or disjoint -/
theorem left_lam (S : STree0 E rk root T) (N : Nb E rk T M L) {B : V → Prop}
    (hB : ∀ u v, E u v → B v → B u) {t a t' a' : V} (h : Con E B t a) (h' : Con E B t' a') :
    lkey' T rk M L t a < key T rk M L t a ∧ (key T rk M L t a < key T rk M L t' a' →
      key T rk M L t a < lkey' T rk M L t' a' ∨ lkey' T rk M L t' a' < lkey' T rk M L t a) := by
  have n := N.small h.1 t
  have n' := N.small h.1 t'
  have r := N.rk _ _ h.1
  have r' := N.rk _ _ h'.1
  have q := kq_bd S t a
  have q' := kq_bd S t' a'
  constructor
  · have : (T.pre t : ℤ) ≤ kq T rk t a := by omega
    have := mul_le_mul_of_nonneg_right this n.2.1
    unfold key lkey'; omega
  intro hk
  have hc := (key_iff S N hB h' h).2 hk.le
  have hne : ¬ (t = t' ∧ a = a') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hk
  unfold key lkey'
  have far : kq T rk t a < T.pre t' → (kq T rk t a : ℤ) * (2 * M * (L + 1)) +
      ((L - T.pre t) * (2 * M) + rk t a) < (T.pre t' : ℤ) * (2 * M * (L + 1)) - rk t' a' := by
    intro g
    have : (kq T rk t a : ℤ) + 1 ≤ T.pre t' := by omega
    have := mul_le_mul_of_nonneg_right this n.2.1
    have := add_mul (kq T rk t a : ℤ) 1 (2 * M * (L + 1))
    omega
  rcases hc with c | c | ⟨c1, c2⟩ | ⟨rfl, c⟩
  · left; exact far (by omega)
  · left; exact far ((kq_iff S t a t').2 (Or.inr ⟨c.1, c.2.le⟩))
  · right
    have g := c1.1
    have := blk (x := T.pre t') (x' := T.pre t) (y := rk t a) (y' := 0)
        (H := 2 * M * (L + 1)) (by omega) (by omega) le_rfl n.2.1
    omega
  · right
    have : rk t' a < rk t' a' := lt_of_le_of_ne c fun e => hne ⟨rfl, S.rkinj _ _ _ h.1 h'.1 e⟩
    omega

end BDP
