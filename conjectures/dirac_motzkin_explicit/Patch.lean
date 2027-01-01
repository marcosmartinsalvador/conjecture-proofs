import conjectures.dirac_motzkin_explicit.Cyc

/-! Full lines and the patch of nineteen lines around a line that is full twice. -/

namespace DME

open Classical

variable {P : Finset V}

/-- a cut with exactly three walls -/
structure Tri (P A : Finset V) (x y z : V) : Prop where
  cut : IsCut P A
  hull : hull P A = {x, y, z}
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

lemma Tri.swap {A : Finset V} {x y z : V} (t : Tri P A x y z) : Tri P A y x z :=
  ⟨t.cut, by rw [t.hull]; ext; simp; tauto, t.xy.symm, t.yz, t.xz⟩
lemma Tri.rot {A : Finset V} {x y z : V} (t : Tri P A x y z) : Tri P A y z x :=
  ⟨t.cut, by rw [t.hull]; ext; simp; tauto, t.yz, t.xy.symm, t.xz.symm⟩

lemma Tri.cor (h : Cfg P) {A : Finset V} {x y z : V} (t : Tri P A x y z) : Cor P A x y :=
  tri_cor h t.cut t.hull t.xy

lemma Tri.mem {A : Finset V} {x y z : V} (t : Tri P A x y z) : x ∈ P ∧ y ∈ P ∧ z ∈ P :=
  ⟨hull_sub (by rw [t.hull]; simp), hull_sub (by rw [t.hull]; simp), hull_sub (by rw [t.hull]; simp)⟩

lemma Tri.nc (h : Cfg P) {A : Finset V} {x y z : V} (t : Tri P A x y z) : D x y z ≠ 0 := by
  intro h0
  apply h.cr_ne t.mem.1 t.mem.2.1 t.xy
  apply zero_of_hull h t.cut
  intro p hp
  rw [t.hull] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rw [lin_cr]
  rcases hp with rfl | rfl | rfl
  · exact D_left _ _
  · exact D_right _ _
  · exact h0

/-- the line `x y` has exactly the three points `x`, `y`, `z` of `P` -/
structure L3 (P : Finset V) (x y z : V) : Prop where
  ln : ln P x y = {x, y, z}
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

lemma L3.mem {x y z : V} (l : L3 P x y z) : x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ D x y z = 0 := by
  have hx : x ∈ DME.ln P x y := by rw [l.ln]; simp
  have hy : y ∈ DME.ln P x y := by rw [l.ln]; simp
  have hz : z ∈ DME.ln P x y := by rw [l.ln]; simp
  exact ⟨(mem_ln.mp hx).1, (mem_ln.mp hy).1, (mem_ln.mp hz).1, (mem_ln.mp hz).2⟩

lemma L3.swap {x y z : V} (l : L3 P x y z) : L3 P y x z :=
  ⟨by rw [ln_comm, l.ln]; ext; simp; tauto, l.xy.symm, l.yz, l.xz⟩

lemma L3.flip (h : Cfg P) {x y z : V} (l : L3 P x y z) : L3 P x z y :=
  ⟨by
    rw [ln_eq h l.mem.1 l.mem.2.1 l.xy (mem_ln.mpr ⟨l.mem.2.2.1, l.mem.2.2.2⟩) l.xz.symm, l.ln]
    ext; simp; tauto, l.xz, l.xy, l.yz.symm⟩

lemma L3.rot (h : Cfg P) {x y z : V} (l : L3 P x y z) : L3 P y z x := (l.swap).flip h

lemma L3.uniq {x y z z' : V} (l : L3 P x y z) (l' : L3 P x y z') : z = z' := by
  have : z ∈ DME.ln P x y := by rw [l.ln]; simp
  rw [l'.ln] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  · exact absurd h l.xz.symm
  · exact absurd h l.yz.symm
  · exact h

lemma exists_third {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (h3 : (ln P x y).card = 3) :
    ∃ z, L3 P x y z := by
  have h1 : (((ln P x y).erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (ln_self_left hx)]
    · omega
    · exact Finset.mem_erase.mpr ⟨hxy.symm, ln_self_right hy⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hz' : z ∈ ((ln P x y).erase x).erase y := by rw [hz]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at hz'
  refine ⟨z, ⟨?_, hxy, hz'.2.1.symm, hz'.1.symm⟩⟩
  ext p
  have : p ∈ ((ln P x y).erase x).erase y ↔ p = z := by rw [hz]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    by_cases h1 : p = x
    · exact Or.inl h1
    by_cases h2 : p = y
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (this.mp ⟨h2, h1, hp⟩))
  · rintro (rfl | rfl | rfl)
    · exact ln_self_left hx
    · exact ln_self_right hy
    · exact hz'.2.2

lemma L3.card {x y z : V} (l : L3 P x y z) : (DME.ln P x y).card = 3 := by
  rw [l.ln]; exact Finset.card_eq_three.mpr ⟨x, y, z, l.xy, l.xz, l.yz, rfl⟩

/-- three points, all faces are triangles, all neighbours have three points -/
def Full (P u : Finset V) : Prop := u.card = 3 ∧ ∀ A x y, Cor P A x y → ln P x y = u →
  (hull P A).card = 3 ∧ ∀ z ∈ hull P A, z ≠ x → z ≠ y → (ln P x z).card = 3 ∧ (ln P y z).card = 3

/-- full, and all neighbours are full -/
def Full2 (P u : Finset V) : Prop := Full P u ∧ ∀ A x y, Cor P A x y → ln P x y = u →
  ∀ z ∈ hull P A, z ≠ x → z ≠ y → Full P (ln P x z) ∧ Full P (ln P y z)

/-- the third wall -/
lemma Full.tri {A : Finset V} {x y : V} (c : Cor P A x y) (F : Full P (ln P x y)) : ∃ z, Tri P A x y z := by
  obtain ⟨h3, -⟩ := F.2 A x y c rfl
  have h1 : (((hull P A).erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem c.hx]
    · omega
    · exact Finset.mem_erase.mpr ⟨c.ne.symm, c.hy⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hz' : z ∈ ((hull P A).erase x).erase y := by rw [hz]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at hz'
  refine ⟨z, ⟨c.cut, ?_, c.ne, hz'.2.1.symm, hz'.1.symm⟩⟩
  ext p
  have : p ∈ ((hull P A).erase x).erase y ↔ p = z := by rw [hz]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    by_cases h1 : p = x
    · exact Or.inl h1
    by_cases h2 : p = y
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (this.mp ⟨h2, h1, hp⟩))
  · rintro (rfl | rfl | rfl)
    · exact c.hx
    · exact c.hy
    · exact hz'.2.2

/-- **Crossing a wall.** -/
lemma step (h : Cfg P) {A : Finset V} {x y z : V} (T : Tri P A x y z) (F : Full P (ln P x y)) :
    ∃ y' z', Tri P (flip A x) x y' z' ∧ L3 P x y z' ∧ L3 P x z y' := by
  have hz : z ∈ hull P A := by rw [T.hull]; simp
  obtain ⟨-, F2⟩ := F.2 A x y (T.cor h) rfl
  obtain ⟨c1, -⟩ := F2 z hz T.xz.symm T.yz.symm
  obtain ⟨z', hz'⟩ := exists_third T.mem.1 T.mem.2.1 T.xy F.1
  obtain ⟨y', hy'⟩ := exists_third T.mem.1 T.mem.2.2 T.xz c1
  obtain ⟨C1, -⟩ := turn h (T.cor h) hz'.ln hz'.xz.symm hz'.yz.symm
  obtain ⟨C2, -⟩ := turn h (T.rot.rot.swap.cor h) hy'.ln hy'.xz.symm hy'.yz.symm
  refine ⟨y', z', ?_, hz', hy'⟩
  have e : ln P x z' = ln P x y := ln_eq h T.mem.1 T.mem.2.1 T.xy (mem_ln.mpr ⟨hz'.mem.2.2.1, hz'.mem.2.2.2⟩)
    hz'.xz.symm
  obtain ⟨w, hw⟩ := Full.tri C1 (by rw [e]; exact F)
  have hne : y' ≠ z' := by
    rintro rfl
    have e2 : ln P x y' = ln P x z := ln_eq h T.mem.1 T.mem.2.2 T.xz
      (mem_ln.mpr ⟨hy'.mem.2.2.1, hy'.mem.2.2.2⟩) hy'.xz.symm
    have : z ∈ ln P x y := by rw [← e, e2]; exact ln_self_right T.mem.2.2
    exact T.nc h (mem_ln.mp this).2
  have : y' ∈ hull P (DME.flip A x) := C2.hy
  rw [hw.hull] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h1 | h1 | h1
  · exact absurd h1 hy'.xz.symm
  · exact absurd h1 hne
  · subst h1
    exact ⟨C1.cut, by rw [hw.hull]; ext; simp; tauto, hy'.xz,
      hz'.xz, hne⟩

/-- the corner two steps away -/
lemma corner6 (h : Cfg P) {X : Finset V} {p q s z w m m' : V} (T1 : Tri P (flip (flip X s) q) q z p)
    (T2 : Tri P (flip X p) p q w) (F : Full P (ln P p q)) (l : L3 P p q s) (hm : L3 P p z m)
    (hm' : L3 P q w m') : L3 P s m m' ∧ Tri P (flip (flip (flip X s) q) p) p m s ∧
      Tri P (flip (flip X p) q) q m' s := by
  -- cross p
  obtain ⟨y1, z1, T3, l1, l2⟩ := step h T1.rot.rot F
  obtain rfl := l1.uniq l
  obtain rfl := l2.uniq hm
  -- cross s
  have e1 : ln P z1 p = ln P p q := by
    rw [ln_comm]
    exact ln_eq h l.mem.1 l.mem.2.1 l.xy (mem_ln.mpr ⟨l.mem.2.2.1, l.mem.2.2.2⟩) l.xz.symm
  obtain ⟨y2, z2, T4, l3, l4⟩ := step h T3.rot.rot (by rw [e1]; exact F)
  obtain rfl := l3.uniq (l.rot h |>.rot h)
  -- cross q from the other side
  obtain ⟨y3, z3, T5, l5, l6⟩ := step h T2.swap (by rw [ln_comm]; exact F)
  obtain rfl := l5.uniq l.swap
  obtain rfl := l6.uniq hm'
  have e2 : flip (flip (flip (flip X z3) z2) p) z3 = flip (flip X p) z2 := by
    rw [flip_comm _ p z3, flip_comm _ z2 z3, flip_flip, flip_comm]
  rw [e2] at T4
  have h1 := T4.hull
  rw [T5.hull] at h1
  have : y3 ∈ ({z3, y2, z2} : Finset V) := by rw [← h1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h2 | h2 | h2
  · exact absurd h2 T5.yz
  · subst h2; exact ⟨l4, T3, T5⟩
  · exact absurd h2 T5.xy.symm

end DME
