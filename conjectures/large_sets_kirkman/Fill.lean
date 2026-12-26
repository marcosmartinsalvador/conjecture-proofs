import conjectures.large_sets_kirkman.Glue2

/-! Filling the holes with large sets. -/
namespace Kirk
variable {ι κ : Type*}

/-- a large set of Kirkman systems on the groups in `B` and the stem, with names for members and classes that fit the second kind -/
structure LK (B : Set ι) (R : Rel ι) : Prop where
  sw1 : ∀ {x y z m c}, R x y z m c → R y x z m c
  sw2 : ∀ {x y z m c}, R x y z m c → R x z y m c
  inB : ∀ {x y z m c}, R x y z m c → In B x
  memB : ∀ {x y z p c}, R x y z (some p) c → p.1 ∈ B
  clB : ∀ {x y z m c}, R x y z m (.inl c) → c.1 ∈ B
  ne : ∀ {x y z m c}, R x y z m c → x ≠ y
  cl1 : ∀ {x y z p c}, R x y z (some p) (.inl c) → c.1 ≠ p.1
  fr2 : ∀ {x y z j}, R x y z none (.inr j) → j = 0
  ex : ∀ {x y z}, In B x → In B y → In B z → x ≠ y → x ≠ z → y ≠ z → ∃ m c, R x y z m c
  un : ∀ {x y z m c m' c'}, R x y z m c → R x y z m' c' → m = m' ∧ c = c'
  pex : ∀ {x y} {p : Pt ι}, In B x → In B y → p.1 ∈ B → x ≠ y → ∃ z c, R x y z (some p) c
  pexF : ∀ {x y}, In B x → In B y → x ≠ y → ∃ z c, R x y z none c
  pun : ∀ {x y z z' m c c'}, R x y z m c → R x y z' m c' → z = z'
  cex1 : ∀ {x} {p : Pt ι} {c : ι × Fin 3}, In B x → p.1 ∈ B → c.1 ∈ B → c.1 ≠ p.1 → ∃ y z, R x y z (some p) (.inl c)
  cex3 : ∀ {x} {p : Pt ι} {j : Fin 4}, In B x → p.1 ∈ B → ∃ y z, R x y z (some p) (.inr j)
  cexF : ∀ {x} {c : ι × Fin 3}, In B x → c.1 ∈ B → ∃ y z, R x y z none (.inl c)
  cexF' : ∀ {x}, In B x → ∃ y z, R x y z none (.inr 0)
  cun : ∀ {x y z y' z' m c}, R x y z m c → R x y' z' m c → y' = y ∨ y' = z
  st : R (.inr 0) (.inr 1) (.inr 2) none (.inr 0)

theorem LK.stem {B : Set ι} {R : Rel ι} (h : LK B R) {i j k : Fin 3} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) : R (.inr i) (.inr j) (.inr k) none (.inr 0) := by
  have a := h.st
  fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | skip
  all_goals fin_cases k <;> first | (exact absurd rfl h2) | (exact absurd rfl h3) | skip
  · exact a
  · exact h.sw2 a
  · exact h.sw1 a
  · exact h.sw2 (h.sw1 a)
  · exact h.sw1 (h.sw2 a)
  · exact h.sw1 (h.sw2 (h.sw1 a))

theorem two_others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide

theorem third (i j : Fin 3) (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by revert i j; decide

/-- two stem points in the system `none`: the third point is in the stem -/
theorem LK.stem_pair {B : Set ι} {R : Rel ι} (h : LK B R) {i j : Fin 3} {z c} (hr : R (.inr i) (.inr j) z none c) :
    ∃ k, z = .inr k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c = .inr 0 := by
  have h1 : i ≠ j := fun e => h.ne hr (by rw [e])
  obtain ⟨k, h2, h3⟩ := third i j h1
  have a := h.stem h1 h2 h3
  obtain rfl := h.pun hr a
  exact ⟨k, rfl, h1, h2, h3, (h.un hr a).2⟩

theorem LK.stem_cl {B : Set ι} {R : Rel ι} (h : LK B R) {i : Fin 3} {y z} (hr : R (.inr i) y z none (.inr 0)) :
    ∃ j k, y = .inr j ∧ z = .inr k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨j, k, h1, h2, h3⟩ := two_others i
  have a := h.stem h1 h2 h3
  rcases h.cun a hr with rfl | rfl
  · obtain ⟨k', e, h1', h2', h3', _⟩ := h.stem_pair hr
    exact ⟨_, k', rfl, e, h1', h2', h3'⟩
  · obtain ⟨k', e, h1', h2', h3', _⟩ := h.stem_pair hr
    exact ⟨_, k', rfl, e, h1', h2', h3'⟩

def lay (part : ι → κ) (i : κ) : Set ι := {a | part a = i}

def Fil (part : ι → κ) (R : Rel ι) (L : κ → Rel ι) : Rel ι := fun x y z m c => R x y z m c ∨ ∃ i, L i x y z m c

section
variable {part : ι → κ} {R : Rel ι} {L : κ → Rel ι} (hR : RP Set.univ part R) (hL : ∀ i, LK (lay part i) (L i))

theorem in_lay {i : κ} {x : Q ι} (h : In (lay part i) x) {a : ι} (ha : part a = i) : Ho part a x := fun b hb => (h b hb).trans ha.symm

theorem lay_in {x : Q ι} {a : ι} (h : Ho part a x) : In (lay part (part a)) x := fun b hb => h b hb

theorem no_sep {i : κ} {x y : Q ι} (h1 : In (lay part i) x) (h2 : In (lay part i) y) : ¬ Sep part x y := by
  rintro ⟨a, b, ha, hb, h⟩
  exact h ((h1 a ha).trans (h2 b hb).symm)

theorem two_lay {i j : κ} (hij : i ≠ j) {x : Q ι} (h1 : In (lay part i) x) (h2 : In (lay part j) x) : ∃ s, x = .inr s := by
  rcases x with x | s
  · exact absurd ((h1 x.1 rfl).symm.trans (h2 x.1 rfl)) hij
  · exact ⟨s, rfl⟩

theorem in3 {i : κ} (hL : LK (lay part i) (L i)) {x y z m c} (h : L i x y z m c) : In (lay part i) x ∧ In (lay part i) y ∧ In (lay part i) z :=
  ⟨hL.inB h, hL.inB (hL.sw1 h), hL.inB (hL.sw1 (hL.sw2 h))⟩

/-- points without a separated pair lie in one layer -/
theorem common {x y : Q ι} (i0 : κ) (h : ¬ Sep part x y) : ∃ i, In (lay part i) x ∧ In (lay part i) y ∧ ((∃ a, grp x = some a ∧ part a = i) ∨ (∃ a, grp y = some a ∧ part a = i) ∨ i = i0) := by
  rcases hx : grp x with _ | a
  · rcases hy : grp y with _ | b
    · exact ⟨i0, fun b hb => by simp [hx] at hb, fun b hb => by simp [hy] at hb, .inr (.inr rfl)⟩
    · exact ⟨part b, fun b hb => by simp [hx] at hb, fun b' hb => by rw [hy] at hb; cases hb; rfl, .inr (.inl ⟨b, rfl, rfl⟩)⟩
  · refine ⟨part a, fun b hb => by rw [hx] at hb; cases hb; rfl, fun b hb => ?_, .inl ⟨a, rfl, rfl⟩⟩
    by_contra hn
    exact h ⟨a, b, hx, hb, fun e => hn e.symm⟩

include hR hL in
theorem fill_LK (i0 : κ) : LK Set.univ (Fil part R L) where
  sw1 := by rintro x y z m c (h | ⟨i, h⟩); exacts [.inl (hR.sw1 h), .inr ⟨i, (hL i).sw1 h⟩]
  sw2 := by rintro x y z m c (h | ⟨i, h⟩); exacts [.inl (hR.sw2 h), .inr ⟨i, (hL i).sw2 h⟩]
  inB := fun _ => in_univ _
  memB := fun _ => trivial
  clB := fun _ => trivial
  ne := by rintro x y z m c (h | ⟨i, h⟩); exacts [hR.ne h, (hL i).ne h]
  cl1 := by rintro x y z p c (h | ⟨i, h⟩); exacts [hR.cl1 h, (hL i).cl1 h]
  fr2 := by rintro x y z j (h | ⟨i, h⟩); exacts [absurd h hR.fr2, (hL i).fr2 h]
  ex := by
    intro x y z _ _ _ h1 h2 h3
    by_cases hs : Sep part x y ∨ Sep part x z ∨ Sep part y z
    · obtain ⟨m, c, h⟩ := hR.ex (in_univ x) (in_univ y) (in_univ z) h1 h2 h3 hs
      exact ⟨m, c, .inl h⟩
    · push Not at hs
      have : ∃ i, In (lay part i) x ∧ In (lay part i) y ∧ In (lay part i) z := by
        obtain ⟨i, a1, a2, a3⟩ := common i0 hs.1
        rcases a3 with ⟨a, ha, hi⟩ | ⟨a, ha, hi⟩ | rfl
        · refine ⟨i, a1, a2, fun b hb => ?_⟩
          by_contra hn
          exact hs.2.1 ⟨a, b, ha, hb, fun e => hn (e.symm.trans hi)⟩
        · refine ⟨i, a1, a2, fun b hb => ?_⟩
          by_contra hn
          exact hs.2.2 ⟨a, b, ha, hb, fun e => hn (e.symm.trans hi)⟩
        · rcases hz : grp z with _ | b
          · exact ⟨i, a1, a2, fun b hb => by simp [hz] at hb⟩
          · refine ⟨part b, fun a ha => ?_, fun a ha => ?_, fun a ha => by rw [hz] at ha; cases ha; rfl⟩
            · by_contra hn; exact hs.2.1 ⟨a, b, ha, hz, hn⟩
            · by_contra hn; exact hs.2.2 ⟨a, b, ha, hz, hn⟩
      obtain ⟨i, a1, a2, a3⟩ := this
      obtain ⟨m, c, h⟩ := (hL i).ex a1 a2 a3 h1 h2 h3
      exact ⟨m, c, .inr ⟨i, h⟩⟩
  un := by
    rintro x y z m c m' c' (h | ⟨i, h⟩) (h' | ⟨j, h'⟩)
    · exact hR.un h h'
    · obtain ⟨a1, a2, a3⟩ := in3 (hL j) h'
      rcases hR.good h with g | g | g
      exacts [absurd g (no_sep a1 a2), absurd g (no_sep a1 a3), absurd g (no_sep a2 a3)]
    · obtain ⟨a1, a2, a3⟩ := in3 (hL i) h
      rcases hR.good h' with g | g | g
      exacts [absurd g (no_sep a1 a2), absurd g (no_sep a1 a3), absurd g (no_sep a2 a3)]
    · by_cases hij : i = j
      · subst hij; exact (hL i).un h h'
      · obtain ⟨a1, a2, a3⟩ := in3 (hL i) h
        obtain ⟨b1, b2, b3⟩ := in3 (hL j) h'
        obtain ⟨s, rfl⟩ := two_lay hij a1 b1
        obtain ⟨t, rfl⟩ := two_lay hij a2 b2
        obtain ⟨u, rfl⟩ := two_lay hij a3 b3
        have h1 : s ≠ t := fun e => (hL i).ne h (by rw [e])
        have h2 : s ≠ u := fun e => (hL i).ne ((hL i).sw2 h) (by rw [e])
        have h3 : t ≠ u := fun e => (hL i).ne ((hL i).sw2 ((hL i).sw1 h)) (by rw [e])
        have e1 := (hL i).un h ((hL i).stem h1 h2 h3)
        have e2 := (hL j).un h' ((hL j).stem h1 h2 h3)
        exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  pex := by
    intro x y p _ _ _ h1
    by_cases hh : Ho part p.1 x ∧ Ho part p.1 y
    · obtain ⟨z, c, h⟩ := (hL (part p.1)).pex (p := p) (lay_in hh.1) (lay_in hh.2) rfl h1
      exact ⟨z, c, .inr ⟨_, h⟩⟩
    · obtain ⟨z, c, h⟩ := hR.pex (in_univ x) (in_univ y) (Set.mem_univ p.1) h1 hh
      exact ⟨z, c, .inl h⟩
  pexF := by
    intro x y _ _ h1
    by_cases hs : Sep part x y
    · obtain ⟨z, c, h⟩ := hR.pexF (in_univ x) (in_univ y) hs
      exact ⟨z, c, .inl h⟩
    · obtain ⟨i, a1, a2, _⟩ := common i0 hs
      obtain ⟨z, c, h⟩ := (hL i).pexF a1 a2 h1
      exact ⟨z, c, .inr ⟨i, h⟩⟩
  pun := by
    have mix : ∀ {x y z z' m c c' i}, R x y z m c → ¬ L i x y z' m c' := by
      intro x y z z' m c c' i h h'
      obtain ⟨a1, a2, a3⟩ := in3 (hL i) h'
      rcases m with _ | p
      · exact no_sep a1 a2 (hR.fr h)
      · have := (hL i).memB h'
        exact hR.hole h ⟨in_lay a1 this, in_lay a2 this⟩
    rintro x y z z' m c c' (h | ⟨i, h⟩) (h' | ⟨j, h'⟩)
    · exact hR.pun h h'
    · exact absurd h' (mix h)
    · exact absurd h (mix h')
    · by_cases hij : i = j
      · subst hij; exact (hL i).pun h h'
      · rcases m with _ | p
        · obtain ⟨a1, a2, a3⟩ := in3 (hL i) h
          obtain ⟨b1, b2, b3⟩ := in3 (hL j) h'
          obtain ⟨s, rfl⟩ := two_lay hij a1 b1
          obtain ⟨t, rfl⟩ := two_lay hij a2 b2
          obtain ⟨k, rfl, h1, h2, h3, _⟩ := (hL i).stem_pair h
          exact (hL j).pun ((hL j).stem h1 h2 h3) h'
        · exact absurd (((hL i).memB h).symm.trans ((hL j).memB h')) hij
  cex1 := by
    intro x p c _ _ _ h1
    by_cases h2 : part c.1 = part p.1
    · by_cases h3 : Ho part p.1 x
      · obtain ⟨y, z, h⟩ := (hL (part p.1)).cex1 (p := p) (c := c) (lay_in h3) rfl h2 h1
        exact ⟨y, z, .inr ⟨_, h⟩⟩
      · obtain ⟨y, z, h⟩ := hR.cex2 (in_univ x) (Set.mem_univ p.1) (Set.mem_univ c.1) h1 h2 h3
        exact ⟨y, z, .inl h⟩
    · obtain ⟨y, z, h⟩ := hR.cex1 (in_univ x) (Set.mem_univ p.1) (Set.mem_univ c.1) h2
      exact ⟨y, z, .inl h⟩
  cex3 := by
    intro x p j _ _
    by_cases h3 : Ho part p.1 x
    · obtain ⟨y, z, h⟩ := (hL (part p.1)).cex3 (p := p) (j := j) (lay_in h3) rfl
      exact ⟨y, z, .inr ⟨_, h⟩⟩
    · obtain ⟨y, z, h⟩ := hR.cex3 (j := j) (in_univ x) (Set.mem_univ p.1) h3
      exact ⟨y, z, .inl h⟩
  cexF := by
    intro x c _ _
    by_cases h3 : Ho part c.1 x
    · obtain ⟨y, z, h⟩ := (hL (part c.1)).cexF (c := c) (lay_in h3) rfl
      exact ⟨y, z, .inr ⟨_, h⟩⟩
    · obtain ⟨y, z, h⟩ := hR.cexF (in_univ x) (Set.mem_univ c.1) h3
      exact ⟨y, z, .inl h⟩
  cexF' := by
    intro x _
    obtain ⟨i, a1, _, _⟩ := common (part := part) (x := x) (y := x) i0 (by rintro ⟨a, b, ha, hb, h⟩; rw [ha] at hb; cases hb; exact h rfl)
    obtain ⟨y, z, h⟩ := (hL i).cexF' a1
    exact ⟨y, z, .inr ⟨i, h⟩⟩
  cun := by
    have mix : ∀ {x y z y' z' m c i}, R x y z m c → ¬ L i x y' z' m c := by
      intro x y z y' z' m c i h h'
      have a1 := (hL i).inB h'
      rcases m with _ | p
      · rcases c with d | j
        · exact hR.fr1 h (in_lay a1 ((hL i).clB h'))
        · exact hR.fr2 h
      · have hp := (hL i).memB h'
        rcases c with d | j
        · exact hR.cl1' h (((hL i).clB h').trans hp.symm) (in_lay a1 hp)
        · exact hR.cl2 h (in_lay a1 hp)
    rintro x y z y' z' m c (h | ⟨i, h⟩) (h' | ⟨j, h'⟩)
    · exact hR.cun h h'
    · exact absurd h' (mix h)
    · exact absurd h (mix h')
    · by_cases hij : i = j
      · subst hij; exact (hL i).cun h h'
      · rcases m with _ | p
        · rcases c with d | k
          · exact absurd (((hL i).clB h).symm.trans ((hL j).clB h')) hij
          · obtain rfl := (hL i).fr2 h
            obtain ⟨s, rfl⟩ := two_lay hij ((hL i).inB h) ((hL j).inB h')
            obtain ⟨a, b, rfl, rfl, h1, h2, h3⟩ := (hL i).stem_cl h
            exact (hL j).cun ((hL j).stem h1 h2 h3) h'
        · exact absurd (((hL i).memB h).symm.trans ((hL j).memB h')) hij
  st := .inr ⟨i0, (hL i0).st⟩

end
end Kirk
