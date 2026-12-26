import conjectures.large_sets_kirkman.Fam

/-! Tripling: from groups of two points to groups of six.  A point over `b` has a height in `ZMod 3`; the member `(m, s)` holds the triples over `m` whose heights add up to `s`;
its class is the class below together with the difference of the heights of the two lowest points. -/
namespace Kirk
namespace Trip
variable {k : ℕ}

/-- the point below -/
def dv (i : Fin 6) : Fin 2 := ⟨i / 3, by omega⟩
def dn (x : Fin k × Fin 6) : Fin k × Fin 2 := (x.1, dv x.2)
/-- the height -/
def ht (x : Fin k × Fin 6) : ZMod 3 := (x.2 : ℕ)
theorem dn1 (x : Fin k × Fin 6) : (dn x).1 = x.1 := rfl
theorem ext {x y : Fin k × Fin 6} (h : dn x = dn y) (h' : ht x = ht y) : x = y := by
  obtain ⟨a, i⟩ := x; obtain ⟨b, j⟩ := y
  simp only [dn, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  refine Prod.ext rfl ?_
  have : ∀ i j : Fin 6, ((i : ℕ) : ZMod 3) = ((j : ℕ) : ZMod 3) → dv i = dv j → i = j := by decide
  exact this i j h' h
theorem sur (b : Fin k × Fin 2) (a : ZMod 3) : ∃ x : Fin k × Fin 6, dn x = b ∧ ht x = a := by
  obtain ⟨g, e⟩ := b
  have : ∀ (e : Fin 2) (a : ZMod 3), ∃ i : Fin 6, dv i = e ∧ ((i : ℕ) : ZMod 3) = a := by decide
  obtain ⟨i, h1, h2⟩ := this e a
  exact ⟨(g, i), Prod.ext rfl h1, h2⟩

/-- the difference of the heights of the lowest two of three points -/
def df (x y z : Fin k × Fin 6) (d : ZMod 3) : Prop :=
  let a := enc (dn x); let b := enc (dn y); let c := enc (dn z)
  (a < b ∧ b < c ∧ ht y = ht x + d) ∨ (a < c ∧ c < b ∧ ht z = ht x + d) ∨ (b < a ∧ a < c ∧ ht x = ht y + d) ∨
  (b < c ∧ c < a ∧ ht z = ht y + d) ∨ (c < a ∧ a < b ∧ ht x = ht z + d) ∨ (c < b ∧ b < a ∧ ht y = ht z + d)

theorem df1 {x y z : Fin k × Fin 6} {d} (h : df x y z d) : df y x z d := by unfold df at *; tauto
theorem df2 {x y z : Fin k × Fin 6} {d} (h : df x y z d) : df x z y d := by unfold df at *; tauto
theorem dfx {x y z : Fin k × Fin 6} (h1 : enc (dn x) ≠ enc (dn y)) (h2 : enc (dn x) ≠ enc (dn z)) (h3 : enc (dn y) ≠ enc (dn z)) : ∃ d, df x y z d := by
  have e : ∀ p q : ZMod 3, p = q + (p - q) := fun p q => by ring
  unfold df
  rcases Nat.lt_or_gt_of_ne h1 with a | a <;> rcases Nat.lt_or_gt_of_ne h2 with b | b <;> rcases Nat.lt_or_gt_of_ne h3 with c | c
  · exact ⟨_, .inl ⟨a, c, e _ _⟩⟩
  · exact ⟨_, .inr (.inl ⟨b, c, e _ _⟩)⟩
  · omega
  · exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨b, a, e _ _⟩))))⟩
  · exact ⟨_, .inr (.inr (.inl ⟨a, b, e _ _⟩))⟩
  · omega
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨c, b, e _ _⟩)))⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr ⟨c, a, e _ _⟩))))⟩
theorem dfu {x y z : Fin k × Fin 6} {d d'} (h : df x y z d) (h' : df x y z d') : d = d' := by
  have e : ∀ {p q a b : ZMod 3}, p = q + a → p = q + b → a = b := fun h h' => add_left_cancel (h.symm.trans h')
  unfold df at *
  rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ <;>
  rcases h' with ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ <;>
  first | exact e h h' | (exfalso; omega)

/-- heights of the other two points -/
theorem slv : (∀ x s d : ZMod 3, ∃ y z, x + y + z = s ∧ y = x + d) ∧ (∀ x s d : ZMod 3, ∃ y z, x + y + z = s ∧ z = x + d) ∧
    (∀ x s d : ZMod 3, ∃ y z, x + y + z = s ∧ x = y + d) ∧ (∀ x s d : ZMod 3, ∃ y z, x + y + z = s ∧ z = y + d) ∧
    (∀ x s d : ZMod 3, ∃ y z, x + y + z = s ∧ x = z + d) ∧ (∀ x s d : ZMod 3, ∃ y z, x + y + z = s ∧ y = z + d) := by decide
theorem slu : (∀ x d y z y' z' : ZMod 3, x + y + z = x + y' + z' → y = x + d → y' = x + d → y = y' ∧ z = z') ∧
    (∀ x d y z y' z' : ZMod 3, x + y + z = x + y' + z' → z = x + d → z' = x + d → y = y' ∧ z = z') ∧
    (∀ x d y z y' z' : ZMod 3, x + y + z = x + y' + z' → x = y + d → x = y' + d → y = y' ∧ z = z') ∧
    (∀ x d y z y' z' : ZMod 3, x + y + z = x + y' + z' → z = y + d → z' = y' + d → y = y' ∧ z = z') ∧
    (∀ x d y z y' z' : ZMod 3, x + y + z = x + y' + z' → x = z + d → x = z' + d → y = y' ∧ z = z') ∧
    (∀ x d y z y' z' : ZMod 3, x + y + z = x + y' + z' → y = z + d → y' = z' + d → y = y' ∧ z = z') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem dfe (x : Fin k × Fin 6) {b c : Fin k × Fin 2} (s d : ZMod 3) (h1 : enc (dn x) ≠ enc b) (h2 : enc (dn x) ≠ enc c) (h3 : enc b ≠ enc c) :
    ∃ y z, dn y = b ∧ dn z = c ∧ ht x + ht y + ht z = s ∧ df x y z d := by
  have key : ∀ p q : ZMod 3, ∃ y z, dn y = b ∧ dn z = c ∧ ht y = p ∧ ht z = q := fun p q => by
    obtain ⟨y, h, h'⟩ := sur b p; obtain ⟨z, g, g'⟩ := sur c q; exact ⟨y, z, h, g, h', g'⟩
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := slv
  unfold df
  rcases Nat.lt_or_gt_of_ne h1 with a | a <;> rcases Nat.lt_or_gt_of_ne h2 with b | b <;> rcases Nat.lt_or_gt_of_ne h3 with c | c
  · obtain ⟨p, q, e, f⟩ := s1 (ht x) s d; obtain ⟨y, z, rfl, rfl, rfl, rfl⟩ := key p q
    exact ⟨y, z, rfl, rfl, e, .inl ⟨a, c, f⟩⟩
  · obtain ⟨p, q, e, f⟩ := s2 (ht x) s d; obtain ⟨y, z, rfl, rfl, rfl, rfl⟩ := key p q
    exact ⟨y, z, rfl, rfl, e, .inr (.inl ⟨b, c, f⟩)⟩
  · omega
  · obtain ⟨p, q, e, f⟩ := s5 (ht x) s d; obtain ⟨y, z, rfl, rfl, rfl, rfl⟩ := key p q
    exact ⟨y, z, rfl, rfl, e, .inr (.inr (.inr (.inr (.inl ⟨b, a, f⟩))))⟩
  · obtain ⟨p, q, e, f⟩ := s3 (ht x) s d; obtain ⟨y, z, rfl, rfl, rfl, rfl⟩ := key p q
    exact ⟨y, z, rfl, rfl, e, .inr (.inr (.inl ⟨a, b, f⟩))⟩
  · omega
  · obtain ⟨p, q, e, f⟩ := s4 (ht x) s d; obtain ⟨y, z, rfl, rfl, rfl, rfl⟩ := key p q
    exact ⟨y, z, rfl, rfl, e, .inr (.inr (.inr (.inl ⟨c, b, f⟩)))⟩
  · obtain ⟨p, q, e, f⟩ := s6 (ht x) s d; obtain ⟨y, z, rfl, rfl, rfl, rfl⟩ := key p q
    exact ⟨y, z, rfl, rfl, e, .inr (.inr (.inr (.inr (.inr ⟨c, a, f⟩))))⟩

theorem dfv {x y z y' z' : Fin k × Fin 6} {d} (h : df x y z d) (h' : df x y' z' d) (hy : dn y' = dn y) (hz : dn z' = dn z)
    (hs : ht x + ht y + ht z = ht x + ht y' + ht z') : y' = y ∧ z' = z := by
  have key : ht y = ht y' ∧ ht z = ht z' → y' = y ∧ z' = z := fun h => ⟨ext hy h.1.symm, ext hz h.2.symm⟩
  apply key
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := slu
  unfold df at *; rw [hy, hz] at h'
  rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ <;>
  rcases h' with ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ | ⟨a', b', h'⟩ <;>
  first | (exfalso; omega) | exact s1 _ _ _ _ _ _ hs h h' | exact s2 _ _ _ _ _ _ hs h h' | exact s3 _ _ _ _ _ _ hs h h' |
    exact s4 _ _ _ _ _ _ hs h h' | exact s5 _ _ _ _ _ _ hs h h' | exact s6 _ _ _ _ _ _ hs h h'

/-- the class number as a difference -/
def fz (i : Fin 3) : ZMod 3 := (i : ℕ)
theorem fz_inj : Function.Injective fz := by decide
theorem fz_sur : Function.Surjective fz := by decide

theorem trip {R} (H : OLg (ι := Fin k) (Fin 2) (Fin 1) R) :
    OLg (ι := Fin k) (Fin 6) (Fin 3) fun x y z m c => R (dn x) (dn y) (dn z) (dn m) (c.1, 0) ∧ ht x + ht y + ht z = ht m ∧ df x y z (fz c.2) := by
  have ne3 : ∀ {x y z m c}, R x y z m c → enc x ≠ enc y ∧ enc x ≠ enc z ∧ enc y ≠ enc z := fun h =>
    ⟨fun e => (H.ne h).1 (congrArg Prod.fst (enc_inj e)), fun e => (H.ne (H.sw2 h)).1 (congrArg Prod.fst (enc_inj e)),
      fun e => (H.ne (H.sw2 (H.sw1 h))).1 (congrArg Prod.fst (enc_inj e))⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y z m c ⟨h1, h2, h3⟩; exact ⟨H.sw1 h1, by rw [← h2]; ring, df1 h3⟩
  · rintro x y z m c ⟨h1, h2, h3⟩; exact ⟨H.sw2 h1, by rw [← h2]; ring, df2 h3⟩
  · rintro x y z m c ⟨h1, h2, h3⟩; exact H.ne h1
  · rintro x y z m c m' c' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    obtain ⟨e, e'⟩ := H.un h1 h1'
    exact ⟨ext e (h2.symm.trans h2'), Prod.ext (congrArg Prod.fst e' :) (fz_inj (dfu h3 h3'))⟩
  · intro x y m h1 h2 h3
    obtain ⟨z, c, h⟩ := H.pex (x := dn x) (y := dn y) (m := dn m) h1 h2 h3
    obtain ⟨z, rfl, hz⟩ := sur z (ht m - ht x - ht y)
    obtain ⟨d, hd⟩ := dfx (ne3 h).1 (ne3 h).2.1 (ne3 h).2.2
    obtain ⟨i, rfl⟩ := fz_sur d
    refine ⟨z, (c.1, i), ?_, by rw [hz]; ring, hd⟩
    have e : c = (c.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
    exact e ▸ h
  · rintro x y z z' m c c' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ext (H.pun h1 h1') (add_left_cancel (h2.trans h2'.symm))
  · intro x m c h1 h2 h3
    obtain ⟨y, z, h⟩ := H.cex (x := dn x) (m := dn m) (c := (c.1, 0)) h1 h2 h3
    obtain ⟨y, z, rfl, rfl, hs, hd⟩ := dfe x (ht m) (fz c.2) (ne3 h).1 (ne3 h).2.1 (ne3 h).2.2
    exact ⟨y, z, h, hs, hd⟩
  · rintro x y z y' z' m c ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    have e1 := H.cun h1 h1'
    have e2 := H.cun (H.sw2 h1) (H.sw2 h1')
    rcases e1 with e1 | e1
    · have e2 : dn z' = dn z := by
        rcases e2 with e | e
        · exact e
        · exact absurd (congrArg enc (e1.trans e.symm)) (ne3 h1').2.2
      exact .inl (dfv h3 h3' e1 e2 (h2.trans h2'.symm)).1
    · have e2 : dn z' = dn y := by
        rcases e2 with e | e
        · exact absurd (congrArg enc (e1.trans e.symm)) (ne3 h1').2.2
        · exact e
      exact .inr (dfv (df2 h3) h3' e1 e2 (by rw [h2', ← h2]; ring)).1
end Trip

theorem Fam.F1' {k : ℕ} {P Z} (H : Fam 1 k 0 P Z) : Kirk.F1 k := (Trip.trip H.OLg).F1
end Kirk
