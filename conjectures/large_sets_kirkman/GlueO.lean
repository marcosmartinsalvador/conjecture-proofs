import conjectures.large_sets_kirkman.Basic

/-! Gluing the first kind, and moving blocks from one set of groups to another. -/
namespace Kirk
section
variable {Y : Type*} {D : Set (Set Y)} {O : Set Y → Pt Y → Pt Y → Pt Y → Pt Y → Y × Fin 3 → Prop}

theorem gluedO (un : ∀ {B B' u v w}, B ∈ D → B' ∈ D → u ≠ v → u ≠ w → v ≠ w → u ∈ B → v ∈ B → w ∈ B → u ∈ B' → v ∈ B' → w ∈ B' → B = B')
    (ex : ∀ {u v w}, u ≠ v → u ≠ w → v ≠ w → ∃ B ∈ D, u ∈ B ∧ v ∈ B ∧ w ∈ B) (hO : ∀ B ∈ D, OL B (O B)) :
    OL Set.univ (fun x y z m c => ∃ B ∈ D, O B x y z m c) where
  sw1 := fun ⟨B, hB, h⟩ => ⟨B, hB, (hO B hB).sw1 h⟩
  sw2 := fun ⟨B, hB, h⟩ => ⟨B, hB, (hO B hB).sw2 h⟩
  mem := fun _ => ⟨trivial, trivial, trivial⟩
  ne := fun ⟨B, hB, h⟩ => (hO B hB).ne h
  ex := by
    intro x y z _ _ _ h1 h2 h3
    obtain ⟨B, hB, a, b, c⟩ := ex h1 h2 h3
    obtain ⟨m, c, h⟩ := (hO B hB).ex a b c h1 h2 h3
    exact ⟨m, c, B, hB, h⟩
  un := by
    rintro x y z m c m' c' ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have H := hO B hB
    have H' := hO B' hB'
    obtain rfl := un hB hB' (H.ne h).1 (H.ne (H.sw2 h)).1 (H.ne (H.sw2 (H.sw1 h))).1 (H.mem h).1 (H.mem (H.sw1 h)).1 (H.mem (H.sw1 (H.sw2 h))).1
      (H'.mem h').1 (H'.mem (H'.sw1 h')).1 (H'.mem (H'.sw1 (H'.sw2 h'))).1
    exact H.un h h'
  pex := by
    intro x y z _ _ _ h1 h2 h3
    obtain ⟨B, hB, a, b, c⟩ := ex h1 h2 h3
    obtain ⟨m, c, h⟩ := (hO B hB).pex a b c h1 h2 h3
    exact ⟨m, c, B, hB, h⟩
  pun := by
    rintro x y z z' m c c' ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have H := hO B hB
    have H' := hO B' hB'
    obtain rfl := un hB hB' (H.ne h).1 (H.ne h).2.1 (H.ne (H.sw1 h)).2.1 (H.mem h).1 (H.mem (H.sw1 h)).1 (H.mem h).2.1
      (H'.mem h').1 (H'.mem (H'.sw1 h')).1 (H'.mem h').2.1
    exact H.pun h h'
  cex := by
    intro x m c _ _ _ h1 h2 h3
    obtain ⟨B, hB, a, b, c⟩ := ex h1 h2 h3
    obtain ⟨m, c, h⟩ := (hO B hB).cex a b c h1 h2 h3
    exact ⟨m, c, B, hB, h⟩
  cun := by
    rintro x y z y' z' m c ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have H := hO B hB
    have H' := hO B' hB'
    obtain rfl := un hB hB' (H.ne h).2.1 (H.ne h).2.2.1 (H.ne h).2.2.2 (H.mem h).1 (H.mem h).2.1 (H.mem h).2.2
      (H'.mem h').1 (H'.mem h').2.1 (H'.mem h').2.2
    exact H.cun h h'
end

/-! ### Moving -/
section
variable {α ι : Type*} (e : α → ι)

def mP (p : Pt α) : Pt ι := (e p.1, p.2)
def mC (c : α × Fin 3) : ι × Fin 3 := (e c.1, c.2)
def mQ : Q α → Q ι
  | .inl p => .inl (mP e p)
  | .inr s => .inr s
def mM : Option (Pt α) → Option (Pt ι)
  | some p => some (mP e p)
  | none => none
def mL : (α × Fin 3) ⊕ Fin 4 → (ι × Fin 3) ⊕ Fin 4
  | .inl c => .inl (mC e c)
  | .inr j => .inr j

variable {e}
theorem mP_inj (he : Function.Injective e) : Function.Injective (mP e) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h; simp only [mP, Prod.mk.injEq] at h; rw [he h.1, h.2]
theorem mC_inj (he : Function.Injective e) : Function.Injective (mC e) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h; simp only [mC, Prod.mk.injEq] at h; rw [he h.1, h.2]
theorem mQ_inj (he : Function.Injective e) : Function.Injective (mQ e) := by
  rintro (p | s) (q | t) h
  · rw [mP_inj he (Sum.inl.inj h)]
  · cases h
  · cases h
  · rw [Sum.inr.inj h]
theorem mM_inj (he : Function.Injective e) : Function.Injective (mM e) := by
  rintro (_ | p) (_ | q) h
  · rfl
  · cases h
  · cases h
  · rw [mP_inj he (Option.some.inj h)]
theorem mL_inj (he : Function.Injective e) : Function.Injective (mL e) := by
  rintro (p | s) (q | t) h
  · rw [mC_inj he (Sum.inl.inj h)]
  · cases h
  · cases h
  · rw [Sum.inr.inj h]

def mvO (e : α → ι) (R : Pt α → Pt α → Pt α → Pt α → α × Fin 3 → Prop) : Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop :=
  fun x y z m c => ∃ x' y' z' m' c', x = mP e x' ∧ y = mP e y' ∧ z = mP e z' ∧ m = mP e m' ∧ c = mC e c' ∧ R x' y' z' m' c'

theorem mvO_iff (he : Function.Injective e) {R x y z m c} : mvO e R (mP e x) (mP e y) (mP e z) (mP e m) (mC e c) ↔ R x y z m c := by
  constructor
  · rintro ⟨x', y', z', m', c', h1, h2, h3, h4, h5, h⟩
    rw [mP_inj he h1, mP_inj he h2, mP_inj he h3, mP_inj he h4, mC_inj he h5]; exact h
  · intro h; exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩

theorem mP_ex {x : Pt ι} (h : x.1 ∈ Set.range e) : ∃ x', x = mP e x' := by
  obtain ⟨a, ha⟩ := h; exact ⟨(a, x.2), Prod.ext ha.symm rfl⟩
theorem mC_ex {x : ι × Fin 3} (h : x.1 ∈ Set.range e) : ∃ x', x = mC e x' := by
  obtain ⟨a, ha⟩ := h; exact ⟨(a, x.2), Prod.ext ha.symm rfl⟩

theorem mvO_OL (he : Function.Injective e) {R} (H : OL Set.univ R) : OL (Set.range e) (mvO e R) where
  sw1 := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact (mvO_iff he).mpr (H.sw1 h)
  sw2 := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact (mvO_iff he).mpr (H.sw2 h)
  mem := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  ne := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩
    obtain ⟨a, b, c, d⟩ := H.ne h
    exact ⟨he.ne a, he.ne b, he.ne c, he.ne d⟩
  ex := by
    intro x y z hx hy hz h1 h2 h3
    obtain ⟨x, rfl⟩ := mP_ex hx; obtain ⟨y, rfl⟩ := mP_ex hy; obtain ⟨z, rfl⟩ := mP_ex hz
    obtain ⟨m, c, h⟩ := H.ex (x := x) (y := y) (z := z) trivial trivial trivial (fun h => h1 (congrArg e h)) (fun h => h2 (congrArg e h)) (fun h => h3 (congrArg e h))
    exact ⟨_, _, (mvO_iff he).mpr h⟩
  un := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, h2, h3, rfl, rfl, h'⟩
    obtain rfl := mP_inj he h1; obtain rfl := mP_inj he h2; obtain rfl := mP_inj he h3
    obtain ⟨rfl, rfl⟩ := H.un h h'; exact ⟨rfl, rfl⟩
  pex := by
    intro x y z hx hy hz h1 h2 h3
    obtain ⟨x, rfl⟩ := mP_ex hx; obtain ⟨y, rfl⟩ := mP_ex hy; obtain ⟨z, rfl⟩ := mP_ex hz
    obtain ⟨m, c, h⟩ := H.pex (x := x) (y := y) (m := z) trivial trivial trivial (fun h => h1 (congrArg e h)) (fun h => h2 (congrArg e h)) (fun h => h3 (congrArg e h))
    exact ⟨_, _, (mvO_iff he).mpr h⟩
  pun := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, h2, rfl, h3, rfl, h'⟩
    obtain rfl := mP_inj he h1; obtain rfl := mP_inj he h2; obtain rfl := mP_inj he h3
    rw [H.pun h h']
  cex := by
    intro x y z hx hy hz h1 h2 h3
    obtain ⟨x, rfl⟩ := mP_ex hx; obtain ⟨y, rfl⟩ := mP_ex hy; obtain ⟨z, rfl⟩ := mC_ex hz
    obtain ⟨m, c, h⟩ := H.cex (x := x) (m := y) (c := z) trivial trivial trivial (fun h => h1 (congrArg e h)) (fun h => h2 (congrArg e h)) (fun h => h3 (congrArg e h))
    exact ⟨_, _, (mvO_iff he).mpr h⟩
  cun := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, rfl, rfl, h2, h3, h'⟩
    obtain rfl := mP_inj he h1; obtain rfl := mP_inj he h2; obtain rfl := mC_inj he h3
    rcases H.cun h h' with rfl | rfl
    exacts [.inl rfl, .inr rfl]

def mv (e : α → ι) (R : Rel α) : Rel ι :=
  fun x y z m c => ∃ x' y' z' m' c', x = mQ e x' ∧ y = mQ e y' ∧ z = mQ e z' ∧ m = mM e m' ∧ c = mL e c' ∧ R x' y' z' m' c'

theorem mv_iff (he : Function.Injective e) {R x y z m c} : mv e R (mQ e x) (mQ e y) (mQ e z) (mM e m) (mL e c) ↔ R x y z m c := by
  constructor
  · rintro ⟨x', y', z', m', c', h1, h2, h3, h4, h5, h⟩
    rw [mQ_inj he h1, mQ_inj he h2, mQ_inj he h3, mM_inj he h4, mL_inj he h5]; exact h
  · intro h; exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩

theorem mQ_ex {x : Q ι} (h : In (Set.range e) x) : ∃ x', x = mQ e x' := by
  rcases x with p | s
  · obtain ⟨p', rfl⟩ := mP_ex (h p.1 rfl); exact ⟨.inl p', rfl⟩
  · exact ⟨.inr s, rfl⟩

theorem grp_mQ (x : Q α) : grp (mQ e x) = (grp x).map e := by rcases x with p | s <;> rfl

theorem ho_mQ (he : Function.Injective e) {a : α} {x : Q α} : Ho (id : ι → ι) (e a) (mQ e x) ↔ Ho (id : α → α) a x := by
  rcases x with p | s
  · constructor
    · intro h b hb; cases hb; exact he (h _ rfl)
    · intro h b hb; cases hb; exact congrArg e (h _ rfl)
  · exact ⟨fun _ b hb => (by cases hb), fun _ b hb => (by cases hb)⟩

theorem sep_mQ (he : Function.Injective e) {x y : Q α} : Sep (id : ι → ι) (mQ e x) (mQ e y) ↔ Sep (id : α → α) x y := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    rcases x with p | s
    · rcases y with q | t
      · cases h1; cases h2; exact ⟨p.1, q.1, rfl, rfl, fun h => h3 (congrArg e h)⟩
      · cases h2
    · cases h1
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨e a, e b, by rw [grp_mQ, h1]; rfl, by rw [grp_mQ, h2]; rfl, he.ne h3⟩

theorem in_mQ (x : Q α) : In (Set.range e) (mQ e x) := by
  rcases x with p | s
  · intro b hb; cases hb; exact ⟨_, rfl⟩
  · intro b hb; cases hb

theorem mv_mp (he : Function.Injective e) {R x y z} {p : Pt α} {c} : mv e R (mQ e x) (mQ e y) (mQ e z) (some (mP e p)) (mL e c) ↔ R x y z (some p) c := mv_iff he (m := some p)

theorem triv (x : Q α) : In Set.univ x := fun _ _ => trivial

theorem mv_RP (he : Function.Injective e) {R} (H : RP Set.univ (id : α → α) R) : RP (Set.range e) (id : ι → ι) (mv e R) where
  sw1 := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact (mv_iff he).mpr (H.sw1 h)
  sw2 := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact (mv_iff he).mpr (H.sw2 h)
  inB := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact in_mQ x
  memB := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, rfl, h⟩
    rcases m with _ | p
    · cases hm
    · cases hm; exact ⟨_, rfl⟩
  clB := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, hc, h⟩
    rcases c with d | j
    · cases hc; exact ⟨_, rfl⟩
    · cases hc
  ne := by rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩; exact (mQ_inj he).ne (H.ne h)
  good := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩
    exact (H.good h).imp (sep_mQ he).mpr (Or.imp (sep_mQ he).mpr (sep_mQ he).mpr)
  hole := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, rfl, h⟩ ⟨h1, h2⟩
    rcases m with _ | p
    · cases hm
    · cases hm; exact H.hole h ⟨(ho_mQ he).mp h1, (ho_mQ he).mp h2⟩
  cl1 := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩
    rcases m with _ | p
    · cases hm
    rcases c with d | j
    · cases hm; cases hc; exact he.ne (H.cl1 h)
    · cases hc
  cl1' := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩ hd
    rcases m with _ | p
    · cases hm
    rcases c with d | j
    · cases hm; cases hc; exact absurd (he hd) (H.cl1 h)
    · cases hc
  cl2 := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩ hd
    rcases m with _ | p
    · cases hm
    rcases c with d | j
    · cases hc
    · cases hm; exact H.cl2 h ((ho_mQ he).mp hd)
  fr := by
    rintro _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, rfl, h⟩
    rcases m with _ | p
    · exact (sep_mQ he).mpr (H.fr h)
    · cases hm
  fr1 := by
    rintro _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩ hd
    rcases m with _ | p
    · rcases c with d | j
      · cases hc; exact H.fr1 h ((ho_mQ he).mp hd)
      · cases hc
    · cases hm
  fr2 := by
    rintro _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩
    rcases m with _ | p
    · rcases c with d | j
      · cases hc
      · exact H.fr2 h
    · cases hm
  ex := by
    intro x y z hx hy hz h1 h2 h3 hs
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨y, rfl⟩ := mQ_ex hy; obtain ⟨z, rfl⟩ := mQ_ex hz
    obtain ⟨m, c, h⟩ := H.ex (triv x) (triv y) (triv z) (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) (fun h => h3 (by rw [h]))
      (hs.imp (sep_mQ he).mp (Or.imp (sep_mQ he).mp (sep_mQ he).mp))
    exact ⟨_, _, (mv_iff he).mpr h⟩
  un := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, h2, h3, rfl, rfl, h'⟩
    obtain rfl := mQ_inj he h1; obtain rfl := mQ_inj he h2; obtain rfl := mQ_inj he h3
    obtain ⟨rfl, rfl⟩ := H.un h h'; exact ⟨rfl, rfl⟩
  pex := by
    intro x y p hx hy hp h1 h2
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨y, rfl⟩ := mQ_ex hy; obtain ⟨p, rfl⟩ := mP_ex hp
    obtain ⟨z, c, h⟩ := H.pex (p := p) (triv x) (triv y) trivial (fun h => h1 (by rw [h])) (fun h => h2 ⟨(ho_mQ he).mpr h.1, (ho_mQ he).mpr h.2⟩)
    exact ⟨_, _, (mv_iff he).mpr h⟩
  pexF := by
    intro x y hx hy hs
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨y, rfl⟩ := mQ_ex hy
    obtain ⟨z, c, h⟩ := H.pexF (triv x) (triv y) ((sep_mQ he).mp hs)
    exact ⟨_, _, (mv_iff he).mpr h⟩
  pun := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, h2, rfl, h3, rfl, h'⟩
    obtain rfl := mQ_inj he h1; obtain rfl := mQ_inj he h2; obtain rfl := mM_inj he h3
    rw [H.pun h h']
  cex1 := by
    intro x p c hx hp hc h1
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨p, rfl⟩ := mP_ex hp; obtain ⟨c, rfl⟩ := mC_ex hc
    obtain ⟨y, z, h⟩ := H.cex1 (p := p) (c := c) (triv x) trivial trivial (fun h => h1 (congrArg e h))
    exact ⟨_, _, (mv_iff he).mpr h⟩
  cex2 := fun _ _ _ h1 h2 => absurd h2 h1
  cex3 := by
    intro x p j hx hp h1
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨p, rfl⟩ := mP_ex hp
    obtain ⟨y, z, h⟩ := H.cex3 (p := p) (j := j) (triv x) trivial (fun h => h1 ((ho_mQ he).mpr h))
    exact ⟨_, _, (mv_iff he).mpr h⟩
  cexF := by
    intro x c hx hc h1
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨c, rfl⟩ := mC_ex hc
    obtain ⟨y, z, h⟩ := H.cexF (c := c) (triv x) trivial (fun h => h1 ((ho_mQ he).mpr h))
    exact ⟨_, _, (mv_iff he).mpr h⟩
  cun := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, rfl, rfl, h2, h3, h'⟩
    obtain rfl := mQ_inj he h1; obtain rfl := mM_inj he h2; obtain rfl := mL_inj he h3
    rcases H.cun h h' with rfl | rfl
    exacts [.inl rfl, .inr rfl]

end
end Kirk
