import conjectures.large_sets_kirkman.Glue2
import conjectures.large_sets_kirkman.GlueO
import conjectures.large_sets_kirkman.Trunc

/-! The recursion, for blocks named by their sizes. -/
namespace Kirk
section
variable {α ι : Type*} {e : α → ι}

theorem mv_LK (he : Function.Injective e) {R} (H : LK (Set.univ : Set α) R) : LK (Set.range e) (mv e R) where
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
  cl1 := by
    rintro _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩
    rcases m with _ | p
    · cases hm
    rcases c with d | j
    · cases hm; cases hc; exact he.ne (H.cl1 h)
    · cases hc
  fr2 := by
    rintro _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, hm, hc, h⟩
    rcases m with _ | p
    · rcases c with d | j
      · cases hc
      · cases hc; exact H.fr2 h
    · cases hm
  ex := by
    intro x y z hx hy hz h1 h2 h3
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨y, rfl⟩ := mQ_ex hy; obtain ⟨z, rfl⟩ := mQ_ex hz
    obtain ⟨m, c, h⟩ := H.ex (triv x) (triv y) (triv z) (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) (fun h => h3 (by rw [h]))
    exact ⟨_, _, (mv_iff he).mpr h⟩
  un := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, h2, h3, rfl, rfl, h'⟩
    obtain rfl := mQ_inj he h1; obtain rfl := mQ_inj he h2; obtain rfl := mQ_inj he h3
    obtain ⟨rfl, rfl⟩ := H.un h h'; exact ⟨rfl, rfl⟩
  pex := by
    intro x y p hx hy hp h1
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨y, rfl⟩ := mQ_ex hy; obtain ⟨p, rfl⟩ := mP_ex hp
    obtain ⟨z, c, h⟩ := H.pex (p := p) (triv x) (triv y) trivial (fun h => h1 (by rw [h]))
    exact ⟨_, _, (mv_iff he).mpr h⟩
  pexF := by
    intro x y hx hy h1
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨y, rfl⟩ := mQ_ex hy
    obtain ⟨z, c, h⟩ := H.pexF (triv x) (triv y) (fun h => h1 (by rw [h]))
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
  cex3 := by
    intro x p j hx hp
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨p, rfl⟩ := mP_ex hp
    obtain ⟨y, z, h⟩ := H.cex3 (p := p) (j := j) (triv x) trivial
    exact ⟨_, _, (mv_iff he).mpr h⟩
  cexF := by
    intro x c hx hc
    obtain ⟨x, rfl⟩ := mQ_ex hx; obtain ⟨c, rfl⟩ := mC_ex hc
    obtain ⟨y, z, h⟩ := H.cexF (c := c) (triv x) trivial
    exact ⟨_, _, (mv_iff he).mpr h⟩
  cexF' := by
    intro x hx
    obtain ⟨x, rfl⟩ := mQ_ex hx
    obtain ⟨y, z, h⟩ := H.cexF' (triv x)
    exact ⟨_, _, (mv_iff he).mpr h⟩
  cun := by
    rintro _ _ _ _ _ _ _ ⟨x, y, z, m, c, rfl, rfl, rfl, rfl, rfl, h⟩ ⟨x', y', z', m', c', h1, rfl, rfl, h2, h3, h'⟩
    obtain rfl := mQ_inj he h1; obtain rfl := mM_inj he h2; obtain rfl := mL_inj he h3
    rcases H.cun h h' with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  st := (mv_iff he).mpr H.st
end

/-- first kind on `k` groups: OLKF(6^k) -/
def F1 (k : ℕ) : Prop := ∃ R, OL (Set.univ : Set (Fin k)) R
/-- second kind on `k` groups: RPCS(6^k : 3) -/
def F2 (k : ℕ) : Prop := ∃ R, RP (Set.univ : Set (Fin k)) id R
/-- large set of Kirkman triple systems on 6k + 3 points -/
def L (k : ℕ) : Prop := ∃ R, LK (Set.univ : Set (Fin k)) R

section
variable {ι : Type*}

theorem embed (B : Set ι) (hB : B.Finite) : ∃ e : Fin B.ncard → ι, Function.Injective e ∧ Set.range e = B := by
  have := hB.fintype
  have h : Fintype.card B = B.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
  let f := (Fintype.equivFinOfCardEq h).symm
  exact ⟨fun i => (f i).1, fun i j hij => f.injective (Subtype.ext hij), by
    ext x; exact ⟨fun ⟨i, hi⟩ => hi ▸ (f i).2, fun hx => ⟨f.symm ⟨x, hx⟩, by simp⟩⟩⟩

theorem F1.on {B : Set ι} (hB : B.Finite) (h : F1 B.ncard) : ∃ R, OL B R := by
  obtain ⟨R, H⟩ := h
  obtain ⟨e, he, hr⟩ := embed B hB
  exact ⟨_, hr ▸ mvO_OL he H⟩
theorem F2.on {B : Set ι} (hB : B.Finite) (h : F2 B.ncard) : ∃ R, RP B (id : ι → ι) R := by
  obtain ⟨R, H⟩ := h
  obtain ⟨e, he, hr⟩ := embed B hB
  exact ⟨_, hr ▸ mv_RP he H⟩
theorem L.on {B : Set ι} (hB : B.Finite) (h : L B.ncard) : ∃ R, LK B R := by
  obtain ⟨R, H⟩ := h
  obtain ⟨e, he, hr⟩ := embed B hB
  exact ⟨_, hr ▸ mv_LK he H⟩

theorem F1.of [Finite ι] {R} (H : OL (Set.univ : Set ι) R) : F1 (Nat.card ι) := by
  let f := Finite.equivFin ι
  exact ⟨_, f.surjective.range_eq ▸ mvO_OL f.injective H⟩
theorem F2.of [Finite ι] {R} (H : RP (Set.univ : Set ι) id R) : F2 (Nat.card ι) := by
  let f := Finite.equivFin ι
  exact ⟨_, f.surjective.range_eq ▸ mv_RP f.injective H⟩
theorem L.of [Finite ι] {R} (H : LK (Set.univ : Set ι) R) : L (Nat.card ι) := by
  let f := Finite.equivFin ι
  exact ⟨_, f.surjective.range_eq ▸ mv_LK f.injective H⟩

theorem fin_small {k : ℕ} (hk : k ≤ 2) (a b c : Fin k) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : False := by omega

theorem F1.small {k : ℕ} (hk : k ≤ 2) : F1 k := ⟨fun _ _ _ _ _ => False,
  { sw1 := False.elim, sw2 := False.elim, mem := False.elim, ne := False.elim
    ex := fun _ _ _ h1 h2 h3 => (fin_small hk _ _ _ h1 h2 h3).elim
    un := False.elim
    pex := fun _ _ _ h1 h2 h3 => (fin_small hk _ _ _ h1 h2 h3).elim
    pun := False.elim
    cex := fun _ _ _ h1 h2 h3 => (fin_small hk _ _ _ h1 h2 h3).elim
    cun := False.elim }⟩

theorem F2.small {k : ℕ} (hk : k ≤ 1) : F2 k := by
  have e : ∀ a b : Fin k, a = b := fun a b => by omega
  have s : ∀ x y : Q (Fin k), ¬ Sep id x y := fun _ _ ⟨a, b, _, _, h⟩ => h (e a b)
  have o : ∀ a (x : Q (Fin k)), Ho id a x := fun a x b _ => e b a
  exact ⟨fun _ _ _ _ _ => False,
  { sw1 := False.elim, sw2 := False.elim, inB := False.elim, memB := False.elim, clB := False.elim, ne := False.elim, good := False.elim
    hole := False.elim, cl1 := False.elim, cl1' := False.elim, cl2 := False.elim, fr := False.elim, fr1 := False.elim, fr2 := id
    ex := fun _ _ _ _ _ _ h => (h.elim (s _ _) (Or.rec (s _ _) (s _ _))).elim
    un := False.elim
    pex := fun _ _ _ _ h => (h ⟨o _ _, o _ _⟩).elim
    pexF := fun _ _ h => (s _ _ h).elim
    pun := False.elim
    cex1 := fun _ _ _ h => (h (e _ _)).elim
    cex2 := fun _ _ _ h => (h (e _ _)).elim
    cex3 := fun _ _ h => (h (o _ _)).elim
    cexF := fun _ _ h => (h (o _ _)).elim
    cun := False.elim }⟩

variable [Finite ι] {κ : Type*} {part : ι → κ} {D : Set (Set (Option ι))}

/-- **Theorem A** by sizes -/
theorem glue_sizes (H : Des part D) (h1 : ∀ B ∈ D, none ∉ B → F1 (low B).ncard) (h2 : ∀ B ∈ D, none ∈ B → F2 (low B).ncard) :
    ∃ R, RP (Set.univ : Set ι) part R := by
  classical
  have a : ∀ B, ∃ O, B ∈ D → none ∉ B → OL (low B) O := fun B => by
    by_cases h : B ∈ D ∧ none ∉ B
    · obtain ⟨O, hO⟩ := (h1 B h.1 h.2).on (Set.toFinite _); exact ⟨O, fun _ _ => hO⟩
    · exact ⟨fun _ _ _ _ _ => False, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  have b : ∀ B, ∃ P, B ∈ D → none ∈ B → RP (low B) (id : ι → ι) P := fun B => by
    by_cases h : B ∈ D ∧ none ∈ B
    · obtain ⟨O, hO⟩ := (h2 B h.1 h.2).on (Set.toFinite _); exact ⟨O, fun _ _ => hO⟩
    · exact ⟨fun _ _ _ _ _ => False, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose O hO using a
  choose P hP using b
  exact ⟨_, glued_RP (O := O) (P := P) ⟨H, hO, hP⟩⟩

/-- **Theorem C** by sizes -/
theorem fill_sizes {R} (hR : RP (Set.univ : Set ι) part R) (i0 : κ) (h : ∀ i, L (lay part i).ncard) : L (Nat.card ι) := by
  choose R' hR' using fun i => (h i).on (Set.toFinite _)
  exact L.of (fill_LK hR hR' i0)

/-- **Theorem B** by sizes, without infinity -/
theorem glueO_sizes (H : Des (id : ι → ι) D) (h1 : ∀ B ∈ D, F1 (low B).ncard) : F1 (Nat.card ι) := by
  have a : ∀ B : Set ι, ∃ O, B ∈ low '' D → OL B O := fun B => by
    by_cases h : B ∈ low '' D
    · obtain ⟨B', hB, rfl⟩ := h
      obtain ⟨O, hO⟩ := (h1 B' hB).on (Set.toFinite _); exact ⟨O, fun _ => hO⟩
    · exact ⟨fun _ _ _ _ _ => False, fun h3 => absurd h3 h⟩
  choose O hO using a
  refine F1.of (gluedO (D := low '' D) (O := O) ?_ ?_ hO)
  · rintro _ _ u v w ⟨B, hB, rfl⟩ ⟨B', hB', rfl⟩ n1 n2 n3 a b c a' b' c'
    rw [H.un hB hB' (u := some u) (v := some v) (w := some w) (by simpa using n1) (by simpa using n2) (by simpa using n3) a b c a' b' c']
  · intro u v w n1 n2 n3
    obtain ⟨B, hB, a, b, c⟩ := H.ex (u := some u) (v := some v) (w := some w) (by simpa using n1) (by simpa using n2) (by simpa using n3)
      (fun ⟨a, ha⟩ => n1 ((ha u (.inl rfl)).trans (ha v (.inr (.inl rfl))).symm))
    exact ⟨_, ⟨B, hB, rfl⟩, a, b, c⟩

/-- **Theorem B** by sizes, with infinity -/
theorem glueO_sizes' (H : Des (id : ι → ι) D) (h1 : ∀ B ∈ D, F1 B.ncard) : F1 (Nat.card ι + 1) := by
  have a : ∀ B : Set (Option ι), ∃ O, B ∈ D → OL B O := fun B => by
    by_cases h : B ∈ D
    · obtain ⟨O, hO⟩ := (h1 B h).on (Set.toFinite _); exact ⟨O, fun _ => hO⟩
    · exact ⟨fun _ _ _ _ _ => False, fun h3 => absurd h3 h⟩
  choose O hO using a
  rw [← Finite.card_option]
  refine F1.of (gluedO (D := D) (O := O) H.un ?_ hO)
  intro u v w n1 n2 n3
  refine H.ex n1 n2 n3 ?_
  rintro ⟨a, ha⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := two_some n1 n2 n3
  exact hpq ((ha p hp).trans (ha q hq).symm)

end
end Kirk
