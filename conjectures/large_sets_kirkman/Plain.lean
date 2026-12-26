import conjectures.large_sets_kirkman.Small

/-! Large sets of Kirkman systems in plain words, and the way there from `L`. -/
namespace Kirk

/-- A timetable `K` for `v` girls: a set of days, a day is a set of groups of three. Every day each girl is in exactly one group,
and any two girls are in one group exactly once in the whole timetable. -/
def IsKirkman (v : ℕ) (K : Set (Set (Finset (Fin v)))) : Prop :=
  (∀ D ∈ K, (∀ t ∈ D, t.card = 3) ∧ ∀ x, ∃! t, t ∈ D ∧ x ∈ t) ∧
  ∀ x y, x ≠ y → ∃! p : Set (Finset (Fin v)) × Finset (Fin v), p.1 ∈ K ∧ p.2 ∈ p.1 ∧ x ∈ p.2 ∧ y ∈ p.2

/-- A set of timetables such that every three girls are a group in exactly one of them. -/
def IsLargeSet (v : ℕ) (S : Set (Set (Set (Finset (Fin v))))) : Prop :=
  (∀ K ∈ S, IsKirkman v K) ∧ ∀ t : Finset (Fin v), t.card = 3 → ∃! K, K ∈ S ∧ ∃ D ∈ K, t ∈ D

section
variable {k v : ℕ} {R : Rel (Fin k)} (e : Q (Fin k) ≃ Fin v)

def day (R : Rel (Fin k)) (m : Option (Pt (Fin k))) (c : (Fin k × Fin 3) ⊕ Fin 4) : Set (Finset (Fin v)) := {t | ∃ x y z, R x y z m c ∧ t = {e x, e y, e z}}
def week (R : Rel (Fin k)) (m : Option (Pt (Fin k))) : Set (Set (Finset (Fin v))) := {D | ∃ c x y z, R x y z m c ∧ D = day e R m c}

variable (H : LK Set.univ R)
include H

theorem LK.ne3 {x y z m c} (h : R x y z m c) : x ≠ y ∧ x ≠ z ∧ y ≠ z := ⟨H.ne h, H.ne (H.sw2 h), H.ne (H.sw2 (H.sw1 h))⟩

/-- the same triple in any order -/
theorem LK.perm {x y z m c a b} (h : R x y z m c) (hab : a ≠ b) (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) :
    ∃ d, R a b d m c ∧ ({e x, e y, e z} : Finset (Fin v)) = {e a, e b, e d} := by
  have s1 := H.sw1 h
  have s2 := H.sw2 h
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try exact absurd rfl hab
  · exact ⟨z, h, rfl⟩
  · exact ⟨y, s2, by ext; simp; tauto⟩
  · exact ⟨z, s1, by ext; simp; tauto⟩
  · exact ⟨x, H.sw2 s1, by ext; simp; tauto⟩
  · exact ⟨y, H.sw1 s2, by ext; simp; tauto⟩
  · exact ⟨x, H.sw2 (H.sw1 s2), by ext; simp; tauto⟩

theorem LK.pair {t : Finset (Fin v)} {m c} (h : t ∈ day e R m c) {a b : Q (Fin k)} (hab : a ≠ b) (ha : e a ∈ t) (hb : e b ∈ t) : ∃ d, R a b d m c ∧ t = {e a, e b, e d} := by
  obtain ⟨x, y, z, h, rfl⟩ := h
  exact H.perm e h hab (by simpa using ha) (by simpa using hb)

theorem LK.uniq {t : Finset (Fin v)} {m c m' c'} (h : t ∈ day e R m c) (h' : t ∈ day e R m' c') : m = m' ∧ c = c' := by
  obtain ⟨x, y, z, h, rfl⟩ := h
  obtain ⟨n1, n2, n3⟩ := H.ne3 h
  obtain ⟨d, h1, h2⟩ := H.pair e h' n1 (by simp) (by simp)
  have : z = d := by
    have h3 : e z ∈ ({e x, e y, e d} : Finset (Fin v)) := h2 ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff] at h3
    rcases h3 with h3 | h3 | h3
    exacts [absurd h3.symm n2, absurd h3.symm n3, h3]
  exact H.un h (this ▸ h1)

theorem LK.cover {x y z m c} (h : R x y z m c) (a : Q (Fin k)) : ∃ b d, R a b d m c := by
  have i : ∀ x : Q (Fin k), In Set.univ x := fun _ _ _ => trivial
  rcases m with _ | p <;> rcases c with c | j
  · exact H.cexF (i a) trivial
  · obtain rfl := H.fr2 h; exact H.cexF' (i a)
  · exact H.cex1 (i a) trivial trivial (H.cl1 h)
  · exact H.cex3 (i a) trivial

theorem week_ok (m) : IsKirkman v (week e R m) := by
  have i : ∀ x : Q (Fin k), In Set.univ x := fun _ _ _ => trivial
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, x, y, z, h, rfl⟩
    refine ⟨?_, fun a => ?_⟩
    · rintro _ ⟨x, y, z, h, rfl⟩
      obtain ⟨n1, n2, n3⟩ := H.ne3 h
      exact Finset.card_eq_three.mpr ⟨_, _, _, e.injective.ne n1, e.injective.ne n2, e.injective.ne n3, rfl⟩
    · obtain ⟨b, d, h1⟩ := H.cover h (e.symm a)
      refine ⟨{a, e b, e d}, ⟨⟨_, _, _, h1, by simp⟩, by simp⟩, ?_⟩
      rintro t ⟨⟨x', y', z', h2, rfl⟩, ha⟩
      obtain ⟨b', hb', hne⟩ : ∃ b', (b' = x' ∨ b' = y' ∨ b' = z') ∧ e.symm a ≠ b' := by
        by_cases hx : e.symm a = x'
        · exact ⟨y', .inr (.inl rfl), hx ▸ H.ne h2⟩
        · exact ⟨x', .inl rfl, hx⟩
      obtain ⟨d', h3, h4⟩ := H.perm e h2 hne (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp) hb'
      rw [h4, Equiv.apply_symm_apply]
      rcases H.cun h1 h3 with rfl | rfl
      · rw [H.pun h1 h3]
      · have := H.pun (H.sw2 h1) h3
        rw [← this]; ext; simp; tauto
  · intro a b hab
    have hab' : e.symm a ≠ e.symm b := e.symm.injective.ne hab
    obtain ⟨d, c, h⟩ : ∃ d c, R (e.symm a) (e.symm b) d m c := by
      rcases m with _ | p
      · exact H.pexF (i _) (i _) hab'
      · exact H.pex (i _) (i _) trivial hab'
    refine ⟨(day e R m c, {a, b, e d}), ⟨⟨c, _, _, _, h, rfl⟩, ⟨_, _, _, h, by simp⟩, by simp, by simp⟩, ?_⟩
    rintro ⟨_, t⟩ ⟨⟨c', _, _, _, _, rfl⟩, ht, ha, hb⟩
    obtain ⟨d', h1, h2⟩ := H.pair e ht hab' (by simpa using ha) (by simpa using hb)
    obtain rfl := H.pun h h1
    obtain ⟨-, rfl⟩ := H.un h h1
    simp only [Equiv.apply_symm_apply] at h2
    rw [h2]

theorem large_ok : IsLargeSet v (Set.range (week e R)) := by
  refine ⟨by rintro _ ⟨m, rfl⟩; exact week_ok e H m, fun t ht => ?_⟩
  obtain ⟨a, b, d, n1, n2, n3, rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨m, c, h⟩ := H.ex (x := e.symm a) (y := e.symm b) (z := e.symm d) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (e.symm.injective.ne n1) (e.symm.injective.ne n2) (e.symm.injective.ne n3)
  have hd : ({a, b, d} : Finset (Fin v)) ∈ day e R m c := ⟨_, _, _, h, by simp⟩
  refine ⟨week e R m, ⟨⟨m, rfl⟩, _, ⟨c, _, _, _, h, rfl⟩, hd⟩, ?_⟩
  rintro _ ⟨⟨m', rfl⟩, _, ⟨c', _, _, _, _, rfl⟩, h'⟩
  rw [(H.uniq e hd h').1]
end

theorem L.plain {k : ℕ} (h : L k) : ∃ S, IsLargeSet (6 * k + 3) S := by
  obtain ⟨R, H⟩ := h
  exact ⟨_, large_ok (Fintype.equivFinOfCardEq (by simp [mul_comm])) H⟩

end Kirk
