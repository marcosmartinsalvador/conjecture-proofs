import conjectures.large_sets_kirkman.Glue

/-! The glued relation has all the properties of the second kind with holes. -/
namespace Kirk
variable {ι κ : Type*} {part : ι → κ} {D : Set (Set (Option ι))}
  {O : Set (Option ι) → Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop} {P : Set (Option ι) → Rel ι}

theorem sep_id {x y : Q ι} (h : Sep part x y) : Sep (id : ι → ι) x y := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨a, b, h1, h2, fun h => h3 (congrArg part h)⟩

theorem ho_id {x : Q ι} {a : ι} (h : Ho (id : ι → ι) a x) : Ho part a x := fun b hb => congrArg part (h b hb)

theorem not_ho {x : Q ι} {a : ι} (h : ¬ Ho part a x) : ∃ b, grp x = some b ∧ part b ≠ part a := by
  unfold Ho at h; push Not at h; exact h

theorem in_low {B : Set (Option ι)} {x : Q ι} (h : grp x ∈ B) : In (low B) x := by
  intro b hb; rw [hb] at h; exact h

theorem grp_some {x : Q ι} (h : grp x ≠ none) : ∃ x', x = .inl x' := by
  rcases x with x | s
  · exact ⟨x, rfl⟩
  · exact absurd rfl h

theorem in_univ (x : Q ι) : In Set.univ x := fun _ _ => Set.mem_univ _

section
variable (H : Data part D O P)
include H

/-- a block through infinity and two groups in different layers -/
theorem blk2 {a b : ι} (h : part a ≠ part b) : ∃ B ∈ D, none ∈ B ∧ some a ∈ B ∧ some b ∈ B := by
  have hab : a ≠ b := fun e => h (congrArg part e)
  refine H.des.ex (by simp) (by simp) (by simpa using hab) ?_
  rintro ⟨e, he⟩
  exact h ((he a (by simp)).trans (he b (by simp)).symm)

theorem glued_ex {x y z : Q ι} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : Sep part x y ∨ Sep part x z ∨ Sep part y z) : ∃ m c, Glued D O P x y z m c := by
  by_cases hd : grp x ≠ grp y ∧ grp x ≠ grp z ∧ grp y ≠ grp z
  · have nf : ¬ Flat part (grp x) (grp y) (grp z) := by
      rintro ⟨e, he⟩
      rcases hs with ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩ <;>
        exact h3 ((he a (by simp [h1])).trans (he b (by simp [h2])).symm)
    obtain ⟨B, hB, h1, h2, h3⟩ := H.des.ex hd.1 hd.2.1 hd.2.2 nf
    by_cases h0 : none ∈ B
    · obtain ⟨m, c, h⟩ := (H.hP B hB h0).ex (in_low h1) (in_low h2) (in_low h3) hxy hxz hyz (hs.imp sep_id (Or.imp sep_id sep_id))
      exact ⟨m, c, B, hB, .inl ⟨h0, h⟩⟩
    · obtain ⟨x', rfl⟩ := grp_some (x := x) (fun h => h0 (h ▸ h1))
      obtain ⟨y', rfl⟩ := grp_some (x := y) (fun h => h0 (h ▸ h2))
      obtain ⟨z', rfl⟩ := grp_some (x := z) (fun h => h0 (h ▸ h3))
      obtain ⟨m, c, h⟩ := (H.hO B hB h0).ex (x := x') (y := y') (z := z') h1 h2 h3 (by simpa [grp] using hd.1) (by simpa [grp] using hd.2.1) (by simpa [grp] using hd.2.2)
      exact ⟨some m, .inl c, B, hB, .inr ⟨h0, x', y', z', m, c, rfl, rfl, rfl, rfl, rfl, h⟩⟩
  · have : ∃ a b, part a ≠ part b ∧ (some a = grp x ∨ some a = grp y ∨ some a = grp z) ∧ (some b = grp x ∨ some b = grp y ∨ some b = grp z) := by
      rcases hs with ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩ <;> exact ⟨a, b, h3, by simp [h1], by simp [h2]⟩
    obtain ⟨a, b, hab, ha, hb⟩ := this
    have hab' : a ≠ b := fun e => hab (congrArg part e)
    obtain ⟨B, hB, h0, h1, h2⟩ := blk2 H hab
    have all : grp x ∈ B ∧ grp y ∈ B ∧ grp z ∈ B := by
      have hab2 : some a ≠ some b := by simpa using hab'
      push Not at hd
      by_cases e1 : grp x = grp y
      · rw [← e1] at ha hb ⊢
        rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> first | (exact absurd (h.trans h'.symm) hab2) | (rw [← h, ← h']; tauto)
      · by_cases e2 : grp x = grp z
        · rw [← e2] at ha hb ⊢
          rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> first | (exact absurd (h.trans h'.symm) hab2) | (rw [← h, ← h']; tauto)
        · have e3 := hd e1 e2
          rw [← e3] at ha hb ⊢
          rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> first | (exact absurd (h.trans h'.symm) hab2) | (rw [← h, ← h']; tauto)
    obtain ⟨m, c, h⟩ := (H.hP B hB h0).ex (in_low all.1) (in_low all.2.1) (in_low all.2.2) hxy hxz hyz (hs.imp sep_id (Or.imp sep_id sep_id))
    exact ⟨m, c, B, hB, .inl ⟨h0, h⟩⟩

theorem glued_pex {x y : Q ι} {p : Pt ι} (hxy : x ≠ y) (hh : ¬ (Ho part p.1 x ∧ Ho part p.1 y)) : ∃ z c, Glued D O P x y z (some p) c := by
  have hh' : ¬ (Ho (id : ι → ι) p.1 x ∧ Ho (id : ι → ι) p.1 y) := fun h => hh ⟨ho_id h.1, ho_id h.2⟩
  have hb : ∃ b, part b ≠ part p.1 ∧ (grp x = some b ∨ grp y = some b) := by
    by_cases h1 : Ho part p.1 x
    · obtain ⟨b, h2, h3⟩ := not_ho (fun h => hh ⟨h1, h⟩)
      exact ⟨b, h3, .inr h2⟩
    · obtain ⟨b, h2, h3⟩ := not_ho h1
      exact ⟨b, h3, .inl h2⟩
  obtain ⟨b, hb, hb1⟩ := hb
  by_cases hd : grp x ≠ grp y ∧ grp x ≠ some p.1 ∧ grp y ≠ some p.1
  · have nf : ¬ Flat part (grp x) (grp y) (some p.1) := by
      rintro ⟨e, he⟩
      exact hb ((he b (by tauto)).trans (he p.1 (by simp)).symm)
    obtain ⟨B, hB, h1, h2, h3⟩ := H.des.ex hd.1 hd.2.1 hd.2.2 nf
    by_cases h0 : none ∈ B
    · obtain ⟨z, c, h⟩ := (H.hP B hB h0).pex (in_low h1) (in_low h2) h3 hxy hh'
      exact ⟨z, c, B, hB, .inl ⟨h0, h⟩⟩
    · obtain ⟨x', rfl⟩ := grp_some (x := x) (fun h => h0 (h ▸ h1))
      obtain ⟨y', rfl⟩ := grp_some (x := y) (fun h => h0 (h ▸ h2))
      obtain ⟨z, c, h⟩ := (H.hO B hB h0).pex (x := x') (y := y') (m := p) h1 h2 h3 (by simpa [grp] using hd.1) (by simpa [grp] using hd.2.1) (by simpa [grp] using hd.2.2)
      exact ⟨.inl z, .inl c, B, hB, .inr ⟨h0, x', y', z, p, c, rfl, rfl, rfl, rfl, rfl, h⟩⟩
  · obtain ⟨B, hB, h0, h1, h2⟩ := blk2 H hb
    have all : grp x ∈ B ∧ grp y ∈ B := by
      by_cases e1 : grp x = grp y
      · rw [← e1] at hb1 ⊢
        rcases hb1 with h | h <;> rw [h] <;> exact ⟨h1, h1⟩
      · by_cases e2 : grp x = some p.1
        · rcases hb1 with h | h
          · rw [e2] at h; cases h; exact absurd rfl hb
          · rw [e2, h]; exact ⟨h2, h1⟩
        · have e3 : grp y = some p.1 := by by_contra e3; exact hd ⟨e1, e2, e3⟩
          rcases hb1 with h | h
          · rw [e3, h]; exact ⟨h1, h2⟩
          · rw [e3] at h; cases h; exact absurd rfl hb
    obtain ⟨z, c, h⟩ := (H.hP B hB h0).pex (in_low all.1) (in_low all.2) h2 hxy hh'
    exact ⟨z, c, B, hB, .inl ⟨h0, h⟩⟩

theorem glued_cl {x : Q ι} {p : Pt ι} {d : ι × Fin 3} (hdp : d.1 ≠ p.1) (hh : part d.1 ≠ part p.1 ∨ ¬ Ho part p.1 x) :
    ∃ y z, Glued D O P x y z (some p) (.inl d) := by
  by_cases hs : grp x ≠ some p.1 ∧ grp x ≠ some d.1
  · have nf : ¬ Flat part (grp x) (some p.1) (some d.1) := by
      rintro ⟨e, he⟩
      rcases hh with h | h
      · exact h ((he _ (by simp)).trans (he _ (by simp)).symm)
      · obtain ⟨b, h1, h2⟩ := not_ho h
        exact h2 ((he b (by simp [h1])).trans (he _ (by simp)).symm)
    obtain ⟨B, hB, h1, h2, h3⟩ := H.des.ex hs.1 hs.2 (by simpa using hdp.symm) nf
    by_cases h0 : none ∈ B
    · obtain ⟨y, z, h⟩ := (H.hP B hB h0).cex1 (x := x) (p := p) (c := d) (in_low h1) h2 h3 hdp
      exact ⟨y, z, B, hB, .inl ⟨h0, h⟩⟩
    · obtain ⟨x', rfl⟩ := grp_some (x := x) (fun h => h0 (h ▸ h1))
      obtain ⟨y, z, h⟩ := (H.hO B hB h0).cex (x := x') (m := p) (c := d) h1 h2 h3 (by simpa [grp] using hs.1) (by simpa [grp] using hs.2) hdp.symm
      exact ⟨.inl y, .inl z, B, hB, .inr ⟨h0, x', y, z, p, d, rfl, rfl, rfl, rfl, rfl, h⟩⟩
  · have hpd : part d.1 ≠ part p.1 := by
      rcases hh with h | h
      · exact h
      · obtain ⟨b, h1, h2⟩ := not_ho h
        by_cases e : grp x = some p.1
        · rw [e] at h1; cases h1; exact absurd rfl h2
        · have e' : grp x = some d.1 := by by_contra e'; exact hs ⟨e, e'⟩
          rw [e'] at h1; cases h1; exact h2
    obtain ⟨B, hB, h0, h1, h2⟩ := blk2 H hpd
    have hx : grp x ∈ B := by
      by_cases e : grp x = some p.1
      · rw [e]; exact h2
      · have e' : grp x = some d.1 := by by_contra e'; exact hs ⟨e, e'⟩
        rw [e']; exact h1
    obtain ⟨y, z, h⟩ := (H.hP B hB h0).cex1 (x := x) (p := p) (c := d) (in_low hx) h2 h1 hdp
    exact ⟨y, z, B, hB, .inl ⟨h0, h⟩⟩

theorem glued_none {B : Set (Option ι)} {x y z : Q ι} {c} (hB : B ∈ D) (h : KB O P B x y z none c) : none ∈ B := by
  by_contra h0
  obtain ⟨x', y', z', p, d, _, _, _, h4, _⟩ := kb_dis H hB h0 h
  cases h4

/-- **Gluing.** -/
theorem glued_RP : RP Set.univ part (Glued D O P) where
  sw1 := fun ⟨B, hB, h⟩ => ⟨B, hB, kb_sw1 H hB h⟩
  sw2 := fun ⟨B, hB, h⟩ => ⟨B, hB, kb_sw2 H hB h⟩
  inB := fun _ => in_univ _
  memB := fun _ => trivial
  clB := fun _ => trivial
  ne := by
    rintro x y z m c ⟨B, hB, h⟩
    by_cases h0 : none ∈ B
    · exact (H.hP B hB h0).ne (kb_P hB h0 h)
    · obtain ⟨x', y', z', p, d, rfl, rfl, rfl, rfl, rfl, h1, _⟩ := kb_dis H hB h0 h
      intro e; cases e; exact h1 rfl
  good := by
    rintro x y z m c ⟨B, hB, h⟩
    have hx := kb_mem H hB h
    have hy := kb_mem H hB (kb_sw1 H hB h)
    have hz := kb_mem H hB (kb_sw1 H hB (kb_sw2 H hB h))
    by_cases h0 : none ∈ B
    · rcases (H.hP B hB h0).good (kb_P hB h0 h) with ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩
      · exact .inl ⟨a, b, h1, h2, nf2 H hB h0 (h1 ▸ hx) (h2 ▸ hy) h3⟩
      · exact .inr (.inl ⟨a, b, h1, h2, nf2 H hB h0 (h1 ▸ hx) (h2 ▸ hz) h3⟩)
      · exact .inr (.inr ⟨a, b, h1, h2, nf2 H hB h0 (h1 ▸ hy) (h2 ▸ hz) h3⟩)
    · obtain ⟨x', y', z', p, d, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, _⟩ := kb_dis H hB h0 h
      by_cases e : part y'.1 = part x'.1
      · exact .inr (.inl ⟨x'.1, z'.1, rfl, rfl, (nf3 H hB hx hy hz h1 h2 h3 e).symm⟩)
      · exact .inl ⟨x'.1, y'.1, rfl, rfl, fun h => e h.symm⟩
  hole := by
    rintro x y z p c ⟨B, hB, h⟩ ⟨k1, k2⟩
    have hx := kb_mem H hB h
    have hy := kb_mem H hB (kb_sw1 H hB h)
    have hp := kb_memm H hB h
    by_cases h0 : none ∈ B
    · refine (H.hP B hB h0).hole (kb_P hB h0 h) ⟨fun b hb => ?_, fun b hb => ?_⟩
      · by_contra hn; exact nf2 H hB h0 (hb ▸ hx) hp hn (k1 b hb)
      · by_contra hn; exact nf2 H hB h0 (hb ▸ hy) hp hn (k2 b hb)
    · obtain ⟨x', y', z', p', d, rfl, rfl, rfl, h4, rfl, h1, h2, h3, h5, h6, _⟩ := kb_dis H hB h0 h
      cases h4
      exact nf3 H hB hp hx hy h5.symm h6.symm h1 (k1 _ rfl) (k2 _ rfl)
  cl1 := by
    rintro x y z p c ⟨B, hB, h⟩
    by_cases h0 : none ∈ B
    · exact (H.hP B hB h0).cl1 (kb_P hB h0 h)
    · obtain ⟨x', y', z', p', d, rfl, rfl, rfl, h4, h5, h1, h2, h3, _, _, _, h6⟩ := kb_dis H hB h0 h
      cases h4; cases h5; exact h6.symm
  cl1' := by
    rintro x y z p c ⟨B, hB, h⟩ hpc hx'
    have hx := kb_mem H hB h
    have hp := kb_memm H hB h
    have hc := kb_memc H hB h
    by_cases h0 : none ∈ B
    · exact nf2 H hB h0 hc hp ((H.hP B hB h0).cl1 (kb_P hB h0 h)) hpc
    · obtain ⟨x', y', z', p', d, rfl, rfl, rfl, h4, h5', h1, h2, h3, h5, h6, h7, h8⟩ := kb_dis H hB h0 h
      cases h4; cases h5'
      exact nf3 H hB hp hc hx h8 h5.symm h7.symm hpc (hx' _ rfl)
  cl2 := by
    rintro x y z p j ⟨B, hB, h⟩ hx'
    by_cases h0 : none ∈ B
    · obtain ⟨b, h1, h2⟩ := not_ho ((H.hP B hB h0).cl2 (kb_P hB h0 h))
      exact nf2 H hB h0 (h1 ▸ kb_mem H hB h) (kb_memm H hB h) h2 (hx' b h1)
    · obtain ⟨x', y', z', p', d, _, _, _, _, h5, _⟩ := kb_dis H hB h0 h
      cases h5
  fr := by
    rintro x y z c ⟨B, hB, h⟩
    have h0 := glued_none H hB h
    obtain ⟨a, b, h1, h2, h3⟩ := (H.hP B hB h0).fr (kb_P hB h0 h)
    exact ⟨a, b, h1, h2, nf2 H hB h0 (h1 ▸ kb_mem H hB h) (h2 ▸ kb_mem H hB (kb_sw1 H hB h)) h3⟩
  fr1 := by
    rintro x y z c ⟨B, hB, h⟩ hx'
    have h0 := glued_none H hB h
    obtain ⟨b, h1, h2⟩ := not_ho ((H.hP B hB h0).fr1 (kb_P hB h0 h))
    exact nf2 H hB h0 (h1 ▸ kb_mem H hB h) (kb_memc H hB h) h2 (hx' b h1)
  fr2 := by
    rintro x y z j ⟨B, hB, h⟩
    have h0 := glued_none H hB h
    exact (H.hP B hB h0).fr2 (kb_P hB h0 h)
  ex := fun _ _ _ h1 h2 h3 h4 => glued_ex H h1 h2 h3 h4
  un := by
    rintro x y z m c m' c' ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    obtain rfl := eqB_tri H hB hB' h h'
    by_cases h0 : none ∈ B
    · exact (H.hP B hB h0).un (kb_P hB h0 h) (kb_P hB h0 h')
    · rcases h with ⟨h1, _⟩ | ⟨_, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
      · exact absurd h1 h0
      rcases h' with ⟨h1, _⟩ | ⟨_, x2, y2, z2, m2, c2, e1, e2, e3, rfl, rfl, h'⟩
      · exact absurd h1 h0
      cases e1; cases e2; cases e3
      obtain ⟨rfl, rfl⟩ := (H.hO B hB h0).un h h'
      exact ⟨rfl, rfl⟩
  pex := fun _ _ _ h1 h2 => glued_pex H h1 h2
  pexF := by
    rintro x y _ _ ⟨a, b, h1, h2, h3⟩
    obtain ⟨B, hB, h0, ha, hb⟩ := blk2 H h3
    obtain ⟨z, c, h⟩ := (H.hP B hB h0).pexF (x := x) (y := y) (in_low (h1 ▸ ha)) (in_low (h2 ▸ hb)) ⟨a, b, h1, h2, fun e => h3 (congrArg part e)⟩
    exact ⟨z, c, B, hB, .inl ⟨h0, h⟩⟩
  pun := by
    rintro x y z z' m c c' ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    obtain rfl := eqB_pair H hB hB' h h'
    by_cases h0 : none ∈ B
    · exact (H.hP B hB h0).pun (kb_P hB h0 h) (kb_P hB h0 h')
    · rcases h with ⟨h1, _⟩ | ⟨_, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
      · exact absurd h1 h0
      rcases h' with ⟨h1, _⟩ | ⟨_, x2, y2, z2, m2, c2, e1, e2, rfl, e3, rfl, h'⟩
      · exact absurd h1 h0
      cases e1; cases e2; cases e3
      exact congrArg _ ((H.hO B hB h0).pun h h')
  cex1 := fun _ _ _ h => glued_cl H (fun e => h (congrArg part e)) (.inl h)
  cex2 := fun _ _ _ h1 _ h3 => glued_cl H h1 (.inr h3)
  cex3 := by
    intro x p j _ _ hx
    obtain ⟨b, h1, h2⟩ := not_ho hx
    obtain ⟨B, hB, h0, ha, hb⟩ := blk2 H h2
    obtain ⟨y, z, h⟩ := (H.hP B hB h0).cex3 (x := x) (p := p) (j := j) (in_low (h1 ▸ ha)) hb (fun e => h2 (congrArg part (e b h1)))
    exact ⟨y, z, B, hB, .inl ⟨h0, h⟩⟩
  cexF := by
    intro x c _ _ hx
    obtain ⟨b, h1, h2⟩ := not_ho hx
    obtain ⟨B, hB, h0, ha, hb⟩ := blk2 H h2
    obtain ⟨y, z, h⟩ := (H.hP B hB h0).cexF (x := x) (c := c) (in_low (h1 ▸ ha)) hb (fun e => h2 (congrArg part (e b h1)))
    exact ⟨y, z, B, hB, .inl ⟨h0, h⟩⟩
  cun := by
    rintro x y z y' z' m c ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    obtain rfl := eqB_cl H hB hB' h h'
    by_cases h0 : none ∈ B
    · exact (H.hP B hB h0).cun (kb_P hB h0 h) (kb_P hB h0 h')
    · rcases h with ⟨h1, _⟩ | ⟨_, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
      · exact absurd h1 h0
      rcases h' with ⟨h1, _⟩ | ⟨_, x2, y2, z2, m2, c2, e1, rfl, rfl, e2, e3, h'⟩
      · exact absurd h1 h0
      cases e1; cases e2; cases e3
      rcases (H.hO B hB h0).cun h h' with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

end
end Kirk
