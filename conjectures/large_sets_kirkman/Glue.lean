import conjectures.large_sets_kirkman.Basic

/-! Gluing: a 3-design and a block on each of its blocks give the second kind with holes. -/
namespace Kirk
variable {ι κ : Type*}

/-- a block of the first kind, read on the points with the stem -/
def LO (O : Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop) : Rel ι := fun x y z m c =>
  ∃ x' y' z' m' c', x = .inl x' ∧ y = .inl y' ∧ z = .inl z' ∧ m = some m' ∧ c = .inl c' ∧ O x' y' z' m' c'

def low (B : Set (Option ι)) : Set ι := {a | some a ∈ B}

/-- the relation on one block of the design -/
def KB (O : Set (Option ι) → Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop) (P : Set (Option ι) → Rel ι)
    (B : Set (Option ι)) : Rel ι := fun x y z m c =>
  (none ∈ B ∧ P B x y z m c) ∨ (none ∉ B ∧ LO (O B) x y z m c)

def Glued (D : Set (Set (Option ι))) (O : Set (Option ι) → Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop)
    (P : Set (Option ι) → Rel ι) : Rel ι := fun x y z m c => ∃ B ∈ D, KB O P B x y z m c

section
variable {part : ι → κ} {D : Set (Set (Option ι))}
  {O : Set (Option ι) → Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop} {P : Set (Option ι) → Rel ι}
  {B B' : Set (Option ι)} {x y z y' z' : Q ι} {m m' : Option (Pt ι)} {c c' : (ι × Fin 3) ⊕ Fin 4}

structure Data (part : ι → κ) (D : Set (Set (Option ι)))
    (O : Set (Option ι) → Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop) (P : Set (Option ι) → Rel ι) : Prop where
  des : Des part D
  hO : ∀ B ∈ D, none ∉ B → OL (low B) (O B)
  hP : ∀ B ∈ D, none ∈ B → RP (low B) (id : ι → ι) (P B)

variable (H : Data part D O P)
include H

theorem kb_sw1 (hB : B ∈ D) (h : KB O P B x y z m c) : KB O P B y x z m c := by
  rcases h with ⟨h0, h⟩ | ⟨h0, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
  · exact .inl ⟨h0, (H.hP B hB h0).sw1 h⟩
  · exact .inr ⟨h0, y', x', z', m', c', rfl, rfl, rfl, rfl, rfl, (H.hO B hB h0).sw1 h⟩

theorem kb_sw2 (hB : B ∈ D) (h : KB O P B x y z m c) : KB O P B x z y m c := by
  rcases h with ⟨h0, h⟩ | ⟨h0, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
  · exact .inl ⟨h0, (H.hP B hB h0).sw2 h⟩
  · exact .inr ⟨h0, x', z', y', m', c', rfl, rfl, rfl, rfl, rfl, (H.hO B hB h0).sw2 h⟩

theorem kb_mem (hB : B ∈ D) (h : KB O P B x y z m c) : grp x ∈ B := by
  rcases h with ⟨h0, h⟩ | ⟨h0, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
  · have := (H.hP B hB h0).inB h
    rcases hx : grp x with _ | a
    · exact h0
    · exact this a hx
  · exact ((H.hO B hB h0).mem h).1

theorem kb_memm (hB : B ∈ D) {p : Pt ι} (h : KB O P B x y z (some p) c) : some p.1 ∈ B := by
  rcases h with ⟨h0, h⟩ | ⟨h0, x', y', z', m', c', rfl, rfl, rfl, hm, rfl, h⟩
  · exact (H.hP B hB h0).memB h
  · cases hm; exact ((H.hO B hB h0).mem h).2.1

theorem kb_memc (hB : B ∈ D) {c : ι × Fin 3} (h : KB O P B x y z m (.inl c)) : some c.1 ∈ B := by
  rcases h with ⟨h0, h⟩ | ⟨h0, x', y', z', m', c', rfl, rfl, rfl, rfl, hc, h⟩
  · exact (H.hP B hB h0).clB h
  · cases hc; exact ((H.hO B hB h0).mem h).2.2


/-- on a block without infinity the three groups are different, and different from those of the member and the class -/
theorem kb_dis (hB : B ∈ D) (h0 : none ∉ B) (h : KB O P B x y z m c) :
    ∃ (x' y' z' p : Pt ι) (d : ι × Fin 3), x = .inl x' ∧ y = .inl y' ∧ z = .inl z' ∧ m = some p ∧ c = .inl d ∧
      x'.1 ≠ y'.1 ∧ x'.1 ≠ z'.1 ∧ y'.1 ≠ z'.1 ∧ x'.1 ≠ p.1 ∧ y'.1 ≠ p.1 ∧ x'.1 ≠ d.1 ∧ p.1 ≠ d.1 := by
  rcases h with ⟨h1, h⟩ | ⟨_, x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, h⟩
  · exact absurd h1 h0
  · have K := H.hO B hB h0
    have a := K.ne h; have b := K.ne (K.sw2 h); have e := K.ne (K.sw1 h); have f := K.ne (K.sw2 (K.sw1 h))
    exact ⟨x', y', z', m', c', rfl, rfl, rfl, rfl, rfl, a.1, b.1, f.1, a.2.1, e.2.1, a.2.2.1, a.2.2.2⟩

omit H in
theorem kb_P (_hB : B ∈ D) (h0 : none ∈ B) (h : KB O P B x y z m c) : P B x y z m c := by
  rcases h with ⟨_, h⟩ | ⟨h1, _⟩
  · exact h
  · exact absurd h0 h1

theorem nf2 (hB : B ∈ D) (h0 : none ∈ B) {a b : ι} (ha : some a ∈ B) (hb : some b ∈ B) (hab : a ≠ b) : part a ≠ part b := by
  intro h
  refine H.des.nf hB (u := none) (v := some a) (w := some b) (by simp) (by simp) (by simpa using hab) h0 ha hb ⟨a, ?_⟩
  rintro d (h' | h' | h')
  · cases h'
  · cases h'; rfl
  · cases h'; exact h.symm

theorem nf3 (hB : B ∈ D) {a b d : ι} (ha : some a ∈ B) (hb : some b ∈ B) (hd : some d ∈ B) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h1 : part b = part a) : part d ≠ part a := by
  intro h2
  refine H.des.nf hB (u := some a) (v := some b) (w := some d) (by simpa using hab) (by simpa using had) (by simpa using hbd) ha hb hd ⟨a, ?_⟩
  rintro e (h' | h' | h') <;> cases h' <;> first | rfl | assumption

theorem two_of_none (hB : B ∈ D) (h0 : none ∈ B) (h : KB O P B x y z m c) :
    ∃ a b, a ≠ b ∧ some a ∈ B ∧ some b ∈ B ∧ (some a = grp x ∨ some a = grp y ∨ some a = grp z) ∧ (some b = grp x ∨ some b = grp y ∨ some b = grp z) := by
  have hx := kb_mem H hB h
  have hy := kb_mem H hB (kb_sw1 H hB h)
  have hz := kb_mem H hB (kb_sw1 H hB (kb_sw2 H hB h))
  rcases (H.hP B hB h0).good (kb_P hB h0 h) with ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, b, h1, h2, h3⟩
  · exact ⟨a, b, h3, h1 ▸ hx, h2 ▸ hy, by simp [h1], by simp [h2]⟩
  · exact ⟨a, b, h3, h1 ▸ hx, h2 ▸ hz, by simp [h1], by simp [h2]⟩
  · exact ⟨a, b, h3, h1 ▸ hy, h2 ▸ hz, by simp [h1], by simp [h2]⟩

theorem eqB_tri (hB : B ∈ D) (hB' : B' ∈ D) (h : KB O P B x y z m c) (h' : KB O P B' x y z m' c') : B = B' := by
  have hx := kb_mem H hB h
  have hy := kb_mem H hB (kb_sw1 H hB h)
  have hz := kb_mem H hB (kb_sw1 H hB (kb_sw2 H hB h))
  have hx' := kb_mem H hB' h'
  have hy' := kb_mem H hB' (kb_sw1 H hB' h')
  have hz' := kb_mem H hB' (kb_sw1 H hB' (kb_sw2 H hB' h'))
  by_cases hd : grp x ≠ grp y ∧ grp x ≠ grp z ∧ grp y ≠ grp z
  · exact H.des.un hB hB' hd.1 hd.2.1 hd.2.2 hx hy hz hx' hy' hz'
  · have key : ∀ {B m c}, B ∈ D → KB O P B x y z m c → none ∈ B := by
      intro B m c hB h
      by_contra h0
      obtain ⟨x', y', z', p, d, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, _⟩ := kb_dis H hB h0 h
      exact hd ⟨by simpa [grp] using h1, by simpa [grp] using h2, by simpa [grp] using h3⟩
    obtain ⟨a, b, hab, ha, hb, h1, h2⟩ := two_of_none H hB (key hB h) h
    have ha' : some a ∈ B' := by rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> assumption
    have hb' : some b ∈ B' := by rcases h2 with h1 | h1 | h1 <;> rw [h1] <;> assumption
    exact H.des.un hB hB' (u := none) (v := some a) (w := some b) (by simp) (by simp) (by simpa using hab) (key hB h) ha hb (key hB' h') ha' hb'

theorem eqB_pair (hB : B ∈ D) (hB' : B' ∈ D) (h : KB O P B x y z m c) (h' : KB O P B' x y z' m c') : B = B' := by
  have hx := kb_mem H hB h
  have hy := kb_mem H hB (kb_sw1 H hB h)
  have hx' := kb_mem H hB' h'
  have hy' := kb_mem H hB' (kb_sw1 H hB' h')
  rcases m with _ | p
  · have key : ∀ {B z c}, B ∈ D → KB O P B x y z none c → none ∈ B := by
      intro B z c hB h
      by_contra h0
      obtain ⟨x', y', z', p, d, _, _, _, h4, _⟩ := kb_dis H hB h0 h
      cases h4
    obtain ⟨a, b, h1, h2, h3⟩ := (H.hP B hB (key hB h)).fr (kb_P hB (key hB h) h)
    exact H.des.un hB hB' (u := none) (v := some a) (w := some b) (by simp) (by simp) (by simpa using h3) (key hB h) (h1 ▸ hx) (h2 ▸ hy) (key hB' h') (h1 ▸ hx') (h2 ▸ hy')
  · have hp := kb_memm H hB h
    have hp' := kb_memm H hB' h'
    by_cases hd : grp x ≠ grp y ∧ grp x ≠ some p.1 ∧ grp y ≠ some p.1
    · exact H.des.un hB hB' hd.1 hd.2.1 hd.2.2 hx hy hp hx' hy' hp'
    · have key : ∀ {B z c}, B ∈ D → KB O P B x y z (some p) c → none ∈ B := by
        intro B z c hB h
        by_contra h0
        obtain ⟨x', y', z', p', d, rfl, rfl, rfl, h4, rfl, h1, h2, h3, h5, h6, _⟩ := kb_dis H hB h0 h
        cases h4
        exact hd ⟨by simpa [grp] using h1, by simpa [grp] using h5, by simpa [grp] using h6⟩
      have hh := (H.hP B hB (key hB h)).hole (kb_P hB (key hB h) h)
      have : ∃ b, b ≠ p.1 ∧ (some b = grp x ∨ some b = grp y) := by
        by_contra hc
        push Not at hc
        refine hh ⟨fun b hb => ?_, fun b hb => ?_⟩
        · by_contra hn; exact (hc b hn).1 hb.symm
        · by_contra hn; exact (hc b hn).2 hb.symm
      obtain ⟨b, hb, hb1⟩ := this
      have h1 : some b ∈ B := by rcases hb1 with h1 | h1 <;> rw [h1] <;> assumption
      have h2 : some b ∈ B' := by rcases hb1 with h1 | h1 <;> rw [h1] <;> assumption
      exact H.des.un hB hB' (u := none) (v := some b) (w := some p.1) (by simp) (by simp) (by simpa using hb) (key hB h) h1 hp (key hB' h') h2 hp'

theorem eqB_cl (hB : B ∈ D) (hB' : B' ∈ D) (h : KB O P B x y z m c) (h' : KB O P B' x y' z' m c) : B = B' := by
  have hx := kb_mem H hB h
  have hx' := kb_mem H hB' h'
  rcases m with _ | p
  · have key : ∀ {B y z c}, B ∈ D → KB O P B x y z none c → none ∈ B := by
      intro B y z c hB h
      by_contra h0
      obtain ⟨x', y', z', p, d, _, _, _, h4, _⟩ := kb_dis H hB h0 h
      cases h4
    have K := H.hP B hB (key hB h)
    have h1 := kb_P hB (key hB h) h
    rcases c with d | j
    · have h2 := K.fr1 h1
      unfold Ho at h2
      push Not at h2
      obtain ⟨b, h3, h4⟩ := h2
      exact H.des.un hB hB' (u := none) (v := some b) (w := some d.1) (by simp) (by simp) (by simpa using h4) (key hB h) (h3 ▸ hx) (kb_memc H hB h) (key hB' h') (h3 ▸ hx') (kb_memc H hB' h')
    · exact absurd h1 K.fr2
  · have hp := kb_memm H hB h
    have hp' := kb_memm H hB' h'
    rcases c with d | j
    · have hdp : d.1 ≠ p.1 := by
        by_cases h0 : none ∈ B
        · exact (H.hP B hB h0).cl1 (kb_P hB h0 h)
        · obtain ⟨x', y', z', p', d', rfl, rfl, rfl, h4, h5, h1, h2, h3, _, _, _, h6⟩ := kb_dis H hB h0 h
          cases h4; cases h5; exact h6.symm
      have hd := kb_memc H hB h
      have hd' := kb_memc H hB' h'
      by_cases hs : grp x ≠ some p.1 ∧ grp x ≠ some d.1
      · exact H.des.un hB hB' hs.1 hs.2 (by simpa using hdp.symm) hx hp hd hx' hp' hd'
      · have key : ∀ {B y z}, B ∈ D → KB O P B x y z (some p) (.inl d) → none ∈ B := by
          intro B y z hB h
          by_contra h0
          obtain ⟨x', y', z', p', d', rfl, rfl, rfl, h4, h5', h1, h2, h3, h5, h6, h7, _⟩ := kb_dis H hB h0 h
          cases h4; cases h5'
          exact hs ⟨by simpa [grp] using h5, by simpa [grp] using h7⟩
        exact H.des.un hB hB' (u := none) (v := some d.1) (w := some p.1) (by simp) (by simp) (by simpa using hdp) (key hB h) hd hp (key hB' h') hd' hp'
    · have key : ∀ {B y z}, B ∈ D → KB O P B x y z (some p) (.inr j) → none ∈ B := by
        intro B y z hB h
        by_contra h0
        obtain ⟨x', y', z', p', d', _, _, _, _, h5, _⟩ := kb_dis H hB h0 h
        cases h5
      have h2 := (H.hP B hB (key hB h)).cl2 (kb_P hB (key hB h) h)
      unfold Ho at h2
      push Not at h2
      obtain ⟨b, h3, h4⟩ := h2
      exact H.des.un hB hB' (u := none) (v := some b) (w := some p.1) (by simp) (by simp) (by simpa using h4) (key hB h) (h3 ▸ hx) hp (key hB' h') (h3 ▸ hx') hp'

end
end Kirk
