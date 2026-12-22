import conjectures.tree_drawing_area.Glue

/-! Section 2 of PROOF.md, geometric part: splitting a triangle, and splitting a box. -/

namespace TreeDrawingArea

variable {V : Type*}

theorem nodup_star_append {a : V} {l l' : List (Tr V)} (h : (a :: vsF (l ++ l')).Nodup) :
    (a :: vsF l).Nodup ∧ (a :: vsF l').Nodup ∧ ∀ u ∈ vsF l, u ∉ vsF l' := by
  rw [vsF_append] at h
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2.1⟩, fun u hu hu' => h.2.2.2 u hu u hu' rfl⟩

theorem star_congr {f g : V → ℤ × ℤ} {a : V} {l : List (Tr V)} (h : Pl f (star a l))
    (ha : f a = g a) (hl : ∀ u ∈ vsF l, f u = g u) : Pl g (star a l) := by
  refine h.congr fun e he => ?_
  have := star_ends he
  constructor
  · rcases List.mem_cons.1 this.1 with h | h
    · rw [h, ha]
    · exact hl _ h
  · rcases List.mem_cons.1 this.2 with h | h
    · rw [h, ha]
    · exact hl _ h

theorem Pl.single {f : V → ℤ × ℤ} {a : V} : Pl f (star a []) := by
  intro e he e' he' hne
  simp only [star, itE_nil, Set.union_empty, Set.mem_singleton_iff] at he he'
  exact absurd (he.trans he'.symm) hne

theorem TriOK.nil (a : V) (α β : ℝ) : TriOK a [] α β :=
  ⟨fun _ => (0, 0), rfl, by simp, Pl.single⟩

theorem TriOK.perm {a : V} {l l' : List (Tr V)} {α β : ℝ} (h : TriOK a l α β) (hp : l.Perm l') :
    TriOK a l' α β := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, h1, fun u hu => h2 u ((vsF_perm hp).mem_iff.2 hu), star_perm hp ▸ h3⟩

/-- two forests in the two halves of a unimodular cone -/
theorem glue_cones {a : V} {l l' : List (Tr V)} (hn : (a :: vsF (l ++ l')).Nodup)
    {f1 f2 : V → ℤ × ℤ} (h1 : f1 a = (0, 0)) (h2 : f2 a = (0, 0))
    (p1 : Pl f1 (star a l)) (p2 : Pl f2 (star a l')) (p q : ℝ)
    (k1 : ∀ u ∈ vsF l, 0 < p * (f1 u).1 + q * (f1 u).2)
    (k2 : ∀ u ∈ vsF l', p * (f2 u).1 + q * (f2 u).2 < 0) :
    ∃ f : V → ℤ × ℤ, f a = (0, 0) ∧ (∀ u ∈ vsF l, f u = f1 u) ∧ (∀ u ∈ vsF l', f u = f2 u) ∧
      Pl f (star a (l ++ l')) := by
  obtain ⟨n1, n2, n3⟩ := nodup_star_append hn
  obtain ⟨f, hf1, hf2⟩ := glue_fun (fun u => u ∈ a :: vsF l) (fun u => u ∈ a :: vsF l') f1 f2 (by
    intro u hu hu'
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h1, h2]
    · rcases List.mem_cons.1 hu' with rfl | hu'
      · rw [h1, h2]
      · exact absurd hu' (n3 u hu))
  have ha : f a = (0, 0) := by rw [hf1 a (by simp), h1]
  have e1 : ∀ u ∈ vsF l, f u = f1 u := fun u hu => hf1 u (List.mem_cons_of_mem _ hu)
  have e2 : ∀ u ∈ vsF l', f u = f2 u := fun u hu => hf2 u (List.mem_cons_of_mem _ hu)
  refine ⟨f, ha, e1, e2, ?_⟩
  refine Pl.halfplane p q (star_congr p1 (by rw [h1, ha]) fun u hu => (e1 u hu).symm)
    (star_congr p2 (by rw [h2, ha]) fun u hu => (e2 u hu).symm) ?_ ?_
  · intro u hu; rw [ha, e1 u hu]; simpa using k1 u hu
  · intro u hu; rw [ha, e2 u hu]; simpa using k2 u hu

/-- 2.1: the two halves of a triangle -/
theorem TriOK.split {a : V} {l l' : List (Tr V)} {α β : ℝ} (hn : (a :: vsF (l ++ l')).Nodup)
    (h1 : TriOK a l α (α + β)) (h2 : TriOK a l' (α + β) β) : TriOK a (l ++ l') α β := by
  obtain ⟨f1, a1, b1, c1⟩ := h1
  obtain ⟨f2, a2, b2, c2⟩ := h2
  have m1 := c1.map 1 1 0 1 0 0 (by norm_num)
  have m2 := c2.map 1 0 1 1 0 0 (by norm_num)
  obtain ⟨f, ha, e1, e2, hp⟩ := glue_cones hn (f1 := fun u => aff 1 1 0 1 0 0 (f1 u))
    (f2 := fun u => aff 1 0 1 1 0 0 (f2 u)) (by simp [aff, a1]) (by simp [aff, a2]) m1 m2 1 (-1)
    (by
      intro u hu
      have : (1 : ℝ) ≤ (f1 u).1 := by exact_mod_cast (b1 u hu).1
      simp only [aff]; push_cast; linarith)
    (by
      intro u hu
      have : (1 : ℝ) ≤ (f2 u).2 := by exact_mod_cast (b2 u hu).2.1
      simp only [aff]; push_cast; linarith)
  refine ⟨f, ha, ?_, hp⟩
  intro u hu
  rw [vsF_append, List.mem_append] at hu
  rcases hu with hu | hu
  · obtain ⟨k1, k2, k3⟩ := b1 u hu
    rw [e1 u hu]
    simp only [aff]
    refine ⟨by omega, by omega, ?_⟩
    push_cast; linarith
  · obtain ⟨k1, k2, k3⟩ := b2 u hu
    rw [e2 u hu]
    simp only [aff]
    refine ⟨by omega, by omega, ?_⟩
    push_cast; linarith

theorem TriOK.swap {a : V} {l : List (Tr V)} {α β : ℝ} (h : TriOK a l α β) : TriOK a l β α := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨fun u => aff 0 1 1 0 0 0 (f u), by simp [aff, h1], ?_, h3.map 0 1 1 0 0 0 (by norm_num)⟩
  intro u hu
  obtain ⟨k1, k2, k3⟩ := h2 u hu
  simp only [aff]
  refine ⟨by omega, by omega, ?_⟩
  push_cast; linarith

theorem BoxOK.swap {a : V} {l : List (Tr V)} {L d : ℕ} (h : BoxOK a l L d) : BoxOK a l d L := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨fun u => aff 0 1 1 0 0 0 (f u), by simp [aff, h1], ?_, h3.map 0 1 1 0 0 0 (by norm_num)⟩
  intro u hu
  obtain ⟨k1, k2, k3, k4⟩ := h2 u hu
  simp only [aff]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem BoxOK.mono {a : V} {l : List (Tr V)} {L d L' d' : ℕ} (h : BoxOK a l L d) (h1 : L ≤ L')
    (h2 : d ≤ d') : BoxOK a l L' d' := by
  obtain ⟨f, k1, k2, k3⟩ := h
  refine ⟨f, k1, fun u hu => ?_, k3⟩
  have := k2 u hu
  omega

theorem BoxOK.perm {a : V} {l l' : List (Tr V)} {L d : ℕ} (h : BoxOK a l L d) (hp : l.Perm l') :
    BoxOK a l' L d := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, h1, fun u hu => h2 u ((vsF_perm hp).mem_iff.2 hu), star_perm hp ▸ h3⟩

/-- `l` hangs from `a` inside the open cone between `(P, Q)` and `(0, 1)`, below the line
`α x + β y = 1` (`α` may have any sign) -/
def ConeOK (a : V) (l : List (Tr V)) (P Q : ℕ) (α β : ℝ) : Prop :=
  ∃ f : V → ℤ × ℤ, f a = (0, 0) ∧
    (∀ u ∈ vsF l, 1 ≤ (f u).1 ∧ 1 ≤ (f u).2 ∧ (Q : ℤ) * (f u).1 < P * (f u).2 ∧
      α * (f u).1 + β * (f u).2 ≤ 1) ∧ Pl f (star a l)

end TreeDrawingArea
