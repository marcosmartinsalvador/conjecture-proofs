import conjectures.heawood_empire.Darts

/-!
# Flips on a two-sided triangulated map

`Tw E vt` : a map given by directed borders, all triangles glued with the same sense, and a name for
every country (the country at the start of a directed border).  Flipping the border of the
triangles `x y a` and `y x b` gives the triangles `a b y` and `b a x`.  The countries stay.
-/

open Function

namespace HeawoodEmpire

/-- Two-sided directed borders with names for the countries. -/
structure Tw {D K : Type} (E : Darts D) (vt : D → K) : Prop where
  tw : ∀ d, E.tw d = false
  hv : ∀ d, vt (E.rev d) = vt (E.nxt d)
  sur : Surjective vt
  sep : ∀ g : D → Prop, (∀ d, g (E.rev d) = g (E.nxt d)) → ∀ d d', vt d = vt d' → g d = g d'

/-- The countries at the two ends of a directed border. -/
def ends {D K : Type} (E : Darts D) (vt : D → K) (d : D) : K × K := (vt d, vt (E.nxt d))

namespace Darts
variable {D : Type} (E : Darts D)

theorem nxt_inj : Injective E.nxt := fun a b h => by
  rw [← E.nxt3 a, h, E.nxt3]

/-- The six sides at a border: `d, e, a` and `r, f, b`. -/
structure Quad (d : D) : Prop where
  h1 : E.rev d ≠ d
  h2 : E.rev d ≠ E.nxt d
  h3 : E.rev d ≠ E.nxt (E.nxt d)

variable [DecidableEq D]

/-- One step in the new triangles. -/
def fnxt (d x : D) : D :=
  if x = d then E.nxt (E.nxt (E.rev d))
  else if x = E.nxt (E.nxt (E.rev d)) then E.nxt d
  else if x = E.nxt d then d
  else if x = E.rev d then E.nxt (E.nxt d)
  else if x = E.nxt (E.nxt d) then E.nxt (E.rev d)
  else if x = E.nxt (E.rev d) then E.rev d
  else E.nxt x

/-- The new start of a directed border. -/
def fvt {K : Type} (vt : D → K) (d x : D) : K :=
  if x = d then vt (E.nxt (E.nxt d)) else if x = E.rev d then vt (E.nxt (E.nxt (E.rev d))) else vt x

section
variable {E} {d : D} (q : E.Quad d)
include q

theorem Quad.ne : (d ≠ E.nxt d ∧ d ≠ E.nxt (E.nxt d) ∧ E.nxt d ≠ E.nxt (E.nxt d)) ∧
    (E.rev d ≠ E.nxt (E.rev d) ∧ E.rev d ≠ E.nxt (E.nxt (E.rev d)) ∧
      E.nxt (E.rev d) ≠ E.nxt (E.nxt (E.rev d))) ∧
    (d ≠ E.rev d ∧ d ≠ E.nxt (E.rev d) ∧ d ≠ E.nxt (E.nxt (E.rev d))) ∧
    (E.nxt d ≠ E.rev d ∧ E.nxt d ≠ E.nxt (E.rev d) ∧ E.nxt d ≠ E.nxt (E.nxt (E.rev d))) ∧
    (E.nxt (E.nxt d) ≠ E.rev d ∧ E.nxt (E.nxt d) ≠ E.nxt (E.rev d) ∧
      E.nxt (E.nxt d) ≠ E.nxt (E.nxt (E.rev d))) := by
  have i := E.nxt_inj
  have n := E.nxt_ne
  have n2 := E.nxt2_ne
  have c := E.nxt3
  refine ⟨⟨(n d).symm, (n2 d).symm, fun h => (n d).symm (i h)⟩,
    ⟨(n _).symm, (n2 _).symm, fun h => (n _).symm (i h)⟩,
    ⟨q.h1.symm, fun h => q.h3 ?_, fun h => q.h2 ?_⟩, ⟨q.h2.symm, fun h => q.h1 (i h).symm, fun h => q.h3 ?_⟩,
    ⟨q.h3.symm, fun h => q.h2 (i h).symm, fun h => q.h1 (i (i h)).symm⟩⟩
  · have := congrArg (fun x => E.nxt (E.nxt x)) h; simpa [c] using this.symm
  · have := congrArg E.nxt h; simpa [c] using this.symm
  · have := congrArg E.nxt h; simpa [c] using this.symm

omit q in
theorem fnxt_1 : E.fnxt d d = E.nxt (E.nxt (E.rev d)) := by simp [fnxt]
theorem fnxt_2 : E.fnxt d (E.nxt (E.nxt (E.rev d))) = E.nxt d := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  simp [fnxt, c3.symm]
theorem fnxt_3 : E.fnxt d (E.nxt d) = d := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  simp [fnxt, a1.symm, d3]
theorem fnxt_4 : E.fnxt d (E.rev d) = E.nxt (E.nxt d) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  simp [fnxt, c1.symm, b2, d1.symm]
theorem fnxt_5 : E.fnxt d (E.nxt (E.nxt d)) = E.nxt (E.rev d) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  simp [fnxt, a2.symm, a3.symm, e1, e3]
theorem fnxt_6 : E.fnxt d (E.nxt (E.rev d)) = E.rev d := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  simp [fnxt, c2.symm, b3, d2.symm, b1.symm, e2.symm]

omit q in
/-- Away from the two triangles nothing changes. -/
theorem fnxt_out {x : D} (h : ∀ y ∈ [d, E.nxt d, E.nxt (E.nxt d), E.rev d, E.nxt (E.rev d),
    E.nxt (E.nxt (E.rev d))], x ≠ y) : E.fnxt d x = E.nxt x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp [fnxt, h]

omit q in
theorem six_cases (d x : D) : (x = d ∨ x = E.nxt d ∨ x = E.nxt (E.nxt d) ∨ x = E.rev d ∨
    x = E.nxt (E.rev d) ∨ x = E.nxt (E.nxt (E.rev d))) ∨
    ∀ y ∈ [d, E.nxt d, E.nxt (E.nxt d), E.rev d, E.nxt (E.rev d), E.nxt (E.nxt (E.rev d))], x ≠ y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  tauto

omit q in
theorem out_nxt {x : D} (h : ∀ y ∈ [d, E.nxt d, E.nxt (E.nxt d), E.rev d, E.nxt (E.rev d),
    E.nxt (E.nxt (E.rev d))], x ≠ y) : ∀ y ∈ [d, E.nxt d, E.nxt (E.nxt d), E.rev d, E.nxt (E.rev d),
    E.nxt (E.nxt (E.rev d))], E.nxt x ≠ y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have i := E.nxt_inj
  have c := E.nxt3
  refine ⟨fun e => h3 (i (by rw [e, c])), fun e => h1 (i e), fun e => h2 (i e),
    fun e => h6 (i (by rw [e, c])), fun e => h4 (i e), fun e => h5 (i e)⟩

/-- The flipped map. -/
def flip : Darts D where
  nxt := E.fnxt d
  nxt3 := fun x => by
    rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · rw [fnxt_1, fnxt_2 q, fnxt_3 q]
    · rw [fnxt_3 q, fnxt_1, fnxt_2 q]
    · rw [fnxt_5 q, fnxt_6 q, fnxt_4 q]
    · rw [fnxt_4 q, fnxt_5 q, fnxt_6 q]
    · rw [fnxt_6 q, fnxt_4 q, fnxt_5 q]
    · rw [fnxt_2 q, fnxt_3 q, fnxt_1]
    · rw [fnxt_out h, fnxt_out (out_nxt h), fnxt_out (out_nxt (out_nxt h)), E.nxt3]
  nxt_ne := fun x => by
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
    rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · rw [fnxt_1]; exact c3.symm
    · rw [fnxt_3 q]; exact a1
    · rw [fnxt_5 q]; exact e2.symm
    · rw [fnxt_4 q]; exact e1
    · rw [fnxt_6 q]; exact b1
    · rw [fnxt_2 q]; exact d3
    · rw [fnxt_out h]; exact E.nxt_ne x
  rev := E.rev
  rev_rev := E.rev_rev
  rev_ne := E.rev_ne
  tw := E.tw
  tw_rev := E.tw_rev
  root := E.root
  conn := fun g h1 h2 => E.conn g (fun x => by
    have s1 := h1 d; rw [fnxt_1] at s1
    have s2 := h1 (E.nxt (E.nxt (E.rev d))); rw [fnxt_2 q] at s2
    have s4 := h1 (E.rev d); rw [fnxt_4 q] at s4
    have s5 := h1 (E.nxt (E.nxt d)); rw [fnxt_5 q] at s5
    have s0 := h2 d
    rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · rw [s2, s1]
    · rw [s4, s0, s2, s1]
    · rw [E.nxt3, s4, s0]
    · rw [s5, s4]
    · rw [s1, s5, s4, s0]
    · rw [E.nxt3, s0, s1]
    · rw [← h1 x, fnxt_out h]) h2

@[simp] theorem flip_nxt (x) : (flip q).nxt x = E.fnxt d x := rfl
@[simp] theorem flip_rev (x) : (flip q).rev x = E.rev x := rfl

variable {K : Type} {vt : D → K}

omit q in
theorem fvt_1 : E.fvt vt d d = vt (E.nxt (E.nxt d)) := by simp [fvt]
theorem fvt_2 : E.fvt vt d (E.rev d) = vt (E.nxt (E.nxt (E.rev d))) := by simp [fvt, q.h1]
omit q in
theorem fvt_out {x : D} (h : x ≠ d) (h' : x ≠ E.rev d) : E.fvt vt d x = vt x := by simp [fvt, h, h']

theorem flip_tw (T : Tw E vt) : Tw (flip q) (E.fvt vt d) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  have rd : E.rev (E.rev d) = d := E.rev_rev d
  have ro : ∀ x, x ≠ d → x ≠ E.rev d → E.rev x ≠ d ∧ E.rev x ≠ E.rev d := fun x h h' =>
    ⟨fun e => h' (by rw [← e, E.rev_rev]), fun e => h (by rw [← E.rev_rev x, e, rd])⟩
  have v1 : vt (E.rev d) = vt (E.nxt d) := T.hv d
  have v2 : vt d = vt (E.nxt (E.rev d)) := by have := T.hv (E.rev d); rwa [rd] at this
  refine ⟨T.tw, fun x => ?_, fun k => ?_, fun g hg => ?_⟩
  · simp only [flip_nxt, flip_rev]
    rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · rw [fnxt_1, fvt_2 q, fvt_out c3.symm b2.symm]
    · rw [fnxt_3 q, fvt_1, fvt_out (ro _ a1.symm d1).1 (ro _ a1.symm d1).2, T.hv]
    · rw [fnxt_5 q, fvt_out c2.symm b1.symm, fvt_out (ro _ a2.symm e1).1 (ro _ a2.symm e1).2, T.hv,
        E.nxt3, v2]
    · rw [fnxt_4 q, rd, fvt_1, fvt_out a2.symm e1]
    · rw [fnxt_6 q, fvt_2 q, fvt_out (ro _ c2.symm b1.symm).1 (ro _ c2.symm b1.symm).2, T.hv]
    · rw [fnxt_2 q, fvt_out a1.symm d1, fvt_out (ro _ c3.symm b2.symm).1 (ro _ c3.symm b2.symm).2, T.hv,
        E.nxt3, v1]
    · have h' := out_nxt h
      rw [fnxt_out h, fvt_out (h' _ (by simp)) (h' _ (by simp)),
        fvt_out (ro _ (h _ (by simp)) (h _ (by simp))).1 (ro _ (h _ (by simp)) (h _ (by simp))).2, T.hv]
  · obtain ⟨x, rfl⟩ := T.sur k
    by_cases h : x = d
    · subst h; exact ⟨E.nxt (E.rev x), by rw [fvt_out c2.symm b1.symm, v2]⟩
    by_cases h' : x = E.rev d
    · subst h'; exact ⟨E.nxt d, by rw [fvt_out a1.symm d1, v1]⟩
    · exact ⟨x, fvt_out h h'⟩
  · simp only [flip_nxt, flip_rev] at hg
    -- the old function
    let h : D → Prop := fun x => if x = d then g (E.nxt (E.rev d)) else if x = E.rev d then g (E.nxt d) else g x
    have h_1 : h d = g (E.nxt (E.rev d)) := by simp [h]
    have h_2 : h (E.rev d) = g (E.nxt d) := by simp [h, q.h1]
    have h_o : ∀ x, x ≠ d → x ≠ E.rev d → h x = g x := fun x k k' => by simp [h, k, k']
    have g1 := hg d; rw [fnxt_1] at g1
    have g4 := hg (E.rev d); rw [fnxt_4 q, rd] at g4
    have hh : ∀ x, h (E.rev x) = h (E.nxt x) := by
      intro x
      rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | k
      · rw [h_2, h_o _ a1.symm d1]
      · rw [h_o _ (ro _ a1.symm d1).1 (ro _ a1.symm d1).2, h_o _ a2.symm e1, hg, fnxt_3 q, g4]
      · rw [h_o _ (ro _ a2.symm e1).1 (ro _ a2.symm e1).2, E.nxt3, h_1, hg, fnxt_5 q]
      · rw [rd, h_1, h_o _ c2.symm b1.symm]
      · rw [h_o _ (ro _ c2.symm b1.symm).1 (ro _ c2.symm b1.symm).2, h_o _ c3.symm b2.symm, hg, fnxt_6 q, g1]
      · rw [h_o _ (ro _ c3.symm b2.symm).1 (ro _ c3.symm b2.symm).2, E.nxt3, h_2, hg, fnxt_2 q]
      · have k' := out_nxt k
        rw [h_o _ (ro _ (k _ (by simp)) (k _ (by simp))).1 (ro _ (k _ (by simp)) (k _ (by simp))).2,
          h_o _ (k' _ (by simp)) (k' _ (by simp)), hg, fnxt_out k]
    have star : ∀ x, ∃ y, E.fvt vt d x = vt y ∧ g x = h y := by
      intro x
      by_cases k : x = d
      · subst k; exact ⟨_, fvt_1, by rw [h_o _ a2.symm e1, g4]⟩
      by_cases k' : x = E.rev d
      · subst k'; exact ⟨_, fvt_2 q, by rw [h_o _ c3.symm b2.symm, g1]⟩
      · exact ⟨x, fvt_out k k', (h_o x k k').symm⟩
    intro x x' e
    obtain ⟨y, e1, e2⟩ := star x
    obtain ⟨y', e1', e2'⟩ := star x'
    rw [e2, e2']
    exact T.sep h hh y y' (by rw [← e1, ← e1', e])

theorem flip_ends (T : Tw E vt) : ends (flip q) (E.fvt vt d) d = (vt (E.nxt (E.nxt d)), vt (E.nxt (E.nxt (E.rev d)))) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  simp only [ends, flip_nxt]
  rw [fnxt_1, fvt_1, fvt_out c3.symm b2.symm]

theorem flip_ends_out (T : Tw E vt) {x : D} (h : x ≠ d) (h' : x ≠ E.rev d) :
    ends (flip q) (E.fvt vt d) x = ends E vt x := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e1, e2, e3⟩ := q.ne
  have rd : E.rev (E.rev d) = d := E.rev_rev d
  have v1 : vt (E.rev d) = vt (E.nxt d) := T.hv d
  have v2 : vt d = vt (E.nxt (E.rev d)) := by have := T.hv (E.rev d); rwa [rd] at this
  simp only [ends, flip_nxt]
  rw [fvt_out h h']
  rcases six_cases (E := E) d x with (rfl | rfl | rfl | rfl | rfl | rfl) | k
  · exact absurd rfl h
  · rw [fnxt_3 q, fvt_1]
  · rw [fnxt_5 q, fvt_out c2.symm b1.symm, E.nxt3, v2]
  · exact absurd rfl h'
  · rw [fnxt_6 q, fvt_2 q]
  · rw [fnxt_2 q, fvt_out a1.symm d1, E.nxt3, v1]
  · have k' := out_nxt k
    rw [fnxt_out k, fvt_out (k' _ (by simp)) (k' _ (by simp))]

end
end Darts
end HeawoodEmpire
