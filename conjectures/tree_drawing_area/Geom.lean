import conjectures.tree_drawing_area.Defs

/-! Planar geometry: gluing drawings along separating lines. -/

namespace TreeDrawingArea

variable {V : Type*} {f g : V → ℤ × ℤ} {S S' : Set (V × V)}

theorem mem_sg {e : V × V} {z : ℝ × ℝ} : z ∈ sg f e ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    z.1 = (1 - t) * ((f e.1).1 : ℝ) + t * ((f e.2).1 : ℝ) ∧
    z.2 = (1 - t) * ((f e.1).2 : ℝ) + t * ((f e.2).2 : ℝ) := by
  unfold sg
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp [toPlane], by simp [toPlane]⟩
  · rintro ⟨t, h0, h1, h2, h3⟩
    exact ⟨t, ⟨h0, h1⟩, by ext <;> simp [toPlane, h2, h3]⟩

theorem left_mem_sg (e : V × V) : toPlane (f e.1) ∈ sg f e := left_mem_segment _ _ _
theorem right_mem_sg (e : V × V) : toPlane (f e.2) ∈ sg f e := right_mem_segment _ _ _

/-- a linear lower bound at both ends holds on the segment -/
theorem sg_ge {e : V × V} {z : ℝ × ℝ} (hz : z ∈ sg f e) (p q c : ℝ)
    (h1 : c ≤ p * (f e.1).1 + q * (f e.1).2) (h2 : c ≤ p * (f e.2).1 + q * (f e.2).2) :
    c ≤ p * z.1 + q * z.2 := by
  obtain ⟨t, h0, h1', hx, hy⟩ := mem_sg.1 hz
  rw [hx, hy]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h1'), mul_le_mul_of_nonneg_left h2 h0]

/-- strict at both ends: strict on the segment -/
theorem sg_gt {e : V × V} {z : ℝ × ℝ} (hz : z ∈ sg f e) (p q c : ℝ)
    (h1 : c < p * (f e.1).1 + q * (f e.1).2) (h2 : c < p * (f e.2).1 + q * (f e.2).2) :
    c < p * z.1 + q * z.2 := by
  have := sg_ge hz p q (min (p * (f e.1).1 + q * (f e.1).2) (p * (f e.2).1 + q * (f e.2).2))
    (min_le_left _ _) (min_le_right _ _)
  exact lt_of_lt_of_le (lt_min h1 h2) this

/-- if the functional is minimal at the first end only, equality forces the first end -/
theorem sg_eq_left {e : V × V} {z : ℝ × ℝ} (hz : z ∈ sg f e) (p q : ℝ)
    (h2 : p * (f e.1).1 + q * (f e.1).2 < p * (f e.2).1 + q * (f e.2).2)
    (h : p * z.1 + q * z.2 ≤ p * (f e.1).1 + q * (f e.1).2) : z = toPlane (f e.1) := by
  obtain ⟨t, h0, h1', hx, hy⟩ := mem_sg.1 hz
  have ht : t = 0 := by
    rw [hx, hy] at h
    have h3 : t * ((p * (f e.2).1 + q * (f e.2).2) - (p * (f e.1).1 + q * (f e.1).2)) ≤ 0 := by
      linarith
    by_contra hne
    have : 0 < t := lt_of_le_of_ne h0 (Ne.symm hne)
    have := mul_pos this (sub_pos.2 h2)
    linarith
  subst ht
  ext
  · simp [toPlane, hx]
  · simp [toPlane, hy]

theorem sg_eq_right {e : V × V} {z : ℝ × ℝ} (hz : z ∈ sg f e) (p q : ℝ)
    (h2 : p * (f e.2).1 + q * (f e.2).2 < p * (f e.1).1 + q * (f e.1).2)
    (h : p * z.1 + q * z.2 ≤ p * (f e.2).1 + q * (f e.2).2) : z = toPlane (f e.2) := by
  have hz' : z ∈ sg f (e.2, e.1) := by
    unfold sg at *
    rwa [segment_symm]
  exact sg_eq_left hz' p q h2 h

theorem sg_diag {u : V} {z : ℝ × ℝ} (hz : z ∈ sg f (u, u)) : z = toPlane (f u) := by
  simpa [sg] using hz

/-- the condition on two items -/
def Ok (f : V → ℤ × ℤ) (e e' : V × V) : Prop :=
  ∀ z, z ∈ sg f e → z ∈ sg f e' → ∃ u, (u = e.1 ∨ u = e.2) ∧ (u = e'.1 ∨ u = e'.2) ∧ z = toPlane (f u)

theorem Ok.symm {e e' : V × V} (h : Ok f e e') : Ok f e' e := by
  intro z h1 h2
  obtain ⟨u, a, b, c⟩ := h z h2 h1
  exact ⟨u, b, a, c⟩

theorem Pl.mono (h : Pl f S) (hs : S' ⊆ S) : Pl f S' :=
  fun e he e' he' => h e (hs he) e' (hs he')

theorem Pl.union (h1 : Pl f S) (h2 : Pl f S')
    (hc : ∀ e ∈ S, ∀ e' ∈ S', e ≠ e' → Ok f e e') : Pl f (S ∪ S') := by
  rintro e (he | he) e' (he' | he') hne
  · exact h1 e he e' he' hne
  · exact hc e he e' he' hne
  · exact (hc e' he' e he (Ne.symm hne)).symm
  · exact h2 e he e' he' hne

theorem Pl.congr (h : Pl f S) (hs : ∀ e ∈ S, f e.1 = g e.1 ∧ f e.2 = g e.2) : Pl g S := by
  intro e he e' he' hne z hz hz'
  have h1 : sg g e = sg f e := by unfold sg; rw [(hs e he).1, (hs e he).2]
  have h2 : sg g e' = sg f e' := by unfold sg; rw [(hs e' he').1, (hs e' he').2]
  rw [h1] at hz; rw [h2] at hz'
  obtain ⟨u, a, b, c⟩ := h e he e' he' hne z hz hz'
  refine ⟨u, a, b, ?_⟩
  rcases a with rfl | rfl
  · rw [← (hs e he).1]; exact c
  · rw [← (hs e he).2]; exact c

/-- an integer affine map of nonzero determinant -/
def aff (a b c d r s : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (a * p.1 + b * p.2 + r, c * p.1 + d * p.2 + s)

theorem Pl.map (h : Pl f S) (a b c d r s : ℤ) (hdet : a * d - b * c ≠ 0) :
    Pl (fun u => aff a b c d r s (f u)) S := by
  intro e he e' he' hne z hz hz'
  have hdet' : (a * d - b * c : ℝ) ≠ 0 := by exact_mod_cast hdet
  -- the preimage of `z`
  set w : ℝ × ℝ := ((d * (z.1 - r) - b * (z.2 - s)) / (a * d - b * c),
    (a * (z.2 - s) - c * (z.1 - r)) / (a * d - b * c)) with hw
  have key : ∀ e : V × V, z ∈ sg (fun u => aff a b c d r s (f u)) e → w ∈ sg f e := by
    intro e hz
    obtain ⟨t, h0, h1, hx, hy⟩ := mem_sg.1 hz
    refine mem_sg.2 ⟨t, h0, h1, ?_, ?_⟩
    · simp only [hw, aff] at *
      push_cast at hx hy
      rw [div_eq_iff hdet', hx, hy]; ring
    · simp only [hw, aff] at *
      push_cast at hx hy
      rw [div_eq_iff hdet', hx, hy]; ring
  obtain ⟨u, h1, h2, h3⟩ := h e he e' he' hne w (key e hz) (key e' hz')
  refine ⟨u, h1, h2, ?_⟩
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only [hw, toPlane] at h4 h5
  rw [div_eq_iff hdet'] at h4 h5
  have e1 : (z.1 - r - (a * (f u).1 + b * (f u).2)) * (a * d - b * c : ℝ) = 0 := by
    linear_combination (a : ℝ) * h4 + (b : ℝ) * h5
  have e2 : (z.2 - s - (c * (f u).1 + d * (f u).2)) * (a * d - b * c : ℝ) = 0 := by
    linear_combination (c : ℝ) * h4 + (d : ℝ) * h5
  have e1' := (mul_eq_zero.1 e1).resolve_right hdet'
  have e2' := (mul_eq_zero.1 e2).resolve_right hdet'
  ext
  · simp only [toPlane, aff]; push_cast; linarith
  · simp only [toPlane, aff]; push_cast; linarith

end TreeDrawingArea
