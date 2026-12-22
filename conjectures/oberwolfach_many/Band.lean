import conjectures.oberwolfach_many.Geometry

namespace Ober

/-- At each step all sixteen positions in the two strips must occur.
The sixteen sums of layers certify the differences, in both rows and
both orientations between rows. Layer zero is the one-layer margin. -/
def Block (A : Arc → Prop) (s : ℕ) :=
  (∀ z < 16, ∃ y, A (16*s+8+z,y)) ∧
  ∀ i j d, i < 2 → j < 2 → d < 4 →
    ∃ b u v, b < 2 ∧ u+v = 4*s+2+d ∧ A (8*u+2*i+b,8*v+4+2*j+b)

def Band (A : Arc → Prop) (k : ℕ) := ∀ s < k, Block A s

namespace Layout

def Contains (g : Layout) (r : ℕ) (A : Arc → Prop) (S : Night) :=
  ∀ x y, A (x,y) → (g.pos r x,g.pos r y) ∈ sides S

variable {g : Layout} {r b i j x d : ℕ} {S T : Night} {A : Arc → Prop}

theorem middle (h : g.OK) (f : Band A (g.k+r))
    (ps : g.Contains r A S) (pt : g.Contains r A T)
    (hi : i < 2) (hj : j < 2) (hd : g.t < d) (he : d ≤ g.D r) :
    ∃ x < g.M r, ∃ y < g.M r, gap (g.M r) x y = d ∧
      Has (g.M r) S T (seat (g.M r) i x) (seat (g.M r) j y) := by
  let z := g.D r - d
  have hz : z/4 < g.k+r := by unfold z D at *; omega
  obtain ⟨b,u,v,hb,hv,ha⟩ := (f _ hz).2 i j (z%4) hi hj (by omega)
  have both := And.intro (ps _ _ ha) (pt _ _ ha)
  rw [pos_left _ _ _ _ hb hi,pos_right _ _ _ _ hb hj] at both
  have := h.bounds (b == 1) r
  have eq : u+v+d = g.D r+2 := by unfold z at hv; omega
  refine ⟨_,?_,_,?_,?_,.inl both⟩ <;> unfold roll <;>
    (try unfold gap) <;> split_ifs <;> omega

theorem Contains.band (h : g.OK) (ps : g.Contains r A S) (f : Band A (g.k+r))
    (hb : b < 2) (hi : i < 2) (hx : x < 2*g.k+2*r) :
    seat (g.M r) i (g.start (b == 1) r + x) ∈ S.flatten ∧
    seat (g.M r) i (g.start (b == 1) r + (g.D r-x)) ∈ S.flatten := by
  have hl := (f (x/2) (by omega)).1
  obtain ⟨_,ha⟩ := hl (8*(x%2)+2*i+b) (by omega)
  obtain ⟨_,hc⟩ := hl (8*(x%2)+4+2*i+b) (by omega)
  have ea := side_vertex (ps _ _ ha)
  have ec := side_vertex (ps _ _ hc)
  have bound := h.bounds (b == 1) r
  have xd : x < g.D r := by unfold D; omega
  rw [show 16*(x/2)+8+(8*(x%2)+2*i+b) = 8*(x+1)+2*i+b by omega,
    pos_left _ _ _ _ hb hi, show roll (g.M r) (g.start (b == 1) r+(x+1)) =
      g.start (b == 1) r+x by simp [roll, show g.start (b == 1) r + (x+1) ≤ g.M r by omega]] at ea
  rw [show 16*(x/2)+8+(8*(x%2)+4+2*i+b) = 8*(x+1)+4+2*i+b by omega,
    pos_right _ _ _ _ hb hi, show roll (g.M r) (g.start (b == 1) r+(g.D r+2-(x+1))) =
      g.start (b == 1) r+(g.D r-x) by unfold roll; split_ifs <;> omega] at ec
  exact ⟨ea,ec⟩

end Layout
end Ober
