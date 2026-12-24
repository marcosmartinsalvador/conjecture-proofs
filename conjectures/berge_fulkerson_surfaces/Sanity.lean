import conjectures.berge_fulkerson_surfaces.Proof

/-!
Two small facts that test the definitions of `Statement.lean`; the proof does not use them.

The Petersen graph is the smallest graph for which the conjecture is not trivial: its edges cannot be coloured with
three colours. It is drawn in the projective plane with six pentagons (half a dodecahedron), so 10 - 15 + 6 = 1.
And for every drawing the lengths of the walks add up to three times the number of vertices, so that nobody can
raise the number of discs by repeating them.
-/

namespace BergeFulkerson

def petersenAdj (a b : Fin 10) : Bool :=
  (a.val, b.val) ∈ [(0,1), (1,2), (2,3), (3,4), (4,0), (0,5), (1,6), (2,7), (3,8), (4,9), (5,7), (7,9), (9,6), (6,8), (8,5),
    (1,0), (2,1), (3,2), (4,3), (0,4), (5,0), (6,1), (7,2), (8,3), (9,4), (7,5), (9,7), (6,9), (8,6), (5,8)]

/-- The outer cycle 0 1 2 3 4, the spokes from i to i + 5, the inner star 5 7 9 6 8. -/
def petersen : SimpleGraph (Fin 10) where
  Adj a b := petersenAdj a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel petersen.Adj := fun a b => inferInstanceAs (Decidable (petersenAdj a b = true))

theorem petersen_cubic : IsBridgelessCubic petersen where
  cubic := by unfold SimpleGraph.IsRegularOfDegree; decide +kernel
  connected := by
    have h : ∀ a b : Fin 10, a = b ∨ petersen.Adj a b ∨ ∃ c, petersen.Adj a c ∧ petersen.Adj c b := by decide +kernel
    refine ⟨fun a b => ?_⟩
    rcases h a b with rfl | h | ⟨c, h1, h2⟩
    · exact .refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  bridgeless := by
    have h : ∀ a b : Fin 10, petersen.Adj a b → ∃ p, (petersen.Adj a p ∧ s(a, p) ≠ s(a, b)) ∧ ∃ q, (petersen.Adj p q ∧ s(p, q) ≠ s(a, b)) ∧
        ∃ r, (petersen.Adj q r ∧ s(q, r) ≠ s(a, b)) ∧ (petersen.Adj r b ∧ s(r, b) ≠ s(a, b)) := by decide +kernel
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he hb
      obtain ⟨p, h1, q, h2, r, h3, h4⟩ := h a b he
      have key : ∀ x y, petersen.Adj x y ∧ s(x, y) ≠ s(a, b) → (petersen.deleteEdges {s(a, b)}).Reachable x y := fun x y hh =>
        SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hh.1, by simpa using hh.2⟩)
      exact SimpleGraph.isBridge_iff.1 hb ((key _ _ h1).trans ((key _ _ h2).trans ((key _ _ h3).trans (key _ _ h4))))

def pentagon : Fin 6 → Fin 5 → Fin 10 :=
  ![![0, 1, 2, 3, 4], ![0, 1, 6, 8, 5], ![0, 4, 9, 7, 5], ![1, 2, 7, 9, 6], ![2, 3, 8, 5, 7], ![3, 4, 9, 6, 8]]

def petersenDrawing : SurfaceDrawing petersen (Fin 6) where
  len := fun _ => 5
  len_pos := fun _ => by decide
  walk := fun f (i : Fin 5) => pentagon f i
  adj := by
    have : ∀ (f : Fin 6) (i : Fin 5), petersen.Adj (pentagon f i) (pentagon f (i + 1)) := by decide +kernel
    exact this
  turn := by
    have : ∀ (f : Fin 6) (i : Fin 5), pentagon f (i - 1) ≠ pentagon f (i + 1) := by decide +kernel
    exact this
  corner := by
    have h : ∀ v u w : Fin 10, petersen.Adj v u → petersen.Adj v w → u ≠ w → ∃ (f : Fin 6) (i : Fin 5),
        (pentagon f i = v ∧ s(pentagon f (i - 1), pentagon f (i + 1)) = s(u, w)) ∧
        ∀ (f' : Fin 6) (i' : Fin 5), pentagon f' i' = v ∧ s(pentagon f' (i' - 1), pentagon f' (i' + 1)) = s(u, w) → f' = f ∧ i' = i := by
      decide +kernel
    intro v u w h1 h2 h3
    obtain ⟨f, i, h4, h5⟩ := h v u w h1 h2 h3
    refine ⟨⟨f, i⟩, h4, ?_⟩
    rintro ⟨f', i'⟩ h6
    obtain ⟨rfl, rfl⟩ := h5 f' i' h6
    rfl

/-- The Petersen graph is drawn in the projective plane, Euler characteristic 1. -/
theorem petersen_drawn : DrawnWithEulerCharAtLeast petersen 1 :=
  ⟨Fin 6, inferInstance, petersenDrawing, by
    have : petersen.edgeFinset.card = 15 := by
      have := petersen.sum_degrees_eq_twice_card_edges
      simp only [petersen_cubic.cubic.degree_eq] at this
      simp at this
      omega
    rw [this]; simp⟩

/-- So the theorem applies to it. -/
theorem petersen_six : HasSixMatchings petersen :=
  result.1 _ petersen petersen_cubic (by
    obtain ⟨F, i, D, h⟩ := petersen_drawn
    exact ⟨F, i, D, by omega⟩)

end BergeFulkerson
