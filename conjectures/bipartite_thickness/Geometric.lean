import conjectures.bipartite_thickness.Curves
import conjectures.bipartite_thickness.Layout

namespace BT
open Finset
noncomputable section

/-- Space consecutive slots far enough apart for all the rows in a drawing. -/
def axis (S : ℕ) (u : Pos) : ℝ := ↑(u.1*(S+1)+u.2)

variable {S : ℕ} {u v w : Pos}

theorem axis_lt (hu : u.2 ≤ S) (hv : v.2 ≤ S) :
    axis S u < axis S v ↔ Before u v := by
  unfold axis Before
  rw [Nat.cast_lt]
  rcases Nat.lt_trichotomy u.1 v.1 with h|h|h
  · have := Nat.mul_le_mul_right (S+1) (show u.1+1 ≤ v.1 from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · rw [h]; omega
  · have := Nat.mul_le_mul_right (S+1) (show v.1+1 ≤ u.1 from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem axis_inj (hu : u.2 ≤ S) (hv : v.2 ≤ S) (he : axis S u = axis S v) : u = v := by
  have a : ¬ Before u v := fun h => (ne_of_lt ((axis_lt hu hv).mpr h)) he
  have b : ¬ Before v u := fun h => (ne_of_lt ((axis_lt hv hu).mpr h)) he.symm
  unfold Before at *
  ext <;> omega

theorem axis_between (hu : u.2 ≤ S) (hv : v.2 ≤ S) (hw : w.2 ≤ S) :
    between (axis S u) (axis S v) (axis S w) ↔ Between u v w := by
  simp only [Between,between,axis_lt hu hw,axis_lt hv hw,axis_lt hw hv,
    axis_lt hw hu]

theorem Drawing.plane {m n : ℕ} {D : Drawing} (h : D.Valid m n)
    (A : Finset (Fin m × Fin n)) (side : Fin m × Fin n → Bool)
    (uses : ∀ e ∈ A, D.edge e.1.val e.2.val (side e)) : Plane A := by
  let S := (range m).sup (fun x => (D.row x).2)
  let R : Fin m → ℝ := fun x => axis S (D.row x.val)
  let C : Fin n → ℝ := fun y => axis S (D.col y.val,0)
  have hr (x : Fin m) : (D.row x.val).2 ≤ S :=
    le_sup (f:=fun i => (D.row i).2) (mem_range.mpr x.isLt)
  have hc (y : Fin n) : (D.col y.val,0).2 ≤ S := Nat.zero_le _
  have ir : Function.Injective R := by
    intro x z he
    exact Fin.ext (h.2.1 _ x.isLt _ z.isLt (axis_inj (hr x) (hr z) he))
  have ic : Function.Injective C := by
    intro y w he
    exact Fin.ext (h.2.2.1 _ y.isLt _ w.isLt (congrArg Prod.fst (axis_inj (hc y) (hc w) he)))
  have diff (x : Fin m) (y : Fin n) : R x ≠ C y := by
    intro e
    have eq := axis_inj (hr x) (hc y) e
    have := h.1 _ x.isLt
    rw [eq] at this
    exact (Nat.lt_irrefl 0) this
  refine ⟨fun x => (R x,0), fun y => (C y,0),
    fun e => curve (R e.1) (C e.2) (side e),
    fun _ _ he => ir (congrArg Prod.fst he), fun _ _ he => ic (congrArg Prod.fst he),
    fun x y he => diff x y (congrArg Prod.fst he), ?_, ?_⟩
  · rintro ⟨x,y⟩ _
    refine ⟨continuous_curve.continuousOn,(curve_inj (diff x y)).injOn,?_,?_,?_⟩
    · simp [curve,along,height,bend]
    · simp [curve,along,height,bend]
    · intro t ht
      exact ⟨fun _ => curve_off (diff x y) ht,fun _ => curve_off (diff x y) ht⟩
  · rintro ⟨x,y⟩ he ⟨z,w⟩ hf ne t ht l hl eq
    apply ne
    have nc : side (x,y) = side (z,w) →
        R x = R z ∨ C y = C w ∨ (between (R x) (C y) (R z) ↔ between (R x) (C y) (C w)) := by
      intro hp
      have ez := uses (z,w) hf
      rw [← hp] at ez
      rcases h.2.2.2 _ x.isLt _ y.isLt _ z.isLt _ w.isLt _ (uses (x,y) he) ez with e|e|e
      · exact Or.inl (congrArg (axis S) e)
      · exact Or.inr (Or.inl (congrArg (axis S) e))
      · exact Or.inr (Or.inr ((axis_between (hr x) (hc y) (hr z)).trans
          (e.trans (axis_between (hr x) (hc y) (hc w)).symm)))
    obtain ⟨ex,ey⟩ := curve_meet (diff x y) (diff z w) (diff x w) nc ht hl eq
    exact Prod.ext (ir ex) (ic ey)

theorem Partition.layers {m n k : ℕ} (h : Partition m n k) : Layers m n k := by
  obtain ⟨L,assign,hL,ha⟩ := h
  refine ⟨fun e => (assign e.1 e.2).1,fun i =>
    Drawing.plane (hL _ i.isLt) _ (fun e => (assign e.1 e.2).2) ?_⟩
  intro e he
  have eq : (assign e.1 e.2).1 = i := (mem_filter.mp he).2
  subst i
  exact ha e.1 e.2

end
end BT
