import conjectures.planar_layout_area.Basic
import conjectures.planar_layout_area.Mesh

/-! Paths along the owned lines. -/

namespace PlanarLayout.Mesh

variable {E N : Type*} (D : Dat E N)

def Dat.H (e : E) (p q : ℤ × ℤ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2 ∧ D.Own e p.1 p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ D.swap.Own e p.2 p.1)

/-- the grid graph of the lines of `e` -/
def Dat.gr (e : E) : SimpleGraph (ℤ × ℤ) where
  Adj p q := D.H e p q ∨ D.H e q p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by unfold Dat.H at h; omega⟩

theorem Dat.swap_reach {e : E} {p q : ℤ × ℤ} (h : (D.swap.gr e).Reachable p q) : (D.gr e).Reachable p.swap q.swap := by
  let f : D.swap.gr e →g D.gr e :=
    { toFun := Prod.swap
      map_rel' := by
        intro a b hab
        rcases hab with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inr ⟨h2, h1, h3⟩)
        · exact Or.inl (Or.inl ⟨h2, h1, h3⟩)
        · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
        · exact Or.inr (Or.inl ⟨h2, h1, h3⟩) }
  exact h.map f

theorem Dat.run {e : E} {X X' Y : ℤ} (hX : X ≤ X') (h : ∀ Z, X ≤ Z → Z < X' → D.Own e Z Y) : (D.gr e).Reachable (X, Y) (X', Y) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, X' = X + n := ⟨(X' - X).toNat, by omega⟩
  have key : ∀ m : ℕ, m ≤ n → (D.gr e).Reachable (X, Y) (X + m, Y) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact Or.inl (Or.inl ⟨by push_cast; ring, rfl, h _ (by omega) (by push_cast; omega)⟩)
  exact key n le_rfl

theorem Dat.run' {e : E} {X X' Y : ℤ} (h : ∀ Z, min X X' ≤ Z → Z < max X X' → D.Own e Z Y) : (D.gr e).Reachable (X, Y) (X', Y) := by
  rcases le_total X X' with hX | hX
  · exact D.run hX (by simpa [hX] using h)
  · exact (D.run hX (by simpa [hX] using h)).symm

variable {D}

theorem Dat.s_def : D.s = 6 * D.C + 1 := rfl
theorem Dat.swap_s : D.swap.s = D.s := rfl
theorem Dat.swap_C : D.swap.C = D.C := rfl

/-- the low row of `e` in a cell -/
theorem Dat.low {e : E} {x y t t' : ℤ} (h : D.U e x y) (h0 : 0 ≤ t) (h1 : t < D.s) (h0' : 0 ≤ t') (h1' : t' < D.s) :
    (D.gr e).Reachable (D.s * x + t, D.s * y + D.idx x y e) (D.s * x + t', D.s * y + D.idx x y e) := by
  have i0 := D.idx_nonneg h
  have i1 := D.idx_lt h
  have hs := D.s_def
  refine D.run' fun Z hZ hZ' => ⟨x, y, Z - D.s * x, _, by ring, rfl, by omega, by omega, i0, by omega, Or.inl ⟨h, rfl, by omega⟩⟩

theorem Dat.high {e : E} {x y t t' : ℤ} (h : D.U e x y) (h0 : 0 ≤ t) (h1 : t < D.s) (h0' : 0 ≤ t') (h1' : t' < D.s) :
    (D.gr e).Reachable (D.s * x + t, D.s * y + (3 * D.C + 1 + D.idx x y e)) (D.s * x + t', D.s * y + (3 * D.C + 1 + D.idx x y e)) := by
  have i0 := D.idx_nonneg h
  have i1 := D.idx_lt h
  have hs := D.s_def
  refine D.run' fun Z hZ hZ' => ⟨x, y, Z - D.s * x, _, by ring, rfl, by omega, by omega, by omega, by omega, Or.inr (Or.inl ⟨h, rfl, by omega⟩)⟩

/-- the meeting point of the two low lines of `e` in a cell -/
def Dat.hub (D : Dat E N) (e : E) (x y : ℤ) : ℤ × ℤ := (D.s * x + D.idx x y e, D.s * y + D.idx x y e)

theorem Dat.hub_lowcol {e : E} {x y t : ℤ} (h : D.U e x y) (h0 : 0 ≤ t) (h1 : t < D.s) :
    (D.gr e).Reachable (D.hub e x y) (D.s * x + D.idx x y e, D.s * y + t) := by
  have i0 := D.idx_nonneg h
  have i1 := D.idx_lt h
  have hs := D.s_def
  exact D.swap_reach (Dat.low (D := D.swap) (e := e) (x := y) (y := x) (t := D.idx x y e) (t' := t) h i0 (by rw [swap_s]; omega) h0 h1)

theorem Dat.hub_lowrow {e : E} {x y t : ℤ} (h : D.U e x y) (h0 : 0 ≤ t) (h1 : t < D.s) :
    (D.gr e).Reachable (D.hub e x y) (D.s * x + t, D.s * y + D.idx x y e) := by
  have i0 := D.idx_nonneg h
  have i1 := D.idx_lt h
  have hs := D.s_def
  exact Dat.low h i0 (by omega) h0 h1

theorem Dat.hub_highcol {e : E} {x y t : ℤ} (h : D.U e x y) (h0 : 0 ≤ t) (h1 : t < D.s) :
    (D.gr e).Reachable (D.hub e x y) (D.s * x + (3 * D.C + 1 + D.idx x y e), D.s * y + t) := by
  have i0 := D.idx_nonneg h
  have i1 := D.idx_lt h
  have hs := D.s_def
  refine (Dat.hub_lowrow h (t := 3 * D.C + 1 + D.idx x y e) (by omega) (by omega)).trans ?_
  exact D.swap_reach (Dat.high (D := D.swap) (e := e) (x := y) (y := x) (t := D.idx x y e) (t' := t) h i0 (by rw [swap_s]; omega) h0 h1)

theorem Dat.hub_right {e : E} {v : N} (h : D.right v e) : (D.gr e).Reachable (D.nx v, D.ny v) (D.hub e (D.px v) (D.py v)) := by
  have hU := D.right_U h
  have i0 := D.idx_nonneg hU
  have i1 := D.idx_lt hU
  have k0 := D.k_nonneg v
  have k1 := D.k_lt v
  have hs := D.s_def
  refine SimpleGraph.Reachable.trans ?_ (Dat.hub_highcol hU (t := D.C + D.k v) (by omega) (by omega)).symm
  refine D.run (by unfold nx; omega) fun Z hZ hZ' => ⟨D.px v, D.py v, Z - D.s * D.px v, _, by ring, rfl, ?_, ?_, by omega, by omega, Or.inr (Or.inr (Or.inl
    ⟨v, rfl, rfl, rfl, ?_, Or.inl ⟨?_, h⟩⟩))⟩ <;> unfold nx at hZ <;> omega

theorem Dat.hub_left {e : E} {v : N} (h : D.left v e) : (D.gr e).Reachable (D.nx v, D.ny v) (D.hub e (D.px v) (D.py v)) := by
  have hU := D.left_U h
  have i0 := D.idx_nonneg hU
  have i1 := D.idx_lt hU
  have k0 := D.k_nonneg v
  have k1 := D.k_lt v
  have hs := D.s_def
  refine SimpleGraph.Reachable.trans ?_ (Dat.hub_lowcol hU (t := D.C + D.k v) (by omega) (by omega)).symm
  refine (D.run (by unfold nx; omega) fun Z hZ hZ' => ⟨D.px v, D.py v, Z - D.s * D.px v, _, by ring, rfl, ?_, ?_, by omega, by omega, Or.inr (Or.inr (Or.inl
    ⟨v, rfl, rfl, rfl, ?_, Or.inr ⟨?_, h⟩⟩))⟩).symm <;> unfold nx at hZ' <;> omega

theorem Dat.hub_up {e : E} {v : N} (h : D.up v e) : (D.gr e).Reachable (D.nx v, D.ny v) (D.hub e (D.px v) (D.py v)) :=
  D.swap_reach (Dat.hub_right (D := D.swap) (v := v) h)

theorem Dat.hub_down {e : E} {v : N} (h : D.down v e) : (D.gr e).Reachable (D.nx v, D.ny v) (D.hub e (D.px v) (D.py v)) :=
  D.swap_reach (Dat.hub_left (D := D.swap) (v := v) h)

theorem Dat.hub_next {e : E} {x y : ℤ} (h : D.U e x y) (h' : D.U e (x + 1) y) : (D.gr e).Reachable (D.hub e x y) (D.hub e (x + 1) y) := by
  have i0 := D.idx_nonneg h
  have i1 := D.idx_lt h
  have j0 := D.idx_nonneg h'
  have j1 := D.idx_lt h'
  have hs := D.s_def
  obtain ⟨z, hz⟩ : ∃ z, z = D.C * ((x + 1) % 2) := ⟨_, rfl⟩
  have hz' : z = 0 ∨ z = D.C := by
    rcases mod2 D.C (x + 1) with h | h
    · left; rw [hz]; exact h.2.2.1
    · right; rw [hz]; exact h.2.2.1
  have hm : D.s * (x + 1) = D.s * x + D.s := by ring
  refine (Dat.hub_lowcol h (t := 4 * D.C + 1 + z + D.idx x y e) (by omega) (by omega)).trans (SimpleGraph.Reachable.trans ?_
    (Dat.hub_lowcol h' (t := 4 * D.C + 1 + z + D.idx x y e) (by omega) (by omega)).symm)
  refine D.run (by omega) fun Z hZ hZ' => ?_
  by_cases hc : Z < D.s * x + D.s
  · exact ⟨x, y, Z - D.s * x, _, by ring, rfl, by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h', by rw [hz]⟩)))⟩
  · refine ⟨x + 1, y, Z - D.s * (x + 1), _, by ring, rfl, by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    rw [add_sub_cancel_right]
    exact ⟨h, h', by rw [hz], by omega⟩

theorem Dat.hub_above {e : E} {x y : ℤ} (h : D.U e x y) (h' : D.U e x (y + 1)) : (D.gr e).Reachable (D.hub e x y) (D.hub e x (y + 1)) :=
  D.swap_reach (Dat.hub_next (D := D.swap) (e := e) (x := y) (y := x) h h')

theorem Dat.hub_joined {e : E} {p q : ℤ × ℤ} (h : Joined {p | D.U e p.1 p.2} p q) : (D.gr e).Reachable (D.hub e p.1 p.2) (D.hub e q.1 q.2) := by
  obtain ⟨h0, h⟩ := h
  induction h with
  | refl => exact .refl _
  | @tail b c hb hbc ih =>
    have hb' : D.U e b.1 b.2 := Joined.right_mem (S := {p | D.U e p.1 p.2}) ⟨h0, hb⟩
    obtain ⟨hs, hc⟩ := hbc
    refine ih.trans ?_
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    simp only [Set.mem_ofPred_eq] at hc hb'
    rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp only at h1 h2 <;> subst h1 <;> subst h2
    · exact Dat.hub_above hb' hc
    · exact (Dat.hub_above hc hb').symm
    · exact Dat.hub_next hb' hc
    · exact (Dat.hub_next hc hb').symm

/-- Two different edges at a point that is no node: one goes straight one way, the other the other way. -/
theorem Dat.cross {e f : E} {p a b a' b' : ℤ × ℤ} (hef : e ≠ f) (hp : ∀ v, p ≠ (D.nx v, D.ny v))
    (ha : (D.gr e).Adj a p) (hb : (D.gr e).Adj p b) (ha' : (D.gr f).Adj a' p) (hb' : (D.gr f).Adj p b') :
    (a.2 = p.2 ∧ b.2 = p.2 ∧ a'.1 = p.1 ∧ b'.1 = p.1) ∨ (a.1 = p.1 ∧ b.1 = p.1 ∧ a'.2 = p.2 ∧ b'.2 = p.2) := by
  -- kinds of pieces at p
  have kind : ∀ {g : E} {c : ℤ × ℤ}, (D.gr g).Adj p c → (c.2 = p.2 ∧ (D.Own g p.1 p.2 ∨ D.Own g (p.1 - 1) p.2)) ∨
      (c.1 = p.1 ∧ (D.swap.Own g p.2 p.1 ∨ D.swap.Own g (p.2 - 1) p.1)) := by
    intro g c h
    rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h2, Or.inl h3⟩
    · exact Or.inr ⟨h1, Or.inl h3⟩
    · refine Or.inl ⟨h2.symm, Or.inr ?_⟩
      rw [h1, h2, add_sub_cancel_right]; exact h3
    · refine Or.inr ⟨h1.symm, Or.inr ?_⟩
      rw [h1, h2, add_sub_cancel_right]; exact h3
  have no : ∀ (D' : Dat E N) (X Y : ℤ), (∀ v, ¬ (X = D'.nx v ∧ Y = D'.ny v)) → (D'.Own e X Y ∨ D'.Own e (X - 1) Y) → (D'.Own f X Y ∨ D'.Own f (X - 1) Y) → False := by
    intro D' X Y hv h1 h2
    have nx : ∀ {g g' : E}, D'.Own g (X - 1) Y → D'.Own g' X Y → g = g' := by
      intro g g' h h'
      rcases D'.own_next h (by rw [sub_add_cancel]; exact h') with h | ⟨v, h⟩
      · exact h
      · rw [sub_add_cancel] at h; exact absurd h (hv v)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hef (D'.own_uniq h1 h2)
    · exact hef (nx h2 h1).symm
    · exact hef (nx h1 h2)
    · exact hef (D'.own_uniq h1 h2)
  have n1 := no D p.1 p.2 (fun v h => hp v (Prod.ext h.1 h.2))
  have n2 := no D.swap p.2 p.1 (fun v h => hp v (Prod.ext h.2 h.1))
  rcases kind ha.symm with ⟨h1, k1⟩ | ⟨h1, k1⟩ <;> rcases kind hb with ⟨h2, k2⟩ | ⟨h2, k2⟩ <;>
  rcases kind ha'.symm with ⟨h3, k3⟩ | ⟨h3, k3⟩ <;> rcases kind hb' with ⟨h4, k4⟩ | ⟨h4, k4⟩ <;>
  first
  | exact (n1 k1 k3).elim
  | exact (n1 k1 k4).elim
  | exact (n1 k2 k3).elim
  | exact (n1 k2 k4).elim
  | exact (n2 k1 k3).elim
  | exact (n2 k1 k4).elim
  | exact (n2 k2 k3).elim
  | exact (n2 k2 k4).elim
  | exact Or.inl ⟨h1, h2, h3, h4⟩
  | exact Or.inr ⟨h1, h2, h3, h4⟩

/-- An edge whose lines touch the point of a node ends in this node. -/
theorem Dat.at_node {e : E} {v : N} {a : ℤ × ℤ} (h : (D.gr e).Adj (D.nx v, D.ny v) a) : D.right v e ∨ D.left v e ∨ D.up v e ∨ D.down v e := by
  rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl (D.own_node.1 h3)
  · exact Or.inr (Or.inr (Or.inl (D.swap.own_node.1 h3)))
  · refine Or.inr (Or.inl (D.own_node.2 ?_))
    simp only at h1 h2
    rw [h1, h2, add_sub_cancel_right]; exact h3
  · refine Or.inr (Or.inr (Or.inr (D.swap.own_node.2 ?_)))
    simp only at h1 h2
    change D.swap.Own e (D.ny v - 1) (D.nx v)
    rw [h1, h2, add_sub_cancel_right]; exact h3

end PlanarLayout.Mesh
