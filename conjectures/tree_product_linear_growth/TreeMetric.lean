import Mathlib

/-!
Distances in a tree, in the form the proof needs (`PROOF.md` (T4), (P0), (P1), by distances
instead of components).

For nodes `y`, `z` of a tree and a node `t`:
* `proj T y z t` is the position on the path from `y` to `z` of the node of that path nearest
  to `t` (positions counted from `y`);
* `off T y z t` is the distance from `t` to that path.

So `dist y t = proj + off` and `dist t z = dist y z - proj + off`.
-/

namespace TPLG

/-- A function that changes by at most 1 along every edge changes by at most the length of a
walk. -/
theorem le_add_length_of_lipschitz {V : Type*} (G : SimpleGraph V) (F : V → ℕ)
    (hF : ∀ u v, G.Adj u v → F v ≤ F u + 1) {u v : V} (p : G.Walk u v) :
    F v ≤ F u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have := hF _ _ hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

variable {W : Type*} (T : SimpleGraph W)

/-- Position of the projection of `t` on the path from `y` to `z`. -/
noncomputable def proj (y z t : W) : ℕ := (T.dist y t + T.dist y z - T.dist t z) / 2

/-- Distance from `t` to the path from `y` to `z`. -/
noncomputable def off (y z t : W) : ℕ := (T.dist y t + T.dist t z - T.dist y z) / 2

variable {T}

/-- A shortest walk from `x` to `a` avoids the edge `a b` when `b` is farther from `x`. -/
theorem reach_del (hT : T.IsTree) {a b x : W} (hlt : T.dist x a < T.dist x b) :
    (T.deleteEdges {s(a, b)}).Reachable x a := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x a
  rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  refine ⟨p, fun he => ?_⟩
  have hb := p.snd_mem_support_of_mem_edges he
  have h1 := SimpleGraph.dist_le (p.takeUntil b hb)
  have h2 := p.length_takeUntil_le_length hb
  omega

theorem dist_adj_le (hT : T.IsTree) (x : W) {u v : W} (h : T.Adj u v) :
    T.dist x v ≤ T.dist x u + 1 := by
  have := hT.connected.dist_triangle (u := x) (v := u) (w := v)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this
  exact this

/-- A neighbour of `t` one step nearer to `w`. -/
theorem exists_adj_toward (hT : T.IsTree) {t w : W} (h : t ≠ w) :
    ∃ u, T.Adj t u ∧ T.dist u w + 1 = T.dist t w := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist t w
  cases p with
  | nil => exact absurd rfl h
  | @cons _ v _ hadj q =>
    refine ⟨v, hadj, ?_⟩
    have h1 := SimpleGraph.dist_le q
    have h2 := hT.connected.dist_triangle (u := t) (v := v) (w := w)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h2
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- In a tree, if the edge `t t'` leads away from `y` and towards `z`, the path from `y` to
`z` uses it. -/
theorem dist_through_edge (hT : T.IsTree) {t t' : W} (h : T.Adj t t') (y z : W)
    (hy : T.dist y t < T.dist y t') (hz : T.dist z t' < T.dist z t) :
    T.dist y z = T.dist y t + 1 + T.dist t' z := by
  classical
  have hbr : ¬ (T.deleteEdges {s(t, t')}).Reachable t t' :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h)
  have hyR : (T.deleteEdges {s(t, t')}).Reachable y t := reach_del hT hy
  have hzR : (T.deleteEdges {s(t, t')}).Reachable z t' := by
    have := reach_del hT hz
    rwa [Sym2.eq_swap] at this
  let F : W → ℕ := fun x =>
    if (T.deleteEdges {s(t, t')}).Reachable t' x then T.dist y t + 1 + T.dist t' x else T.dist y x
  have hF : ∀ u v, T.Adj u v → F v ≤ F u + 1 := by
    intro u v huv
    have tri1 := dist_adj_le hT y huv
    have tri2 := dist_adj_le hT t' huv
    by_cases hu : (T.deleteEdges {s(t, t')}).Reachable t' u <;>
      by_cases hv : (T.deleteEdges {s(t, t')}).Reachable t' v <;>
      simp only [F, hu, hv, ite_true, ite_false]
    · omega
    · by_cases he : s(u, v) = s(t, t')
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hu.symm hbr
        · simp only [SimpleGraph.dist_self]; omega
      · exfalso
        apply hv
        refine hu.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨huv, fun hm => he (Set.mem_singleton_iff.mp hm)⟩
    · by_cases he : s(u, v) = s(t, t')
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [SimpleGraph.dist_self]; omega
        · exact absurd SimpleGraph.Reachable.rfl hu
      · exfalso
        apply hu
        refine hv.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨huv.symm, fun hm => he ?_⟩
        rw [Sym2.eq_swap]
        exact Set.mem_singleton_iff.mp hm
    · omega
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist y z
  have key := le_add_length_of_lipschitz T F hF p
  have hzC : (T.deleteEdges {s(t, t')}).Reachable t' z := hzR.symm
  have hyC : ¬ (T.deleteEdges {s(t, t')}).Reachable t' y := fun h' => hbr (h'.trans hyR).symm
  simp only [F, hzC, hyC, ite_true, ite_false, SimpleGraph.dist_self] at key
  have u1 := hT.connected.dist_triangle (u := y) (v := t) (w := z)
  have u2 := hT.connected.dist_triangle (u := t) (v := t') (w := z)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at u2
  omega

theorem nf_aux (hT : T.IsTree) (y z : W) : ∀ {u w : W} (p : T.Walk u w), w = y →
    ∃ a o, T.dist y u = a + o ∧ T.dist u z + a = T.dist y z + o := by
  intro u w p
  induction p with
  | nil => intro h; subst h; exact ⟨0, 0, by simp, by simp [SimpleGraph.dist_comm]⟩
  | @cons u v w hadj _p ih =>
    intro h
    obtain ⟨a, o, h1, h2⟩ := ih h
    have c1 : T.dist u z = T.dist z u := SimpleGraph.dist_comm
    have c2 : T.dist v z = T.dist z v := SimpleGraph.dist_comm
    have c3 : T.dist u y = T.dist y u := SimpleGraph.dist_comm
    have t1 := hT.connected.dist_triangle (u := y) (v := u) (w := z)
    have t2 := hT.connected.dist_triangle (u := u) (v := y) (w := z)
    rcases hT.dist_eq_dist_add_one_of_adj y hadj with e1 | e1 <;>
      rcases hT.dist_eq_dist_add_one_of_adj z hadj with e2 | e2 <;>
      first
      | exact ⟨a, o + 1, by omega, by omega⟩
      | exact ⟨a, o - 1, by omega, by omega⟩
      | exact ⟨a + 1, o, by omega, by omega⟩
      | exact ⟨a - 1, o, by omega, by omega⟩

theorem nf_spec (hT : T.IsTree) (y z t : W) :
    proj T y z t + off T y z t = T.dist y t ∧
    T.dist t z + proj T y z t = T.dist y z + off T y z t ∧ proj T y z t ≤ T.dist y z := by
  obtain ⟨p⟩ := hT.connected t y
  obtain ⟨a, o, h1, h2⟩ := nf_aux hT y z p rfl
  have tri := hT.connected.dist_triangle (u := y) (v := z) (w := t)
  have c : T.dist z t = T.dist t z := SimpleGraph.dist_comm
  unfold proj off
  omega

theorem proj_add_off (hT : T.IsTree) (y z t : W) :
    proj T y z t + off T y z t = T.dist y t := by
  exact (nf_spec hT y z t).1

theorem dist_add_proj (hT : T.IsTree) (y z t : W) :
    T.dist t z + proj T y z t = T.dist y z + off T y z t := by
  exact (nf_spec hT y z t).2.1

theorem proj_le (hT : T.IsTree) (y z t : W) : proj T y z t ≤ T.dist y z := by
  exact (nf_spec hT y z t).2.2

theorem proj_left (hT : T.IsTree) (y z : W) : proj T y z y = 0 := by
  unfold proj
  simp

theorem proj_right (hT : T.IsTree) (y z : W) : proj T y z z = T.dist y z := by
  unfold proj
  simp only [SimpleGraph.dist_self, Nat.sub_zero]
  omega

theorem off_left (hT : T.IsTree) (y z : W) : off T y z y = 0 := by
  unfold off
  simp

theorem off_right (hT : T.IsTree) (y z : W) : off T y z z = 0 := by
  unfold off
  simp

/-- (P1): along an edge of the tree (or staying put), `proj` and `off` change by at most 1, and
`proj` changes only between two nodes of the path. -/
theorem proj_off_step (hT : T.IsTree) (y z : W) {t t' : W} (h : t = t' ∨ T.Adj t t') :
    (proj T y z t' ≤ proj T y z t + 1 ∧ proj T y z t ≤ proj T y z t' + 1) ∧
    (off T y z t' ≤ off T y z t + 1 ∧ off T y z t ≤ off T y z t' + 1) ∧
    (proj T y z t' ≠ proj T y z t → off T y z t = 0 ∧ off T y z t' = 0) := by
  rcases h with rfl | h
  · simp
  have s1 := nf_spec hT y z t
  have s2 := nf_spec hT y z t'
  have c1 : T.dist t z = T.dist z t := SimpleGraph.dist_comm
  have c2 : T.dist t' z = T.dist z t' := SimpleGraph.dist_comm
  have k1 : T.dist y t < T.dist y t' → T.dist z t' < T.dist z t →
      T.dist y z = T.dist y t + 1 + T.dist t' z := dist_through_edge hT h y z
  have k2 : T.dist y t' < T.dist y t → T.dist z t < T.dist z t' →
      T.dist y z = T.dist y t' + 1 + T.dist t z := dist_through_edge hT h.symm y z
  have e1 := hT.dist_eq_dist_add_one_of_adj y h
  have e2 := hT.dist_eq_dist_add_one_of_adj z h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> omega

/-- The path from `y` to `z` has a node at every position `q ≤ dist y z`. -/
theorem exists_node (hT : T.IsTree) (y z : W) (q : ℕ) (hq : q ≤ T.dist y z) :
    ∃ w, proj T y z w = q ∧ off T y z w = 0 := by
  induction q with
  | zero => exact ⟨y, proj_left hT y z, off_left hT y z⟩
  | succ q ih =>
    obtain ⟨w, hp, ho⟩ := ih (by omega)
    have hwz : w ≠ z := by
      rintro rfl
      rw [proj_right hT] at hp
      omega
    obtain ⟨u, hu, hd⟩ := exists_adj_toward hT hwz
    have sw := nf_spec hT y z w
    have su := nf_spec hT y z u
    have e1 := hT.dist_eq_dist_add_one_of_adj y hu
    have tri := hT.connected.dist_triangle (u := y) (v := u) (w := z)
    refine ⟨u, ?_, ?_⟩ <;> omega

theorem dist_node_ge (hT : T.IsTree) (y z w t : W) (hw : off T y z w = 0) :
    off T y z t + (max (proj T y z t) (proj T y z w) - min (proj T y z t) (proj T y z w)) ≤
      T.dist t w := by
  have st := nf_spec hT y z t
  have sw := nf_spec hT y z w
  have t1 := hT.connected.dist_triangle (u := y) (v := w) (w := t)
  have t2 := hT.connected.dist_triangle (u := t) (v := w) (w := z)
  have c : T.dist w t = T.dist t w := SimpleGraph.dist_comm
  omega

/-- Distance from any node `t` to a node `w` of the path from `y` to `z`. -/
theorem dist_node (hT : T.IsTree) (y z w t : W) (hw : off T y z w = 0) :
    T.dist t w = off T y z t +
      (max (proj T y z t) (proj T y z w) - min (proj T y z t) (proj T y z w)) := by
  suffices H : ∀ n, ∀ t, T.dist t w = n → T.dist t w = off T y z t +
      (max (proj T y z t) (proj T y z w) - min (proj T y z t) (proj T y z w)) from H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t ht
  have ge := dist_node_ge hT y z w t hw
  by_cases htw : t = w
  · subst htw
    simp only [SimpleGraph.dist_self] at ge ⊢
    omega
  obtain ⟨u, hu, hd⟩ := exists_adj_toward hT htw
  have IH := ih (T.dist u w) (by omega) u rfl
  have st := nf_spec hT y z t
  have su := nf_spec hT y z u
  have sw := nf_spec hT y z w
  have e1 := hT.dist_eq_dist_add_one_of_adj y hu
  have e2 := hT.dist_eq_dist_add_one_of_adj z hu
  have k1 : T.dist y t < T.dist y u → T.dist w u < T.dist w t →
      T.dist y w = T.dist y t + 1 + T.dist u w := dist_through_edge hT hu y w
  have k2 : T.dist z t < T.dist z u → T.dist w u < T.dist w t →
      T.dist z w = T.dist z t + 1 + T.dist u w := dist_through_edge hT hu z w
  have c1 : T.dist w u = T.dist u w := SimpleGraph.dist_comm
  have c2 : T.dist w t = T.dist t w := SimpleGraph.dist_comm
  have c3 : T.dist z w = T.dist w z := SimpleGraph.dist_comm
  have c4 : T.dist z t = T.dist t z := SimpleGraph.dist_comm
  have c5 : T.dist z u = T.dist u z := SimpleGraph.dist_comm
  have tri := hT.connected.dist_triangle (u := y) (v := t) (w := z)
  omega

/-- A node of the path is determined by its position. -/
theorem node_unique (hT : T.IsTree) (y z w w' : W) (hw : off T y z w = 0)
    (hw' : off T y z w' = 0) (h : proj T y z w = proj T y z w') : w = w' := by
  have d := dist_node hT y z w' w hw'
  rw [hw, h] at d
  simp only [max_self, min_self, Nat.sub_self, add_zero] at d
  exact hT.connected.dist_eq_zero_iff.mp d

/-- Projection on a sub-path: clamp and shift. -/
theorem proj_sub (hT : T.IsTree) (y z y' z' : W) (hy' : off T y z y' = 0)
    (hz' : off T y z z' = 0) (hle : proj T y z y' ≤ proj T y z z') (t : W) :
    proj T y' z' t =
      min (max (proj T y z t) (proj T y z y')) (proj T y z z') - proj T y z y' := by
  have d1 := dist_node hT y z y' t hy'
  have d2 := dist_node hT y z z' t hz'
  have d3 := dist_node hT y z z' y' hz'
  have c : T.dist y' t = T.dist t y' := SimpleGraph.dist_comm
  rw [hy'] at d3
  rw [show proj T y' z' t = (T.dist y' t + T.dist y' z' - T.dist t z') / 2 from rfl]
  omega

end TPLG
