import conjectures.boolean_dimension_planar.Pieces

/-!
PROOF.md, part B: the colouring lemma, by distance layers.
-/

namespace BDP

universe u

variable {V : Type u} [Fintype V] {l m f : V → ℤ}

/-- The graph of the colouring lemma. -/
def G (l m f : V → ℤ) : SimpleGraph V where
  Adj u v := Adj l m f u v ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

omit [Fintype V] in
theorem ne_of_E {u v : V} (h : E l m f u v) : u ≠ v := by
  rintro rfl; unfold E at h; omega

omit [Fintype V] in
theorem adj_iff {u v : V} : (G l m f).Adj u v ↔ Adj l m f u v :=
  ⟨fun h => h.1, fun h => ⟨h, by rcases h with h | h; exacts [ne_of_E h, (ne_of_E h).symm]⟩⟩

omit [Fintype V] in
/-- Every vertex at distance `k + 1` has a neighbour at distance `k`. -/
theorem pred {W : Type u} (H : SimpleGraph W) {r x : W} {k : ℕ} (h : H.Reachable r x)
    (hk : H.dist r x = k + 1) : ∃ y, H.Adj x y ∧ H.Reachable r y ∧ H.dist r y = k := by
  obtain ⟨p, hp⟩ := h.symm.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm, hk] at hp
  cases p with
  | nil => simp at hp
  | @cons _ y _ h1 p =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
    refine ⟨y, h1, p.reverse.reachable, ?_⟩
    have a1 : H.dist r y ≤ k := by
      rw [← hp, ← SimpleGraph.Walk.length_reverse]; exact SimpleGraph.dist_le _
    obtain ⟨p', hp'⟩ := (p.reverse.reachable).exists_walk_length_eq_dist
    have a2 : H.dist r x ≤ H.dist r y + 1 := by
      rw [← hp']
      have := SimpleGraph.dist_le (p'.concat h1.symm)
      simpa using this
    omega

/-- **The colouring lemma**, PROOF.md, part B. -/
theorem lemma11 (F : Fam l m f) : ∃ c : V → Fin 54, ∀ u v, E l m f u v → c u ≠ c v := by
  classical
  let H := G l m f
  let root : V → V := fun v => (H.connectedComponentMk v).out
  have hroot : ∀ v, H.Reachable (root v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (H.connectedComponentMk v).out_eq
  have hadj : ∀ u v, H.Adj u v → root u = root v := by
    intro u v h
    have : H.connectedComponentMk u = H.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound h.reachable
    simp only [root, this]
  let d : V → ℕ := fun v => H.dist (root v) v
  have hd : ∀ u v, H.Adj u v → d v ≤ d u + 1 := by
    intro u v h
    obtain ⟨p, hp⟩ := (hroot u).exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (p.concat h)
    simp only [SimpleGraph.Walk.length_concat] at this
    simp only [d]
    rw [← hadj u v h]
    omega
  have layer : ∀ (r : V) (i : ℕ), ∃ c : V → Col, ∀ u w,
      (root u = r ∧ d u = i + 2) → (root w = r ∧ d w = i + 2) → E l m f u w → c u ≠ c w := by
    intro r i
    by_cases hr : root r = r
    swap
    · refine ⟨fun _ => .inr (.inr 0), fun u w hu => absurd ?_ hr⟩
      rw [← hu.1]
      have : H.connectedComponentMk (root u) = H.connectedComponentMk u :=
        SimpleGraph.ConnectedComponent.sound (hroot u)
      simp only [root] at this ⊢
      rw [this]
    have hr0 : d r = 0 := by
      simp only [d]
      rw [hr]; exact SimpleGraph.dist_self
    have back : ∀ v k, root v = r → d v = k + 1 → ∃ y, H.Adj v y ∧ root y = r ∧ d y = k := by
      intro v k h1 h2
      obtain ⟨y, h3, _, h5⟩ := pred H (hroot v) h2
      have h6 := hadj v y h3
      refine ⟨y, h3, by rw [← h6, h1], ?_⟩
      simp only [d]
      rw [← h6]; exact h5
    apply c3 F (fun v => root v = r ∧ d v ≤ i) (fun v => root v = r ∧ d v = i + 2) r
      ⟨hr, by omega⟩
    · intro T hT hTs
      have : ∀ k s, root s = r → d s = k → k ≤ i → T s := by
        intro k
        induction k with
        | zero =>
          intro s h1 h2 _
          have : s = r := by
            simp only [d] at h2
            rw [h1] at h2
            have h3 := hroot s
            rw [h1] at h3
            exact ((SimpleGraph.Reachable.dist_eq_zero_iff h3).1 h2).symm
          rw [this]; exact hT
        | succ k ih =>
          intro s h1 h2 h3
          obtain ⟨y, h4, h5, h6⟩ := back s k h1 h2
          exact hTs y s ⟨h5, by omega⟩ ⟨h1, by omega⟩ (ih y h5 h6 (by omega)) (adj_iff.1 h4.symm)
      intro s hs
      exact this _ s hs.1 rfl hs.2
    · rintro w ⟨_, h1⟩ ⟨_, h2⟩; omega
    · rintro w ⟨_, h1⟩ s ⟨_, h2⟩ h3
      have := hd s w (adj_iff.2 h3.symm)
      omega
    · rintro w ⟨h1, h2⟩
      obtain ⟨p, h3, h4, h5⟩ := back w (i + 1) h1 h2
      obtain ⟨s, h6, h7, h8⟩ := back p i h4 h5
      exact ⟨p, adj_iff.1 h3, s, ⟨h7, h8.le⟩, adj_iff.1 h6⟩
  choose g hg using layer
  let c : V → Fin 2 × Col := fun v => (⟨d v % 2, Nat.mod_lt _ (by norm_num)⟩,
    g (root v) (d v - 2) v)
  have hc : ∀ u v, E l m f u v → c u ≠ c v := by
    intro u v e heq
    have a1 : H.Adj u v := adj_iff.2 (Or.inl e)
    have a2 := hd u v a1
    have a3 := hd v u a1.symm
    have a4 := hadj u v a1
    simp only [c, Prod.mk.injEq, Fin.mk.injEq] at heq
    have a5 : d u = d v := by omega
    obtain ⟨i, hi⟩ | hlt : (∃ i, d u = i + 2) ∨ d u < 2 := by
      by_cases h : d u < 2
      · exact Or.inr h
      · exact Or.inl ⟨d u - 2, by omega⟩
    · have := hg (root u) i u v ⟨rfl, hi⟩ ⟨a4.symm, by omega⟩ e
      apply this
      have h6 := heq.2
      rw [← a4, ← a5, show d u - 2 = i by omega] at h6
      exact h6
    · have h0 : d u = 0 ∨ d u = 1 := by omega
      have b1 := hroot u
      have b2 := hroot v
      rw [← a4] at b2
      rcases h0 with h0 | h0
      · have h1 : root u = u := (SimpleGraph.Reachable.dist_eq_zero_iff b1).1 h0
        have h2 : root u = v := by
          apply (SimpleGraph.Reachable.dist_eq_zero_iff b2).1
          have : d v = 0 := by omega
          simp only [d] at this
          rwa [← a4] at this
        exact ne_of_E e (h1.symm.trans h2)
      · obtain ⟨y, h3, h4, h5⟩ := pred H b1 h0
        have h6 : H.dist (root u) v = 0 + 1 := by
          have : d v = 1 := by omega
          simp only [d] at this
          rwa [← a4] at this
        obtain ⟨z, h7, h8, h9⟩ := pred H b2 h6
        have h10 := (SimpleGraph.Reachable.dist_eq_zero_iff h4).1 h5
        have h11 := (SimpleGraph.Reachable.dist_eq_zero_iff h8).1 h9
        rw [← h10] at h3
        rw [← h11] at h7
        have k1 := adj_iff.1 h3
        have k2 := adj_iff.1 h7
        generalize root u = t at k1 k2
        unfold Adj E at k1 k2
        unfold E at e
        omega
  have hcard : Fintype.card (Fin 2 × Col) = 54 := by
    simp [Col, ZMod.card]
  let eq := Fintype.equivFinOfCardEq hcard
  exact ⟨fun v => eq (c v), fun u v e h => hc u v e (eq.injective h)⟩

end BDP
