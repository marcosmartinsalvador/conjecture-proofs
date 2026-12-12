import conjectures.bipartite_thickness.Stars

/-! The bipartite Euler inequality for arbitrary continuous plane drawings.
Take each column's entire star of half-arcs. For each row, use the component
of its star left after removing all the column regions. Each incident edge
reaches its own column first, because its first half is disjoint from every
other column star. These disjoint regions exhibit the graph as a grid minor. -/
namespace BT
open Set
variable {m n : ℕ} {A : Finset (Fin m × Fin n)}

theorem Stars.bound (D : Stars A) (hs : 3 ≤ m+n) : A.card ≤ 2*(m+n-2) := by
  let K : Left A ⊕ Right A → Set Point := Sum.elim D.L D.R
  obtain ⟨M,cover,sep⟩ := Mesh.exists_mesh K (by rintro (i|j); exact D.lc i; exact D.rc j)
  have meet (i j) (p) (hi : M.Hit (K i) p) (hj : M.Hit (K j) p) :
      ∃ x ∈ K i, x ∈ K j := by
    by_contra hn
    exact sep i j (Set.disjoint_left.mpr (fun x hx hy => hn ⟨x,hx,hy⟩)) p hi hj
  have cross (i j) (p) (hi : M.Hit (D.L i) p) (hj : M.Hit (D.R j) p) :
      ∃ e : ↥A, i = .inr e ∧ j = .inr e := by
    obtain ⟨x,hx,hy⟩ := meet (.inl i) (.inr j) p hi hj
    exact D.lr _ _ _ hx hy
  choose r ir hr using fun i : Fin m =>
    cover (.inl (.inl i)) (D.row i) (D.lm (.inl i))
  choose c ic hc using fun j : Fin n =>
    cover (.inr (.inl j)) (D.col j) (D.rm (.inl j))
  have baseL (i) : M.Hit (D.L i) (r (rowOf A i)) :=
    ⟨ir _,_,D.lm i,hr _⟩
  have baseR (j) : M.Hit (D.R j) (c (colOf A j)) :=
    ⟨ic _,_,D.rm j,hc _⟩
  let C (j : Fin n) (p : Pixel) := ∃ k, colOf A k = j ∧ M.Hit (D.R k) p
  let P (i : Fin m) (p : Pixel) :=
    (∃ k, rowOf A k = i ∧ M.Hit (D.L k) p) ∧ ∀ j, ¬ C j p
  let R (i : Fin m) := Component M.n (P i) (r i)
  have root (i) : P i (r i) := by
    refine ⟨⟨.inl i,rfl,baseL (.inl i)⟩,?_⟩
    rintro j ⟨k,_,hp⟩
    obtain ⟨_,bad,_⟩ := cross (.inl i) k _ (baseL (.inl i)) hp
    cases bad
  refine grid_bound hs r c R C ir ic (fun i => ⟨root i,fun _ h _ => h⟩)
    (fun j => ⟨.inl j,rfl,baseR (.inl j)⟩) (fun _ _ h => Component.conn h)
    ?_ ?_ ?_ (fun _ j _ h => h.1.2 j) ?_
  · rintro j p ⟨k,rfl,hk⟩
    exact (M.connected (D.rp k) (cover (.inr k)) (baseR k) hk).mono
      (fun _ h => ⟨k,rfl,h⟩)
  · rintro i j p ⟨⟨⟨a,rfl,ha⟩,_⟩,_⟩ ⟨⟨⟨b,rfl,hb⟩,_⟩,_⟩
    obtain ⟨x,hx,hy⟩ := meet (.inl a) (.inl b) p ha hb
    exact D.ll _ _ _ hx hy
  · rintro i j p ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    obtain ⟨x,hx,hy⟩ := meet (.inr a) (.inr b) p ha hb
    exact D.rr _ _ _ hx hy
  · intro a ha
    let e : ↥A := ⟨a,ha⟩
    obtain ⟨x,hx,hy⟩ := D.mid e
    obtain ⟨p,hp,xp⟩ := cover (.inl (.inr e)) x hx
    have target : C a.2 p := ⟨.inr e,rfl,hp,x,hy,xp⟩
    have path := M.connected (D.lp (.inr e)) (cover (.inl (.inr e)))
      (baseL (.inr e)) ⟨hp,x,hx,xp⟩
    apply first_touch (root a.1) (fun h => h.2 a.2 target) path
    intro q hq
    by_cases h : C a.2 q
    · exact Or.inr h
    refine Or.inl ⟨⟨.inr e,rfl,hq⟩,?_⟩
    rintro j ⟨k,_,hk⟩
    obtain ⟨f,eq,rfl⟩ := cross (.inr e) k q hq hk
    cases Sum.inr.inj eq
    exact h ⟨.inr e,rfl,hk⟩

theorem plane_bound (hs : 3 ≤ m+n) (H : Plane A) : A.card ≤ 2*(m+n-2) := by
  obtain ⟨D⟩ := H.stars
  exact D.bound hs

end BT
