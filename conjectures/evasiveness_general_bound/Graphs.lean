import conjectures.evasiveness_general_bound.Case3Def

/-!
Facts about the graphs of `Statement.lean`: adjacency in `graphOf`, renaming the vertices of a
pair, the star and its complement under renaming.
-/

namespace Evasive

open SimpleGraph

theorem pair_ne {n : ℕ} {u v : Fin n} (h : u ≠ v) : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag :=
  Sym2.mk_isDiag_iff.not.mpr h

theorem graphOf_adj {n : ℕ} (x : Pair n → Bool) (u v : Fin n) :
    (graphOf x).Adj u v ↔ ∃ h : u ≠ v, x ⟨s(u, v), pair_ne h⟩ = true := by
  simp only [graphOf, fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hx⟩, huv⟩
    exact ⟨huv, hx⟩
  · rintro ⟨huv, hx⟩
    exact ⟨⟨pair_ne huv, hx⟩, huv⟩

/-- The graph whose edges are the pairs in `U`. -/
def graphFin {n : ℕ} (U : Finset (Pair n)) : SimpleGraph (Fin n) :=
  graphOf (fun e => decide (e ∈ U))

/-- Rename the two vertices of a pair. -/
def liftPair {k m : ℕ} (ι : Fin k ↪ Fin m) (e : Pair k) : Pair m :=
  ⟨Sym2.map ι e.1, by rw [Sym2.isDiag_map ι.injective]; exact e.2⟩

theorem liftPair_val {k m : ℕ} (ι : Fin k ↪ Fin m) (u v : Fin k)
    (h : ¬ (s(u, v) : Sym2 (Fin k)).IsDiag) :
    (liftPair ι ⟨s(u, v), h⟩).1 = s(ι u, ι v) := by
  simp [liftPair]

theorem liftPair_injective {k m : ℕ} (ι : Fin k ↪ Fin m) : Function.Injective (liftPair ι) := by
  intro a b h
  apply Subtype.ext
  exact Sym2.map.injective ι.injective (congrArg Subtype.val h)

/-- A permutation of the vertices, acting on pairs. -/
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Pair n) where
  toFun := liftPair σ.toEmbedding
  invFun := liftPair σ.symm.toEmbedding
  left_inv e := by
    apply Subtype.ext
    simp [liftPair, Sym2.map_map]
  right_inv e := by
    apply Subtype.ext
    simp [liftPair, Sym2.map_map]

theorem liftPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Pair n) :
    liftPerm σ e = liftPair σ.toEmbedding e := rfl

/-- The action of the vertex permutations on pairs, as a group homomorphism. -/
def liftHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Pair n) where
  toFun := liftPerm
  map_one' := by
    ext e : 1
    apply Subtype.ext
    simp [liftPerm, liftPair]
  map_mul' σ τ := by
    ext e : 1
    apply Subtype.ext
    simp [liftPerm, liftPair, Sym2.map_map, Function.comp_def]

theorem liftHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Pair n) :
    liftHom n σ e = liftPair σ.toEmbedding e := rfl

theorem liftHom_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n)
    (h : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag) :
    ((liftHom n σ) ⟨s(u, v), h⟩).1 = s(σ u, σ v) := by
  simp [liftHom_apply, liftPair]

/-- Renaming the vertices of the pairs in `U` renames the graph. -/
theorem graphFin_map {n : ℕ} (U : Finset (Pair n)) (σ : Equiv.Perm (Fin n)) :
    graphFin (U.map (liftHom n σ).toEmbedding) = (graphFin U).map σ.toEmbedding := by
  ext u v
  simp only [graphFin, graphOf_adj, map_adj, Finset.mem_map_equiv, decide_eq_true_eq]
  constructor
  · rintro ⟨huv, hU⟩
    refine ⟨σ.symm u, σ.symm v, ⟨fun h => huv (by simpa using congrArg σ h), ?_⟩, by simp, by simp⟩
    convert hU using 1
    apply Subtype.ext
    have : (liftHom n σ).symm = liftHom n σ⁻¹ := by
      rw [map_inv, Equiv.Perm.inv_def]
    rw [this]
    simp [liftHom_apply, liftPair, Equiv.Perm.inv_def]
  · rintro ⟨u', v', ⟨huv, hU⟩, rfl, rfl⟩
    refine ⟨fun h => huv (σ.injective h), ?_⟩
    convert hU using 1
    apply Subtype.ext
    have : (liftHom n σ).symm = liftHom n σ⁻¹ := by
      rw [map_inv, Equiv.Perm.inv_def]
    rw [this]
    simp [liftHom_apply, liftPair, Equiv.Perm.inv_def]

theorem map_sup_graph {V W : Type} (f : V ↪ W) (A B : SimpleGraph V) :
    (A ⊔ B).map f = A.map f ⊔ B.map f := by
  ext u v
  simp only [map_adj, sup_adj]
  constructor
  · rintro ⟨u', v', (h | h), rfl, rfl⟩
    · exact Or.inl ⟨u', v', h, rfl, rfl⟩
    · exact Or.inr ⟨u', v', h, rfl, rfl⟩
  · rintro (⟨u', v', h, rfl, rfl⟩ | ⟨u', v', h, rfl, rfl⟩)
    · exact ⟨u', v', Or.inl h, rfl, rfl⟩
    · exact ⟨u', v', Or.inr h, rfl, rfl⟩

theorem map_bot_graph {V W : Type} (f : V ↪ W) : (⊥ : SimpleGraph V).map f = ⊥ := by
  ext u v
  simp [map_adj]

theorem starGraph_adj {k : ℕ} (c u v : Fin k) :
    (starGraph c).Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c) := by
  simp only [starGraph, fromRel_adj]
  tauto

theorem coStarGraph_adj {k : ℕ} (c u v : Fin k) :
    (coStarGraph c).Adj u v ↔ u ≠ v ∧ u ≠ c ∧ v ≠ c := by
  simp only [coStarGraph, fromRel_adj]
  tauto

theorem map_starGraph {k : ℕ} (c : Fin k) (σ : Equiv.Perm (Fin k)) :
    (starGraph c).map σ.toEmbedding = starGraph (σ c) := by
  ext u v
  simp only [map_adj, starGraph_adj]
  constructor
  · rintro ⟨u', v', ⟨hne, h⟩, rfl, rfl⟩
    exact ⟨fun h' => hne (σ.injective h'), by rcases h with rfl | rfl <;> simp⟩
  · rintro ⟨hne, h⟩
    refine ⟨σ.symm u, σ.symm v, ⟨fun h' => hne (by simpa using congrArg σ h'), ?_⟩, by simp, by simp⟩
    rcases h with rfl | rfl <;> simp

theorem map_coStarGraph {k : ℕ} (c : Fin k) (σ : Equiv.Perm (Fin k)) :
    (coStarGraph c).map σ.toEmbedding = coStarGraph (σ c) := by
  ext u v
  simp only [map_adj, coStarGraph_adj]
  constructor
  · rintro ⟨u', v', ⟨hne, h1, h2⟩, rfl, rfl⟩
    exact ⟨fun h' => hne (σ.injective h'), fun h' => h1 (σ.injective h'),
      fun h' => h2 (σ.injective h')⟩
  · rintro ⟨hne, h1, h2⟩
    refine ⟨σ.symm u, σ.symm v, ⟨fun h' => hne (by simpa using congrArg σ h'), ?_, ?_⟩,
      by simp, by simp⟩
    · intro h'; apply h1; rw [← h']; simp
    · intro h'; apply h2; rw [← h']; simp

theorem graphOf_not {n : ℕ} (x : Pair n → Bool) : graphOf (fun e => !x e) = (graphOf x)ᶜ := by
  ext u v
  simp only [graphOf_adj, compl_adj, Bool.not_eq_true']
  constructor
  · rintro ⟨huv, h⟩
    exact ⟨huv, fun ⟨_, h'⟩ => by simp [h'] at h⟩
  · rintro ⟨huv, h⟩
    refine ⟨huv, ?_⟩
    cases hx : x ⟨s(u, v), pair_ne huv⟩
    · rfl
    · exact absurd ⟨huv, hx⟩ h

theorem map_compl_perm {k : ℕ} (G : SimpleGraph (Fin k)) (σ : Equiv.Perm (Fin k)) :
    (Gᶜ).map σ.toEmbedding = (G.map σ.toEmbedding)ᶜ := by
  ext u v
  simp only [map_adj, compl_adj]
  constructor
  · rintro ⟨u', v', ⟨hne, h⟩, rfl, rfl⟩
    refine ⟨fun h' => hne (σ.injective h'), ?_⟩
    rintro ⟨a, b, hab, ha, hb⟩
    rw [σ.injective ha, σ.injective hb] at hab
    exact h hab
  · rintro ⟨hne, h⟩
    refine ⟨σ.symm u, σ.symm v, ⟨fun h' => hne (by simpa using congrArg σ h'), ?_⟩, by simp, by simp⟩
    intro h'
    exact h ⟨σ.symm u, σ.symm v, h', by simp, by simp⟩

end Evasive
