import conjectures.evasiveness_general_bound.PrimeBase

/-!
# Small facts about the definitions of `Statement.lean`

Not part of the proof. They would fail if a definition said something else than meant.
-/

namespace Evasive

/-- Every graph is the graph of some answers. -/
theorem graphOf_surjective {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ x : Pair n → Bool, graphOf x = G := by
  classical
  refine ⟨fun e => decide (e.1 ∈ G.edgeSet), ?_⟩
  ext u v
  rw [graphOf_adj]
  simp only [decide_eq_true_eq, SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.ne, h⟩⟩

theorem exists_tree {α : Type} [DecidableEq α] (s : Finset α) :
    ∀ f : (α → Bool) → Bool, (∀ x y, (∀ a ∈ s, x a = y a) → f x = f y) →
      ∃ t : DTree α, (∀ x, t.eval x = f x) ∧ t.depth ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf
    exact ⟨.leaf (f fun _ => false), fun x => hf _ _ (by simp), by simp [DTree.depth]⟩
  | insert a s ha ih =>
    intro f hf
    have h : ∀ b : Bool, ∃ t : DTree α, (∀ x, t.eval x = f (Function.update x a b)) ∧
        t.depth ≤ s.card := by
      intro b
      refine ih (fun x => f (Function.update x a b)) fun x y hxy => hf _ _ fun c hc => ?_
      by_cases hca : c = a
      · subst hca; simp
      · simp [Function.update_of_ne hca, hxy c ((Finset.mem_insert.mp hc).resolve_left hca)]
    obtain ⟨t₀, h₀, d₀⟩ := h false
    obtain ⟨t₁, h₁, d₁⟩ := h true
    refine ⟨.node a t₀ t₁, fun x => ?_, ?_⟩
    · cases hx : x a
      · simp only [DTree.eval, hx, h₀, Bool.false_eq_true, if_false]
        rw [← hx, Function.update_eq_self]
      · simp only [DTree.eval, hx, h₁, if_true]
        rw [← hx, Function.update_eq_self]
    · rw [Finset.card_insert_of_notMem ha]
      simp only [DTree.depth]
      omega

/-- Every property of graphs on `Fin n` has a decision tree with at most `n(n-1)/2` questions. So
the bound of `Claim` speaks about trees that exist, and `1/2` is the most the constant can be. -/
theorem exists_tree_choose {n : ℕ} (P : SimpleGraph (Fin n) → Prop) :
    ∃ t : DTree (Pair n), (∀ x, t.eval x = true ↔ P (graphOf x)) ∧ t.depth ≤ n.choose 2 := by
  classical
  obtain ⟨t, h, hd⟩ := exists_tree (Finset.univ : Finset (Pair n))
    (fun x => decide (P (graphOf x)))
    (fun x y hxy => by rw [show x = y from funext fun a => hxy a (Finset.mem_univ a)])
  refine ⟨t, fun x => by rw [h]; exact decide_eq_true_iff, ?_⟩
  rwa [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin] at hd

/-- The same for `DecidedIn`. (`decidedIn_iff` in `Tree.lean` compares `DecidedIn` with trees.) -/
theorem decidedIn_choose {n : ℕ} (P : SimpleGraph (Fin n) → Prop) :
    DecidedIn (fun x : Pair n → Bool => P (graphOf x)) (n.choose 2) :=
  (decidedIn_iff _ _).mpr (exists_tree_choose P)

/-- On a prime number of points the full conjecture holds (Rivest and Vuillemin): some tree
reaches `q(q-1)/2` and none is shallower. -/
theorem prime_exact {q : ℕ} (hq : q.Prime) (P : SimpleGraph (Fin q) → Prop)
    (hP : IsGood P) :
    (∃ t : DTree (Pair q), Computes t P ∧ t.depth = q.choose 2) ∧
      ∀ t : DTree (Pair q), Computes t P → q.choose 2 ≤ t.depth := by
  refine ⟨?_, prime_base oliverAb hq P hP⟩
  obtain ⟨t, ht, hd⟩ := exists_tree_choose P
  exact ⟨t, ht, le_antisymm hd (prime_base oliverAb hq P hP t ht)⟩

end Evasive
