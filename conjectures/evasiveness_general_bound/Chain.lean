import conjectures.evasiveness_general_bound.Restrict
import conjectures.evasiveness_general_bound.Graphs

/-!
The reduction of Kahn, Saks and Sturtevant (1984): a nontrivial increasing property on `k + 1`
vertices either restricts to one on `k` vertices (fix the pairs through the last vertex all
present, or all absent), or the star has it and the complete graph on the other vertices does not
("case 3"). So a lower bound for a base size `Q` and for case 3 on every size between `Q` and `n`
is a lower bound on every size between `Q` and `n`.
-/

namespace Evasive

open SimpleGraph

/-- An increasing property of graphs on `Fin k`, invariant under renaming, not constant. -/
def IsGood {k : ℕ} (P : SimpleGraph (Fin k) → Prop) : Prop :=
  (∀ G H : SimpleGraph (Fin k), G ≤ H → P G → P H) ∧
  (∀ (G : SimpleGraph (Fin k)) (σ : Fin k ≃ Fin k), P (G.map σ.toEmbedding) ↔ P G) ∧
  (∃ G, P G) ∧ (∃ G, ¬ P G)

/-- The tree `t` computes the property `P`. -/
def Computes {k : ℕ} (t : DTree (Pair k)) (P : SimpleGraph (Fin k) → Prop) : Prop :=
  ∀ x : Pair k → Bool, t.eval x = true ↔ P (graphOf x)

theorem IsGood.top {k : ℕ} {P : SimpleGraph (Fin k) → Prop} (h : IsGood P) : P ⊤ := by
  obtain ⟨G, hG⟩ := h.2.2.1
  exact h.1 G ⊤ le_top hG

theorem IsGood.not_bot {k : ℕ} {P : SimpleGraph (Fin k) → Prop} (h : IsGood P) : ¬ P ⊥ := by
  intro hb
  obtain ⟨G, hG⟩ := h.2.2.2
  exact hG (h.1 ⊥ G bot_le hb)

/-- Fix the answers to the pairs through the last vertex as `d`; rename the other pairs. -/
noncomputable def fixLast {k : ℕ} (d : Bool) (e : Pair (k + 1)) : Bool ⊕ Pair k := by
  classical
  exact if h : ∃ e', liftPair Fin.castSuccEmb e' = e then .inr h.choose else .inl d

theorem last_not_mem_lift {k : ℕ} (e' : Pair k) :
    Fin.last k ∉ (liftPair Fin.castSuccEmb e').1 := by
  simp only [liftPair, Sym2.mem_map]
  rintro ⟨a, _, ha⟩
  exact Fin.castSucc_ne_last a (by simpa using ha)

theorem combine_fixLast_of_mem {k : ℕ} (d : Bool) (y : Pair k → Bool) (e : Pair (k + 1))
    (he : Fin.last k ∈ e.1) : combine (fixLast d) y e = d := by
  have h : ¬ ∃ e', liftPair Fin.castSuccEmb e' = e := by
    rintro ⟨e', rfl⟩
    exact last_not_mem_lift e' he
  unfold combine fixLast
  rw [dif_neg h]

theorem combine_fixLast_lift {k : ℕ} (d : Bool) (y : Pair k → Bool) (e' : Pair k) :
    combine (fixLast d) y (liftPair Fin.castSuccEmb e') = y e' := by
  have h : ∃ e'', liftPair Fin.castSuccEmb e'' = liftPair Fin.castSuccEmb e' := ⟨e', rfl⟩
  have hc : h.choose = e' := liftPair_injective _ h.choose_spec
  unfold combine fixLast
  rw [dif_pos h]
  simp only [hc]

/-- What the fixed answers add: the star at the last vertex, or nothing. -/
def Bd (k : ℕ) (d : Bool) : SimpleGraph (Fin (k + 1)) :=
  if d then starGraph (Fin.last k) else ⊥

theorem Bd_adj_castSucc {k : ℕ} (d : Bool) (i j : Fin k) :
    ¬ (Bd k d).Adj i.castSucc j.castSucc := by
  cases d <;> simp [Bd, starGraph_adj, Fin.castSucc_ne_last]

theorem Bd_adj_last {k : ℕ} (d : Bool) (j : Fin k) :
    (Bd k d).Adj (Fin.last k) j.castSucc ↔ d = true := by
  cases d <;> simp [Bd, starGraph_adj, (Fin.castSucc_ne_last j).symm]

theorem graphOf_combine_fixLast {k : ℕ} (d : Bool) (y : Pair k → Bool) :
    graphOf (combine (fixLast d) y) = (graphOf y).map Fin.castSuccEmb ⊔ Bd k d := by
  ext u v
  rw [sup_adj, map_adj, graphOf_adj]
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last =>
      simp only [ne_eq, not_true_eq_false, IsEmpty.exists_iff, false_iff, not_or]
      refine ⟨?_, (Bd k d).irrefl⟩
      rintro ⟨u', v', _, hu, _⟩
      exact Fin.castSucc_ne_last u' (by simpa using hu)
    | cast j =>
      have hne : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      have hmem : Fin.last k ∈ (⟨s(Fin.last k, j.castSucc), pair_ne hne⟩ : Pair (k + 1)).1 :=
        Sym2.mem_mk_left _ _
      constructor
      · rintro ⟨_, hx⟩
        rw [combine_fixLast_of_mem d y _ hmem] at hx
        exact Or.inr ((Bd_adj_last d j).2 hx)
      · rintro (⟨u', v', _, hu, _⟩ | hB)
        · exact absurd (by simpa using hu) (Fin.castSucc_ne_last u')
        · exact ⟨hne, by rw [combine_fixLast_of_mem d y _ hmem]; exact (Bd_adj_last d j).1 hB⟩
  | cast i =>
    induction v using Fin.lastCases with
    | last =>
      have hne : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
      have hmem : Fin.last k ∈ (⟨s(i.castSucc, Fin.last k), pair_ne hne⟩ : Pair (k + 1)).1 :=
        Sym2.mem_mk_right _ _
      constructor
      · rintro ⟨_, hx⟩
        rw [combine_fixLast_of_mem d y _ hmem] at hx
        exact Or.inr (((Bd_adj_last d i).2 hx).symm)
      · rintro (⟨u', v', _, _, hv⟩ | hB)
        · exact absurd (by simpa using hv) (Fin.castSucc_ne_last v')
        · exact ⟨hne, by
            rw [combine_fixLast_of_mem d y _ hmem]; exact (Bd_adj_last d i).1 hB.symm⟩
    | cast j =>
      constructor
      · rintro ⟨h, hx⟩
        have hij : i ≠ j := fun e => h (by rw [e])
        have hp : (⟨s(i.castSucc, j.castSucc), pair_ne h⟩ : Pair (k + 1)) =
            liftPair Fin.castSuccEmb ⟨s(i, j), pair_ne hij⟩ := Subtype.ext (by simp [liftPair])
        rw [hp, combine_fixLast_lift] at hx
        exact Or.inl ⟨i, j, (graphOf_adj y i j).2 ⟨hij, hx⟩, by simp, by simp⟩
      · rintro (⟨u', v', hadj, hu, hv⟩ | hB)
        · have hu' : u' = i := Fin.castSucc_injective _ (by simpa using hu)
          have hv' : v' = j := Fin.castSucc_injective _ (by simpa using hv)
          subst hu' hv'
          obtain ⟨hij, hx⟩ := (graphOf_adj y u' v').1 hadj
          have h : u'.castSucc ≠ v'.castSucc := fun e => hij (Fin.castSucc_injective _ e)
          have hp : (⟨s(u'.castSucc, v'.castSucc), pair_ne h⟩ : Pair (k + 1)) =
              liftPair Fin.castSuccEmb ⟨s(u', v'), pair_ne hij⟩ := Subtype.ext (by simp [liftPair])
          refine ⟨h, ?_⟩
          rw [hp, combine_fixLast_lift]
          exact hx
        · exact absurd hB (Bd_adj_castSucc d i j)

/-- A permutation of `Fin k`, extended to `Fin (k + 1)` by fixing the last vertex. -/
def extLast {k : ℕ} (σ : Fin k ≃ Fin k) : Fin (k + 1) ≃ Fin (k + 1) :=
  (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm

theorem extLast_castSucc {k : ℕ} (σ : Fin k ≃ Fin k) (i : Fin k) :
    extLast σ i.castSucc = (σ i).castSucc := by
  simp [extLast, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

theorem extLast_last {k : ℕ} (σ : Fin k ≃ Fin k) : extLast σ (Fin.last k) = Fin.last k := by
  simp [extLast, finSuccEquivLast_last, finSuccEquivLast_symm_none]

theorem Bd_map_extLast {k : ℕ} (d : Bool) (σ : Fin k ≃ Fin k) :
    (Bd k d).map (extLast σ).toEmbedding = Bd k d := by
  cases d
  · simp only [Bd]
    exact map_bot_graph _
  · simp only [Bd, if_true]
    rw [map_starGraph, extLast_last]

theorem map_castSucc_perm {k : ℕ} (G : SimpleGraph (Fin k)) (σ : Fin k ≃ Fin k) (d : Bool) :
    (G.map σ.toEmbedding).map Fin.castSuccEmb ⊔ Bd k d =
      (G.map Fin.castSuccEmb ⊔ Bd k d).map (extLast σ).toEmbedding := by
  rw [map_sup_graph, Bd_map_extLast, map_map, map_map]
  congr 2
  funext i
  simp [extLast_castSucc]

/-- One step of the reduction. -/
theorem step {k : ℕ} (P : SimpleGraph (Fin (k + 1)) → Prop) (hP : IsGood P) (d : Bool)
    (hT : P ((⊤ : SimpleGraph (Fin k)).map Fin.castSuccEmb ⊔ Bd k d)) (hB : ¬ P (Bd k d))
    (t : DTree (Pair (k + 1))) (ht : Computes t P) :
    ∃ P' : SimpleGraph (Fin k) → Prop, IsGood P' ∧
      ∃ t' : DTree (Pair k), Computes t' P' ∧ t'.depth ≤ t.depth := by
  refine ⟨fun G => P (G.map Fin.castSuccEmb ⊔ Bd k d), ⟨?_, ?_, ⟨⊤, hT⟩, ⟨⊥, ?_⟩⟩,
    t.restrict (fixLast d), ?_, DTree.depth_restrict _ _⟩
  · intro G H hGH h
    exact hP.1 _ _ (sup_le_sup_right (map_monotone _ hGH) _) h
  · intro G σ
    show P ((G.map σ.toEmbedding).map Fin.castSuccEmb ⊔ Bd k d) ↔ P (G.map Fin.castSuccEmb ⊔ Bd k d)
    rw [map_castSucc_perm]
    exact hP.2.1 _ _
  · show ¬ P ((⊥ : SimpleGraph (Fin k)).map Fin.castSuccEmb ⊔ Bd k d)
    rw [map_bot_graph, bot_sup_eq]
    exact hB
  · intro y
    rw [DTree.eval_restrict, ht, graphOf_combine_fixLast]

theorem top_map_sup_star {k : ℕ} :
    (⊤ : SimpleGraph (Fin k)).map Fin.castSuccEmb ⊔ Bd k true = ⊤ := by
  ext u v
  rw [sup_adj, map_adj, top_adj]
  simp only [Bd, if_true, starGraph_adj, top_adj]
  constructor
  · rintro (⟨u', v', h, rfl, rfl⟩ | ⟨h, _⟩)
    · exact fun e => h (Fin.castSucc_injective _ (by simpa using e))
    · exact h
  · intro h
    induction u using Fin.lastCases with
    | last => exact Or.inr ⟨h, Or.inl rfl⟩
    | cast i =>
      induction v using Fin.lastCases with
      | last => exact Or.inr ⟨h, Or.inr rfl⟩
      | cast j =>
        exact Or.inl ⟨i, j, fun e => h (by rw [e]), by simp, by simp⟩

theorem top_map_sup_bot {k : ℕ} :
    (⊤ : SimpleGraph (Fin k)).map Fin.castSuccEmb ⊔ Bd k false = coStarGraph (Fin.last k) := by
  ext u v
  rw [sup_adj, map_adj, coStarGraph_adj]
  simp only [Bd, Bool.false_eq_true, if_false, bot_adj, or_false, top_adj]
  constructor
  · rintro ⟨u', v', h, rfl, rfl⟩
    exact ⟨fun e => h (Fin.castSucc_injective _ (by simpa using e)),
      by simpa using Fin.castSucc_ne_last u', by simpa using Fin.castSucc_ne_last v'⟩
  · rintro ⟨h, hu, hv⟩
    induction u using Fin.lastCases with
    | last => exact absurd rfl hu
    | cast i =>
      induction v using Fin.lastCases with
      | last => exact absurd rfl hv
      | cast j => exact ⟨i, j, fun e => h (by rw [e]), by simp, by simp⟩

/-- **The chain.** A bound `L` for the base size `Q` and for case 3 on every size up to `n`
is a bound for every nontrivial increasing invariant property on every size from `Q` to `n`. -/
theorem chain (L Q n : ℕ)
    (hbase : ∀ P : SimpleGraph (Fin Q) → Prop, IsGood P → ∀ t, Computes t P → L ≤ t.depth)
    (h3 : ∀ k, Q ≤ k → k + 1 ≤ n → ∀ P : SimpleGraph (Fin (k + 1)) → Prop, IsGood P →
      P (starGraph (Fin.last k)) → ¬ P (coStarGraph (Fin.last k)) →
      ∀ t, Computes t P → L ≤ t.depth) :
    ∀ k, Q ≤ k → k ≤ n → ∀ P : SimpleGraph (Fin k) → Prop, IsGood P →
      ∀ t, Computes t P → L ≤ t.depth := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => hbase
  | succ k hQk ih =>
    intro hkn P hP t ht
    by_cases hs : P (starGraph (Fin.last k))
    · by_cases hc : P (coStarGraph (Fin.last k))
      · have hT : P ((⊤ : SimpleGraph (Fin k)).map Fin.castSuccEmb ⊔ Bd k false) := by
          rw [top_map_sup_bot]; exact hc
        have hB : ¬ P (Bd k false) := by
          simp only [Bd, Bool.false_eq_true, if_false]; exact hP.not_bot
        obtain ⟨P', hP', t', ht', hd⟩ := step P hP false hT hB t ht
        exact le_trans (ih (by omega) P' hP' t' ht') hd
      · exact h3 k hQk hkn P hP hs hc t ht
    · have hT : P ((⊤ : SimpleGraph (Fin k)).map Fin.castSuccEmb ⊔ Bd k true) := by
        rw [top_map_sup_star]; exact hP.top
      have hB : ¬ P (Bd k true) := by
        simp only [Bd, if_true]; exact hs
      obtain ⟨P', hP', t', ht', hd⟩ := step P hP true hT hB t ht
      exact le_trans (ih (by omega) P' hP' t' ht') hd

end Evasive
