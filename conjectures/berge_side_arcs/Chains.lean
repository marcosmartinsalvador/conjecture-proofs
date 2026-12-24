import Mathlib
import conjectures.berge_side_arcs.Statement

/-!
Cutting an acyclic partial matching into paths. `S` is a relation on a finite set, without
cycles, in which every vertex has at most one successor and at most one predecessor.
-/

namespace BergeSideArcs

open Finset Classical Relation

variable {V : Type} [Fintype V]

theorem wf_back {S : V → V → Prop} (hac : ∀ v, ¬ TransGen S v v) : WellFounded S := by
  have : IsTrans V (TransGen S) := inferInstance
  have h2 : Std.Irrefl (TransGen S) := ⟨hac⟩
  exact Subrelation.wf (fun h => TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (TransGen S))

theorem wf_fwd {S : V → V → Prop} (hac : ∀ v, ¬ TransGen S v v) :
    WellFounded (fun x y => S y x) := by
  apply wf_back
  intro v hv
  apply hac v
  have := (transGen_swap (r := S)).1 hv
  exact this

/-- The path starting at `v` and following `S` as long as possible. -/
theorem exists_chain {S : V → V → Prop} (hac : ∀ v, ¬ TransGen S v v) (v : V) :
    ∃ t : List V, (v :: t).IsChain S ∧ ∀ w, ¬ S ((v :: t).getLast (by simp)) w := by
  induction v using (wf_fwd hac).induction with
  | _ v ih =>
    by_cases h : ∃ w, S v w
    · obtain ⟨w, hw⟩ := h
      obtain ⟨t, h1, h2⟩ := ih w hw
      refine ⟨w :: t, ?_, ?_⟩
      · exact List.isChain_cons_cons.2 ⟨hw, h1⟩
      · simpa using h2
    · push Not at h
      exact ⟨[], by simp, by simpa using h⟩

omit [Fintype V] in
theorem nodup_of_chain {S : V → V → Prop} (hac : ∀ v, ¬ TransGen S v v) {l : List V}
    (h : l.IsChain S) : l.Nodup := by
  have h1 : l.IsChain (TransGen S) := h.imp fun _ _ h => TransGen.single h
  have h2 := h1.pairwise
  refine h2.imp ?_
  rintro a b hab rfl
  exact hac a hab

omit [Fintype V] in
theorem succ_mem {S : V → V → Prop} (hfun : ∀ u v w, S u v → S u w → v = w) :
    ∀ (l : List V) (hne : l ≠ []), l.IsChain S → (∀ w, ¬ S (l.getLast hne) w) →
      ∀ u ∈ l, ∀ w, S u w → w ∈ l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _ hc hl u hu w hw
    cases t with
    | nil =>
      simp at hu hl; subst hu; exact absurd hw (hl w)
    | cons y t =>
      rw [List.isChain_cons_cons] at hc
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [hfun _ _ _ hw hc.1]; simp
      · exact List.mem_cons_of_mem _ (ih (by simp) hc.2 (by simpa using hl) u hu w hw)

omit [Fintype V] in
theorem pred_mem {S : V → V → Prop} :
    ∀ (x : V) (t : List V), (x :: t).IsChain S → ∀ u ∈ x :: t, u = x ∨ ∃ u' ∈ x :: t, S u' u := by
  intro x t
  induction t generalizing x with
  | nil => intro _ u hu; left; simpa using hu
  | cons y t ih =>
    intro hc u hu
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hu with rfl | hu
    · left; rfl
    · right
      rcases ih y hc.2 u hu with rfl | ⟨u', h1, h2⟩
      · exact ⟨x, by simp, hc.1⟩
      · exact ⟨u', List.mem_cons_of_mem _ h1, h2⟩

/-- An acyclic partial matching `S` is cut into paths: every vertex lies on exactly one of
them, consecutive vertices are matched, the first has no predecessor, the last no successor. -/
theorem exists_partition {S : V → V → Prop} (hac : ∀ v, ¬ TransGen S v v)
    (hfun : ∀ u v w, S u v → S u w → v = w) (hinj : ∀ u v w, S u w → S v w → u = v) :
    ∃ Q : Finset (List V), IsPathPartition S Q ∧
      ∀ q ∈ Q, ∀ hne : q ≠ [], (∀ u, ¬ S u (q.head hne)) ∧ ∀ w, ¬ S (q.getLast hne) w := by
  choose t ht hl using exists_chain hac
  let Q : Finset (List V) := (univ.filter fun v => ∀ u, ¬ S u v).image fun v => v :: t v
  have huniq : ∀ u v w, (∀ x, ¬ S x v) → (∀ x, ¬ S x w) → u ∈ v :: t v → u ∈ w :: t w →
      v = w := by
    intro u
    induction u using (wf_back hac).induction with
    | _ u ih =>
      intro v w hv hw huv huw
      rcases pred_mem v (t v) (ht v) u huv with h1 | ⟨u1, h1, h2⟩
      · rcases pred_mem w (t w) (ht w) u huw with h3 | ⟨u2, h3, h4⟩
        · rw [← h1, h3]
        · exact absurd h4 (h1 ▸ hv u2)
      · rcases pred_mem w (t w) (ht w) u huw with h3 | ⟨u2, h3, h4⟩
        · exact absurd h2 (h3 ▸ hw u1)
        · have := hinj _ _ _ h2 h4
          subst this
          exact ih u1 h2 v w hv hw h1 h3
  have hex : ∀ u, ∃ v, (∀ x, ¬ S x v) ∧ u ∈ v :: t v := by
    intro u
    induction u using (wf_back hac).induction with
    | _ u ih =>
      by_cases h : ∃ x, S x u
      · obtain ⟨x, hx⟩ := h
        obtain ⟨v, hv, hm⟩ := ih x hx
        exact ⟨v, hv, succ_mem hfun _ (by simp) (ht v) (hl v) x hm u hx⟩
      · push Not at h
        exact ⟨u, h, by simp⟩
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨by simp, nodup_of_chain hac (ht v), ht v⟩
  · intro u
    obtain ⟨v, hv, hm⟩ := hex u
    refine ⟨v :: t v, ⟨Finset.mem_image.2 ⟨v, by simpa using hv, rfl⟩, hm⟩, ?_⟩
    rintro q ⟨hq, huq⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    have : v = w := huniq u v w hv (by simpa using hw) hm huq
    subst this; rfl
  · intro q hq hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨by simpa using hv, hl v⟩

/-- Summing over the vertices is summing over the paths and along each path. -/
theorem sum_partition {adj : V → V → Prop} {P : Finset (List V)} (hP : IsPathPartition adj P)
    (g : V → ℤ) : ∑ p ∈ P, (p.map g).sum = ∑ v, g v := by
  have h1 : ∀ p ∈ P, (p.map g).sum = ∑ v ∈ p.toFinset, g v := fun p hp =>
    (List.sum_toFinset g (hP.1 p hp).2.1).symm
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · congr 1
    ext v
    obtain ⟨p, hp, _⟩ := hP.2 v
    simp only [mem_biUnion, List.mem_toFinset, mem_univ, iff_true]
    exact ⟨p, hp⟩
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    exact hpq ((hP.2 v).unique ⟨hp, by simpa using hv⟩ ⟨hq, by simpa using hv'⟩)

end BergeSideArcs
