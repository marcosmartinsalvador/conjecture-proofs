import Mathlib
import conjectures.berge_side_arcs.Statement
import conjectures.berge_side_arcs.Classes

/-!
Proof of the claim: choose a largest acyclic digraph `A` without side arcs that contains the
paths of `P`, add the side arcs that do not close a cycle with `A`, take labels, read off sets.
-/

namespace BergeSideArcs

open Relation Classical Finset

variable {V : Type}

/-- Consecutive on a path of `P`. -/
def Con (P : Finset (List V)) (u v : V) : Prop := ∃ p ∈ P, [u, v] <:+: p

theorem idx_lt {p : List V} (hp : p.Nodup) {u v : V} (h : [u, v] <:+: p) :
    p.idxOf u < p.idxOf v := by
  obtain ⟨l1, l2, rfl⟩ := h
  have h2 : (l1 ++ [u, v] ++ l2) = l1 ++ u :: v :: l2 := by simp
  rw [h2] at hp ⊢
  have hu : u ∉ l1 := fun h => (List.nodup_append.1 hp).2.2 u h u (by simp) rfl
  have hv : v ∉ l1 := fun h => (List.nodup_append.1 hp).2.2 v h v (by simp) rfl
  have huv : u ≠ v := by
    have := (List.nodup_append.1 hp).2.1
    rw [List.nodup_cons] at this
    intro h; exact this.1 (by simp [h])
  rw [List.idxOf_append_of_notMem hu, List.idxOf_append_of_notMem hv]
  simp [List.idxOf_cons_ne _ huv]

theorem con_acyclic {adj : V → V → Prop} {P : Finset (List V)} (hP : IsPathPartition adj P)
    (v : V) : ¬ TransGen (Con P) v v := by
  choose pth hpth _ using hP.2
  have hidx : ∀ u w, Con P u w → (pth u).idxOf u < (pth w).idxOf w := by
    rintro u w ⟨p, hp, h⟩
    have h1 : pth u = p := (hP.2 u).unique (hpth u) ⟨hp, h.subset (by simp)⟩
    have h2 : pth w = p := (hP.2 w).unique (hpth w) ⟨hp, h.subset (by simp)⟩
    rw [h1, h2]
    exact idx_lt (hP.1 p hp).2.1 h
  have : ∀ u w, TransGen (Con P) u w → (pth u).idxOf u < (pth w).idxOf w := by
    intro u w h
    induction h with
    | single h => exact hidx _ _ h
    | tail _ h ih => exact ih.trans (hidx _ _ h)
  exact fun h => lt_irrefl _ (this v v h)

theorem con_adj {adj : V → V → Prop} {P : Finset (List V)} (hP : IsPathPartition adj P)
    {u v : V} (h : Con P u v) : adj u v := by
  obtain ⟨p, hp, h⟩ := h
  have := (hP.1 p hp).2.2.infix h
  simpa using this

theorem pred_unique {p : List V} (hp : p.Nodup) {u w v : V} (h1 : [u, v] <:+: p)
    (h2 : [w, v] <:+: p) : u = w := by
  obtain ⟨l1, l2, rfl⟩ := h1
  obtain ⟨m1, m2, h⟩ := h2
  have e1 : (l1 ++ [u, v] ++ l2) = (l1 ++ [u]) ++ v :: l2 := by simp
  have e2 : (m1 ++ [w, v] ++ m2) = (m1 ++ [w]) ++ v :: m2 := by simp
  rw [e1, e2] at h
  rw [e1] at hp
  have hv1 : v ∉ l1 ++ [u] := fun h => (List.nodup_append.1 hp).2.2 v h v (by simp) rfl
  have hv2 : v ∉ m1 ++ [w] := by
    rw [← h] at hp
    exact fun h => (List.nodup_append.1 hp).2.2 v h v (by simp) rfl
  have h3 : (m1 ++ [w]).length = (l1 ++ [u]).length := by
    have := congrArg (List.idxOf v) h
    rwa [List.idxOf_append_of_notMem hv1, List.idxOf_append_of_notMem hv2, List.idxOf_cons_self,
      List.idxOf_cons_self, add_zero, add_zero] at this
  have h4 := (List.append_inj h h3).1
  have := congrArg List.getLast? h4
  simpa using this.symm

theorem con_not_side {adj : V → V → Prop} {k : ℕ} {P : Finset (List V)}
    (hP : IsPathPartition adj P) {u v : V} (h : Con P u v) : ¬ Side k P u v := by
  rintro ⟨q, hq, _, w, hw, hne⟩
  obtain ⟨p, hp, h⟩ := h
  have : p = q := (hP.2 v).unique ⟨hp, h.subset (by simp)⟩ ⟨hq, hw.subset (by simp)⟩
  subst this
  exact hne (pred_unique (hP.1 p hp).2.1 hw h)

/-- A largest acyclic digraph without side arcs that contains the paths of `P`. -/
theorem exists_maximal [Finite V] {adj : V → V → Prop} {k : ℕ} {P : Finset (List V)}
    (hP : IsPathPartition adj P) :
    ∃ A : V → V → Prop, (∀ u v, Con P u v → A u v) ∧ (∀ u v, A u v → adj u v ∧ ¬ Side k P u v) ∧
      (∀ v, ¬ TransGen A v v) ∧
      ∀ u v, adj u v → ¬ Side k P u v → ¬ A u v → ReflTransGen A v u := by
  let G : (V → V → Prop) → Prop := fun A =>
    (∀ u v, A u v → adj u v ∧ ¬ Side k P u v) ∧ ∀ v, ¬ TransGen A v v
  obtain ⟨A, hle, hA⟩ := Finite.exists_le_maximal (p := G) (a := Con P)
    ⟨fun u v h => ⟨con_adj hP h, con_not_side hP h⟩, con_acyclic hP⟩
  refine ⟨A, hle, hA.prop.1, hA.prop.2, ?_⟩
  intro u v huv hs hn
  by_contra hr
  let A' : V → V → Prop := fun x y => A x y ∨ (x = u ∧ y = v)
  have hG' : G A' := by
    refine ⟨?_, ?_⟩
    · rintro x y (h | ⟨rfl, rfl⟩)
      · exact hA.prop.1 x y h
      · exact ⟨huv, hs⟩
    · -- a walk in `A'` either stays in `A` or uses `u → v` once for the last time
      have key : ∀ x y, TransGen A' x y →
          TransGen A x y ∨ (ReflTransGen A x u ∧ ReflTransGen A v y) := by
        intro x y h
        induction h with
        | single h =>
          rcases h with h | ⟨rfl, rfl⟩
          · exact Or.inl (TransGen.single h)
          · exact Or.inr ⟨ReflTransGen.refl, ReflTransGen.refl⟩
        | tail _ h ih =>
          rcases h with h | ⟨rfl, rfl⟩
          · rcases ih with ih | ih
            · exact Or.inl (ih.tail h)
            · exact Or.inr ⟨ih.1, ih.2.tail h⟩
          · rcases ih with ih | ih
            · exact Or.inr ⟨ih.to_reflTransGen, ReflTransGen.refl⟩
            · exact absurd ih.2 hr
      intro x hx
      rcases key x x hx with h | h
      · exact hA.prop.2 x h
      · exact hr (h.2.trans h.1)
  have hle' : A ≤ A' := fun x y h => Or.inl h
  exact hn (hA.le_of_ge hG' hle' u v (Or.inr ⟨rfl, rfl⟩))

theorem isChain_con {P : Finset (List V)} {p : List V} (hp : p ∈ P) : p.IsChain (Con P) := by
  have : ∀ l : List V, l <:+: p → l.IsChain (Con P) := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      intro h
      cases t with
      | nil => simp
      | cons y t =>
        rw [List.isChain_cons_cons]
        refine ⟨⟨p, hp, ?_⟩, ih ?_⟩
        · exact (List.prefix_append [x, y] t).isInfix.trans h
        · exact (List.suffix_cons x (y :: t)).isInfix.trans h
  exact this p (List.infix_refl p)

/-- With fewer than `2 k + 4` vertices at most one path has more than `k + 1`. -/
theorem no_ties_of_card [Fintype V] {adj : V → V → Prop} {k : ℕ} {P : Finset (List V)}
    (hP : IsPathPartition adj P) (hk : Fintype.card V < 2 * k + 4) :
    ∀ p ∈ P, ∀ q ∈ P, k + 2 ≤ p.length → k + 2 ≤ q.length → p = q := by
  intro p hp q hq h1 h2
  by_contra hne
  have hd : Disjoint p.toFinset q.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hne ((hP.2 v).unique ⟨hp, by simpa using hv⟩ ⟨hq, by simpa using hv'⟩)
  have h3 := Finset.card_le_univ (p.toFinset ∪ q.toFinset)
  rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup (hP.1 p hp).2.1,
    List.toFinset_card_of_nodup (hP.1 q hq).2.1] at h3
  omega

end BergeSideArcs

open BergeSideArcs Relation Classical in
theorem result : Claim := by
  intro V _ adj hirr k hk P hopt hcase
  have hno : NoCycleTiesTwoBigPaths adj k P := by
    rcases hcase with h | h | h
    · exact h
    · exact fun _ _ _ _ p hp q hq _ _ h1 h2 => h p hp q hq h1.1 h2.1
    · exact fun _ _ _ _ p hp q hq _ _ h1 h2 =>
        no_ties_of_card hopt.1 h p hp q hq h1.1 h2.1
  have hP := hopt.1
  obtain ⟨A, hCon, hA, hAac, hAmax⟩ := exists_maximal (k := k) hP
  have hPA : ∀ p ∈ P, p.IsChain A := fun p hp => (isChain_con hp).imp fun u v h => hCon u v h
  have hHac := hrel_acyclic hno (fun u v h => (hA u v h).1) hAac hPA
  obtain ⟨a, b, hF, hL⟩ := exists_labels (H := Hrel adj A k P)
    (fun u v h => h.elim (fun h => (hA u v h).1) fun h => h.1) hHac hopt
    (fun p hp => (hPA p hp).imp fun u v h => Or.inl h)
  have hG : Good b a k P := hL
  refine ⟨fun i => {v | Cls b a k P (i.val + 1 : ℤ) v}, ⟨?_, ?_⟩, ?_⟩
  · intro i u hu v hv
    exact stable hirr hP hG hF.one hF.arc (fun u v h => (hA u v h).2) hAmax
      (by have := i.isLt; omega) (by omega) hu hv
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hv hv'
    have h1 : b v = i.val + 1 := hv.1
    have h2 : b v = j.val + 1 := hv'.1
    exact hij (Fin.ext (by omega))
  · intro p hp
    have hne := (hP.1 p hp).1
    rcases Nat.lt_or_ge p.length k with hlt | hge
    · -- a short path: its vertices have different labels
      have hs := (hL p hp hne).2 hlt
      rw [min_eq_left hlt.le]
      have hnot : ∀ v ∈ p, ∀ e, Later b k P e v := by
        intro v hv e q hq hkq l1 l2 hql
        have : p = q := (hP.2 v).unique ⟨hp, hv⟩ ⟨hq, by simp [hql]⟩
        subst this; omega
      have hdec : p.Pairwise (fun u v => b v < b u) := by
        have h1 : p.IsChain (fun u v => A u v ∧ (u ∈ p ∧ v ∈ p)) := by
          refine List.isChain_iff_getElem.2 fun i hi => ?_
          exact ⟨List.isChain_iff_getElem.1 (hPA p hp) i hi, List.getElem_mem _, List.getElem_mem _⟩
        have h2 : p.IsChain (fun u v => b v < b u) := h1.imp fun u v h => by
          have h3 := hF.arc u v (Or.inl h.1)
          have h4 := hs u h.2.1
          omega
        have : IsTrans V (fun u v => b v < b u) := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
        exact h2.pairwise
      have hrange : ∀ v ∈ p, 1 ≤ b v ∧ b v ≤ k := by
        intro v hv
        have := hs v hv
        have := hF.a0 v
        exact ⟨by omega, hF.bk v⟩
      let num : V → ℕ := fun v => (b v - 1).toNat
      have hset : {i : Fin k | ∃ v ∈ p, v ∈ {v | Cls b a k P (i.val + 1 : ℤ) v}} =
          (Fin.val ⁻¹' ((p.map num).toFinset : Set ℕ) : Set (Fin k)) := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, List.mem_toFinset,
          List.mem_map]
        refine exists_congr fun v => and_congr_right fun hv => ?_
        have h1 := hrange v hv
        have h2 := hs v hv
        constructor
        · intro h; have := h.1; simp only [num]; omega
        · intro h
          simp only [num] at h
          exact ⟨by omega, by omega, hnot v hv _⟩
      rw [hset, Set.ncard_preimage_of_injective_subset_range Fin.val_injective, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup, List.length_map]
      · refine List.Nodup.map_on ?_ (hP.1 p hp).2.1
        intro x hx y hy hxy
        by_contra hn
        have h1 := hrange x hx
        have h2 := hrange y hy
        simp only [num] at hxy
        have h3 : b x = b y := by omega
        have h4 : p.Pairwise (fun u v => b u ≠ b v) := hdec.imp fun h => (ne_of_lt h).symm
        have : Std.Symm (fun u v => b u ≠ b v) := ⟨fun _ _ h => h.symm⟩
        exact h4.forall hx hy hn h3
      · intro i hi
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hi
        obtain ⟨v, hv, rfl⟩ := hi
        have h1 := hrange v hv
        exact ⟨⟨num v, by simp only [num]; omega⟩, rfl⟩
    · -- a long path meets every set
      rw [min_eq_right hge]
      obtain ⟨h1, h2, h3⟩ := (hL p hp hne).1 hge
      have : {i : Fin k | ∃ v ∈ p, v ∈ {v | Cls b a k P (i.val + 1 : ℤ) v}} = Set.univ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hi := i.isLt
        cases p with
        | nil => exact absurd rfl hne
        | cons x t =>
          obtain ⟨l1, v, l2, h4, h5, h6, h7⟩ := exists_last a b (i.val + 1 : ℤ) (by omega) hF.one
            x t h2 ⟨x, by simp, by simp only [List.head_cons] at h1; omega⟩ h3
          have hv : v ∈ x :: t := by rw [h4]; simp
          refine ⟨v, hv, h5, h6, ?_⟩
          intro q hq _ m1 m2 hqm
          have hpq : x :: t = q := (hP.2 v).unique ⟨hp, hv⟩ ⟨hq, by simp [hqm]⟩
          have hnd := (hP.1 _ hp).2.1
          have h8 : l1 ++ v :: l2 = m1 ++ v :: m2 := by rw [← h4, hpq, hqm]
          have hv1 : v ∉ l1 := by
            rw [h4] at hnd
            exact fun h => (List.nodup_append.1 hnd).2.2 v h v (by simp) rfl
          have hv2 : v ∉ m1 := by
            rw [h4, h8] at hnd
            exact fun h => (List.nodup_append.1 hnd).2.2 v h v (by simp) rfl
          have h9 : l1.length = m1.length := by
            have := congrArg (List.idxOf v) h8
            rwa [List.idxOf_append_of_notMem hv1, List.idxOf_append_of_notMem hv2,
              List.idxOf_cons_self, List.idxOf_cons_self, add_zero, add_zero] at this
          have := (List.append_inj h8 h9).2
          simp only [List.cons.injEq, true_and] at this
          rw [← this]
          exact h7
      rw [this, Set.ncard_univ, Nat.card_fin]
