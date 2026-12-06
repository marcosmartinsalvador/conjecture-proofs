import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs
import conjectures.tilted_r_polynomial_comparison.GaleSort
import conjectures.tilted_r_polynomial_comparison.Gale
import conjectures.tilted_r_polynomial_comparison.PtSupport
import conjectures.tilted_r_polynomial_comparison.PtKeys

/-!
# The point count: the variety in terms of supports

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtTilted".
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

/-! ### Auxiliary lemmas -/

theorem ncard_inter_coe_eq {X : Set (Fin n)} {A : Finset (Fin n)} (h : X = (↑A : Set (Fin n)))
    (S : Finset (Fin n)) : (X ∩ (↑S : Set (Fin n))).ncard = (A ∩ S).card := by
  rw [h, ← Finset.coe_inter, Set.ncard_coe_finset]

theorem rankOn_cycIco_of_min {r : Fin n} {W : Submodule K (Fin n → K)} {A : Finset (Fin n)}
    (hA : minSupp r W = (↑A : Set (Fin n))) (i : Fin n) :
    rankOn (cycIco r i) W = (A ∩ cycIco r i).card := by
  rw [rankOn_upper (revKey r) (revKey_injective r) _ (cycIco_revKey_upper r i)]
  exact ncard_inter_coe_eq hA _

theorem rankOn_compl_of_max {r : Fin n} {W : Submodule K (Fin n → K)} {B : Finset (Fin n)}
    (hB : maxSupp r W = (↑B : Set (Fin n))) (i : Fin n) :
    rankOn (cycIco r i)ᶜ W = (B ∩ (cycIco r i)ᶜ).card := by
  rw [rankOn_upper (keyR r) (keyR_injective r) _ (compl_cycIco_upper r i)]
  exact ncard_inter_coe_eq hB _

theorem rankOn_cycIco'_of_max {r : Fin n} {W : Submodule K (Fin n → K)} {B : Finset (Fin n)}
    (hB : maxSupp r W = (↑B : Set (Fin n))) (i : Fin n) :
    rankOn (cycIco i r) W = (B ∩ cycIco i r).card := by
  rw [rankOn_upper (keyR r) (keyR_injective r) _ (cycIco_upper r i)]
  exact ncard_inter_coe_eq hB _

theorem card_of_min {r : Fin n} {W : Submodule K (Fin n → K)} {A : Finset (Fin n)}
    (hA : minSupp r W = (↑A : Set (Fin n))) : A.card = Module.finrank K W := by
  have h := ncard_topSupp (revKey r) (revKey_injective r) W
  change (minSupp r W).ncard = _ at h
  rw [hA, Set.ncard_coe_finset] at h
  exact h

theorem card_of_max {r : Fin n} {W : Submodule K (Fin n → K)} {B : Finset (Fin n)}
    (hB : maxSupp r W = (↑B : Set (Fin n))) : B.card = Module.finrank K W := by
  have h := ncard_topSupp (keyR r) (keyR_injective r) W
  change (maxSupp r W).ncard = _ at h
  rw [hB, Set.ncard_coe_finset] at h
  exact h

theorem card_inter_compl_eq (A S : Finset (Fin n)) :
    (A ∩ Sᶜ).card = A.card - (A ∩ S).card := by
  have h := Finset.card_inter_add_card_sdiff A S
  rw [Finset.sdiff_eq_inter_compl] at h
  omega

theorem card_pre_succ (w : Perm n) (k : Fin n) : (pre w (k.val + 1)).card = k.val + 1 := by
  rw [card_pre]
  have := k.isLt
  omega

theorem finrank_succ_of_flag {V : Flags K n} (hV : IsFlag V) (k : Fin n) :
    Module.finrank K ↥(V k.succ) = k.val + 1 := by
  rw [hV.2 k.succ, Fin.val_succ]

/-- From the rank conditions on the initial segments of `≤_r`: the min support. -/
theorem min_eq_of_ranks {r : Fin n} {W : Submodule K (Fin n → K)} {P : Finset (Fin n)}
    (hcard : Module.finrank K W = P.card)
    (h : ∀ i : Fin n, rankOn (cycIco r i) W = (P ∩ cycIco r i).card) :
    minSupp r W = (↑P : Set (Fin n)) := by
  have hfin : (minSupp r W).Finite := Set.toFinite _
  have hM : minSupp r W = (↑hfin.toFinset : Set (Fin n)) := hfin.coe_toFinset.symm
  have e : hfin.toFinset = P := by
    apply eq_of_count_cycIco (r := r)
    · rw [card_of_min hM, hcard]
    · intro i
      rw [← rankOn_cycIco_of_min hM i, h i]
  rw [hM, e]

/-- From the rank conditions on the final segments of `≤_r`: the max support. -/
theorem max_eq_of_ranks {r : Fin n} {W : Submodule K (Fin n → K)} {P : Finset (Fin n)}
    (hcard : Module.finrank K W = P.card)
    (h : ∀ i : Fin n, rankOn (cycIco i r) W = (P ∩ cycIco i r).card) :
    maxSupp r W = (↑P : Set (Fin n)) := by
  have hfin : (maxSupp r W).Finite := Set.toFinite _
  have hM : maxSupp r W = (↑hfin.toFinset : Set (Fin n)) := hfin.coe_toFinset.symm
  have hMc : hfin.toFinset.card = P.card := by rw [card_of_max hM, hcard]
  have e : hfin.toFinset = P := by
    apply eq_of_count_cycIco (r := r) hMc
    intro i
    by_cases hi : i = r
    · subst hi
      simp [cycIco_self]
    · have h1 := rankOn_cycIco'_of_max hM i
      rw [h i, cycIco_compl r i hi, card_inter_compl_eq, card_inter_compl_eq, hMc] at h1
      have h2 : (P ∩ cycIco r i).card ≤ P.card := Finset.card_le_card Finset.inter_subset_left
      have h3 : (hfin.toFinset ∩ cycIco r i).card ≤ P.card := by
        rw [← hMc]; exact Finset.card_le_card Finset.inter_subset_left
      omega
  rw [hM, e]

theorem mem_vanishOn_iff' {S : Set (Fin n)} {c : Fin n → K} :
    c ∈ vanishOn K S ↔ ∀ e ∈ S, c e = 0 := Iff.rfl

/-- If the min and the max support of `W` (for one `r`) are the same set `A`, then `W` lies in
the coordinate subspace of `A`. -/
theorem le_vanishOn_of_supp {r : Fin n} {W : Submodule K (Fin n → K)} {A : Finset (Fin n)}
    (hA : minSupp r W = (↑A : Set (Fin n))) (hB : maxSupp r W = (↑A : Set (Fin n))) :
    W ≤ vanishOn K ((↑A : Set (Fin n))ᶜ) := by
  classical
  intro c hc
  rw [mem_vanishOn_iff']
  intro e he
  by_contra hce
  have hsplit : rankOn (cycIco r e) W + rankOn (cycIco r e)ᶜ W = Module.finrank K W := by
    rw [rankOn_cycIco_of_min hA, rankOn_compl_of_max hB, card_inter_compl_eq, card_of_max hB]
    have h2 := Finset.card_le_card (Finset.inter_subset_left : A ∩ cycIco r e ⊆ A)
    rw [card_of_max hB] at h2
    omega
  have hres := restrict_mem_of_split (cycIco r e) W hsplit hc
  have hd : (fun x => if x ∈ cycIco r e then 0 else c x) ∈ W := by
    have h3 := W.sub_mem hc hres
    convert h3 using 1
    funext x
    by_cases hx : x ∈ cycIco r e <;> simp [hx]
  have htop : IsTop (revKey r) (fun x => if x ∈ cycIco r e then 0 else c x) e := by
    refine ⟨?_, ?_⟩
    · have hne : e ∉ cycIco r e := by rw [mem_cycIco]; exact lt_irrefl _
      simp only [hne, ite_false]
      exact hce
    · intro x hx
      have hx' : x ∈ cycIco r e := by rw [mem_cycIco]; exact (revKey_lt_iff r e x).1 hx
      simp only [hx', ite_true]
  have hm : e ∈ minSupp r W := ⟨_, hd, htop⟩
  rw [hA] at hm
  exact he hm

theorem mem_openTilted_iff (u v : Perm n) (a : Fin n → Fin n) (V : Flags K n) :
    V ∈ openTilted K u v a ↔ IsFlag V ∧ ∀ k : Fin n,
      minSupp (a k) (V k.succ) = (↑(pre u (k.val + 1)) : Set (Fin n)) ∧
      maxSupp (a k) (V k.succ) = (↑(pre v (k.val + 1)) : Set (Fin n)) := by
  constructor
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun k => ⟨?_, ?_⟩⟩
    · apply min_eq_of_ranks
      · rw [finrank_succ_of_flag hV k, card_pre_succ]
      · intro i
        exact (h k i).1
    · apply max_eq_of_ranks
      · rw [finrank_succ_of_flag hV k, card_pre_succ]
      · intro i
        exact (h k i).2
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun k i => ⟨?_, ?_⟩⟩
    · exact rankOn_cycIco_of_min (h k).1 i
    · exact rankOn_cycIco'_of_max (h k).2 i

theorem galeLe_of_supp {r : Fin n} {W : Submodule K (Fin n → K)} {A B : Finset (Fin n)}
    (hA : minSupp r W = (↑A : Set (Fin n))) (hB : maxSupp r W = (↑B : Set (Fin n))) :
    galeLe r A B := by
  apply galeLe_of_count_cycIco
  · rw [card_of_min hA, card_of_max hB]
  · intro i
    have h1 := finrank_le_rankOn_add_compl (cycIco r i) W
    rw [rankOn_cycIco_of_min hA i, rankOn_compl_of_max hB i, card_inter_compl_eq,
      card_of_max hB] at h1
    have h2 := Finset.card_le_card (Finset.inter_subset_left : B ∩ cycIco r i ⊆ B)
    rw [card_of_max hB] at h2
    omega

theorem leA_of_mem_openTilted {u v : Perm n} {a : Fin n → Fin n} {V : Flags K n}
    (h : V ∈ openTilted K u v a) : leA a u v := by
  rw [mem_openTilted_iff] at h
  intro k
  exact galeLe_of_supp (h.2 k).1 (h.2 k).2

theorem supp_transfer {r r' : Fin n} {W : Submodule K (Fin n → K)} {A B : Finset (Fin n)}
    (hA : minSupp r W = (↑A : Set (Fin n))) (hB : maxSupp r W = (↑B : Set (Fin n)))
    (hcount : (A ∩ cycIco r r').card = (B ∩ cycIco r r').card) :
    minSupp r' W = (↑A : Set (Fin n)) ∧ maxSupp r' W = (↑B : Set (Fin n)) := by
  have hsplit : rankOn (cycIco r r') W + rankOn (cycIco r r')ᶜ W = Module.finrank K W := by
    rw [rankOn_cycIco_of_min hA, rankOn_compl_of_max hB, card_inter_compl_eq, ← hcount,
      card_of_max hB]
    have h2 := Finset.card_le_card (Finset.inter_subset_left : A ∩ cycIco r r' ⊆ A)
    rw [card_of_min hA] at h2
    omega
  constructor
  · rw [← hA]
    exact (topSupp_congr_of_split (revKey r) (revKey r') _ W hsplit (revKey_lt_iff_in r r')
      (revKey_lt_iff_out r r')).symm
  · rw [← hB]
    exact (topSupp_congr_of_split (keyR r) (keyR r') _ W hsplit (keyR_lt_iff_in r r')
      (keyR_lt_iff_out r r')).symm

theorem openTilted_subset_of_leA {u v : Perm n} {a a' : Fin n → Fin n} (h : leA a u v)
    (h' : leA a' u v) : openTilted K u v a ⊆ openTilted K u v a' := by
  intro V hV
  rw [mem_openTilted_iff] at hV ⊢
  refine ⟨hV.1, fun k => ?_⟩
  exact supp_transfer (hV.2 k).1 (hV.2 k).2 (card_inter_cycIco_eq (h k) (h' k))

theorem openTilted_congr {u v : Perm n} {a a' : Fin n → Fin n} (h : leA a u v)
    (h' : leA a' u v) : openTilted K u v a = openTilted K u v a' :=
  Set.Subset.antisymm (openTilted_subset_of_leA h h') (openTilted_subset_of_leA h' h)

theorem card_openTilted_self (u : Perm n) (a : Fin n → Fin n) :
    Nat.card ↥(openTilted K u u a) = 1 := by
  classical
  let F : Flags K n := fun j => vanishOn K ((↑(pre u j.val) : Set (Fin n))ᶜ)
  have hfr : ∀ j : Fin (n + 1), Module.finrank K ↥(F j) = j.val := by
    intro j
    show Module.finrank K ↥(vanishOn K ((↑(pre u j.val) : Set (Fin n))ᶜ)) = j.val
    rw [finrank_vanishOn_compl, card_pre]
    have := j.isLt
    omega
  have hFflag : IsFlag F := by
    refine ⟨fun j j' hjj' => ?_, hfr⟩
    intro c hc
    rw [mem_vanishOn_iff'] at hc ⊢
    intro e he
    apply hc e
    intro he'
    apply he
    simp only [Finset.mem_coe, mem_pre] at he' ⊢
    have : j.val ≤ j'.val := hjj'
    omega
  have hFmem : F ∈ openTilted K u u a := by
    rw [mem_openTilted_iff]
    refine ⟨hFflag, fun k => ?_⟩
    have e : F k.succ = vanishOn K ((↑(pre u (k.val + 1)) : Set (Fin n))ᶜ) := rfl
    rw [e]
    exact ⟨topSupp_vanishOn_compl _ _, topSupp_vanishOn_compl _ _⟩
  have huniq : ∀ V ∈ openTilted K u u a, V = F := by
    intro V hV
    rw [mem_openTilted_iff] at hV
    obtain ⟨hVf, hs⟩ := hV
    funext j
    have hle : V j ≤ F j := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · have h0 : V 0 = ⊥ := Submodule.finrank_eq_zero.1 (by rw [hVf.2 0]; rfl)
        rw [h0]
        exact bot_le
      · exact le_vanishOn_of_supp (hs k).1 (hs k).2
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hVf.2 j, hfr j])
  have hset : openTilted K u u a = {F} := Set.eq_singleton_iff_unique_mem.2 ⟨hFmem, huniq⟩
  rw [hset]
  simp

end TiltedCore
