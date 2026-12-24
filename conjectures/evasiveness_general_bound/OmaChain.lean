import Mathlib

/-!
# Parts 1 and 2: chain complexes, order complexes, cones

Copied, unchanged except for the split into files, from
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
github.com/lefttosolve2/open-math-agents (Left to Solve), under the Apache License 2.0:
see `OLIVER_LICENSE.txt` and `OLIVER_NOTICE.md` in this folder.
Parts 1 to 7 of that file are credited there to @IvanWest33 (copied by @Semyazi from their
`reductions/wpc-evasiveness-conjecture.R1.lean`).
Our only changes: the file was cut into several files at its part boundaries, and each piece
opens the namespace again; the line that opened the namespace of their own problem statement
was dropped, since nothing here uses it.
-/

namespace OMA.Ev6

open scoped BigOperators Classical

/-! ### Part 1: Universal chain complex on lists of finsets -/

section ChainComplex

variable {E R : Type*} [CommRing R]

lemma eraseIdx_map_eq {α β : Type*} (f : α → β) (L : List α) (i : ℕ) :
    (L.map f).eraseIdx i = (L.eraseIdx i).map f := by
  induction L generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

/-- Boundary of a single list `L` as a formal `R`-linear combination of its `eraseIdx` faces. -/
noncomputable def bdList (L : List (Finset E)) : List (Finset E) →₀ R :=
  ∑ i : Fin L.length, Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1)

/-- Universal boundary operator on `List (Finset E) →₀ R`. -/
noncomputable def bd (E R : Type*) [CommRing R] :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (bdList (E := E) (R := R))

lemma bd_single (L : List (Finset E)) (r : R) :
    bd E R (Finsupp.single L r) = r • bdList (R := R) L := by
  simp [bd]

lemma bd_single_one (L : List (Finset E)) :
    bd E R (Finsupp.single L (1 : R)) = bdList (R := R) L := by
  simp [bd]

lemma bd_bdList (L : List (Finset E)) :
    bd E R (bdList (R := R) L) = 0 := by
  unfold bdList
  rw [map_sum]
  have hterm : ∀ i : Fin L.length,
      bd E R (Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1)) =
      ∑ j : Fin (L.eraseIdx i.1).length,
        Finsupp.single ((L.eraseIdx i.1).eraseIdx j.1) (((-1 : R) ^ i.1) * ((-1 : R) ^ j.1)) := by
    intro i
    rw [bd_single]
    unfold bdList
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hterm]
  generalize hlen : L.length = n
  cases n with
  | zero => simp
  | succ m =>
    have hlen_er : ∀ i : Fin (m + 1), (L.eraseIdx i.1).length = m := fun i => by
      rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega
    let f : ℕ → ℕ → (List (Finset E) →₀ R) := fun i j =>
      Finsupp.single ((L.eraseIdx i).eraseIdx j) (((-1 : R) ^ i) * ((-1 : R) ^ j))
    have hsum_eq :
        (∑ i : Fin (m + 1), ∑ j : Fin (L.eraseIdx i.1).length,
          Finsupp.single ((L.eraseIdx i.1).eraseIdx j.1) (((-1 : R) ^ i.1) * ((-1 : R) ^ j.1))) =
        ∑ i : Fin (m + 1), ∑ j : Fin m, f i.1 j.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_equiv (finCongr (hlen_er i)) (by simp) fun j _ => ?_
      rfl
    rw [hsum_eq, ← Finset.sum_product', Finset.univ_product_univ]
    let S₁ := (Finset.univ : Finset (Fin (m + 1) × Fin m)).filter (fun p => p.1.1 ≤ p.2.1)
    let S₂ := (Finset.univ : Finset (Fin (m + 1) × Fin m)).filter (fun p => p.2.1 < p.1.1)
    have hpart : (∑ p : Fin (m + 1) × Fin m, f p.1.1 p.2.1) =
        (∑ p ∈ S₁, f p.1.1 p.2.1) + (∑ p ∈ S₂, f p.1.1 p.2.1) := by
      rw [← Finset.sum_union]
      · congr 1
        ext p
        simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2
        omega
    rw [hpart]
    have hbij : (∑ p ∈ S₁, f p.1.1 p.2.1) = -(∑ p ∈ S₂, f p.1.1 p.2.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp =>
        have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
        (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · ext
          · simp; omega
          · simp
      · intro p hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [f]
        have her : (L.eraseIdx (p.2.1 + 1)).eraseIdx p.1.1 = (L.eraseIdx p.1.1).eraseIdx p.2.1 := by
          have h1 : p.2.1 + 1 < L.length := by omega
          have h2 : p.1.1 < (L.eraseIdx (p.2.1 + 1)).length := by
            rw [List.length_eraseIdx_of_lt h1]; omega
          have h3 : p.1.1 < L.length := by omega
          have h4 : p.2.1 < (L.eraseIdx p.1.1).length := by
            rw [List.length_eraseIdx_of_lt h3]; omega
          refine List.ext_getElem ?_ ?_
          · rw [List.length_eraseIdx_of_lt h2, List.length_eraseIdx_of_lt h1,
                List.length_eraseIdx_of_lt h4, List.length_eraseIdx_of_lt h3]
          · intro k hk1 hk2
            by_cases hkp1 : k < p.1.1
            · rw [List.getElem_eraseIdx_of_lt hk1 hkp1,
                  List.getElem_eraseIdx_of_lt _ (by omega),
                  List.getElem_eraseIdx_of_lt hk2 (by omega),
                  List.getElem_eraseIdx_of_lt _ hkp1]
            · by_cases hkp2 : k < p.2.1
              · rw [List.getElem_eraseIdx_of_ge hk1 (by omega),
                    List.getElem_eraseIdx_of_lt _ (by omega),
                    List.getElem_eraseIdx_of_lt hk2 hkp2,
                    List.getElem_eraseIdx_of_ge _ (by omega)]
              · rw [List.getElem_eraseIdx_of_ge hk1 (by omega),
                    List.getElem_eraseIdx_of_ge _ (by omega),
                    List.getElem_eraseIdx_of_ge hk2 (by omega),
                    List.getElem_eraseIdx_of_ge _ (by omega)]
        rw [her, ← Finsupp.single_neg]
        congr 1
        rw [pow_succ]
        ring
    rw [hbij, neg_add_cancel]

lemma bd_comp_bd (c : List (Finset E) →₀ R) : bd E R (bd E R c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single L r => rw [bd_single, map_smul, bd_bdList, smul_zero]

/-- A subcomplex is a set of lists closed under `eraseIdx`. -/
def IsSubcomplex (K : Set (List (Finset E))) : Prop :=
  ∀ L ∈ K, ∀ i < L.length, L.eraseIdx i ∈ K

/-- Degree-`d` chains supported on `K`. -/
def ChainSub (E R : Type*) [CommRing R] (K : Set (List (Finset E))) (d : ℕ) :
    Submodule R (List (Finset E) →₀ R) where
  carrier := { c | ∀ L ∈ c.support, L ∈ K ∧ L.length = d }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy L hL
    rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
    · exact hx L h
    · exact hy L h
  smul_mem' := by
    intro r x hx L hL
    exact hx L (Finsupp.support_smul hL)

lemma single_mem_chainSub {K : Set (List (Finset E))} {d : ℕ} {L : List (Finset E)}
    {r : R} (hK : L ∈ K) (hlen : L.length = d) :
    Finsupp.single L r ∈ ChainSub E R K d := by
  intro M hM
  have hEq : M = L := Finset.mem_singleton.mp (Finsupp.support_single_subset hM)
  exact hEq ▸ ⟨hK, hlen⟩

lemma bd_mem_chainSub {K : Set (List (Finset E))} (hK : IsSubcomplex K) {d : ℕ}
    {c : List (Finset E) →₀ R} (hc : c ∈ ChainSub E R K (d + 1)) :
    bd E R c ∈ ChainSub E R K d := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rcases hc L hL with ⟨hLK, hLlen⟩
  rw [bd_single]
  refine Submodule.smul_mem _ _ ?_
  unfold bdList
  refine Submodule.sum_mem _ fun i _ => ?_
  refine single_mem_chainSub (hK L hLK i.1 i.2) ?_
  rw [List.length_eraseIdx_of_lt i.2, hLlen]
  omega

lemma bd_eq_zero_of_deg_zero {K : Set (List (Finset E))} {c : List (Finset E) →₀ R}
    (hc : c ∈ ChainSub E R K 0) : bd E R c = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun L hL => ?_
  have hlen : L.length = 0 := (hc L hL).2
  rw [bd_single]
  unfold bdList
  have : Finset.univ (α := Fin L.length) = ∅ := by
    ext i
    have hi := i.2
    omega
  simp [this]

/-- Reduced `R`-acyclicity of a subcomplex `K` (shifted by `+1`: `d = 0` is `H̃_{-1}`). -/
def Acyclic (R : Type*) [CommRing R] (K : Set (List (Finset E))) : Prop :=
  ∀ d : ℕ, ∀ c ∈ ChainSub E R K d, bd E R c = 0 →
    ∃ b ∈ ChainSub E R K (d + 1), bd E R b = c

end ChainComplex

/-! ### Part 2: Order complex `sd Δ`, `chainElem`, Cone Lemma, and Mayer-Vietoris -/

section OrderComplex

variable {E R : Type*} [CommRing R]

/-- The order complex `sd Δ` of strictly increasing chains of nonempty faces of `Δ`
(including the empty chain `[]`). -/
def sd (Δ : Finset (Finset E)) : Set (List (Finset E)) :=
  { L | L.Pairwise (· ⊂ ·) ∧ ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty }

lemma nil_mem_sd (Δ : Finset (Finset E)) : [] ∈ sd Δ :=
  ⟨List.Pairwise.nil, by simp⟩

lemma isSubcomplex_sd (Δ : Finset (Finset E)) : IsSubcomplex (sd Δ) := by
  intro L hL i _
  refine ⟨hL.1.sublist (List.eraseIdx_sublist L i), fun A hA => ?_⟩
  exact hL.2 A ((List.eraseIdx_sublist L i).subset hA)

/-- Maps a strictly increasing list `L` to `Finsupp.single L 1`, and any other list to `0`. -/
noncomputable def chainElem (R : Type*) [CommRing R] (L : List (Finset E)) :
    List (Finset E) →₀ R :=
  if L.Pairwise (· ⊂ ·) then Finsupp.single L 1 else 0

lemma chainElem_of_pairwise {L : List (Finset E)} (h : L.Pairwise (· ⊂ ·)) :
    chainElem R L = Finsupp.single L 1 := by
  simp [chainElem, h]

lemma chainElem_mem_chainSub {Δ : Finset (Finset E)} {L : List (Finset E)}
    (hmem : ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty) :
    chainElem R L ∈ ChainSub E R (sd Δ) L.length := by
  unfold chainElem
  split_ifs with h
  · exact single_mem_chainSub ⟨h, hmem⟩ rfl
  · exact Submodule.zero_mem _

lemma exists_adj_eq_of_pairwise_subset_not_ssubset {L : List (Finset E)}
    (hsub : L.Pairwise (· ⊆ ·)) (hnot : ¬ L.Pairwise (· ⊂ ·)) :
    ∃ k : ℕ, ∃ hk : k + 1 < L.length, L[k] = L[k + 1] := by
  induction L with
  | nil => exact absurd List.Pairwise.nil hnot
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.pairwise_singleton _ a) hnot
    | cons b t' =>
      rw [List.pairwise_cons] at hsub
      by_cases hab : a = b
      · exact ⟨0, by simp, hab⟩
      · have hab_sub : a ⊆ b := hsub.1 b (by simp)
        have hab_ssub : a ⊂ b := ssubset_iff_subset_ne.mpr ⟨hab_sub, hab⟩
        have hall_ssub : ∀ x ∈ b :: t', a ⊂ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hab_ssub
          · exact lt_of_lt_of_le hab_ssub ((List.pairwise_cons.mp hsub.2).1 x hx')
        have ht_not : ¬ (b :: t').Pairwise (· ⊂ ·) := by
          intro ht
          exact hnot (List.pairwise_cons.mpr ⟨hall_ssub, ht⟩)
        rcases ih hsub.2 ht_not with ⟨k, hk, heq⟩
        exact ⟨k + 1, by simpa using Nat.succ_lt_succ hk, heq⟩

lemma not_pairwise_ssubset_eraseIdx_of_adj_eq {L : List (Finset E)}
    {k : ℕ} (hk : k + 1 < L.length) (heq : L[k] = L[k + 1])
    {i : ℕ} (hi1 : i ≠ k) (hi2 : i ≠ k + 1) :
    ¬ (L.eraseIdx i).Pairwise (· ⊂ ·) := by
  intro hp
  rw [List.pairwise_iff_getElem] at hp
  by_cases hik : i < k
  · have h1 : k - 1 < (L.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    have h2 : k < (L.eraseIdx i).length := by
      rw [List.length_eraseIdx_of_lt (by omega)]; omega
    have hlt := hp (k - 1) k h1 h2 (by omega)
    rw [List.getElem_eraseIdx_of_ge h1 (by omega),
        List.getElem_eraseIdx_of_ge h2 (by omega)] at hlt
    have heq' : L[k - 1 + 1] = L[k + 1] := by
      have : k - 1 + 1 = k := by omega
      simp only [this, heq]
    exact lt_irrefl _ (heq' ▸ hlt)
  · have hki : k + 1 < i := by omega
    have h1 : k < (L.eraseIdx i).length := by
      by_cases hi : i < L.length
      · rw [List.length_eraseIdx_of_lt hi]; omega
      · rw [List.eraseIdx_of_length_le (by omega)]; omega
    have h2 : k + 1 < (L.eraseIdx i).length := by
      by_cases hi : i < L.length
      · rw [List.length_eraseIdx_of_lt hi]; omega
      · rw [List.eraseIdx_of_length_le (by omega)]; omega
    have hlt := hp k (k + 1) h1 h2 (by omega)
    rw [List.getElem_eraseIdx_of_lt h1 (by omega),
        List.getElem_eraseIdx_of_lt h2 (by omega)] at hlt
    exact lt_irrefl _ (heq ▸ hlt)

lemma eraseIdx_eq_of_adj_eq {L : List (Finset E)} {k : ℕ}
    (hk : k + 1 < L.length) (heq : L[k] = L[k + 1]) :
    L.eraseIdx k = L.eraseIdx (k + 1) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt hk]
  · intro i h1 h2
    by_cases hik : i < k
    · rw [List.getElem_eraseIdx_of_lt h1 hik, List.getElem_eraseIdx_of_lt h2 (by omega)]
    · by_cases hik' : i = k
      · subst hik'
        rw [List.getElem_eraseIdx_of_ge h1 (le_refl _),
            List.getElem_eraseIdx_of_lt h2 (by omega)]
        exact heq.symm
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega),
            List.getElem_eraseIdx_of_ge h2 (by omega)]

/-- Key universal identity: for any weakly increasing list `L`, `bd (chainElem L)` equals
the alternating sum of `chainElem (L.eraseIdx i)`. -/
lemma bd_chainElem_of_mono {L : List (Finset E)} (hsub : L.Pairwise (· ⊆ ·)) :
    bd E R (chainElem R L) =
      ∑ i : Fin L.length, (-1 : R) ^ i.1 • chainElem R (L.eraseIdx i.1) := by
  by_cases hp : L.Pairwise (· ⊂ ·)
  · rw [chainElem_of_pairwise hp, bd_single_one]
    unfold bdList
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : (L.eraseIdx i.1).Pairwise (· ⊂ ·) := hp.sublist (List.eraseIdx_sublist _ _)
    rw [chainElem_of_pairwise hpi, Finsupp.smul_single, smul_eq_mul, mul_one]
  · have hlhs : chainElem R L = 0 := by simp [chainElem, hp]
    rw [hlhs, map_zero]
    rcases exists_adj_eq_of_pairwise_subset_not_ssubset hsub hp with ⟨k, hk, heq⟩
    let i₁ : Fin L.length := ⟨k, by omega⟩
    let i₂ : Fin L.length := ⟨k + 1, hk⟩
    have hne : i₁ ≠ i₂ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [i₁, i₂] at hv
      omega
    have hzero : ∀ i : Fin L.length, i ∉ ({i₁, i₂} : Finset (Fin L.length)) →
        (-1 : R) ^ i.1 • chainElem R (L.eraseIdx i.1) = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : i.1 ≠ k := fun h => hi.1 (Fin.ext h)
      have h2 : i.1 ≠ k + 1 := fun h => hi.2 (Fin.ext h)
      have hnot := not_pairwise_ssubset_eraseIdx_of_adj_eq hk heq h1 h2
      simp [chainElem, hnot]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin L.length)))
      (fun i _ hi => hzero i hi)]
    rw [Finset.sum_pair hne]
    simp only [i₁, i₂]
    rw [eraseIdx_eq_of_adj_eq hk heq, ← add_smul, pow_succ]
    simp

/-- Auxiliary list `L.take (k + 1) ++ (L.drop k).map (insert s)` for the first cone homotopy. -/
def prismList [DecidableEq E] (s : E) (L : List (Finset E)) (k : ℕ) : List (Finset E) :=
  L.take (k + 1) ++ (L.drop k).map (insert s)

lemma prismList_length [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).length = L.length + 1 := by
  unfold prismList
  simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

lemma prismList_pairwise_subset [DecidableEq E] (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) :
    ∀ k < L.length, (prismList s L k).Pairwise (· ⊆ ·) := by
  intro k hk
  have hsub : L.Pairwise (· ⊆ ·) := hL.imp (fun h => le_of_lt h)
  unfold prismList
  rw [List.pairwise_append]
  refine ⟨hsub.take, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hsub.drop.imp (fun h => Finset.insert_subset_insert s h)
  · intro a ha b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩
    rw [List.mem_iff_getElem] at ha hb'
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb' with ⟨j, hj, rfl⟩
    simp only [List.length_take, List.length_drop] at hi hj
    rw [List.getElem_take, List.getElem_drop]
    have hij : i ≤ k + j := by omega
    have hle : L[i] ⊆ L[k + j] := by
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hL) i (k + j) (by omega) (by omega) hlt)
      · simp [heq]
    exact hle.trans (Finset.subset_insert s _)

lemma prismList_mem_cone [DecidableEq E] {Δ : Finset (Finset E)} {s : E}
    (hcone : ∀ A ∈ Δ, insert s A ∈ Δ) {L : List (Finset E)}
    (hmem : ∀ A ∈ L, A ∈ Δ ∧ A.Nonempty) (k : ℕ) :
    ∀ A ∈ prismList s L k, A ∈ Δ ∧ A.Nonempty := by
  intro A hA
  unfold prismList at hA
  rcases List.mem_append.mp hA with h1 | h2
  · exact hmem A (List.mem_of_mem_take h1)
  · rcases List.mem_map.mp h2 with ⟨B, hB, rfl⟩
    have hB' := hmem B (List.mem_of_mem_drop hB)
    exact ⟨hcone B hB'.1, Finset.insert_nonempty s B⟩

lemma eraseIdx_prismList_lt [DecidableEq E] (s : E) (L : List (Finset E)) {k j : ℕ}
    (hk : k < L.length) (hjk : j < k) :
    (prismList s L k).eraseIdx j = prismList s (L.eraseIdx j) (k - 1) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_lt_length (by omega)]
  congr 1
  · refine List.ext_getElem ?_ ?_
    · simp only [List.length_eraseIdx_of_lt (by omega : j < (L.take (k + 1)).length),
        List.length_take, List.length_eraseIdx_of_lt (by omega : j < L.length)]
      omega
    · intro i h1 h2
      have h2' : i < (L.eraseIdx j).length := by
        simp only [List.length_take] at h2; omega
      rw [List.getElem_take]
      by_cases hij : i < j
      · rw [List.getElem_eraseIdx_of_lt h1 hij, List.getElem_take,
            List.getElem_eraseIdx_of_lt h2' hij]
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega), List.getElem_take,
            List.getElem_eraseIdx_of_ge h2' (by omega)]
  · congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_drop, List.length_eraseIdx_of_lt (by omega : j < L.length)]
      omega
    · intro i h1 h2
      have h2' : k - 1 + i < (L.eraseIdx j).length := by
        simp only [List.length_drop] at h2; omega
      rw [List.getElem_drop, List.getElem_drop, List.getElem_eraseIdx_of_ge h2' (by omega)]
      congr 1; omega

lemma eraseIdx_prismList_gt [DecidableEq E] (s : E) (L : List (Finset E)) {k j : ℕ}
    (hk : k < L.length) (hj1 : k + 1 < j) (hj2 : j < L.length + 1) :
    (prismList s L k).eraseIdx j = prismList s (L.eraseIdx (j - 1)) k := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), htlen, eraseIdx_map_eq]
  congr 1
  · refine List.ext_getElem ?_ ?_
    · simp only [List.length_take, List.length_eraseIdx_of_lt (by omega : j - 1 < L.length)]
      omega
    · intro i h1 h2
      have h1' : i < k + 1 := by simp only [List.length_take] at h1; omega
      have h2' : i < (L.eraseIdx (j - 1)).length := by
        simp only [List.length_take] at h2; omega
      rw [List.getElem_take, List.getElem_take, List.getElem_eraseIdx_of_lt h2' (by omega)]
  · congr 1
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_eraseIdx_of_lt (by simp; omega : j - (k + 1) < (L.drop k).length),
        List.length_drop, List.length_eraseIdx_of_lt (by omega : j - 1 < L.length)]
      omega
    · intro i h1 h2
      have h2' : k + i < (L.eraseIdx (j - 1)).length := by
        simp only [List.length_drop] at h2; omega
      rw [List.getElem_drop]
      by_cases hi : i < j - (k + 1)
      · rw [List.getElem_eraseIdx_of_lt h1 hi, List.getElem_drop,
          List.getElem_eraseIdx_of_lt h2' (by omega)]
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega), List.getElem_drop,
          List.getElem_eraseIdx_of_ge h2' (by omega)]
        congr 1

lemma eraseIdx_prismList_eq [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).eraseIdx k = L.take k ++ (L.drop k).map (insert s) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_lt_length (by omega)]
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp [List.length_eraseIdx_of_lt (by omega : k < (L.take (k + 1)).length)]; omega
  · intro i h1 h2
    have hik : i < k := by simp only [List.length_take] at h2; omega
    rw [List.getElem_eraseIdx_of_lt h1 hik, List.getElem_take, List.getElem_take]

lemma eraseIdx_prismList_succ [DecidableEq E] (s : E) (L : List (Finset E)) {k : ℕ}
    (hk : k < L.length) :
    (prismList s L k).eraseIdx (k + 1) = L.take (k + 1) ++ (L.drop (k + 1)).map (insert s) := by
  unfold prismList
  have htlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), htlen, Nat.sub_self, eraseIdx_map_eq]
  congr 2
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    rw [List.getElem_eraseIdx_of_ge h1 (Nat.zero_le _), List.getElem_drop, List.getElem_drop]
    congr 1; omega

/-- First cone homotopy `h₁` from `id` to `L ↦ L.map (insert s)`. -/
noncomputable def h1List [DecidableEq E] (R : Type*) [CommRing R] (s : E)
    (L : List (Finset E)) : List (Finset E) →₀ R :=
  ∑ k : Fin L.length, (-1 : R) ^ k.1 • chainElem R (prismList s L k.1)

noncomputable def h1Op [DecidableEq E] (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (h1List R s)

noncomputable def insOp [DecidableEq E] (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (fun L => chainElem R (L.map (insert s)))

lemma bd_h1_add_h1_bd [DecidableEq E] (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) (hne : L ≠ []) :
    bd E R (h1Op R s (Finsupp.single L 1)) + h1Op R s (bd E R (Finsupp.single L 1)) =
      insOp R s (Finsupp.single L 1) - Finsupp.single L 1 := by
  simp only [h1Op, insOp, Finsupp.linearCombination_single, one_smul]
  rw [bd_single_one]
  let F : Fin L.length × Fin (L.length + 1) → (List (Finset E) →₀ R) := fun p =>
    ((-1 : R) ^ p.1.1 * (-1 : R) ^ p.2.1) • chainElem R ((prismList s L p.1.1).eraseIdx p.2.1)
  let G : Fin L.length × Fin (L.length - 1) → (List (Finset E) →₀ R) := fun q =>
    ((-1 : R) ^ q.1.1 * (-1 : R) ^ q.2.1) • chainElem R (prismList s (L.eraseIdx q.1.1) q.2.1)
  have hterm1 : bd E R (h1List R s L) = ∑ k : Fin L.length, ∑ j : Fin (L.length + 1), F (k, j) := by
    unfold h1List
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, bd_chainElem_of_mono (prismList_pairwise_subset s hL k.1 k.2), Finset.smul_sum]
    refine Finset.sum_equiv (finCongr (prismList_length s L k.2)) (by simp) fun j _ => ?_
    simp only [F, smul_smul]; rfl
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hterm2 :
      Finsupp.linearCombination R (h1List R s) (bdList (R := R) L) =
      ∑ i : Fin L.length, ∑ r : Fin (L.length - 1), G (i, r) := by
    unfold bdList
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single]
    unfold h1List
    rw [Finset.smul_sum]
    have hler : (L.eraseIdx i.1).length = L.length - 1 := List.length_eraseIdx_of_lt i.2
    refine Finset.sum_equiv (finCongr hler) (by simp) fun r _ => ?_
    simp only [G, smul_smul]; rfl
  rw [hterm1, hterm2]
  have hsplit1 :
      (∑ k : Fin L.length, ∑ j : Fin (L.length + 1), F (k, j)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1), F p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hdisj12 : Disjoint
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hdisj123 : Disjoint
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1) ∪
         Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    have hdisj1234 : Disjoint
        ((Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1) ∪
          Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1)) ∪
         Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1))
        (Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    rw [← Finset.sum_union hdisj12, ← Finset.sum_union hdisj123, ← Finset.sum_union hdisj1234]
    congr 1; ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hsplit2 :
      (∑ i : Fin L.length, ∑ r : Fin (L.length - 1), G (i, r)) =
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) := by
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_union]
    · congr 1; ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  have hcancel1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) = 0 := by
    have hneg :
        (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 < p.1.1), F p) =
        -(∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.1.1 ≤ q.2.1), G q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp =>
          have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
          have hp1 : p.1.1 < L.length := p.1.2
          (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.1 < L.length := q.1.2
        have hq2 : q.2.1 < L.length - 1 := q.2.2
        refine ⟨(⟨q.2.1 + 1, by omega⟩, ⟨q.1.1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, G]
        rw [eraseIdx_prismList_lt s L p.1.2 hp, ← neg_smul]
        congr 1
        have hk : p.1.1 = (p.1.1 - 1) + 1 := by omega
        conv_lhs => rw [hk, pow_succ]
        ring
    rw [hneg, neg_add_cancel]
  have hcancel2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) = 0 := by
    have hneg :
        (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.1.1 + 1 < p.2.1), F p) =
        -(∑ q ∈ Finset.univ.filter (fun q : Fin L.length × Fin (L.length - 1) => q.2.1 < q.1.1), G q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp =>
          have hlt : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
          have hp1 : p.1.1 < L.length := p.1.2
          have hp2 : p.2.1 < L.length + 1 := p.2.2
          (⟨p.2.1 - 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.1 < L.length := q.1.2
        have hq2 : q.2.1 < L.length - 1 := q.2.2
        refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, G]
        rw [eraseIdx_prismList_gt s L p.1.2 hp p.2.2, ← neg_smul]
        congr 1
        have hj : p.2.1 = (p.2.1 - 1) + 1 := by omega
        conv_lhs => rw [hj, pow_succ]
        ring
    rw [hneg, neg_add_cancel]
  let T : ℕ → (List (Finset E) →₀ R) := fun k =>
    chainElem R (L.take k ++ (L.drop k).map (insert s))
  have hdiag1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1), F p) =
      ∑ k ∈ Finset.range L.length, T k := by
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_range.mpr p.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> omega
    · intro k hk
      have hkl : k < L.length := Finset.mem_range.mp hk
      exact ⟨(⟨k, hkl⟩, ⟨k, by omega⟩), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, T, hp, eraseIdx_prismList_eq s L p.1.2]
      have hsq : (-1 : R) ^ p.1.1 * (-1 : R) ^ p.1.1 = 1 := by
        rw [← mul_pow]; simp
      rw [hsq, one_smul]
  have hdiag2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin L.length × Fin (L.length + 1) => p.2.1 = p.1.1 + 1), F p) =
      -(∑ k ∈ Finset.range L.length, T (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_range.mpr p.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> omega
    · intro k hk
      have hkl : k < L.length := Finset.mem_range.mp hk
      exact ⟨(⟨k, hkl⟩, ⟨k + 1, by omega⟩), by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, T, hp, eraseIdx_prismList_succ s L p.1.2]
      have hsq : (-1 : R) ^ p.1.1 * (-1 : R) ^ (p.1.1 + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
      rw [hsq, neg_one_smul]
  have htelesc : (∑ k ∈ Finset.range L.length, T k) + -(∑ k ∈ Finset.range L.length, T (k + 1)) =
      T 0 - T L.length := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub' T L.length
  have hT0 : T 0 = chainElem R (L.map (insert s)) := by simp [T]
  have hTd : T L.length = Finsupp.single L 1 := by
    simp only [T, List.take_length, List.drop_length, List.map_nil, List.append_nil,
      chainElem_of_pairwise hL]
  rw [hsplit1, hsplit2, hdiag1, hdiag2]
  have hrearr :
      ∀ (a b c d e f : List (Finset E) →₀ R),
        a + e = 0 → d + f = 0 →
        (a + b + c + d) + (e + f) = b + c := by
    intro a b c d e f h1 h2
    calc (a + b + c + d) + (e + f)
        = (a + e) + (d + f) + (b + c) := by abel
      _ = 0 + 0 + (b + c) := by rw [h1, h2]
      _ = b + c := by simp
  rw [hrearr _ _ _ _ _ _ hcancel1 hcancel2, htelesc, hT0, hTd]

/-- Second cone homotopy `h₂`: prepend `{s}` to chains whose elements all contain `s`. -/
noncomputable def h2Op (R : Type*) [CommRing R] (s : E) :
    (List (Finset E) →₀ R) →ₗ[R] (List (Finset E) →₀ R) :=
  Finsupp.linearCombination R (fun L => chainElem R ({s} :: L))

lemma bd_h2_add_h2_bd (s : E) {L : List (Finset E)}
    (hL : L.Pairwise (· ⊂ ·)) (hs : ∀ A ∈ L, s ∈ A) :
    bd E R (h2Op R s (Finsupp.single L 1)) + h2Op R s (bd E R (Finsupp.single L 1)) =
      Finsupp.single L 1 := by
  simp only [h2Op, Finsupp.linearCombination_single, one_smul]
  rw [bd_single_one]
  have hmono : ({s} :: L).Pairwise (· ⊆ ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun A hA => Finset.singleton_subset_iff.mpr (hs A hA), hL.imp (fun h => le_of_lt h)⟩
  rw [bd_chainElem_of_mono hmono]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, List.eraseIdx_zero, List.tail_cons,
    chainElem_of_pairwise hL, Fin.val_succ, List.eraseIdx_cons_succ]
  unfold bdList
  rw [map_sum]
  have hcancel :
      (∑ i : Fin L.length, (-1 : R) ^ (i.1 + 1) • chainElem R ({s} :: L.eraseIdx i.1)) +
      (∑ i : Fin L.length,
        Finsupp.linearCombination R (fun M => chainElem R ({s} :: M))
          (Finsupp.single (L.eraseIdx i.1) ((-1 : R) ^ i.1))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.linearCombination_single, ← add_smul, pow_succ]
    simp
  rw [add_assoc, hcancel, add_zero]

/-- **Cone Lemma**: if `Δ` is a nonempty downward-closed family with cone apex `s`,
then `sd Δ` is `R`-acyclic for every commutative ring `R`. -/
lemma acyclic_sd_of_cone [DecidableEq E] {Δ : Finset (Finset E)} {s : E}
    (hempty : ∅ ∈ Δ) (hcone : ∀ A ∈ Δ, insert s A ∈ Δ) :
    Acyclic R (sd Δ) := by
  have hs_mem : {s} ∈ Δ := by
    have := hcone ∅ hempty
    simpa using this
  intro d c hc hbdc
  cases d with
  | zero =>
    refine ⟨h2Op R s c, ?_, ?_⟩
    · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun L hL => ?_
      rcases hc L hL with ⟨_, hLlen⟩
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hLnil
      simp only [h2Op, Finsupp.linearCombination_single]
      refine Submodule.smul_mem _ _ ?_
      exact chainElem_mem_chainSub (by simp [hs_mem])
    · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun L hL => ?_
      rcases hc L hL with ⟨_, hLlen⟩
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hLnil
      have h0 := bd_h2_add_h2_bd (R := R) s (L := []) List.Pairwise.nil (by simp)
      have hbd0 : bd E R (Finsupp.single ([] : List (Finset E)) (1 : R)) = 0 :=
        bd_eq_zero_of_deg_zero (single_mem_chainSub (nil_mem_sd Δ) rfl)
      rw [hbd0, map_zero, add_zero] at h0
      have hsmul : Finsupp.single ([] : List (Finset E)) (c []) =
          c [] • Finsupp.single [] (1 : R) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, h0]
  | succ m =>
    let c' := insOp R s c
    have hh1_eq : bd E R (h1Op R s c) = c' - c := by
      have htot : bd E R (h1Op R s c) + h1Op R s (bd E R c) = c' - c := by
        dsimp only [c']
        conv_lhs => rw [← Finsupp.sum_single c]
        conv_rhs => rw [← Finsupp.sum_single c]
        simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        have hne : L ≠ [] := by intro h; subst h; simp at hLlen
        have hsmul : Finsupp.single L (c L) = c L • Finsupp.single L (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        simp only [map_smul, ← smul_add, ← smul_sub, bd_h1_add_h1_bd s hLsd.1 hne]
      rw [hbdc, map_zero, add_zero] at htot
      exact htot
    have hc'_supp : ∀ M ∈ c'.support, M ∈ sd Δ ∧ M.length = m + 1 ∧ ∀ A ∈ M, s ∈ A := by
      let S : Submodule R (List (Finset E) →₀ R) :=
        { carrier := { x | ∀ N ∈ x.support, N ∈ sd Δ ∧ N.length = m + 1 ∧ ∀ A ∈ N, s ∈ A }
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy N hN
            rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
            · exact hx N h
            · exact hy N h
          smul_mem' := by
            intro r x hx N hN
            exact hx N (Finsupp.support_smul hN) }
      have hc'_in_S : c' ∈ S := by
        dsimp only [c']
        rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        simp only [insOp, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        unfold chainElem
        split_ifs with hp
        · intro N hN
          have hNEq : N = L.map (insert s) :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset hN)
          subst hNEq
          refine ⟨⟨hp, fun A hA => ?_⟩, by simp [hLlen], fun A hA => ?_⟩
          · rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
            exact ⟨hcone B (hLsd.2 B hB).1, Finset.insert_nonempty s B⟩
          · rcases List.mem_map.mp hA with ⟨B, _, rfl⟩
            exact Finset.mem_insert_self s B
        · exact Submodule.zero_mem _
      exact hc'_in_S
    have hbdc' : bd E R c' = 0 := by
      have : c' = c + bd E R (h1Op R s c) := by rw [hh1_eq]; abel
      rw [this, map_add, hbdc, bd_comp_bd, add_zero]
    have hh2_eq : bd E R (h2Op R s c') = c' := by
      have htot : bd E R (h2Op R s c') + h2Op R s (bd E R c') = c' := by
        conv_lhs => rw [← Finsupp.sum_single c']
        conv_rhs => rw [← Finsupp.sum_single c']
        simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M hM => ?_
        rcases hc'_supp M hM with ⟨hMsd, _, hMs⟩
        have hsmul : Finsupp.single M (c' M) = c' M • Finsupp.single M (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        simp only [map_smul, ← smul_add, bd_h2_add_h2_bd s hMsd.1 hMs]
      rw [hbdc', map_zero, add_zero] at htot
      exact htot
    refine ⟨h2Op R s c' - h1Op R s c, ?_, ?_⟩
    · refine Submodule.sub_mem _ ?_ ?_
      · rw [← Finsupp.sum_single c', Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun M hM => ?_
        rcases hc'_supp M hM with ⟨hMsd, hMlen, _⟩
        simp only [h2Op, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        have hlen' : ({s} :: M).length = m + 1 + 1 := by simp [hMlen]
        rw [← hlen']
        refine chainElem_mem_chainSub fun A hA => ?_
        rcases List.mem_cons.mp hA with rfl | hA'
        · exact ⟨hs_mem, Finset.singleton_nonempty s⟩
        · exact hMsd.2 A hA'
      · rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun L hL => ?_
        rcases hc L hL with ⟨hLsd, hLlen⟩
        simp only [h1Op, Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ ?_
        unfold h1List
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        have hlen' : (prismList s L k.1).length = m + 1 + 1 := by
          rw [prismList_length s L k.2, hLlen]
        rw [← hlen']
        exact chainElem_mem_chainSub (prismList_mem_cone hcone hLsd.2 k.1)
    · rw [map_sub, hh2_eq, hh1_eq]
      abel

/-- **Mayer-Vietoris Lemma**: if `K₁`, `K₂`, and `K₁ ∩ K₂` are `R`-acyclic subcomplexes,
then `K₁ ∪ K₂` is `R`-acyclic. -/
lemma acyclic_union_of_acyclic {K₁ K₂ : Set (List (Finset E))}
    (hK₁ : IsSubcomplex K₁) (hK₂ : IsSubcomplex K₂)
    (hA₁ : Acyclic R K₁) (hA₂ : Acyclic R K₂) (hA₁₂ : Acyclic R (K₁ ∩ K₂)) :
    Acyclic R (K₁ ∪ K₂) := by
  intro d c hc hbdc
  let c₁ : List (Finset E) →₀ R := c.filter (fun L => L ∈ K₁)
  let c₂ : List (Finset E) →₀ R := c - c₁
  have hc_eq : c = c₁ + c₂ := by simp [c₂]
  have hc₁_mem : c₁ ∈ ChainSub E R K₁ d := by
    intro L hL
    have hne : c₁ L ≠ 0 := Finsupp.mem_support_iff.mp hL
    by_cases h1 : L ∈ K₁
    · have hcL : L ∈ c.support := by
        rw [Finsupp.mem_support_iff]
        rwa [show c₁ L = c L from Finsupp.filter_apply_pos _ _ h1] at hne
      exact ⟨h1, (hc L hcL).2⟩
    · exfalso
      exact hne (Finsupp.filter_apply_neg _ _ h1)
  have hc₂_mem : c₂ ∈ ChainSub E R K₂ d := by
    intro L hL
    by_cases h1 : L ∈ K₁
    · exfalso
      have h0 : c₂ L = 0 := by simp [c₂, c₁, Finsupp.filter_apply_pos _ _ h1]
      exact (Finsupp.mem_support_iff.mp hL) h0
    · have hLc : L ∈ c.support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        intro hc0
        apply hL
        simp [c₂, c₁, hc0, Finsupp.filter_apply_neg _ _ h1]
      rcases (hc L hLc).1 with h1' | h2'
      · exact absurd h1' h1
      · exact ⟨h2', (hc L hLc).2⟩
  have hsub1 : ChainSub E R K₁ (d + 1) ≤ ChainSub E R (K₁ ∪ K₂) (d + 1) :=
    fun x hx L hL => ⟨Or.inl (hx L hL).1, (hx L hL).2⟩
  have hsub2 : ChainSub E R K₂ (d + 1) ≤ ChainSub E R (K₁ ∪ K₂) (d + 1) :=
    fun x hx L hL => ⟨Or.inr (hx L hL).1, (hx L hL).2⟩
  cases d with
  | zero =>
    rcases hA₁ 0 c₁ hc₁_mem (bd_eq_zero_of_deg_zero hc₁_mem) with ⟨b₁, hb₁, hbdb₁⟩
    rcases hA₂ 0 c₂ hc₂_mem (bd_eq_zero_of_deg_zero hc₂_mem) with ⟨b₂, hb₂, hbdb₂⟩
    exact ⟨b₁ + b₂, Submodule.add_mem _ (hsub1 hb₁) (hsub2 hb₂), by
      rw [map_add, hbdb₁, hbdb₂, ← hc_eq]⟩
  | succ m =>
    have hbd_rel : bd E R c₁ = - bd E R c₂ := by
      have : bd E R c₁ + bd E R c₂ = 0 := by rw [← map_add, ← hc_eq, hbdc]
      exact eq_neg_of_add_eq_zero_left this
    have hbdc₁_inter : bd E R c₁ ∈ ChainSub E R (K₁ ∩ K₂) m := by
      intro L hL
      have h1 := bd_mem_chainSub hK₁ hc₁_mem L hL
      have hL2 : L ∈ (bd E R c₂).support := by
        rw [Finsupp.mem_support_iff] at hL ⊢
        rw [hbd_rel] at hL
        simpa using hL
      have h2 := bd_mem_chainSub hK₂ hc₂_mem L hL2
      exact ⟨⟨h1.1, h2.1⟩, h1.2⟩
    rcases hA₁₂ m (bd E R c₁) hbdc₁_inter (bd_comp_bd c₁) with ⟨a, ha, hbda⟩
    have ha₁ : a ∈ ChainSub E R K₁ (m + 1) := fun L hL => ⟨(ha L hL).1.1, (ha L hL).2⟩
    have ha₂ : a ∈ ChainSub E R K₂ (m + 1) := fun L hL => ⟨(ha L hL).1.2, (ha L hL).2⟩
    rcases hA₁ (m + 1) (c₁ - a) (Submodule.sub_mem _ hc₁_mem ha₁)
      (by rw [map_sub, hbda, sub_self]) with ⟨b₁, hb₁, hbdb₁⟩
    rcases hA₂ (m + 1) (c₂ + a) (Submodule.add_mem _ hc₂_mem ha₂)
      (by rw [map_add, hbda, hbd_rel]; abel) with ⟨b₂, hb₂, hbdb₂⟩
    refine ⟨b₁ + b₂, Submodule.add_mem _ (hsub1 hb₁) (hsub2 hb₂), ?_⟩
    rw [map_add, hbdb₁, hbdb₂]
    calc (c₁ - a) + (c₂ + a) = c₁ + c₂ := by abel
      _ = c := hc_eq.symm

end OrderComplex

end OMA.Ev6
