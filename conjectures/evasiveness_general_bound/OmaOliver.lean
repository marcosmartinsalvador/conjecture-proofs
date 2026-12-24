import conjectures.evasiveness_general_bound.OmaCount

/-!
# Part 10: Oliver's equation for a complex that is not evasive

Copied, unchanged except for the split into files, from
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
github.com/lefttosolve2/open-math-agents (Left to Solve), under the Apache License 2.0:
see `OLIVER_LICENSE.txt` and `OLIVER_NOTICE.md` in this folder.
Parts 8 to 11 of that file are credited there to @Semyazi.
Our only changes: the file was cut into several files at its part boundaries, and each piece
opens the namespace again; the line that opened the namespace of their own problem statement
was dropped, since nothing here uses it. In this file the last steps of `oliver_eq` were adapted to our Mathlib: after `convert hL using 4`
only one goal is left here, so `· rfl` was dropped and the other bullet unindented.
-/

namespace OMA.Ev6

open scoped BigOperators Classical

/-! ### Part 10: Oliver's equation for a non-evasive complex -/

section Oliver

variable {E : Type*}

lemma actList_eq_self_iff (g : Equiv.Perm E) (L : List (Finset E)) :
    actList g L = L ↔ ∀ A ∈ L, actFace g A = A := by
  induction L with
  | nil => simp [actList]
  | cons A L ih =>
    simp only [actList, List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

lemma actFace_pow_of_fixed {g : Equiv.Perm E} {A : Finset E} (h : actFace g A = A) (i : ℕ) :
    actFace (g ^ i) A = A := by
  induction i with
  | zero => simp [actFace_one]
  | succ i ih => rw [pow_succ', actFace_mul, ih, h]

lemma apply_mem_iff_of_fixed {g : Equiv.Perm E} {A : Finset E} (h : actFace g A = A) (x : E) :
    g x ∈ A ↔ x ∈ A := by
  have := Finset.mem_map' (f := g.toEmbedding) (s := A) (a := x)
  rw [show A.map g.toEmbedding = actFace g A from rfl, h] at this
  exact this

lemma mem_actFace_iff {g : Equiv.Perm E} {A : Finset E} {x : E} :
    x ∈ actFace g A ↔ g.symm x ∈ A := by
  simp [actFace, Finset.mem_map_equiv]

variable [Fintype E] [DecidableEq E]

/-- **Oliver's equation.** Let `Δ` be non-evasive on `S` (decided by a tree of depth `< |S|`).
Let `gs` be commuting permutations of order dividing `p` preserving `Δ`, and `g` a permutation
preserving `Δ` and normalizing `gs`. Suppose a class function `c : E → Fin k` is invariant under
`gs` and `g`, and the group `⟨gs, g⟩` is transitive on each class. Then
`Σ_{T ⊆ Fin k, c⁻¹(T) ∈ Δ} (-1)^|T| = 0`. -/
lemma oliver_eq (p : ℕ) [Fact p.Prime]
    (Δ : Finset (Finset E)) (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ)
    (S : Finset E) (hsub : ∀ A ∈ Δ, A ⊆ S) (t : BTree E)
    (heval : ∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ)) (hdepth : t.depth < S.card)
    (gs : List (Equiv.Perm E)) (hgp : ∀ h ∈ gs, h ^ p = 1)
    (hcomm : ∀ h ∈ gs, ∀ h' ∈ gs, h * h' = h' * h)
    (hΔgs : ∀ h ∈ gs, ∀ A, A ∈ Δ ↔ actFace h A ∈ Δ)
    (g : Equiv.Perm E) (hΔg : ∀ A, A ∈ Δ ↔ actFace g A ∈ Δ)
    (hn1 : ∀ h ∈ gs, ∃ h' ∈ gs, h * g = g * h')
    (hn2 : ∀ h ∈ gs, ∃ h' ∈ gs, g * h = h' * g)
    {k : ℕ} (c : E → Fin k) (r : Fin k → E) (hr : ∀ j, c (r j) = j)
    (hcg : ∀ e, c (g e) = c e) (hcgs : ∀ h ∈ gs, ∀ e, c (h e) = c e)
    (htrans : ∀ e, ∃ h ∈ gs, ∃ i : ℕ, (h * g ^ i) (r (c e)) = e) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun T => Finset.univ.filter (fun e => c e ∈ T) ∈ Δ), (-1 : ℤ) ^ T.card = 0 := by
  -- Step 1: `sd Δ` is `ZMod p`-acyclic
  have hAc_sd : Acyclic (ZMod p) (sd Δ) :=
    acyclic_sd_of_btree t S Δ hsub hdown hempty heval hdepth
  -- Bound on chain length in `sd Δ`
  let N := Fintype.card E
  have hsd_bdd : ∀ L ∈ sd Δ, L.length ≤ N := by
    intro L hL
    have hcard_inc : (L.map Finset.card).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hL.1.imp (fun h => Finset.card_lt_card h)
    have hle_N : ∀ x ∈ L.map Finset.card, 1 ≤ x ∧ x ≤ N := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨A, hA, rfl⟩
      exact ⟨Finset.card_pos.mpr (hL.2 A hA).2, Finset.card_le_univ A⟩
    have hnodup : (L.map Finset.card).Nodup := hcard_inc.imp (fun h => ne_of_lt h)
    have hsub' : (L.map Finset.card).toFinset ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hle_N x hx)
    have hlen_eq : L.length = (L.map Finset.card).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [hlen_eq]
    calc (L.map Finset.card).toFinset.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub'
      _ = N := by simp
  -- Permutations preserving `Δ` preserve `sd Δ`
  have hpres : ∀ π : Equiv.Perm E, (∀ A, A ∈ Δ ↔ actFace π A ∈ Δ) →
      ∀ L, L ∈ sd Δ ↔ actList π L ∈ sd Δ := by
    have hdir : ∀ π : Equiv.Perm E, (∀ A, A ∈ Δ ↔ actFace π A ∈ Δ) →
        ∀ L ∈ sd Δ, actList π L ∈ sd Δ := by
      intro π hπ L hL
      refine ⟨?_, ?_⟩
      · simp only [actList, List.pairwise_map]
        exact hL.1.imp fun {A B} hAB => by
          rw [ssubset_iff_subset_ne] at hAB ⊢
          refine ⟨Finset.map_subset_map.mpr hAB.1, fun heq => hAB.2 ?_⟩
          have := congrArg (actFace π⁻¹) heq
          simpa [actFace, ← actFace_mul] using this
      · intro B hB
        rcases List.mem_map.mp hB with ⟨A, hAL, rfl⟩
        rcases hL.2 A hAL with ⟨hAΔ, hAne⟩
        exact ⟨(hπ A).mp hAΔ, hAne.map⟩
    intro π hπ L
    refine ⟨hdir π hπ L, fun h => ?_⟩
    have hπinv : ∀ A, A ∈ Δ ↔ actFace π⁻¹ A ∈ Δ := by
      intro A
      rw [hπ (actFace π⁻¹ A), ← actFace_mul, mul_inv_cancel, actFace_one]
    have h1 := hdir π⁻¹ hπinv _ h
    rw [actList_inv_left] at h1
    exact h1
  -- Step 2: Smith theory for the commuting order-`p` list `gs`
  have hAc_fix : Acyclic (ZMod p) { L ∈ sd Δ | ∀ h ∈ gs, actList h L = L } :=
    acyclic_fixed_list (isSubcomplex_sd Δ) hsd_bdd gs hgp hcomm
      (fun h hh => hpres h (hΔgs h hh)) hAc_sd
  let Kstar : Set (List (Finset E)) := { L ∈ sd Δ | ∀ h ∈ gs, actList h L = L }
  have hKstar_sub : IsSubcomplex Kstar := by
    intro L hL i hi
    exact ⟨isSubcomplex_sd Δ L hL.1 i hi, fun h hh => by rw [← actList_eraseIdx, hL.2 h hh]⟩
  have hKstar_bdd : ∀ L ∈ Kstar, L.length ≤ N := fun L hL => hsd_bdd L hL.1
  -- Finite degree-`d` slices of `Kstar`
  let allLists : ℕ → Finset (List (Finset E)) := fun d =>
    (Finset.univ : Finset (Fin d → Finset E)).image List.ofFn
  have hmem_allLists : ∀ d (L : List (Finset E)), L.length = d → L ∈ allLists d := by
    intro d L hlen
    refine Finset.mem_image.mpr ⟨fun i : Fin d => L[i.1]'(hlen.symm ▸ i.2), Finset.mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
  let Sd : ℕ → Finset (List (Finset E)) := fun d => (allLists d).filter (fun L => L ∈ Kstar)
  have hSd_spec : ∀ d L, L ∈ Sd d ↔ L ∈ Kstar ∧ L.length = d := by
    intro d L
    simp only [Sd, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨f, _, rfl⟩
      exact ⟨h2, List.length_ofFn⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hmem_allLists d L h2, h1⟩
  clear_value Sd allLists
  -- Step 3: `ℚ`-exactness
  rcases exact_rat_of_acyclic_zmod hKstar_sub Sd hSd_spec hAc_fix with ⟨hsurj_q, hexact_q⟩
  -- Step 4: `g` acts on `Kstar`
  have hKg : ∀ L, L ∈ Kstar ↔ actList g L ∈ Kstar := by
    intro L
    constructor
    · rintro ⟨hL1, hL2⟩
      refine ⟨(hpres g hΔg L).mp hL1, fun h hh => ?_⟩
      obtain ⟨h', hh', he⟩ := hn1 h hh
      rw [← actList_mul, he, actList_mul, hL2 h' hh']
    · rintro ⟨hL1, hL2⟩
      refine ⟨(hpres g hΔg L).mpr hL1, fun h hh => ?_⟩
      obtain ⟨h', hh', he⟩ := hn2 h hh
      apply actList_injective g
      rw [← actList_mul, he, actList_mul, hL2 h' hh']
  have hL := hopf_lefschetz hKstar_sub hKstar_bdd Sd hSd_spec g hKg hsurj_q hexact_q
  -- Step 5: the fixed chains are the chains of unions of classes
  let O : Fin k → Finset E := fun j => Finset.univ.filter (fun e => c e = j)
  have hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hij (hx1.symm.trans hx2)
  have hne : ∀ i, (O i).Nonempty := fun i => ⟨r i, by simp [O, hr]⟩
  have huni : ∀ T, uni O T = Finset.univ.filter (fun e => c e ∈ T) := by
    intro T
    ext x
    simp [uni, O]
  let 𝒯 : Finset (Finset (Fin k)) := Finset.univ.filter (fun T => uni O T ∈ Δ)
  have h𝒯down : ∀ T ∈ 𝒯, ∀ T', T' ⊆ T → T' ∈ 𝒯 := by
    intro T hT T' hT'
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact hdown _ hT _ (Finset.biUnion_subset_biUnion_of_subset_left O hT')
  have h𝒯empty : (∅ : Finset (Fin k)) ∈ 𝒯 := by
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [uni] using hempty
  have hinv_iff : ∀ A : Finset E,
      (A ∈ Δ ∧ A.Nonempty ∧ (∀ h ∈ gs, actFace h A = A) ∧ actFace g A = A) ↔
        A ∈ upFam O 𝒯 ∅ := by
    intro A
    constructor
    · rintro ⟨hAΔ, hAne, hAgs, hAg⟩
      have hπ : ∀ h ∈ gs, ∀ i : ℕ, ∀ x, (h * g ^ i) x ∈ A ↔ x ∈ A := by
        intro h hh i x
        apply apply_mem_iff_of_fixed
        rw [actFace_mul, actFace_pow_of_fixed hAg, hAgs h hh]
      have hrep : ∀ x, x ∈ A ↔ r (c x) ∈ A := by
        intro x
        obtain ⟨h, hh, i, hi⟩ := htrans x
        rw [← hπ h hh i (r (c x)), hi]
      let T : Finset (Fin k) := Finset.univ.filter (fun j => r j ∈ A)
      have hAT : uni O T = A := by
        rw [huni]
        ext x
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hrep x).symm
      refine Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨?_, ?_⟩, hAT⟩
      · simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hAT]; exact hAΔ
      · rw [Finset.empty_ssubset]
        obtain ⟨x, hx⟩ := hAne
        exact ⟨c x, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hrep x).mp hx⟩
    · intro hA
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_filter] at hT
      obtain ⟨hT1, hT2⟩ := hT
      simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hT1
      refine ⟨hT1, ?_, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Finset.empty_ssubset.mp hT2
        exact ⟨r j, by rw [huni]; simp [hr, hj]⟩
      · intro h hh
        rw [huni]
        ext x
        rw [mem_actFace_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hcgs h hh (h.symm x)
        rw [Equiv.apply_symm_apply] at this
        rw [← this]
      · rw [huni]
        ext x
        rw [mem_actFace_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hcg (g.symm x)
        rw [Equiv.apply_symm_apply] at this
        rw [← this]
  have hfix_eq : ∀ d, (Sd d).filter (fun L => actList g L = L) = chainsLen d (upFam O 𝒯 ∅) := by
    intro d
    ext L
    rw [Finset.mem_filter, hSd_spec, mem_chainsLen, actList_eq_self_iff]
    simp only [Kstar, Set.mem_ofPred_eq, sd, actList_eq_self_iff, ← hinv_iff]
    constructor
    · rintro ⟨⟨⟨⟨hpw, hmem⟩, hgs⟩, hlen⟩, hg⟩
      exact ⟨hlen, hpw, fun A hA => ⟨(hmem A hA).1, (hmem A hA).2,
        fun h hh => hgs h hh A hA, hg A hA⟩⟩
    · rintro ⟨hlen, hpw, hmem⟩
      exact ⟨⟨⟨⟨hpw, fun A hA => ⟨(hmem A hA).1, (hmem A hA).2.1⟩⟩,
        fun h hh A hA => (hmem A hA).2.2.1 h hh⟩, hlen⟩, fun A hA => (hmem A hA).2.2.2⟩
  -- Step 6: chain count
  have hkN : k ≤ N := by
    have hinj : Function.Injective r := fun i j hij => by
      have := congrArg c hij; rwa [hr, hr] at this
    simpa using Fintype.card_le_of_injective r hinj
  have hA := altSum_upFam O hdisj hne 𝒯 h𝒯down (N + 2) ∅ h𝒯empty (by simp; omega)
  have hsum_eq : (∑ T ∈ 𝒯, (-1 : ℤ) ^ T.card) =
      ∑ d ∈ Finset.range (N + 2), (-1 : ℤ) ^ d *
        (((Sd d).filter (fun L => actList g L = L)).card : ℤ) := by
    have h𝒯f : 𝒯.filter (fun T' => (∅ : Finset (Fin k)) ⊆ T') = 𝒯 := by
      ext T; simp
    rw [h𝒯f, Finset.card_empty, pow_zero, one_mul] at hA
    rw [← hA, altSum]
    exact Finset.sum_congr rfl fun d _ => by rw [hfix_eq d]
  have hfilter : (Finset.univ : Finset (Finset (Fin k))).filter
      (fun T => Finset.univ.filter (fun e => c e ∈ T) ∈ Δ) = 𝒯 := by
    ext T
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and, huni]
  rw [hfilter, hsum_eq]
  have hcast : ((∑ d ∈ Finset.range (N + 2), (-1 : ℤ) ^ d *
      (((Sd d).filter (fun L => actList g L = L)).card : ℤ) : ℤ) : ℚ) = 0 := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    convert hL using 4
    congr 1
    ext L
    simp only [Finset.mem_filter]
  exact_mod_cast hcast

end Oliver

end OMA.Ev6
