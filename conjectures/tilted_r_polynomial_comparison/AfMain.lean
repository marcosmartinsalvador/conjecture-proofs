import conjectures.tilted_r_polynomial_comparison.AfTube5
import conjectures.tilted_r_polynomial_comparison.AfOrder
import conjectures.tilted_r_polynomial_comparison.PtMain

/-!
# Theorem B: the final theorem (PLAN_D sections 5 and 6)

For `2 ≤ n`, admissible `μ`, `u ⩽_x v` and `R` satisfying He-Yu's rules:
1. (`hyRules_mul_right`, `R_hyEmb_add`) right multiplication by a length-additive element does
   not change `R`, so `μ` may be replaced by `μ' = μ + K·2ρ^∨` for any `K` (PLAN_D A1-A4);
2. (`hyRules_aeval_dyer`, `AfBridge2.lean`) Dyer's formula for the ratio order of `thF n`
   (`AfOrder.lean`), with `ℓ(w(v)) - ℓ(w(u)) = ℓ(u,v)` (`affLen_hyEmb_sub`);
3. (`dyer_sum_eq_pathSum`) for `K` large the label-increasing chains `w(u) → w(v)` are the
   `tubeChain`s of the minimal-weight walks that are increasing for the reflection ordering
   `L_x` sorted by `finKey x` (`affChain_of_minWalk`, `minWalk_of_chain`, `exists_K_compare`);
4. Lemma 3 (`pathSum_indep`) and `igSum_eq` change `L_x` into any reflection ordering `L`.
`theoremB_holds : TheoremBClaim`; `theoremBPoints_holds : TheoremBPoints` (with
`pointCount_holds`). The cases `n = 0, 1` are trivial (`theoremB_lt2`).
-/

open Finset

namespace TiltedCore

open Polynomial OAI.KLInvariance

variable {n : ℕ}

/-! ## 1. Right multiplication by a length-additive element (PLAN_D A3) -/

theorem hyRules_mul_word (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) : ∀ (ω : List (Fin n)) (w w' : affPerm n),
      (affCox n hn).length (w * (affCox n hn).wordProd ω) = (affCox n hn).length w + ω.length →
      (affCox n hn).length (w' * (affCox n hn).wordProd ω) =
        (affCox n hn).length w' + ω.length →
      R ((w * (affCox n hn).wordProd ω : affPerm n) : Equiv.Perm ℤ)
        ((w' * (affCox n hn).wordProd ω : affPerm n) : Equiv.Perm ℤ) = R w w' := by
  intro ω
  induction ω with
  | nil => intro w w' _ _; simp
  | cons i ω ih =>
    intro w w' h1 h2
    have hlen : ∀ g : affPerm n,
        (affCox n hn).length (g * (affCox n hn).wordProd (i :: ω)) =
          (affCox n hn).length g + (i :: ω).length →
        (affCox n hn).length (g * (affCox n hn).simple i) = (affCox n hn).length g + 1 ∧
        (affCox n hn).length (g * (affCox n hn).simple i * (affCox n hn).wordProd ω) =
          (affCox n hn).length (g * (affCox n hn).simple i) + ω.length := by
      intro g h
      have a1 := (affCox n hn).length_mul_le (g * (affCox n hn).simple i) ((affCox n hn).wordProd ω)
      have a2 := (affCox n hn).length_wordProd_le ω
      have a3 := (affCox n hn).length_mul_simple g i
      rw [(affCox n hn).wordProd_cons, ← mul_assoc] at h
      simp only [List.length_cons] at h
      constructor <;> omega
    obtain ⟨hl1, hl1'⟩ := hlen w h1
    obtain ⟨hl2, hl2'⟩ := hlen w' h2
    have e : ∀ g : affPerm n, g * (affCox n hn).wordProd (i :: ω) =
        g * (affCox n hn).simple i * (affCox n hn).wordProd ω := by
      intro g; rw [(affCox n hn).wordProd_cons, mul_assoc]
    rw [e w, e w', ih _ _ hl1' hl2']
    have hs : ∀ g : affPerm n, ((g * (affCox n hn).simple i : affPerm n) : Equiv.Perm ℤ) *
        affSimple n ((i : ℕ) : ℤ) = g := by
      intro g
      rw [Subgroup.coe_mul, affCox_simple_coe, mul_assoc, affSimple_mul_self, mul_one]
    obtain ⟨-, -, h3⟩ := hR
    have hv : affLen n (((w' * (affCox n hn).simple i : affPerm n) : Equiv.Perm ℤ) *
        affSimple n ((i : ℕ) : ℤ)) < affLen n ((w' * (affCox n hn).simple i : affPerm n) :
          Equiv.Perm ℤ) := by
      rw [hs, ← affCox_length n hn, ← affCox_length n hn]; omega
    have hu : affLen n (((w * (affCox n hn).simple i : affPerm n) : Equiv.Perm ℤ) *
        affSimple n ((i : ℕ) : ℤ)) < affLen n ((w * (affCox n hn).simple i : affPerm n) :
          Equiv.Perm ℤ) := by
      rw [hs, ← affCox_length n hn, ← affCox_length n hn]; omega
    rw [h3 _ _ _ (w * (affCox n hn).simple i).2 (w' * (affCox n hn).simple i).2 hv, if_pos hu,
      hs, hs]

/-- **PLAN_D A3**: `R(wτ, w'τ) = R(w, w')` when `ℓ(wτ) = ℓ w + ℓ τ` and `ℓ(w'τ) = ℓ w' + ℓ τ` -/
theorem hyRules_mul_right (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) {w w' τ : Equiv.Perm ℤ} (hw : IsAff n w) (hw' : IsAff n w')
    (hτ : IsAff n τ) (h1 : affLen n (w * τ) = affLen n w + affLen n τ)
    (h2 : affLen n (w' * τ) = affLen n w' + affLen n τ) : R (w * τ) (w' * τ) = R w w' := by
  obtain ⟨ω, hω, hτω⟩ := (affCox n hn).exists_isReduced ⟨τ, hτ⟩
  have hlen : ω.length = affLen n τ := by
    rw [← hω.eq, ← hτω, affCox_length]
  have key := hyRules_mul_word hn hR ω ⟨w, hw⟩ ⟨w', hw'⟩
    (by rw [← hτω, affCox_length, affCox_length, hlen]; exact h1)
    (by rw [← hτω, affCox_length, affCox_length, hlen]; exact h2)
  rw [← hτω] at key
  exact key

/-! ## 2. Changing `μ` (PLAN_D A1-A4) -/

/-- `2ρ^∨ = (n-1, n-3, …, 1-n)` -/
def rho2 (n : ℕ) : Fin n → ℤ := fun p => (n : ℤ) - 1 - 2 * ((p : ℕ) : ℤ)

theorem rho2_antitone : Antitone (rho2 n) := by
  intro p q hpq
  have : (p : ℕ) ≤ (q : ℕ) := hpq
  simp only [rho2]; omega

theorem sum_rho2 : ∑ p, rho2 n p = 0 := by
  have hrev : ∀ p : Fin n, rho2 n (Fin.revPerm p) = - rho2 n p := by
    intro p
    simp only [rho2, Fin.revPerm_apply, Fin.val_rev]
    have := p.isLt
    omega
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (rho2 n)
  simp only [hrev, Finset.sum_neg_distrib] at h
  linarith

theorem GapGe.add_antitone {μ lam : Fin n → ℤ} {g : ℤ} (h : GapGe μ g) (hl : Antitone lam) :
    GapGe (μ + lam) g := by
  intro k hk
  have h1 := h k hk
  have h2 : lam ⟨k.val + 1, hk⟩ ≤ lam k := hl (show k ≤ ⟨k.val + 1, hk⟩ from by
    rw [Fin.le_def]; simp)
  simp only [Pi.add_apply]
  linarith

/-- **PLAN_D A4**: replacing `μ` by `μ + λ` (`λ` dominant, coordinate sum `0`) does not change
`R(w(u), w(v))` -/
theorem R_hyEmb_add (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) {μ lam : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (hsum : ∑ i, μ i = 0)
    (hlam : Antitone lam) (hsuml : ∑ i, lam i = 0) (x u v : Perm n) :
    R (hyEmb n (μ + lam) x u) (hyEmb n (μ + lam) x v) = R (hyEmb n μ x u) (hyEmb n μ x v) := by
  rw [hyEmb_add, hyEmb_add]
  apply hyRules_mul_right hn hR (isAff_hyEmb hsum x u) (isAff_hyEmb hsum x v) (isAff_tubeEl x x hsuml)
  · rw [← hyEmb_add]; exact affLen_hyEmb_add hμ hlam x u
  · rw [← hyEmb_add]; exact affLen_hyEmb_add hμ hlam x v

/-! ## 3. Labels along tube chains -/

theorem mem_tubeChain {μ : Fin n → ℤ} {x : Perm n} :
    ∀ (l : List (PosRoot n)) (z : Perm n) (t : Equiv.Perm ℤ), t ∈ tubeChain n μ x z l →
      ∃ z' γ, γ ∈ l ∧ t = tubeRefl n μ x z' γ
  | [], _, _, h => by simp [tubeChain] at h
  | β :: l, z, t, h => by
    simp only [tubeChain, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨z, β, List.mem_cons_self .., h⟩
    · obtain ⟨z', γ, hγ, rfl⟩ := mem_tubeChain l (mulRefl z β) t h
      exact ⟨z', γ, List.mem_cons_of_mem _ hγ, rfl⟩

/-- the hypothesis "labels of tube steps compare like the finite keys" -/
def LabelCompare (hn : 2 ≤ n) (μ : Fin n → ℤ) (x : Perm n) : Prop :=
  ∀ (z z' : Perm n) (β γ : PosRoot n), β ≠ γ →
    (affLabel hn (thF n) (tubeRefl n μ x z β) < affLabel hn (thF n) (tubeRefl n μ x z' γ) ↔
      finKey x β < finKey x γ)

theorem pairwise_tubeChain_of (hn : 2 ≤ n) {μ : Fin n → ℤ} {x : Perm n}
    (hcmp : LabelCompare hn μ x) :
    ∀ (l : List (PosRoot n)) (z : Perm n), l.Pairwise (fun a b => finKey x a < finKey x b) →
      (tubeChain n μ x z l).Pairwise
        (fun t t' => affLabel hn (thF n) t < affLabel hn (thF n) t')
  | [], _, _ => by simp [tubeChain]
  | β :: l, z, h => by
    rw [List.pairwise_cons] at h
    simp only [tubeChain, List.pairwise_cons]
    refine ⟨fun t ht => ?_, pairwise_tubeChain_of hn hcmp l _ h.2⟩
    obtain ⟨z', γ, hγ, rfl⟩ := mem_tubeChain l _ t ht
    have hk := h.1 γ hγ
    have hne : β ≠ γ := fun e => by rw [e] at hk; exact lt_irrefl _ hk
    exact (hcmp z z' β γ hne).2 hk

theorem edgeWt_add_mulRefl (w : Perm n) (β : PosRoot n) :
    edgeWt w β + edgeWt (mulRefl w β) β = coroot β := by
  have hne : β.1.1 ≠ β.1.2 := ne_of_lt β.2
  have h1 : (mulRefl w β) β.1.1 = w β.1.2 := by simp [mulRefl, Equiv.swap_apply_left]
  have h2 : (mulRefl w β) β.1.2 = w β.1.1 := by simp [mulRefl, Equiv.swap_apply_right]
  have hw : w β.1.1 ≠ w β.1.2 := w.injective.ne hne
  unfold edgeWt
  rw [h1, h2]
  rcases lt_or_gt_of_ne hw with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), zero_add]
  · rw [if_neg (not_lt.2 h.le), if_pos h, add_zero]

/-- a minimal-weight walk never takes the same label twice in a row -/
theorem minWalk_no_repeat {z v : Perm n} {β : PosRoot n} {l : List (PosRoot n)}
    (h : walk (β :: β :: l) univ z = (v, depthVec z v)) : False := by
  rw [walk_univ_cons, walk_univ_cons, mulRefl_mulRefl] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hge := walk_wt_ge l univ z
  rw [h1] at hge
  have hc := congrFun h2 β.1.1
  have hge' := hge β.1.1
  have hs := congrFun (edgeWt_add_mulRefl z β) β.1.1
  simp only [Pi.add_apply] at hc hs
  rw [mk_coroot_self] at hs
  linarith

theorem pairwise_of_tubeChain (hn : 2 ≤ n) {μ : Fin n → ℤ} {x : Perm n}
    (hcmp : LabelCompare hn μ x) :
    ∀ (l : List (PosRoot n)) (z v : Perm n), walk l univ z = (v, depthVec z v) →
      (tubeChain n μ x z l).Pairwise
        (fun t t' => affLabel hn (thF n) t < affLabel hn (thF n) t') →
      l.Pairwise (fun a b => finKey x a < finKey x b)
  | [], _, _, _, _ => List.Pairwise.nil
  | β :: l, z, v, hw, hp => by
    have hz : depthVec z z + depthVec z v = depthVec z v := by rw [depthVec_self, zero_add]
    have hw' := (minWalk_cons hz hw).2.2
    simp only [tubeChain, List.pairwise_cons] at hp
    have ih := pairwise_of_tubeChain hn hcmp l (mulRefl z β) v hw' hp.2
    -- labels after the first step are larger
    have hlab : ∀ γ ∈ l, γ ≠ β → finKey x β < finKey x γ := by
      intro γ hγ hne
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hγ
      have hmem : tubeRefl n μ x (walk (l.take s) univ (mulRefl z β)).1 l[s] ∈
          tubeChain n μ x (mulRefl z β) l := by
        have key : ∀ (l : List (PosRoot n)) (z : Perm n) (s : ℕ) (hs : s < l.length),
            tubeRefl n μ x (walk (l.take s) univ z).1 l[s] ∈ tubeChain n μ x z l := by
          intro l
          induction l with
          | nil => intro z s hs; simp at hs
          | cons δ l ih' =>
            intro z s hs
            cases s with
            | zero => simp [tubeChain, walk_univ_nil]
            | succ s =>
              simp only [List.take_succ_cons, List.getElem_cons_succ, tubeChain, List.mem_cons]
              right
              rw [walk_univ_cons]
              exact ih' (mulRefl z δ) s (by simpa using hs)
        exact key l (mulRefl z β) s hs
      exact (hcmp z _ β l[s] hne.symm).1 (hp.1 _ hmem)
    refine List.pairwise_cons.2 ⟨fun γ hγ => ?_, ih⟩
    by_cases hne : γ = β
    · exfalso
      subst hne
      cases l with
      | nil => simp at hγ
      | cons δ l' =>
        by_cases hδ : δ = γ
        · subst hδ; exact minWalk_no_repeat hw
        · have h1 := hlab δ (List.mem_cons_self ..) hδ
          rw [List.mem_cons] at hγ
          rcases hγ with hγ | hγ
          · exact hδ hγ.symm
          · have h2 := (List.pairwise_cons.1 ih).1 γ hγ
            linarith
    · exact hlab γ hγ hne

/-! ## 4. Dyer's chains and the minimal-weight walks -/

theorem filter_eq_of_pairwise {L l : List (PosRoot n)} {r : PosRoot n → PosRoot n → Prop}
    (hr : ∀ a b, r a b → r b a → False) (hL : L.Pairwise r) (hl : l.Pairwise r)
    (hLall : ∀ β, β ∈ L) (hnd : L.Nodup) (hlnd : l.Nodup) :
    L.filter (· ∈ l.toFinset) = l := by
  apply List.Perm.eq_of_pairwise (le := r) (fun a b _ _ h1 h2 => (hr a b h1 h2).elim)
    (hL.sublist List.filter_sublist) hl
  rw [List.perm_ext_iff_of_nodup (hnd.filter _) hlnd]
  intro a
  simp [hLall a]

theorem filter_length_eq {L : List (PosRoot n)} (hL : IsReflOrd L) (S : Finset (PosRoot n)) :
    (L.filter (· ∈ S)).length = S.card := by
  have h1 : (L.filter (· ∈ S)).toFinset = S := by
    ext β; simp [hL.2.1 β]
  rw [← List.toFinset_card_of_nodup (hL.1.filter _), h1]

/-- **PLAN_D M4**: Dyer's sum over label-increasing chains `w(u) → w(v)` is the minimal-weight
path sum for the reflection ordering `L_x` -/
theorem dyer_sum_eq_pathSum (hn : 2 ≤ n) {μ : Fin n → ℤ} (hg : GapGe μ (tubeGap n))
    (hsum : ∑ i, μ i = 0) {x u v : Perm n} (hx : tiltLe x u v) (hcmp : LabelCompare hn μ x)
    {Lx : List (PosRoot n)} (hLx : IsReflOrd Lx)
    (hLk : Lx.Pairwise (fun a b => finKey x a < finKey x b)) (z : ℝ) :
    ∑ ts ∈ affDyerSet hn (-thF n) (hyEmb n μ x u) (hyEmb n μ x v) (isAff_hyEmb hsum x u)
        (isAff_hyEmb hsum x v), z ^ ts.length = pathSum z Lx u v (depthVec u v) := by
  classical
  rw [pathSum, toFinset_eq_univ hLx, Finset.powerset_univ, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun S _ => tubeChain n μ x u (Lx.filter (· ∈ S)))
  · intro S hS
    rw [Finset.mem_filter] at hS
    have hl : walk (Lx.filter (· ∈ S)) univ u = (v, depthVec u v) := by
      rw [← walk_eq_walk_filter]; exact hS.2
    rw [mem_affDyerSet_neg hn (thF n) (thF_generic hn)]
    exact ⟨affChain_of_minWalk hn hg hx hl,
      pairwise_tubeChain_of hn hcmp _ u (hLk.sublist List.filter_sublist)⟩
  · intro S₁ _ S₂ _ h
    have h' := tubeChain_injective hg x u h
    ext β
    have := congrArg (fun l : List (PosRoot n) => β ∈ l) h'
    simpa [hLx.2.1 β] using this
  · intro ts hts
    rw [mem_affDyerSet_neg hn (thF n) (thF_generic hn)] at hts
    obtain ⟨hch, hpw⟩ := hts
    obtain ⟨l, hl, rfl⟩ := minWalk_of_chain hn hsum hg hx hch
    have hlp := pairwise_of_tubeChain hn hcmp l u v hl hpw
    have hlnd : l.Nodup := hlp.imp (fun h e => by rw [e] at h; exact lt_irrefl _ h)
    have hfil : Lx.filter (· ∈ l.toFinset) = l :=
      filter_eq_of_pairwise (fun a b h1 h2 => lt_irrefl _ (h1.trans h2)) hLk hlp hLx.2.1 hLx.1
        hlnd
    refine ⟨l.toFinset, ?_, by rw [hfil]⟩
    rw [Finset.mem_filter, walk_eq_walk_filter, hfil]
    exact ⟨Finset.mem_univ _, hl⟩
  · intro S _
    rw [tubeChain_length, filter_length_eq hLx]

/-! ## 5. The label comparison for `μ + K·2ρ^∨` -/

/-- a bound for the offsets of He-Yu's labels -/
def offBound (μ : Fin n → ℤ) : ℕ := 2 * ∑ p, (μ p).natAbs + 2 * n + 1

theorem corootEps_abs_le {c : Fin n → ℤ} (h0 : 0 ≤ c) (h1 : ∀ p, c p ≤ n) (p : Fin n) :
    |corootEps c p| ≤ n := by
  unfold corootEps
  have a : 0 ≤ c p := h0 p
  have b := h1 p
  have hn0 : (0 : ℤ) ≤ n := by positivity
  rw [abs_le]
  split_ifs with h
  · have c1 : 0 ≤ c ⟨p.val - 1, by omega⟩ := h0 _
    have c2 := h1 ⟨p.val - 1, by omega⟩
    constructor <;> linarith
  · constructor <;> linarith

theorem hyLabel_split (μ : Fin n → ℤ) (K : ℕ) (x z : Perm n) (β : PosRoot n) :
    ∃ m : ℤ, |m| ≤ (offBound μ : ℤ) ∧
      hyLabel (μ + (K : ℤ) • rho2 n) x z β =
        2 * K * (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)) + m := by
  refine ⟨hyLabel (μ + (K : ℤ) • rho2 n) x z β - 2 * K * (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)),
    ?_, by ring⟩
  have hc0 : 0 ≤ qwt x z := by rw [qwt_eq_depthVec]; exact depthVec_nonneg x z
  have hc1 : ∀ p, qwt x z p ≤ n := by
    intro p; rw [qwt_eq_depthVec]
    have := depthVec_le_sub x z p; omega
  have e1 := corootEps_abs_le hc0 hc1 β.1.1
  have e2 := corootEps_abs_le hc0 hc1 β.1.2
  have hμ1 : |μ β.1.1| ≤ ∑ p, |μ p| :=
    Finset.single_le_sum (f := fun p => |μ p|) (fun p _ => abs_nonneg _) (Finset.mem_univ _)
  have hμ2 : |μ β.1.2| ≤ ∑ p, |μ p| :=
    Finset.single_le_sum (f := fun p => |μ p|) (fun p _ => abs_nonneg _) (Finset.mem_univ _)
  have hob : ((offBound μ : ℕ) : ℤ) = 2 * ∑ p, |μ p| + 2 * n + 1 := by
    simp only [offBound]; push_cast; ring
  have hid : hyLabel (μ + (K : ℤ) • rho2 n) x z β -
      2 * K * (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)) =
      (μ β.1.1 - μ β.1.2) + (corootEps (qwt x z) β.1.1 - corootEps (qwt x z) β.1.2) +
        (if z β.1.2 < z β.1.1 then 1 else 0) := by
    simp only [hyLabel, hyNu, rho2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  have hd : (0 : ℤ) ≤ (if z β.1.2 < z β.1.1 then 1 else 0) ∧
      (if z β.1.2 < z β.1.1 then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp
  rw [hob]
  generalize (if z β.1.2 < z β.1.1 then (1 : ℤ) else 0) = d at hd ⊢
  rw [abs_le] at e1 e2 hμ1 hμ2 ⊢
  constructor <;> linarith [hd.1, hd.2, e1.1, e1.2, e2.1, e2.2, hμ1.1, hμ1.2, hμ2.1, hμ2.2]

theorem labelCompare_of (hn : 2 ≤ n) {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) {K K0 : ℕ} (hK : K0 ≤ K)
    (hK0 : ∀ K : ℕ, K0 ≤ K → ∀ (x : Perm n) (β β' : PosRoot n) (m m' : ℤ), β ≠ β' →
      |m| ≤ (offBound μ : ℕ) → |m'| ≤ (offBound μ : ℕ) →
      (stepVal x β (2 * K * (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)) + m) <
          stepVal x β' (2 * K * (((β'.1.2 : ℕ) : ℤ) - ((β'.1.1 : ℕ) : ℤ)) + m') ↔
        finKey x β < finKey x β'))
    (x : Perm n) : LabelCompare hn (μ + (K : ℤ) • rho2 n) x := by
  intro z z' β γ hne
  have hμ' : GapGe (μ + (K : ℤ) • rho2 n) (tubeGap n) :=
    hμ.add_antitone (fun p q h => by
      have := rho2_antitone (n := n) h
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left this (by positivity))
  unfold tubeRefl
  rw [affLabel_step hn x β (one_le_hyLabel hμ' x z β),
    affLabel_step hn x γ (one_le_hyLabel hμ' x z' γ), add_lt_add_iff_left]
  obtain ⟨m, hm, hm'⟩ := hyLabel_split μ K x z β
  obtain ⟨m', hmm, hmm'⟩ := hyLabel_split μ K x z' γ
  rw [hm', hmm']
  exact hK0 K hK x β γ m m' hne hm hmm

/-! ## 6. Theorem B -/

theorem antitone_smul_rho2 (K : ℕ) : Antitone ((K : ℤ) • rho2 n) := by
  intro p q h
  have := rho2_antitone (n := n) h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem sum_smul_rho2 (K : ℕ) : ∑ i, ((K : ℤ) • rho2 n) i = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_rho2, mul_zero]

theorem theoremB_ge2 (hn : 2 ≤ n) (μ : Fin n → ℤ) (x u v : Perm n) (hμ : SuffDomReg n μ)
    (hx : tiltLe x u v) (R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ) (hR : HYRules n R)
    (L : List (PosRoot n)) (hL : IsReflOrd L) (t : ℝˣ) :
    Polynomial.aeval ((t : ℝ) ^ 2) (R (hyEmb n μ x u) (hyEmb n μ x v)) =
      (t : ℝ) ^ qdist u v * igSum t L u v := by
  have hg := suffDomReg_gapGe hμ
  obtain ⟨K0, hK0⟩ := exists_K_compare n (offBound μ)
  set μ' := μ + (K0 : ℤ) • rho2 n with hμ'
  have hg' : GapGe μ' (tubeGap n) := hg.add_antitone (antitone_smul_rho2 K0)
  have hsum' : ∑ i, μ' i = 0 := by
    simp only [hμ', Pi.add_apply, Finset.sum_add_distrib, hμ.1, sum_smul_rho2, add_zero]
  -- step 1: change `μ`
  rw [← R_hyEmb_add hn hR (hg) hμ.1 (antitone_smul_rho2 K0) (sum_smul_rho2 K0)]
  -- step 2: Dyer's formula
  have hneg : Function.Injective
      (fun a : OAI.KLInvariance.TitsSpace.PositiveRoot (affMatrix n) (affCox n hn) =>
      (-thF n) (OAI.KLInvariance.TitsSpace.normalizedRoot a)) := by
    intro a b h
    apply thF_generic hn
    simpa using h
  rw [hyRules_aeval_dyer hn hR (-thF n) hneg (isAff_hyEmb hsum' x u) (isAff_hyEmb hsum' x v) t,
    affLen_hyEmb_sub (hg') hx]
  -- step 3: the bijection
  obtain ⟨Lx, hLx, hLk⟩ := exists_reflOrd_key x
  have hcmp : LabelCompare hn μ' x := labelCompare_of hn (hg) le_rfl hK0 x
  rw [dyer_sum_eq_pathSum hn hg' hsum' hx hcmp hLx hLk]
  -- step 4: Lemma 3
  have h3 := lemma3_of_markedInv n (markedInv_holds n)
  rw [pathSum_indep h3 hLx hL, igSum_eq h3 hL, zpow_natCast, Units.val_inv_eq_inv_val]

/-! ## 7. `n = 0, 1` -/

theorem qdist_self (u : Perm n) : qdist u u = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨0, QPath.nil u⟩)

theorem theoremB_lt2 (hn : n < 2) (μ : Fin n → ℤ) (x u v : Perm n) (hμ : SuffDomReg n μ)
    (R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ) (hR : HYRules n R)
    (L : List (PosRoot n)) (t : ℝˣ) :
    Polynomial.aeval ((t : ℝ) ^ 2) (R (hyEmb n μ x u) (hyEmb n μ x v)) =
      (t : ℝ) ^ qdist u v * igSum t L u v := by
  classical
  have hsub : Subsingleton (Fin n) := by
    constructor; intro a b; apply Fin.ext; have := a.isLt; have := b.isLt; omega
  have huv : u = v := Subsingleton.elim u v
  subst huv
  have hemp : IsEmpty (PosRoot n) :=
    ⟨fun β => by have := β.2; have := β.1.2.isLt; have : (β.1.1 : ℕ) < β.1.2 := β.2; omega⟩
  have hLnil : L = [] := by
    cases L with
    | nil => rfl
    | cons β _ => exact (hemp.false β).elim
  rw [hR.2.1 _ (isAff_hyEmb hμ.1 x u), qdist_self, pow_zero, one_mul, map_one]
  unfold igSum
  rw [Finset.sum_eq_single ∅]
  · subst hLnil
    simp [walk_empty, inIntervalGraph]
  · intro S _ hS
    exact absurd (Finset.eq_empty_of_isEmpty S) hS
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 8. The statements -/

theorem theoremB_holds : TheoremBClaim := by
  intro n μ x u v hμ hx R hR L hL t
  by_cases hn : 2 ≤ n
  · exact theoremB_ge2 hn μ x u v hμ hx R hR L hL t
  · exact theoremB_lt2 (by omega) μ x u v hμ R hR L t

theorem theoremBPoints_holds : TheoremBPoints := by
  intro n μ x u v hμ hx R hR K _ _ a ha
  obtain ⟨L, hL, -⟩ := exists_reflOrd_key x
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.2 hq
  set t : ℝˣ := Units.mk0 (Real.sqrt (Fintype.card K)) hs.ne' with ht
  have ht2 : (t : ℝ) ^ 2 = Fintype.card K := by
    rw [ht, Units.val_mk0, Real.sq_sqrt hq.le]
  have h1 := theoremB_holds n μ x u v hμ hx R hR L hL t
  have h2 := (pointCount_holds n K u v a ha).2 L hL t ht2
  rw [ht2, ← h2] at h1
  have h3 := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ)
    ((Fintype.card K : ℤ)) (R (hyEmb n μ x u) (hyEmb n μ x v))
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at h3
  rw [h1] at h3
  exact_mod_cast h3.symm

end TiltedCore
