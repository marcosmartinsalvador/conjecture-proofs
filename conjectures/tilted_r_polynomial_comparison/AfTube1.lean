import conjectures.tilted_r_polynomial_comparison.AfGroup
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.Interval
import conjectures.tilted_r_polynomial_comparison.Marked
import conjectures.tilted_r_polynomial_comparison.MarkedInvProof
import conjectures.tilted_r_polynomial_comparison.ReflOrd

/-!
# Tube elements, part 1: definitions and basic facts

`tubeEl n x z ν` is the affine permutation with value `z k + n ν_k` at window position `x k`
(the tube element `T(x, z, ν)`). He-Yu's `w_{μ,x}(z)` is
`tubeEl n x z (μ + corootEps (qwt x z))` (`hyEmb_eq_tubeEl`). The levels `ν` are in
`e`-coordinates; quantum Bruhat graph weights (`qwt`, `depthVec`, `coroot`) are in
simple-coroot coordinates and `corootEps` converts. Everything is 0-indexed.

Bounds: `ℓ(w) ≤ N := ℓ(w_0)` (`invCount_le`) and `|wt(u,v)| ≤ N` (`sum_depthVec_le`, from
`wt(u,v)_m ≤ n - m - 1`). The gap hypothesis of the tube theorems is `GapGe μ (2N + 1)`
(`tubeGap`), implied by He-Yu's `3N + 3` (`suffDomReg_gapGe`).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ## Definitions -/

/-- The tube element `T(x, z, ν)`: `x k + q n ↦ z k + (ν k + q) n` (`tubeEl_apply`). -/
def tubeEl (n : ℕ) (x z : Perm n) (ν : Fin n → ℤ) : Equiv.Perm ℤ :=
  liftPerm n z * liftTrans n ν * (liftPerm n x)⁻¹

/-- The levels of He-Yu's `w_{μ,x}(z)`: `ν = μ + wt(x, z)` in `e`-coordinates. -/
noncomputable def hyNu (μ : Fin n → ℤ) (x z : Perm n) : Fin n → ℤ := μ + corootEps (qwt x z)

/-- All simple gaps of `μ` are at least `g`: `g ≤ μ_k - μ_{k+1}`. -/
def GapGe (μ : Fin n → ℤ) (g : ℤ) : Prop :=
  ∀ (k : Fin n) (h : k.val + 1 < n), g ≤ μ k - μ ⟨k.val + 1, h⟩

/-- The gap that the tube theorems need: `2N + 1`, `N = ℓ(w_0)`. -/
def tubeGap (n : ℕ) : ℤ := 2 * (invCount (Fin.revPerm : Perm n) : ℤ) + 1

/-! ## Evaluation, periodicity, `IsAff` -/

theorem liftPerm_apply (z : Perm n) (k : Fin n) (q : ℤ) :
    liftPerm n z (((k : ℕ) : ℤ) + q * n) = ((z k : ℕ) : ℤ) + q * n := by
  have hn : n ≠ 0 := by have := k.2; omega
  have : NeZero n := ⟨hn⟩
  have e : Int.divModEquiv n (((k : ℕ) : ℤ) + q * n) = (q, k) := by
    rw [Equiv.apply_eq_iff_eq_symm_apply, Int.divModEquiv_symm_apply]; ring
  unfold liftPerm
  rw [dif_neg hn]
  simp only [Equiv.trans_apply, e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Int.divModEquiv_symm_apply]
  ring

theorem liftTrans_apply (ν : Fin n → ℤ) (k : Fin n) (q : ℤ) :
    liftTrans n ν (((k : ℕ) : ℤ) + q * n) = ((k : ℕ) : ℤ) + (q + ν k) * n := by
  have hn : n ≠ 0 := by have := k.2; omega
  have : NeZero n := ⟨hn⟩
  have e : Int.divModEquiv n (((k : ℕ) : ℤ) + q * n) = (q, k) := by
    rw [Equiv.apply_eq_iff_eq_symm_apply, Int.divModEquiv_symm_apply]; ring
  unfold liftTrans
  rw [dif_neg hn]
  simp only [Equiv.trans_apply, e, Equiv.coe_fn_mk, Int.divModEquiv_symm_apply]
  ring

theorem exists_window_decomp (hn : 0 < n) (p : ℤ) : ∃ q : ℤ, ∃ r : Fin n, p = (r : ℤ) + q * n :=
  ⟨p / n, affRes n hn p, by linarith [affRes_decomp n hn p]⟩

/-- He-Yu's lifts are AfGroup's lifts. -/
theorem liftPerm_eq_affOfPerm (z : Perm n) : liftPerm n z = affOfPerm n z := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [liftPerm, affOfPerm]
  ext p
  obtain ⟨q, r, rfl⟩ := exists_window_decomp hn p
  rw [liftPerm_apply, affOfPerm_apply hn]
  unfold affOfPermFun
  rw [show ((r : ℕ) : ℤ) + q * n = q * n + ((r : ℕ) : ℤ) by ring, affOfPermFun_div n hn,
    affOfPermFun_res n hn]
  ring

theorem liftTrans_eq_affTrans (ν : Fin n → ℤ) : liftTrans n ν = affTrans n ν := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [liftTrans, affTrans]
  ext p
  obtain ⟨q, r, rfl⟩ := exists_window_decomp hn p
  rw [liftTrans_apply, affTrans_apply hn, affRes_add_mul, affRes_fin]
  ring

theorem liftTrans_add (a b : Fin n → ℤ) : liftTrans n (a + b) = liftTrans n a * liftTrans n b := by
  simp only [liftTrans_eq_affTrans, affTrans_add]

/-- `T(x, z, ν)(x k + q n) = z k + (ν k + q) n`. -/
theorem tubeEl_apply (x z : Perm n) (ν : Fin n → ℤ) (k : Fin n) (q : ℤ) :
    tubeEl n x z ν (((x k : ℕ) : ℤ) + q * n) = ((z k : ℕ) : ℤ) + (ν k + q) * n := by
  have h1 : (liftPerm n x)⁻¹ (((x k : ℕ) : ℤ) + q * n) = ((k : ℕ) : ℤ) + q * n := by
    rw [Equiv.Perm.inv_eq_iff_eq, liftPerm_apply]
  simp only [tubeEl, Equiv.Perm.mul_apply, h1, liftTrans_apply, liftPerm_apply]
  ring

theorem tubeEl_apply_zero (x z : Perm n) (ν : Fin n → ℤ) (k : Fin n) :
    tubeEl n x z ν ((x k : ℕ) : ℤ) = ((z k : ℕ) : ℤ) + ν k * n := by
  have := tubeEl_apply x z ν k 0
  simpa using this

theorem isPer_tubeEl (x z : Perm n) (ν : Fin n → ℤ) : IsPer n (tubeEl n x z ν) := by
  rw [tubeEl, liftPerm_eq_affOfPerm, liftPerm_eq_affOfPerm, liftTrans_eq_affTrans]
  exact ((isPer_affOfPerm n z).mul (isPer_affTrans n ν)).mul (isPer_affOfPerm n x).inv

theorem isAff_tubeEl (x z : Perm n) {ν : Fin n → ℤ} (hν : ∑ k, ν k = 0) :
    IsAff n (tubeEl n x z ν) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : tubeEl 0 x z ν = 1 := by simp [tubeEl, liftPerm, liftTrans]
    rw [this]; exact isAff_one 0
  rw [tubeEl, liftPerm_eq_affOfPerm, liftPerm_eq_affOfPerm, liftTrans_eq_affTrans]
  exact ((isAff_affOfPerm n z).mul ((isAff_affTrans_iff hn ν).2 hν)).mul
    (isAff_affOfPerm n x).inv

/-- He-Yu's `w_{μ,x}(z)` is the tube element with levels `μ + wt(x,z)`. -/
theorem hyEmb_eq_tubeEl (μ : Fin n → ℤ) (x z : Perm n) :
    hyEmb n μ x z = tubeEl n x z (hyNu μ x z) := by
  unfold hyEmb tubeEl hyT hyNu
  rw [neg_neg]

/-- Relabelling the tube data by `σ` does not change the element. -/
theorem tubeEl_relabel (x z σ : Perm n) (ν : Fin n → ℤ) :
    tubeEl n (x * σ) (z * σ) (fun k => ν (σ k)) = tubeEl n x z ν := by
  simp only [tubeEl, liftPerm_eq_affOfPerm, liftTrans_eq_affTrans, affOfPerm_mul, mul_inv_rev]
  have h := affOfPerm_conj_affTrans n σ (fun k => ν (σ k))
  have e : (fun r => (fun k => ν (σ k)) (σ⁻¹ r)) = ν := by
    funext r; simp
  rw [e] at h
  rw [← h]
  simp only [mul_assoc]

/-- Adding levels is right multiplication by `T(x, x, λ)`. -/
theorem tubeEl_add (x z : Perm n) (ν lam : Fin n → ℤ) :
    tubeEl n x z (ν + lam) = tubeEl n x z ν * tubeEl n x x lam := by
  simp only [tubeEl, liftTrans_add, mul_assoc, inv_mul_cancel_left]

/-- `w_{μ+λ,x}(z) = w_{μ,x}(z) · T(x, x, λ)` for every `z`. -/
theorem hyEmb_add (μ lam : Fin n → ℤ) (x z : Perm n) :
    hyEmb n (μ + lam) x z = hyEmb n μ x z * tubeEl n x x lam := by
  rw [hyEmb_eq_tubeEl, hyEmb_eq_tubeEl, ← tubeEl_add]
  congr 1
  unfold hyNu
  abel

/-! ## `corootEps` -/

theorem corootEps_add (a b : Fin n → ℤ) : corootEps (a + b) = corootEps a + corootEps b := by
  funext p
  simp only [corootEps, Pi.add_apply]
  split_ifs <;> ring

theorem corootEps_smul (c : ℤ) (a : Fin n → ℤ) : corootEps (c • a) = c • corootEps a := by
  funext p
  simp only [corootEps, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem corootEps_zero' (c : Fin n → ℤ) (h : 0 < n) : corootEps c ⟨0, h⟩ = c ⟨0, h⟩ := by
  unfold corootEps; simp

theorem corootEps_succ (c : Fin n → ℤ) (m : ℕ) (hm : m + 1 < n) :
    corootEps c ⟨m + 1, hm⟩ = c ⟨m + 1, hm⟩ - c ⟨m, by omega⟩ := by
  unfold corootEps
  rw [dif_pos (Nat.succ_pos m)]
  rfl

theorem corootEps_injective : Function.Injective (corootEps : (Fin n → ℤ) → Fin n → ℤ) := by
  intro a b h
  have key : ∀ m (hm : m < n), a ⟨m, hm⟩ = b ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have := congrFun h ⟨0, hm⟩
      rwa [corootEps_zero', corootEps_zero'] at this
    | succ m ih =>
      intro hm
      have := congrFun h ⟨m + 1, hm⟩
      rw [corootEps_succ, corootEps_succ, ih (by omega)] at this
      linarith
  funext p
  exact key p.1 p.2

/-- `β^∨` in `e`-coordinates is `e_i - e_j`. -/
theorem corootEps_coroot (β : PosRoot n) :
    corootEps (coroot β) = Pi.single β.1.1 (1 : ℤ) - Pi.single β.1.2 (1 : ℤ) := by
  funext p
  have hij : β.1.1.val < β.1.2.val := β.2
  simp only [corootEps, coroot, Pi.sub_apply, Pi.single_apply, Fin.le_def, Fin.lt_def,
    Fin.ext_iff]
  split_ifs <;> omega

/-- The sum of the `e`-coordinates telescopes to the last coordinate. -/
theorem sum_corootEps {c : Fin n → ℤ} (hc : ∀ m : Fin n, m.val + 1 = n → c m = 0) :
    ∑ p, corootEps c p = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ]
    have h0 : corootEps c 0 = c 0 := corootEps_zero' c (Nat.succ_pos k)
    have hs : ∀ i : Fin k, corootEps c i.succ = c i.succ - c i.castSucc := by
      intro i
      have hp : 0 < (i.succ : Fin (k + 1)).val := Nat.succ_pos _
      unfold corootEps
      rw [dif_pos hp]
      rfl
    simp only [h0, hs, Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ c
    have h2 := Fin.sum_univ_castSucc c
    have h3 := hc (Fin.last k) (by simp)
    linarith

/-- `⟨cochar c, α_k⟩ = 2 c_k - c_{k+1} - c_{k-1}` (`c_{-1} = 0`). -/
theorem corootEps_gap (c : Fin n → ℤ) (k : Fin n) (h : k.val + 1 < n) :
    corootEps c k - corootEps c ⟨k.val + 1, h⟩ =
      2 * c k - c ⟨k.val + 1, h⟩ - (if h0 : 0 < k.val then c ⟨k.val - 1, by omega⟩ else 0) := by
  rw [corootEps_succ]
  show c k - (if h0 : 0 < k.val then c ⟨k.val - 1, by omega⟩ else 0) - _ = _
  ring

theorem coroot_last (β : PosRoot n) (m : Fin n) (hm : m.val + 1 = n) : coroot β m = 0 := by
  have := β.1.2.isLt
  simp only [coroot, Fin.lt_def]
  split_ifs with h
  · omega
  · rfl

theorem coroot_nonneg (β : PosRoot n) : 0 ≤ coroot β := by
  intro m
  simp only [coroot, Pi.zero_apply]
  split_ifs <;> norm_num

theorem coroot_fst (β : PosRoot n) : coroot β β.1.1 = 1 := by
  simp [coroot, β.2]

/-! ## The weight `qwt` is `depthVec` -/

theorem exists_isReflOrd (n : ℕ) : ∃ L : List (PosRoot n), IsReflOrd L := by
  by_cases hn : 2 ≤ n
  · obtain ⟨L₁, h⟩ := exists_ordLast (n := n) ⟨0, by omega⟩ (by simp only; omega)
    exact ⟨_, h⟩
  · refine ⟨[], List.nodup_nil, fun β => ?_, fun i j k hij hjk => ?_⟩
    · exfalso
      have h1 : β.1.1.val < β.1.2.val := β.2
      have h2 := β.1.2.isLt
      omega
    · exfalso
      have h1 : i.val < j.val := hij
      have h2 : j.val < k.val := hjk
      have h3 := k.isLt
      omega

/-- He-Yu's `wt(x, z)` (`qwt`, a chosen shortest path) is GGG's depth vector. -/
theorem qwt_eq_depthVec (x z : Perm n) : qwt x z = depthVec x z := by
  have h3 := lemma3_of_markedInv n (markedInv_holds n)
  obtain ⟨L, hL⟩ := exists_isReflOrd n
  obtain ⟨S, hS, hc⟩ := exists_minWalk h3 hL x z
  have hq : QPath x z S.card (depthVec x z) := qpath_of_card hL hS hc
  have hmem : S.card ∈ {m | ∃ lam, QPath x z m lam} := ⟨_, hq⟩
  have hex : ∃ lam, QPath x z (qdist x z) lam := Nat.sInf_mem ⟨_, hmem⟩
  unfold qwt
  rw [dif_pos hex]
  obtain ⟨hlen, hge⟩ := QPath_len hex.choose_spec
  have hd := qdist_eq h3 hL x z
  unfold Lfun at hd
  have hsum : ∑ i, depthVec x z i = ∑ i, hex.choose i := by linarith
  have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hge i)).1 hsum
  funext i
  exact (this i (Finset.mem_univ i)).symm

theorem tiltLe_iff (x u v : Perm n) :
    tiltLe x u v ↔ depthVec x u + depthVec u v = depthVec x v := by
  unfold tiltLe
  rw [qwt_eq_depthVec, qwt_eq_depthVec, qwt_eq_depthVec]

theorem hyNu_eq (μ : Fin n → ℤ) (x z : Perm n) : hyNu μ x z = μ + corootEps (depthVec x z) := by
  unfold hyNu
  rw [qwt_eq_depthVec]

/-- `w_{μ,x}(z)` is an affine permutation when `Σ μ = 0`. -/
theorem isAff_hyEmb {μ : Fin n → ℤ} (hμ : ∑ i, μ i = 0) (x z : Perm n) :
    IsAff n (hyEmb n μ x z) := by
  rw [hyEmb_eq_tubeEl]
  apply isAff_tubeEl
  rw [hyNu_eq]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hμ, zero_add]
  exact sum_corootEps (depthVec_last x z)

/-! ## Bounds -/

theorem card_filter_lt_fin (m : Fin n) :
    (((univ.filter fun l : Fin n => m < l).card : ℕ) : ℤ) = n - (m.val + 1) := by
  rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have := m.isLt
  omega

/-- `wt(u,v)_m ≤ n - (m + 1)`: the prefix sets have `m + 1` elements. -/
theorem depthVec_le_sub (u v : Perm n) (m : Fin n) : depthVec u v m ≤ (n : ℤ) - (m.val + 1) := by
  obtain ⟨r, hr, he⟩ := exists_eq_depth (pre u (m.val + 1)) (pre v (m.val + 1))
  show depth (pre u (m.val + 1)) (pre v (m.val + 1)) ≤ _
  rw [he]
  have hA : (pre u (m.val + 1)).card = m.val + 1 := by
    rw [card_pre]; have := m.isLt; omega
  have hB : (pre v (m.val + 1)).card = m.val + 1 := by
    rw [card_pre]; have := m.isLt; omega
  unfold cnt
  have e1 := Finset.card_filter_add_card_filter_not
    (s := pre u (m.val + 1)) (p := fun x : Fin n => x.val < r)
  have e2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (p := fun x : Fin n => x.val < r)
  have i1 : ((pre v (m.val + 1)).filter fun x : Fin n => x.val < r).card ≤
      ((univ : Finset (Fin n)).filter fun x : Fin n => x.val < r).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have i2 : ((pre u (m.val + 1)).filter fun x : Fin n => ¬ x.val < r).card ≤
      ((univ : Finset (Fin n)).filter fun x : Fin n => ¬ x.val < r).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at e2
  omega

theorem invCount_le (w : Perm n) : invCount w ≤ invCount (Fin.revPerm : Perm n) := by
  unfold invCount
  apply Finset.card_le_card
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
  rintro ⟨h1, -⟩
  exact ⟨h1, Fin.rev_lt_rev.2 h1⟩

theorem invCount_revPerm_eq : (invCount (Fin.revPerm : Perm n) : ℤ) = ∑ m : Fin n, ((n : ℤ) - (m.val + 1)) := by
  have e : invCount (Fin.revPerm : Perm n) =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    unfold invCount
    congr 1
    apply Finset.filter_congr
    intro p _
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
    exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  rw [e, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  rw [← card_filter_lt_fin m, Finset.card_filter]
  push_cast
  rfl

/-- `|wt(u,v)| ≤ N`. -/
theorem sum_depthVec_le (u v : Perm n) :
    ∑ m, depthVec u v m ≤ (invCount (Fin.revPerm : Perm n) : ℤ) := by
  rw [invCount_revPerm_eq]
  exact Finset.sum_le_sum fun m _ => depthVec_le_sub u v m

/-! ## Gaps -/

/-- He-Yu's bound implies the tube bound. -/
theorem suffDomReg_gapGe {μ : Fin n → ℤ} (hμ : SuffDomReg n μ) : GapGe μ (tubeGap n) := by
  intro k h
  have := hμ.2 k ⟨k.val + 1, h⟩ (by simp [Fin.lt_def])
  unfold tubeGap
  have h0 : (0 : ℤ) ≤ invCount (Fin.revPerm : Perm n) := by positivity
  linarith

theorem GapGe.mono {μ : Fin n → ℤ} {g g' : ℤ} (h : GapGe μ g) (hg : g' ≤ g) : GapGe μ g' :=
  fun k hk => le_trans hg (h k hk)

theorem le_sum_two {c : Fin n → ℤ} (hc : 0 ≤ c) {a b : Fin n} (hab : a ≠ b) :
    c a + c b ≤ ∑ m, c m := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hc i)

theorem le_sum_one {c : Fin n → ℤ} (hc : 0 ≤ c) (a : Fin n) : c a ≤ ∑ m, c m :=
  Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ a)

/-- Gaps of `μ + cochar c`, `c ≥ 0`: at least the gap of `μ` minus `Σ c`. -/
theorem gap_add_corootEps_ge {μ c : Fin n → ℤ} (hc : 0 ≤ c) (k : Fin n) (h : k.val + 1 < n) :
    μ k - μ ⟨k.val + 1, h⟩ - ∑ m, c m ≤
      (μ + corootEps c) k - (μ + corootEps c) ⟨k.val + 1, h⟩ := by
  have e := corootEps_gap c k h
  simp only [Pi.add_apply]
  have hk : 0 ≤ c k := hc k
  have hne : k ≠ ⟨k.val + 1, h⟩ := by intro e'; have := congrArg Fin.val e'; simp at this
  split_ifs at e with h0
  · have hne2 : (⟨k.val - 1, by omega⟩ : Fin n) ≠ ⟨k.val + 1, h⟩ := by
      intro e'; have := congrArg Fin.val e'; simp at this
    have := le_sum_two hc hne2
    linarith
  · have := le_sum_one hc ⟨k.val + 1, h⟩
    linarith

theorem gapGe_add_corootEps {μ c : Fin n → ℤ} {g : ℤ} (hμ : GapGe μ g) (hc : 0 ≤ c) :
    GapGe (μ + corootEps c) (g - ∑ m, c m) := by
  intro k h
  have := gap_add_corootEps_ge (μ := μ) hc k h
  have := hμ k h
  linarith

theorem strictAnti_of_gapGe {ν : Fin n → ℤ} (h : GapGe ν 1) : StrictAnti ν := by
  have key : ∀ (d : ℕ) (a : Fin n) (hb : a.val + d + 1 < n), ν ⟨a.val + d + 1, hb⟩ < ν a := by
    intro d
    induction d with
    | zero =>
      intro a hb
      have := h a hb
      have e : (⟨a.val + 0 + 1, hb⟩ : Fin n) = ⟨a.val + 1, hb⟩ := rfl
      rw [e]; linarith
    | succ d ih =>
      intro a hb
      have h1 := ih a (by omega)
      have h2 := h ⟨a.val + d + 1, by omega⟩ (by simp only; omega)
      have e : (⟨a.val + (d + 1) + 1, hb⟩ : Fin n) = ⟨(⟨a.val + d + 1, by omega⟩ : Fin n).val + 1,
          by simp only; omega⟩ := Fin.ext (by simp only; omega)
      rw [e]; linarith
  intro a b hab
  have hab' : a.val < b.val := hab
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by omega⟩
  have e : b = ⟨a.val + d + 1, by omega⟩ := Fin.ext hd
  rw [e]
  exact key d a _

/-- The levels of `w_{μ,x}(z)` are strictly decreasing under the tube bound. -/
theorem hyNu_strictAnti {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (x z : Perm n) :
    StrictAnti (hyNu μ x z) := by
  rw [hyNu_eq]
  apply strictAnti_of_gapGe
  apply (gapGe_add_corootEps hμ (depthVec_nonneg x z)).mono
  have := sum_depthVec_le x z
  unfold tubeGap
  have h0 : (0 : ℤ) ≤ invCount (Fin.revPerm : Perm n) := by positivity
  linarith

end TiltedCore
