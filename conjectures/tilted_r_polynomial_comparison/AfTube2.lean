import conjectures.tilted_r_polynomial_comparison.AfTube1

/-!
# Tube elements, part 2: the length of a tube element (He-Yu (2.2))

`affLen` is Shi's inversion count `Σ_{p<q<n} |⌊(f q - f p)/n⌋|`. For `f = T(x, z, ν)` the pair
of window positions `x k, x l` (`k < l`) contributes `|φ(k,l)|`,
`φ(k,l) = ν_l - ν_k - [z l < z k] + [x l < x k]` (`affLen_tubeEl`). Hence
`ℓ(T(x,z,ν)) ≥ ℓ(z) - ℓ(x) + ⟨ν, 2ρ⟩` (`affLen_tubeEl_ge`), with equality when `ν` is strictly
decreasing (He-Yu (2.2), `affLen_tubeEl_anti`).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- `⟨ν, 2ρ⟩ = Σ_{k<l} (ν_k - ν_l)`. -/
def pairSum (ν : Fin n → ℤ) : ℤ := ∑ k, ∑ l, if k < l then ν k - ν l else 0

/-- The term of the pair `k, l` of `T(x, z, ν)`. -/
def phiT (x z : Perm n) (ν : Fin n → ℤ) (k l : Fin n) : ℤ :=
  ν l - ν k - (if z l < z k then 1 else 0) + (if x l < x k then 1 else 0)

/-! ## `affLen` as a sum over pairs of window positions -/

theorem affLen_eq_sum_fin (f : Equiv.Perm ℤ) :
    (affLen n f : ℤ) = ∑ a : Fin n, ∑ b : Fin n,
      if a < b then |(f ((b : ℕ) : ℤ) - f ((a : ℕ) : ℤ)) / (n : ℤ)| else 0 := by
  unfold affLen
  push_cast
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a < b
  · have h' : (a : ℕ) < b := h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ (a : ℕ) < b := h
    simp only [h', h, ↓reduceIte]

theorem sum_lt_symm (G : Fin n → Fin n → ℤ) (hG : ∀ k l, G k l = G l k) :
    2 * ∑ k, ∑ l, (if k < l then G k l else 0) = ∑ k, ∑ l, (if k ≠ l then G k l else 0) := by
  have h1 : ∀ k l, (if k ≠ l then G k l else 0) =
      (if k < l then G k l else 0) + (if l < k then G k l else 0) := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if l < k then G k l else 0)]
  have h2 : ∑ y, ∑ x, (if y < x then G x y else 0) = ∑ y, ∑ x, (if y < x then G y x else 0) := by
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro x _
    rw [hG]
  rw [h2]
  ring

/-- `affLen` summed over the pairs `{x k, x l}`, `k < l`, smaller position first. -/
theorem affLen_eq_sum_relabel (f : Equiv.Perm ℤ) (x : Perm n) :
    (affLen n f : ℤ) = ∑ k : Fin n, ∑ l : Fin n,
      if k < l then |(f ((max (x k) (x l) : ℕ) : ℤ) - f ((min (x k) (x l) : ℕ) : ℤ)) / (n : ℤ)|
      else 0 := by
  set g : Fin n → Fin n → ℤ := fun a b =>
    |(f ((max a b : ℕ) : ℤ) - f ((min a b : ℕ) : ℤ)) / (n : ℤ)| with hg
  have hgs : ∀ a b, g a b = g b a := by
    intro a b; simp only [hg, max_comm, min_comm]
  have e1 : (affLen n f : ℤ) = ∑ a, ∑ b, if a < b then g a b else 0 := by
    rw [affLen_eq_sum_fin]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    by_cases h : a < b
    · have h' : (a : ℕ) ≤ b := h.le
      simp only [h, ↓reduceIte, hg, max_eq_right h', min_eq_left h']
    · simp only [h, ↓reduceIte]
  have e2 : (∑ k : Fin n, ∑ l : Fin n, if k < l then g (x k) (x l) else 0) =
      ∑ k : Fin n, ∑ l : Fin n,
        if k < l then |(f ((max (x k) (x l) : ℕ) : ℤ) - f ((min (x k) (x l) : ℕ) : ℤ)) / (n : ℤ)|
        else 0 := rfl
  rw [← e2, e1]
  have s1 := sum_lt_symm g hgs
  have s2 := sum_lt_symm (fun k l => g (x k) (x l)) (fun k l => hgs _ _)
  have s3 : (∑ k, ∑ l, if k ≠ l then g (x k) (x l) else 0) =
      ∑ a, ∑ b, if a ≠ b then g a b else 0 := by
    rw [← Equiv.sum_comp x (fun a => ∑ b, if a ≠ b then g a b else 0)]
    apply Finset.sum_congr rfl; intro k _
    rw [← Equiv.sum_comp x (fun b => if x k ≠ b then g (x k) b else 0)]
    apply Finset.sum_congr rfl; intro l _
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
  linarith

/-! ## The pair terms of a tube element -/

theorem ediv_small (hn : 0 < n) (p r : ℤ) (h1 : -(n : ℤ) < r) (h2 : r < n) :
    (p * n + r) / (n : ℤ) = p - (if r < 0 then 1 else 0) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [add_comm, Int.add_mul_ediv_right _ _ hn']
  split_ifs with h
  · have e := Int.add_mul_ediv_right r 1 hn'
    rw [Int.ediv_eq_zero_of_lt (by linarith) (by linarith)] at e
    linarith
  · rw [Int.ediv_eq_zero_of_lt (by linarith) h2]; ring

theorem tube_pair_div (x z : Perm n) (ν : Fin n → ℤ) (k l : Fin n) :
    (tubeEl n x z ν ((x l : ℕ) : ℤ) - tubeEl n x z ν ((x k : ℕ) : ℤ)) / (n : ℤ) =
      ν l - ν k - (if z l < z k then 1 else 0) := by
  have hn : 0 < n := by have := k.2; omega
  rw [tubeEl_apply_zero, tubeEl_apply_zero]
  have hzk := (z k).isLt
  have hzl := (z l).isLt
  rw [show ((z l : ℕ) : ℤ) + ν l * n - (((z k : ℕ) : ℤ) + ν k * n) =
    (ν l - ν k) * n + (((z l : ℕ) : ℤ) - ((z k : ℕ) : ℤ)) by ring,
    ediv_small hn _ _ (by omega) (by omega)]
  have : (((z l : ℕ) : ℤ) - ((z k : ℕ) : ℤ) < 0) ↔ z l < z k := by
    rw [Fin.lt_def]; omega
  simp only [this]

/-- The length of any tube element. -/
theorem affLen_tubeEl (x z : Perm n) (ν : Fin n → ℤ) :
    (affLen n (tubeEl n x z ν) : ℤ) = ∑ k, ∑ l, if k < l then |phiT x z ν k l| else 0 := by
  rw [affLen_eq_sum_relabel _ x]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  by_cases hkl : k < l
  · simp only [hkl, ↓reduceIte]
    have hne : z k ≠ z l := fun e => (ne_of_lt hkl) (z.injective e)
    rcases lt_or_gt_of_ne (fun e : x k = x l => (ne_of_lt hkl) (x.injective e)) with hx | hx
    · have hx' : (x k : ℕ) ≤ x l := hx.le
      rw [max_eq_right hx', min_eq_left hx', tube_pair_div]
      unfold phiT
      simp [not_lt_of_gt hx]
    · have hx' : (x l : ℕ) ≤ x k := hx.le
      rw [max_eq_left hx', min_eq_right hx', tube_pair_div]
      unfold phiT
      rw [← abs_neg]
      congr 1
      rcases lt_or_gt_of_ne hne with hz | hz
      · simp [hz, not_lt_of_gt hz, hx]; ring
      · simp [hz, not_lt_of_gt hz, hx]
  · simp only [hkl, ↓reduceIte]

/-! ## `pairSum` -/

theorem pairSum_add (a b : Fin n → ℤ) : pairSum (a + b) = pairSum a + pairSum b := by
  unfold pairSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro l _
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem pairSum_smul (c : ℤ) (a : Fin n → ℤ) : pairSum (c • a) = c * pairSum a := by
  unfold pairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `⟨ν, 2ρ⟩ = Σ_k (n - 1 - 2k) ν_k`. -/
theorem pairSum_eq_weighted (ν : Fin n → ℤ) :
    pairSum ν = ∑ k : Fin n, ((n : ℤ) - 1 - 2 * k.val) * ν k := by
  unfold pairSum
  have e1 : ∀ k l : Fin n, (if k < l then ν k - ν l else 0) =
      (if k < l then ν k else 0) - (if k < l then ν l else 0) := by
    intro k l; split_ifs <;> ring
  simp only [e1, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k l => if k < l then ν l else 0)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.sum_const, add_zero, add_zero]
  have c1 := card_filter_lt_fin k
  have c2 : (((univ.filter fun l : Fin n => l < k).card : ℕ) : ℤ) = k.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [nsmul_eq_mul]
  rw [c1, c2]
  ring

theorem pairSum_single_sub (a b : Fin n) :
    pairSum (Pi.single a (1 : ℤ) - Pi.single b (1 : ℤ)) = 2 * ((b.val : ℤ) - a.val) := by
  rw [pairSum_eq_weighted]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- `⟨cochar c, 2ρ⟩ = 2 |c|` when the last coordinate of `c` is `0`. -/
theorem pairSum_corootEps {c : Fin n → ℤ} (hc : ∀ m : Fin n, m.val + 1 = n → c m = 0) :
    pairSum (corootEps c) = 2 * ∑ m, c m := by
  rw [pairSum_eq_weighted]
  cases n with
  | zero => simp
  | succ K =>
    rw [Fin.sum_univ_succ]
    have h0 : corootEps c 0 = c 0 := corootEps_zero' c (Nat.succ_pos K)
    have hs : ∀ i : Fin K, corootEps c i.succ = c i.succ - c i.castSucc := by
      intro i
      have hp : 0 < (i.succ : Fin (K + 1)).val := Nat.succ_pos _
      unfold corootEps
      rw [dif_pos hp]
      rfl
    simp only [h0, hs, mul_sub, Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ (fun k : Fin (K + 1) => ((↑(K + 1) : ℤ) - 1 - 2 * k.val) * c k)
    have h2 := Fin.sum_univ_castSucc (fun k : Fin (K + 1) => ((↑(K + 1) : ℤ) - 1 - 2 * k.val) * c k)
    have h3 := hc (Fin.last K) (by simp)
    have h4 := Fin.sum_univ_castSucc c
    have h5 : ∑ i : Fin K, ((↑(K + 1) : ℤ) - 1 - 2 * (i.succ : Fin (K + 1)).val) * c i.castSucc =
        ∑ i : Fin K, ((↑(K + 1) : ℤ) - 1 - 2 * (i.castSucc : Fin (K + 1)).val) * c i.castSucc -
          2 * ∑ i : Fin K, c i.castSucc := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [Fin.val_succ, Fin.coe_castSucc]; push_cast; ring
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, sub_zero] at h1 ⊢
    rw [h5]
    rw [h3, mul_zero, add_zero] at h2
    rw [h3, add_zero] at h4
    linarith

/-- `⟨c β^∨, 2ρ⟩ = 2 c (j - i)`. -/
theorem pairSum_eps (β : PosRoot n) (c : ℤ) :
    pairSum (c • corootEps (coroot β)) = 2 * c * ((β.1.2 : ℤ) - (β.1.1 : ℤ)) := by
  rw [pairSum_smul, corootEps_coroot, pairSum_single_sub]
  ring

/-! ## Lengths -/

theorem invCount_eq_sum (w : Perm n) :
    (invCount w : ℤ) = ∑ k, ∑ l, if k < l then (if w l < w k then 1 else 0) else 0 := by
  unfold invCount
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  by_cases h : k < l <;> simp [h]

theorem sum_neg_phiT (x z : Perm n) (ν : Fin n → ℤ) :
    (∑ k, ∑ l, if k < l then -phiT x z ν k l else 0) =
      (invCount z : ℤ) - invCount x + pairSum ν := by
  rw [invCount_eq_sum, invCount_eq_sum, pairSum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro l _
  unfold phiT
  split_ifs <;> ring

/-- The general lower bound `ℓ(T(x,z,ν)) ≥ ℓ(z) - ℓ(x) + ⟨ν, 2ρ⟩`. -/
theorem affLen_tubeEl_ge (x z : Perm n) (ν : Fin n → ℤ) :
    (invCount z : ℤ) - invCount x + pairSum ν ≤ affLen n (tubeEl n x z ν) := by
  rw [affLen_tubeEl, ← sum_neg_phiT]
  apply Finset.sum_le_sum; intro k _
  apply Finset.sum_le_sum; intro l _
  split_ifs
  · exact neg_le_abs _
  · exact le_rfl

theorem affLen_tubeEl_of_nonpos (x z : Perm n) (ν : Fin n → ℤ)
    (h : ∀ k l, k < l → phiT x z ν k l ≤ 0) :
    (affLen n (tubeEl n x z ν) : ℤ) = invCount z - invCount x + pairSum ν := by
  rw [affLen_tubeEl, ← sum_neg_phiT]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  split_ifs with hkl
  · exact abs_of_nonpos (h k l hkl)
  · rfl

/-- He-Yu (2.2), tube form. -/
theorem affLen_tubeEl_anti (x z : Perm n) {ν : Fin n → ℤ} (hν : StrictAnti ν) :
    (affLen n (tubeEl n x z ν) : ℤ) = invCount z - invCount x + pairSum ν := by
  apply affLen_tubeEl_of_nonpos
  intro k l hkl
  have := hν hkl
  unfold phiT
  split_ifs <;> omega

/-- `ℓ(T(x, x, λ)) = ⟨λ, 2ρ⟩` for `λ` weakly decreasing. -/
theorem affLen_tubeEl_self (x : Perm n) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    (affLen n (tubeEl n x x lam) : ℤ) = pairSum lam := by
  rw [affLen_tubeEl_of_nonpos]
  · ring
  · intro k l hkl
    have := hlam hkl.le
    unfold phiT
    split_ifs <;> omega

/-- Adding a weakly decreasing `λ` to strictly decreasing levels adds lengths. -/
theorem affLen_tubeEl_add (x z : Perm n) {ν lam : Fin n → ℤ} (hν : StrictAnti ν)
    (hlam : Antitone lam) :
    affLen n (tubeEl n x z (ν + lam)) = affLen n (tubeEl n x z ν) + affLen n (tubeEl n x x lam) := by
  have hνl : StrictAnti (ν + lam) := fun a b h => add_lt_add_of_lt_of_le (hν h) (hlam h.le)
  have e1 := affLen_tubeEl_anti x z hνl
  have e2 := affLen_tubeEl_anti x z hν
  have e3 := affLen_tubeEl_self x hlam
  rw [pairSum_add] at e1
  have : (affLen n (tubeEl n x z (ν + lam)) : ℤ) =
      affLen n (tubeEl n x z ν) + affLen n (tubeEl n x x lam) := by linarith
  exact_mod_cast this

theorem mul_add_inj {a b r s : ℤ} (hn : 0 < n) (hr : 0 ≤ r) (hr' : r < n) (hs : 0 ≤ s)
    (hs' : s < n) (h : r + a * n = s + b * n) : a = b ∧ r = s := by
  have ha : a = b := by
    by_contra hab
    rcases lt_or_gt_of_ne hab with h1 | h1
    · have : (a + 1) * (n : ℤ) ≤ b * n := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    · have : (b + 1) * (n : ℤ) ≤ a * n := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
  subst ha
  exact ⟨rfl, by linarith⟩

/-- Strictly decreasing tube data are determined by the element. -/
theorem tubeEl_inj {x z x' z' : Perm n} {ν ν' : Fin n → ℤ} (hν : StrictAnti ν)
    (hν' : StrictAnti ν') (h : tubeEl n x z ν = tubeEl n x' z' ν') :
    x = x' ∧ z = z' ∧ ν = ν' := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    refine ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, funext fun k => k.elim0⟩
  set σ : Perm n := x'⁻¹ * x with hσ
  have hxσ : ∀ k, x k = x' (σ k) := by intro k; simp [hσ]
  have key : ∀ k, ν k = ν' (σ k) ∧ z k = z' (σ k) := by
    intro k
    have e := congrArg (fun f => f ((x k : ℕ) : ℤ)) h
    simp only [tubeEl_apply_zero] at e
    rw [hxσ k, tubeEl_apply_zero] at e
    obtain ⟨h1, h2⟩ := mul_add_inj hn (by positivity) (by exact_mod_cast (z k).isLt)
      (by positivity) (by exact_mod_cast (z' (σ k)).isLt) e
    exact ⟨h1, Fin.ext (by exact_mod_cast h2)⟩
  have hrange : Set.range ν = Set.range ν' := by
    ext v
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨σ k, (key k).1.symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨σ⁻¹ k, ?_⟩
      rw [(key _).1]; simp
  have hνν : ν = ν' := (StrictAnti.range_inj_of_wellFoundedGT hν hν').1 hrange
  have hσ1 : ∀ k, σ k = k := by
    intro k
    apply hν'.injective
    rw [← (key k).1, hνν]
  refine ⟨?_, ?_, hνν⟩
  · ext k; rw [hxσ k, hσ1]
  · ext k; rw [(key k).2, hσ1]

/-! ## He-Yu's elements -/

/-- He-Yu (2.2) for `w_{μ,x}(z)`: `ℓ = ℓ(z) - ℓ(x) + ⟨μ, 2ρ⟩ + 2 |wt(x,z)|`. -/
theorem affLen_hyEmb {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (x z : Perm n) :
    (affLen n (hyEmb n μ x z) : ℤ) =
      invCount z - invCount x + pairSum μ + 2 * ∑ m, depthVec x z m := by
  rw [hyEmb_eq_tubeEl, affLen_tubeEl_anti x z (hyNu_strictAnti hμ x z), hyNu_eq, pairSum_add,
    pairSum_corootEps (depthVec_last x z)]
  ring

/-- Lengths add when `μ` is replaced by `μ + λ`, `λ` weakly decreasing. -/
theorem affLen_hyEmb_add {μ lam : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) (hlam : Antitone lam)
    (x z : Perm n) :
    affLen n (hyEmb n (μ + lam) x z) = affLen n (hyEmb n μ x z) + affLen n (tubeEl n x x lam) := by
  rw [hyEmb_add, hyEmb_eq_tubeEl, ← tubeEl_add]
  exact affLen_tubeEl_add x z (hyNu_strictAnti hμ x z) hlam

/-- `ℓ(w(v)) - ℓ(w(u)) = ℓ(u,v)` (`qdist`) when `u ⩽_x v`. -/
theorem affLen_hyEmb_sub {μ : Fin n → ℤ} (hμ : GapGe μ (tubeGap n)) {x u v : Perm n}
    (huv : tiltLe x u v) :
    (affLen n (hyEmb n μ x v) : ℤ) - affLen n (hyEmb n μ x u) = qdist u v := by
  rw [affLen_hyEmb hμ, affLen_hyEmb hμ]
  obtain ⟨L, hL⟩ := exists_isReflOrd n
  rw [qdist_eq (lemma3_of_markedInv n (markedInv_holds n)) hL]
  unfold Lfun
  rw [tiltLe_iff] at huv
  rw [← huv]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

end TiltedCore
