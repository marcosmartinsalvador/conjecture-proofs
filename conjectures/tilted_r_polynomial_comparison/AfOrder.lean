import conjectures.tilted_r_polynomial_comparison.AfRoot2

/-!
# Theorem B: the ratio order and the large-`K` comparison (PLAN_D section 4)

* `thF n`: the functional with value `θ^p` on the simple root `α_p` (`θ` a Liouville number,
  hence transcendental); `thF_generic`: it is injective on all normalised positive roots of the
  affine group (the hypothesis of Dyer's formula), PLAN_D O6.
* `finGn x β` (`= n · G_x(β)`) and `finKey x β = finGn x β / ht β`, the finite key of a label;
  `finGn_cross_ne` (PLAN_D O3: distinct roots have distinct keys) and `exists_reflOrd_key`
  (PLAN_D O7: sorting the positive roots by `finKey x` gives a reflection ordering).
* `affLabel_step`: the label of the reflection `t_{x i, x j + M n}` (`M ≥ 1`) is
  `C/n + stepVal x β M`; `exists_K_compare` (PLAN_D O4): for `M = 2K ht(β) + m` with `|m|`
  bounded and `K` large, the order of the labels of two different roots is the order of their
  finite keys.
-/

open Finset

namespace TiltedCore

open OAI.KLInvariance OAI.KLInvariance.TitsSpace

variable {n : ℕ}

/-! ## A transcendental number -/

/-- a transcendental real number (Liouville's constant) -/
noncomputable def thθ : ℝ := liouvilleNumber 2

theorem thθ_transc : Transcendental ℤ thθ := transcendental_liouvilleNumber le_rfl

/-- an integer combination of `θ^0, …, θ^(n-1)` vanishes only if all coefficients vanish -/
theorem int_coeff_eq_zero (a : Fin n → ℤ)
    (h : ∑ p : Fin n, (a p : ℝ) * thθ ^ (p : ℕ) = 0) (p : Fin n) : a p = 0 := by
  classical
  set P : Polynomial ℤ := ∑ q : Fin n, Polynomial.C (a q) * Polynomial.X ^ (q : ℕ) with hPdef
  have hP : Polynomial.aeval thθ P = 0 := by
    rw [hPdef, map_sum]
    simpa using h
  have h0 : P = 0 := (transcendental_iff.1 thθ_transc) P hP
  have hc : P.coeff p = a p := by
    rw [hPdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rw [if_neg]
      intro h'
      exact hq (Fin.ext h'.symm)
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [← hc, h0, Polynomial.coeff_zero]

/-! ## The functional -/

/-- the values `θ^p` on the simple roots -/
noncomputable def thc (n : ℕ) : Fin n → ℝ := fun p => thθ ^ (p : ℕ)

/-- the numerator functional: `α_p ↦ θ^p` -/
noncomputable def thF (n : ℕ) : Module.Dual ℝ (Fin n → ℝ) := coeffFunctional n (thc n)

/-- its value on `δ = Σ α_p` -/
noncomputable def thC (n : ℕ) : ℝ := ∑ p : Fin n, thc n p

/-- the integer coordinates of `intervalRoot` -/
def irZ (n : ℕ) (a b : ℤ) (p : Fin n) : ℤ :=
  (b - (p : ℕ) - 1) / (n : ℤ) - (a - (p : ℕ) - 1) / (n : ℤ)

theorem intervalRoot_eq_irZ (a b : ℤ) (p : Fin n) :
    intervalRoot n a b p = (irZ n a b p : ℝ) := rfl

theorem thF_intervalRoot (a b : ℤ) :
    thF n (intervalRoot n a b) = ∑ p : Fin n, (irZ n a b p : ℝ) * thθ ^ (p : ℕ) := by
  rw [thF, coeffFunctional_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [intervalRoot_eq_irZ, thc, mul_comm]

/-- **PLAN_D O6**: `thF` is injective on the normalised positive roots of the affine group -/
theorem thF_generic (hn : 2 ≤ n) :
    Function.Injective
      (fun a : PositiveRoot (affMatrix n) (affCox n hn) => thF n (normalizedRoot a)) := by
  apply injective_of_interval hn
  intro a b a' b' hab _ hab' _ heq
  have d1 : ((b - a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show b - a ≠ 0 by omega)
  have d2 : ((b' - a' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show b' - a' ≠ 0 by omega)
  rw [div_eq_div_iff d1 d2, thF_intervalRoot, thF_intervalRoot, Finset.sum_mul, Finset.sum_mul,
    ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
  have hz := int_coeff_eq_zero
    (fun p => (b' - a') * irZ n a b p - (b - a) * irZ n a' b' p) (by
      rw [← heq]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring)
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, intervalRoot_eq_irZ]
  have h1 := hz p
  have h2 : (b' - a') * irZ n a b p = (b - a) * irZ n a' b' p := by linarith
  exact_mod_cast h2

/-! ## Coordinates of short interval roots -/

theorem ediv_small_sub (a : ℤ) (p : ℕ) (ha0 : 0 ≤ a) (ha : a < n) (hp : p < n) :
    (a - (p : ℤ) - 1) / (n : ℤ) = if (p : ℤ) < a then 0 else -1 := by
  split_ifs with h
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  · exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)

theorem irZ_small {a b : ℤ} (ha0 : 0 ≤ a) (ha : a < n) (hb0 : 0 ≤ b) (hb : b < n) (p : Fin n) :
    irZ n a b p =
      (if (((p : ℕ) : ℤ)) < b then 1 else 0) - (if (((p : ℕ) : ℤ)) < a then 1 else 0) := by
  rw [irZ, ediv_small_sub a p ha0 ha p.isLt, ediv_small_sub b p hb0 hb p.isLt]
  split_ifs <;> ring

/-! ## The finite keys -/

/-- `n · G_x(β)` for `β = (i, j)`: `n · f(ρ(x i, x j)) - (x j - x i) · C` -/
noncomputable def finGn (x : Perm n) (β : PosRoot n) : ℝ :=
  n * thF n (intervalRoot n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) : ℤ)) -
    (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ)) * thC n

/-- the height `j - i` of `β = e_i - e_j` -/
def htR (β : PosRoot n) : ℝ := ((β.1.2 : ℕ) : ℝ) - ((β.1.1 : ℕ) : ℝ)

theorem htR_pos (β : PosRoot n) : 0 < htR β := by
  have h : (β.1.1 : ℕ) < (β.1.2 : ℕ) := β.2
  unfold htR
  have : ((β.1.1 : ℕ) : ℝ) < ((β.1.2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- the finite key `G_x(β) / ht(β)` (up to the factor `n`) -/
noncomputable def finKey (x : Perm n) (β : PosRoot n) : ℝ := finGn x β / htR β

theorem finGn_eq (x : Perm n) (β : PosRoot n) :
    finGn x β = ∑ p : Fin n,
      ((n * irZ n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) : ℤ) p -
        (((x β.1.2 : ℕ) : ℤ) - ((x β.1.1 : ℕ) : ℤ)) : ℤ) : ℝ) * thθ ^ (p : ℕ) := by
  rw [finGn, thF_intervalRoot, thC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [thc]
  push_cast; ring

theorem ind_range (a b p : ℤ) :
    (if p < b then (1 : ℤ) else 0) - (if p < a then 1 else 0) = -1 ∨
      (if p < b then (1 : ℤ) else 0) - (if p < a then 1 else 0) = 0 ∨
      (if p < b then (1 : ℤ) else 0) - (if p < a then 1 else 0) = 1 := by
  split_ifs <;> simp

theorem ind_pos (a b p : ℤ) :
    (if p < b then (1 : ℤ) else 0) - (if p < a then 1 else 0) = 1 ↔ (a ≤ p ∧ p < b) := by
  split_ifs <;> omega

theorem ind_neg (a b p : ℤ) :
    (if p < b then (1 : ℤ) else 0) - (if p < a then 1 else 0) = -1 ↔ (b ≤ p ∧ p < a) := by
  split_ifs <;> omega

theorem sign_eq_of_mul {u v k k' : ℤ} (hu : u = -1 ∨ u = 0 ∨ u = 1) (hv : v = -1 ∨ v = 0 ∨ v = 1)
    (hk : 0 < k) (hk' : 0 < k') (h : k' * u = k * v) : u = v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [mul_one, mul_zero, mul_neg] at h <;> omega

/-- the arithmetic behind PLAN_D O3: equal coefficient vectors force equal intervals -/
theorem coeffs_eq {a b a' b' k k' : ℤ} (ha0 : 0 ≤ a) (ha : a < n) (hb0 : 0 ≤ b) (hb : b < n)
    (ha0' : 0 ≤ a') (ha' : a' < n) (hb0' : 0 ≤ b') (hb' : b' < n) (hk : 0 < k) (hk' : 0 < k')
    (hab : a ≠ b) (hab' : a' ≠ b')
    (hcoef : ∀ p : Fin n, k' * (n * irZ n a b p - (b - a)) = k * (n * irZ n a' b' p - (b' - a'))) :
    a = a' ∧ b = b' := by
  have hpos : 0 < n := by omega
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hp0 := hcoef ⟨n - 1, by omega⟩
  rw [irZ_small ha0 ha hb0 hb, irZ_small ha0' ha' hb0' hb'] at hp0
  have e : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
  simp only [e] at hp0
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hp0
  have hI : ∀ p : ℤ, 0 ≤ p → p < n →
      (if p < b then (1 : ℤ) else 0) - (if p < a then 1 else 0) =
        (if p < b' then (1 : ℤ) else 0) - (if p < a' then 1 else 0) := by
    intro p hp0' hpn
    have h1 := hcoef ⟨p.toNat, by omega⟩
    have h2 : (n : ℤ) * (k' * irZ n a b ⟨p.toNat, by omega⟩ - k * irZ n a' b' ⟨p.toNat, by omega⟩) = 0 := by
      linear_combination h1 - hp0
    have h3 : k' * irZ n a b ⟨p.toNat, by omega⟩ = k * irZ n a' b' ⟨p.toNat, by omega⟩ := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact absurd h4 hn0
      · linarith
    rw [irZ_small ha0 ha hb0 hb, irZ_small ha0' ha' hb0' hb'] at h3
    have e2 : ((((⟨p.toNat, by omega⟩ : Fin n) : ℕ) : ℤ)) = p := by
      simp only; omega
    rw [e2] at h3
    exact sign_eq_of_mul (ind_range a b p) (ind_range a' b' p) hk hk' h3
  have hP : ∀ p : ℤ, 0 ≤ p → p < n → ((a ≤ p ∧ p < b) ↔ (a' ≤ p ∧ p < b')) := by
    intro p h1 h2; rw [← ind_pos, ← ind_pos, hI p h1 h2]
  have hN : ∀ p : ℤ, 0 ≤ p → p < n → ((b ≤ p ∧ p < a) ↔ (b' ≤ p ∧ p < a')) := by
    intro p h1 h2; rw [← ind_neg, ← ind_neg, hI p h1 h2]
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hab' with h' | h'
  · have q1 := hP a (by omega) (by omega)
    have q2 := hP a' (by omega) (by omega)
    have q3 := hP (b - 1) (by omega) (by omega)
    have q4 := hP (b' - 1) (by omega) (by omega)
    omega
  · have q1 := hP a (by omega) (by omega)
    omega
  · have q1 := hN b (by omega) (by omega)
    omega
  · have q1 := hN b (by omega) (by omega)
    have q2 := hN b' (by omega) (by omega)
    have q3 := hN (a - 1) (by omega) (by omega)
    have q4 := hN (a' - 1) (by omega) (by omega)
    omega

theorem finGn_cross_sum (x : Perm n) (β β' : PosRoot n) :
    finGn x β * htR β' - finGn x β' * htR β = ∑ p : Fin n,
      (((((β'.1.2 : ℕ) : ℤ) - ((β'.1.1 : ℕ) : ℤ)) *
          (n * irZ n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) : ℤ) p -
            (((x β.1.2 : ℕ) : ℤ) - ((x β.1.1 : ℕ) : ℤ))) -
        (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)) *
          (n * irZ n ((x β'.1.1 : ℕ) : ℤ) ((x β'.1.2 : ℕ) : ℤ) p -
            (((x β'.1.2 : ℕ) : ℤ) - ((x β'.1.1 : ℕ) : ℤ))) : ℤ) : ℝ) * thθ ^ (p : ℕ) := by
  rw [finGn_eq, finGn_eq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [htR]
  push_cast; ring

/-- **PLAN_D O3**: different roots have different finite keys -/
theorem finGn_cross_ne (x : Perm n) {β β' : PosRoot n} (h : β ≠ β') :
    finGn x β * htR β' ≠ finGn x β' * htR β := by
  intro heq
  rw [← sub_eq_zero, finGn_cross_sum] at heq
  have hcoef := fun p => int_coeff_eq_zero _ heq p
  have hA : ∀ y : Fin n, 0 ≤ ((y : ℕ) : ℤ) ∧ ((y : ℕ) : ℤ) < n := fun y =>
    ⟨by positivity, by exact_mod_cast y.isLt⟩
  have hk : (0 : ℤ) < ((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ) := by
    have : (β.1.1 : ℕ) < (β.1.2 : ℕ) := β.2
    omega
  have hk' : (0 : ℤ) < ((β'.1.2 : ℕ) : ℤ) - ((β'.1.1 : ℕ) : ℤ) := by
    have : (β'.1.1 : ℕ) < (β'.1.2 : ℕ) := β'.2
    omega
  have hab : ((x β.1.1 : ℕ) : ℤ) ≠ ((x β.1.2 : ℕ) : ℤ) := by
    intro e
    have : x β.1.1 = x β.1.2 := Fin.ext (by exact_mod_cast e)
    exact absurd (x.injective this) (ne_of_lt β.2)
  have hab' : ((x β'.1.1 : ℕ) : ℤ) ≠ ((x β'.1.2 : ℕ) : ℤ) := by
    intro e
    have : x β'.1.1 = x β'.1.2 := Fin.ext (by exact_mod_cast e)
    exact absurd (x.injective this) (ne_of_lt β'.2)
  obtain ⟨e5, e6⟩ := coeffs_eq (hA _).1 (hA _).2 (hA _).1 (hA _).2 (hA _).1 (hA _).2 (hA _).1
    (hA _).2 hk hk' hab hab' (fun p => by have := hcoef p; linarith)
  apply h
  have f1 : x β.1.1 = x β'.1.1 := Fin.ext (by exact_mod_cast e5)
  have f2 : x β.1.2 = x β'.1.2 := Fin.ext (by exact_mod_cast e6)
  exact Subtype.ext (Prod.ext (x.injective f1) (x.injective f2))

theorem finKey_injective (x : Perm n) : Function.Injective (finKey x) := by
  intro β β' h
  by_contra hne
  apply finGn_cross_ne x hne
  unfold finKey at h
  rwa [div_eq_div_iff (htR_pos β).ne' (htR_pos β').ne'] at h

/-! ## Sorting by the key gives a reflection ordering (PLAN_D O7) -/

theorem finGn_add (x : Perm n) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    finGn x (root i k (hij.trans hjk)) = finGn x (root i j hij) + finGn x (root j k hjk) := by
  simp only [finGn, root]
  rw [← intervalRoot_add n _ ((x j : ℕ) : ℤ) _, map_add]
  ring

theorem htR_add (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    htR (root i k (hij.trans hjk)) = htR (root i j hij) + htR (root j k hjk) := by
  simp only [htR, root]
  ring

theorem mediant_lt {g1 g2 k1 k2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (h : g1 / k1 < g2 / k2) :
    g1 / k1 < (g1 + g2) / (k1 + k2) ∧ (g1 + g2) / (k1 + k2) < g2 / k2 := by
  rw [div_lt_div_iff₀ hk1 hk2] at h
  constructor
  · rw [div_lt_div_iff₀ hk1 (by linarith)]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hk2]; nlinarith

/-- a list sorted strictly by a real key contains every strictly sorted list of its entries -/
theorem sublist_of_sorted_keyR {α : Type*} (f : α → ℝ) :
    ∀ (L l : List α), L.Pairwise (fun x y => f x < f y) → l.Pairwise (fun x y => f x < f y) →
      (∀ x ∈ l, x ∈ L) → List.Sublist l L
  | [], l, _, _, hsub => by
      cases l with
      | nil => exact List.Sublist.slnil
      | cons y l => exact absurd (hsub y (by simp)) (by simp)
  | _ :: _, [], _, _, _ => List.nil_sublist _
  | x :: L, y :: l, hL, hl, hsub => by
      rw [List.pairwise_cons] at hL hl
      by_cases hyx : y = x
      · subst hyx
        apply List.Sublist.cons_cons
        apply sublist_of_sorted_keyR f L l hL.2 hl.2
        intro z hz
        have h1 := hl.1 z hz
        rcases List.mem_cons.mp (hsub z (by simp [hz])) with h3 | h3
        · subst h3; exact absurd h1 (lt_irrefl _)
        · exact h3
      · apply List.Sublist.cons
        have hyL : y ∈ L := by
          rcases List.mem_cons.mp (hsub y (by simp)) with h3 | h3
          · exact absurd h3 hyx
          · exact h3
        have hxy := hL.1 y hyL
        apply sublist_of_sorted_keyR f L (y :: l) hL.2 (List.pairwise_cons.mpr hl)
        intro z hz
        rcases List.mem_cons.mp hz with h3 | h3
        · subst h3; exact hyL
        · have h1 := hl.1 z h3
          rcases List.mem_cons.mp (hsub z (by simp [h3])) with h4 | h4
          · subst h4; exact absurd (h1.trans hxy) (lt_irrefl _)
          · exact h4

/-- **PLAN_D O7**: a reflection ordering sorted strictly by `finKey x` -/
theorem exists_reflOrd_key (x : Perm n) :
    ∃ L : List (PosRoot n), IsReflOrd L ∧ L.Pairwise (fun a b => finKey x a < finKey x b) := by
  classical
  set L := (Finset.univ : Finset (PosRoot n)).toList.mergeSort
    (fun a b => decide (finKey x a ≤ finKey x b)) with hLdef
  have hperm : L.Perm (Finset.univ : Finset (PosRoot n)).toList := List.mergeSort_perm _ _
  have hle : L.Pairwise (fun a b => decide (finKey x a ≤ finKey x b) = true) :=
    List.pairwise_mergeSort
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact h1.trans h2)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  have hnd : L.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hlt : L.Pairwise (fun a b => finKey x a < finKey x b) := by
    refine (hle.and hnd).imp ?_
    rintro a b ⟨h1, h2⟩
    exact lt_of_le_of_ne (by simpa using h1) (fun h => h2 (finKey_injective x h))
  have hmem : ∀ β, β ∈ L := fun β =>
    hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ β))
  refine ⟨L, ⟨hnd, hmem, ?_⟩, hlt⟩
  intro i j k hij hjk
  have hne : finKey x (root i j hij) ≠ finKey x (root j k hjk) := by
    intro h
    have := finKey_injective x h
    have h1 : (root i j hij).1.1 = (root j k hjk).1.1 := by rw [this]
    simp only [root] at h1
    exact absurd h1 (ne_of_lt hij)
  have hkey : finKey x (root i k (hij.trans hjk)) =
      (finGn x (root i j hij) + finGn x (root j k hjk)) /
        (htR (root i j hij) + htR (root j k hjk)) := by
    rw [finKey, finGn_add, htR_add]
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have hm := mediant_lt (htR_pos _) (htR_pos _) h
    rw [← hkey] at hm
    apply sublist_of_sorted_keyR (finKey x) L _ hlt
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
        forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
        and_true]
      exact ⟨⟨hm.1, h⟩, hm.2⟩
    · intro y _; exact hmem y
  · right
    have hm := mediant_lt (htR_pos _) (htR_pos _) h
    rw [add_comm (finGn x _), add_comm (htR _), ← hkey] at hm
    apply sublist_of_sorted_keyR (finKey x) L _ hlt
    · simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
        forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
        and_true]
      exact ⟨⟨hm.1, h⟩, hm.2⟩
    · intro y _; exact hmem y

/-! ## Labels of tube steps -/

/-- the label of `t_{x i, x j + M n}` minus `C/n` -/
noncomputable def stepVal (x : Perm n) (β : PosRoot n) (M : ℤ) : ℝ :=
  finGn x β / (n * ((M : ℝ) * n + (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ))))

theorem intervalRoot_shift (hn : 0 < n) (b M : ℤ) :
    intervalRoot n b (b + M * n) = fun _ => (M : ℝ) := by
  funext p
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [intervalRoot_apply]
  rw [show b + M * n - ((p : ℕ) : ℤ) - 1 = (b - (p : ℕ) - 1) + M * n by ring,
    Int.add_mul_ediv_right _ _ hn']
  push_cast; ring

theorem thF_const (M : ℝ) : thF n (fun _ => M) = M * thC n := by
  rw [thF, coeffFunctional_apply, thC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- the label of a tube step: `C/n + stepVal` -/
theorem affLabel_step (hn : 2 ≤ n) (x : Perm n) (β : PosRoot n) {M : ℤ} (hM : 1 ≤ M) :
    affLabel hn (thF n) (affRefl n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) + M * n)) =
      thC n / n + stepVal x β M := by
  have hpos : 0 < n := by omega
  have ha : ((x β.1.1 : ℕ) : ℤ) < n := by exact_mod_cast (x β.1.1).isLt
  have hb : ((x β.1.2 : ℕ) : ℤ) < n := by exact_mod_cast (x β.1.2).isLt
  have ha0 : (0 : ℤ) ≤ ((x β.1.1 : ℕ) : ℤ) := by positivity
  have hb0 : (0 : ℤ) ≤ ((x β.1.2 : ℕ) : ℤ) := by positivity
  have hMn : (n : ℤ) ≤ M * n := by nlinarith
  have hab : ((x β.1.1 : ℕ) : ℤ) < ((x β.1.2 : ℕ) : ℤ) + M * n := by omega
  have hne : x β.1.1 ≠ x β.1.2 := x.injective.ne (ne_of_lt β.2)
  have hmod : ¬ ((x β.1.1 : ℕ) : ℤ) ≡ ((x β.1.2 : ℕ) : ℤ) + M * n [ZMOD n] := by
    intro h
    have h1 : ((x β.1.1 : ℕ) : ℤ) % n = ((x β.1.2 : ℕ) : ℤ) % n := by
      unfold Int.ModEq at h; rwa [Int.add_mul_emod_self_right] at h
    rw [Int.emod_eq_of_lt ha0 ha, Int.emod_eq_of_lt hb0 hb] at h1
    exact hne (Fin.ext (by exact_mod_cast h1))
  rw [affLabel_affRefl hn _ hab hmod, ← map_intervalRoot hpos hab.le,
    ← intervalRoot_add n _ ((x β.1.2 : ℕ) : ℤ) _, map_add, intervalRoot_shift hpos, thF_const]
  unfold stepVal finGn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hH0 : (0 : ℤ) < M * n + (((x β.1.2 : ℕ) : ℤ) - ((x β.1.1 : ℕ) : ℤ)) := by omega
  have hH : (M : ℝ) * n + (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) * n + (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ)) := by
      exact_mod_cast hH0
    exact this.ne'
  have hH' : ((((x β.1.2 : ℕ) : ℤ) + M * n - ((x β.1.1 : ℕ) : ℤ) : ℤ) : ℝ) =
      (M : ℝ) * n + (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ)) := by push_cast; ring
  rw [hH']
  field_simp
  ring

/-! ## The large-`K` comparison (PLAN_D O4) -/

theorem abs_mul_le_of {g E E0 : ℝ} (hE : |E| ≤ E0) : -(|g| * E0) ≤ g * E ∧ g * E ≤ |g| * E0 := by
  have h : |g * E| ≤ |g| * E0 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hE (abs_nonneg g)
  exact abs_le.1 h

/-- the real arithmetic of PLAN_D O4 -/
theorem compare_core {N K g g' k k' E E' E0 : ℝ} (hN : 0 < N) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hE : |E| ≤ E0) (hE' : |E'| ≤ E0) (hK : E0 < 2 * N * K) (hc : g * k' - g' * k ≠ 0)
    (hbig : (|g| + |g'|) * E0 < 2 * N * K * |g * k' - g' * k|) :
    g / (N * (2 * N * K * k + E)) < g' / (N * (2 * N * K * k' + E')) ↔ g / k < g' / k' := by
  have hE0 : 0 ≤ E0 := le_trans (abs_nonneg E) hE
  have hNK : 0 < 2 * N * K := by linarith
  have h1 := (abs_le.1 hE).1
  have h2 := (abs_le.1 hE').1
  have hH : 0 < 2 * N * K * k + E := by nlinarith
  have hH' : 0 < 2 * N * K * k' + E' := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity), div_lt_div_iff₀ (by linarith) (by linarith)]
  have hA := abs_mul_le_of (g := g) hE'
  have hB := abs_mul_le_of (g := g') hE
  have hid : g * (N * (2 * N * K * k' + E')) - g' * (N * (2 * N * K * k + E)) =
      N * (2 * N * K * (g * k' - g' * k) + (g * E' - g' * E)) := by ring
  rcases lt_or_gt_of_ne hc with hneg | hpos'
  · rw [abs_of_neg hneg] at hbig
    have h3 : 2 * N * K * (g * k' - g' * k) + (g * E' - g' * E) < 0 := by nlinarith
    have h4 : g * (N * (2 * N * K * k' + E')) - g' * (N * (2 * N * K * k + E)) < 0 := by
      rw [hid]; exact mul_neg_of_pos_of_neg hN h3
    constructor
    · intro _; linarith
    · intro _; linarith
  · rw [abs_of_pos hpos'] at hbig
    have h3 : 0 < 2 * N * K * (g * k' - g' * k) + (g * E' - g' * E) := by nlinarith
    have h4 : 0 < g * (N * (2 * N * K * k' + E')) - g' * (N * (2 * N * K * k + E)) := by
      rw [hid]; exact mul_pos hN h3
    constructor
    · intro h; linarith
    · intro h; linarith

theorem stepVal_eq (x : Perm n) (β : PosRoot n) (K : ℕ) (m : ℤ) :
    stepVal x β (2 * K * (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)) + m) =
      finGn x β / (n * (2 * n * K * htR β +
        ((m : ℝ) * n + (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ))))) := by
  unfold stepVal htR
  congr 2
  push_cast; ring

theorem offset_bound (x : Perm n) (β : PosRoot n) {m : ℤ} {m0 : ℕ} (hm : |m| ≤ m0) :
    |(m : ℝ) * n + (((x β.1.2 : ℕ) : ℝ) - ((x β.1.1 : ℕ) : ℝ))| ≤ n * m0 + n := by
  have hmR : |(m : ℝ)| ≤ m0 := by exact_mod_cast hm
  have hnR : (0 : ℝ) ≤ n := by positivity
  have h1 : |(m : ℝ) * n| ≤ m0 * n := by
    rw [abs_mul, abs_of_nonneg hnR]; exact mul_le_mul_of_nonneg_right hmR hnR
  have hb1 : ((x β.1.2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (x β.1.2).isLt.le
  have hb2 : ((x β.1.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (x β.1.1).isLt.le
  have hb3 : (0 : ℝ) ≤ ((x β.1.2 : ℕ) : ℝ) := by positivity
  have hb4 : (0 : ℝ) ≤ ((x β.1.1 : ℕ) : ℝ) := by positivity
  rw [abs_le] at h1 ⊢
  obtain ⟨h1a, h1b⟩ := h1
  constructor <;> nlinarith

theorem one_le_htR (β : PosRoot n) : 1 ≤ htR β := by
  have h : (β.1.1 : ℕ) + 1 ≤ (β.1.2 : ℕ) := β.2
  have : ((β.1.1 : ℕ) : ℝ) + 1 ≤ ((β.1.2 : ℕ) : ℝ) := by exact_mod_cast h
  unfold htR; linarith

/-- **PLAN_D O4**: for `K` large, the labels `2K ht(β) + m` (`|m| ≤ m0`) of two different roots
compare like their finite keys -/
theorem exists_K_compare (n m0 : ℕ) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ (x : Perm n) (β β' : PosRoot n) (m m' : ℤ), β ≠ β' →
      |m| ≤ m0 → |m'| ≤ m0 →
      (stepVal x β (2 * K * (((β.1.2 : ℕ) : ℤ) - ((β.1.1 : ℕ) : ℤ)) + m) <
          stepVal x β' (2 * K * (((β'.1.2 : ℕ) : ℤ) - ((β'.1.1 : ℕ) : ℤ)) + m') ↔
        finKey x β < finKey x β') := by
  classical
  let bnd : Perm n × PosRoot n × PosRoot n → ℝ := fun τ =>
    (|finGn τ.1 τ.2.1| + |finGn τ.1 τ.2.2|) * ((n : ℝ) * m0 + n) /
      (2 * n * |finGn τ.1 τ.2.1 * htR τ.2.2 - finGn τ.1 τ.2.2 * htR τ.2.1|)
  have hbnd : ∀ τ, 0 ≤ bnd τ := fun τ => by
    apply div_nonneg
    · apply mul_nonneg (by positivity) (by positivity)
    · positivity
  refine ⟨⌈∑ τ, bnd τ⌉₊ + m0 + 1, fun K hK x β β' m m' hne hm hm' => ?_⟩
  have hKS : bnd (x, β, β') < K := by
    have h1 : bnd (x, β, β') ≤ ∑ τ, bnd τ :=
      Finset.single_le_sum (fun τ _ => hbnd τ) (Finset.mem_univ _)
    have h2 : ∑ τ, bnd τ ≤ ⌈∑ τ, bnd τ⌉₊ := Nat.le_ceil _
    have h3 : ((⌈∑ τ, bnd τ⌉₊ : ℕ) : ℝ) + 1 ≤ K := by
      exact_mod_cast (show ⌈∑ τ, bnd τ⌉₊ + 1 ≤ K by omega)
    linarith
  have hKm : (m0 : ℝ) + 1 ≤ K := by exact_mod_cast (show m0 + 1 ≤ K by omega)
  have hn2 : 0 < n := by have := β.1.2.isLt; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn2
  have hc : finGn x β * htR β' - finGn x β' * htR β ≠ 0 := sub_ne_zero.2 (finGn_cross_ne x hne)
  rw [stepVal_eq, stepVal_eq]
  unfold finKey
  apply compare_core hnR (one_le_htR β) (one_le_htR β') (offset_bound x β hm)
    (offset_bound x β' hm') _ hc
  · have hcpos : 0 < 2 * n * |finGn x β * htR β' - finGn x β' * htR β| := by positivity
    have h5 := (div_lt_iff₀ hcpos).1 hKS
    nlinarith
  · nlinarith

end TiltedCore
