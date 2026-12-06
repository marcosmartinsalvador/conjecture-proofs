import conjectures.tilted_r_polynomial_comparison.AfLen2
import conjectures.tilted_r_polynomial_comparison.OaiRight

/-!
# Positive roots of affine transpositions in the Tits representation (Theorem B job)

Conventions (checked by `lean_dev/thmB/tests/roots_check.py`): `action M cs` is a LEFT action,
`action (s_i) v = v - (∑ j, gram i j * v j) • root i`, and `w ∈ affPerm n` acts on `ℤ` by
evaluation, `(f * g) p = f (g p)`.

* `intervalRoot n a b : Fin n → ℝ`, coordinate `i` = `⌊(b-i-1)/n⌋ - ⌊(a-i-1)/n⌋`, which for
  `a ≤ b` is the number of `a ≤ j < b` with `j ≡ i (mod n)` (`intervalRoot_apply_card`), so
  `intervalRoot n a b = ∑ j ∈ Ico a b, root (j mod n)` (`intervalRoot_eq_sum`) and its height is
  `b - a`. It is the signed root `ρ(a, b)`: additive, antisymmetric, `n`-periodic.
* `action_intervalRoot`: `w · ρ(a, b) = ρ(w a, w b)` for every `w : affPerm n`.
* `positiveRoot_affRefl`: for `a < b`, `a ≢ b`, the positive root of the reflection
  `affRefl n a b` of `affCox n hn` is `intervalRoot n a b`; `rightLabel_affRefl` for edge labels.
* `dual_normalizedRoot_affRefl`: `f (normalizedRoot) = (∑ j ∈ Ico a b, f (root (j mod n))) / (b - a)`.
* `exists_interval_of_positiveRoot`: every positive root is some `intervalRoot n a b`, `a < b`,
  `a ≢ b`; `injective_of_interval`: a criterion for the genericity hypothesis `hf`.
-/

namespace TiltedCore

open OAI.KLInvariance OAI.KLInvariance.TitsSpace

/-! ## The signed interval root -/

/-- `ρ(a, b)` in simple-root coordinates: coordinate `i` is `⌊(b-i-1)/n⌋ - ⌊(a-i-1)/n⌋`, the number
of `a ≤ j < b` with `j ≡ i (mod n)` when `a ≤ b` -/
def intervalRoot (n : ℕ) (a b : ℤ) : Fin n → ℝ :=
  fun i => (((b - (i : ℕ) - 1) / (n : ℤ) - (a - (i : ℕ) - 1) / (n : ℤ) : ℤ) : ℝ)

theorem intervalRoot_apply (n : ℕ) (a b : ℤ) (i : Fin n) : intervalRoot n a b i =
    (((b - (i : ℕ) - 1) / (n : ℤ) - (a - (i : ℕ) - 1) / (n : ℤ) : ℤ) : ℝ) := rfl

@[simp] theorem intervalRoot_self (n : ℕ) (a : ℤ) : intervalRoot n a a = 0 := by
  funext i; simp [intervalRoot]

theorem intervalRoot_add (n : ℕ) (a b c : ℤ) :
    intervalRoot n a b + intervalRoot n b c = intervalRoot n a c := by
  funext i; simp only [intervalRoot, Pi.add_apply]; push_cast; ring

theorem intervalRoot_swap (n : ℕ) (a b : ℤ) : intervalRoot n b a = - intervalRoot n a b := by
  funext i; simp only [intervalRoot, Pi.neg_apply]; push_cast; ring

theorem intervalRoot_sub_left (n : ℕ) (a b c : ℤ) :
    intervalRoot n c b - intervalRoot n c a = intervalRoot n a b := by
  rw [← intervalRoot_add n c a b]; abel

theorem intervalRoot_add_mul (n : ℕ) (hn : 0 < n) (a b k : ℤ) :
    intervalRoot n (a + k * n) (b + k * n) = intervalRoot n a b := by
  funext i
  simp only [intervalRoot]
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show b + k * n - (i : ℕ) - 1 = b - (i : ℕ) - 1 + k * n by ring,
    show a + k * n - (i : ℕ) - 1 = a - (i : ℕ) - 1 + k * n by ring,
    Int.add_mul_ediv_right _ _ hn', Int.add_mul_ediv_right _ _ hn']
  push_cast; ring

/-- `root i j = if j = i then 1 else 0` -/
theorem root_apply {n : ℕ} (i j : Fin n) : (TitsSpace.root i : Fin n → ℝ) j = if j = i then 1 else 0 := by
  unfold TitsSpace.root
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `⌊(x+1)/n⌋ - ⌊x/n⌋` is `1` if `n ∣ x + 1` and `0` otherwise -/
theorem ediv_succ_sub {n : ℤ} (hn : 0 < n) (x : ℤ) :
    (x + 1) / n - x / n = if (x + 1) % n = 0 then 1 else 0 := by
  have h := Int.emod_add_ediv_mul x n
  have h0 := Int.emod_nonneg x hn.ne'
  have h1 := Int.emod_lt_of_pos x hn
  set q := x / n
  set r := x % n
  rcases (show r + 1 < n ∨ r + 1 = n by omega) with h2 | h2
  · have e1 : (x + 1) / n = q := by
      rw [show x + 1 = (r + 1) + n * q by linarith, Int.add_mul_ediv_left _ _ hn.ne',
        Int.ediv_eq_zero_of_lt (by omega) h2, zero_add]
    have e2 : (x + 1) % n = r + 1 := by
      rw [show x + 1 = (r + 1) + n * q by linarith, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) h2]
    rw [e1, e2, ite_eq_right (by omega)]; ring
  · have e1 : (x + 1) / n = q + 1 := by
      rw [show x + 1 = n * (q + 1) by linarith, Int.mul_ediv_cancel_left _ hn.ne']
    have e2 : (x + 1) % n = 0 := by
      rw [show x + 1 = n * (q + 1) by linarith, Int.mul_emod_right]
    rw [e1, e2, ite_eq_left rfl]; ring

/-- `ρ(p, p+1) = α_{p mod n}` -/
theorem intervalRoot_succ {n : ℕ} (hn : 0 < n) (p : ℤ) (k : Fin n) (hk : p % (n : ℤ) = (k : ℕ)) :
    intervalRoot n p (p + 1) = TitsSpace.root k := by
  funext j
  rw [intervalRoot_apply, root_apply,
    show p + 1 - (j : ℕ) - 1 = (p - (j : ℕ) - 1) + 1 by ring,
    ediv_succ_sub (by exact_mod_cast hn), show p - (j : ℕ) - 1 + 1 = p - (j : ℕ) by ring]
  have e : (p - (j : ℕ)) % (n : ℤ) = 0 ↔ j = k := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hk, natCast_emod_fin, Nat.cast_inj, Fin.val_inj,
      eq_comm]
  by_cases h : j = k
  · rw [ite_eq_left (e.2 h), ite_eq_left h]; simp
  · rw [ite_eq_right (fun h' => h (e.1 h')), ite_eq_right h]; simp

theorem intervalRoot_pred {n : ℕ} (hn : 0 < n) (p : ℤ) (k : Fin n) (hk : (p - 1) % (n : ℤ) = (k : ℕ)) :
    intervalRoot n (p - 1) p = TitsSpace.root k := by
  have := intervalRoot_succ hn (p - 1) k hk
  rwa [sub_add_cancel] at this

/-- `ρ(a, b) = ∑_{a ≤ j < b} α_{j mod n}` -/
theorem intervalRoot_eq_sum {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≤ b) :
    intervalRoot n a b = ∑ j ∈ Finset.Ico a b, TitsSpace.root (affRes n hn j) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc,
      ← Finset.sum_Ico_add_eq_sum_Ico_add_one (show a ≤ a + d by omega), ← ih,
      ← intervalRoot_add n a (a + d) (a + d + 1),
      intervalRoot_succ hn (a + d) (affRes n hn (a + d)) (affRes_val n hn (a + d)).symm]

/-- the value of any linear functional on `ρ(a, b)` -/
theorem map_intervalRoot {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≤ b)
    (f : Module.Dual ℝ (Fin n → ℝ)) :
    f (intervalRoot n a b) = ∑ j ∈ Finset.Ico a b, f (TitsSpace.root (affRes n hn j)) := by
  rw [intervalRoot_eq_sum hn hab, map_sum]

/-- coordinate `i` of `ρ(a, b)` counts the `a ≤ j < b` with `j ≡ i (mod n)` -/
theorem intervalRoot_apply_card {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≤ b) (i : Fin n) :
    intervalRoot n a b i = ((Finset.Ico a b).filter (fun j => affRes n hn j = i)).card := by
  rw [intervalRoot_eq_sum hn hab, Finset.sum_apply]
  simp only [root_apply]
  rw [Finset.sum_boole]
  congr 2
  ext j; simp [eq_comm]

theorem intervalRoot_nonneg {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≤ b) (i : Fin n) :
    0 ≤ intervalRoot n a b i := by
  rw [intervalRoot_apply_card hn hab]; exact Nat.cast_nonneg _

@[simp] theorem height_root {n : ℕ} (k : Fin n) : height (TitsSpace.root k : Fin n → ℝ) = 1 := by
  show ∑ i, (TitsSpace.root k : Fin n → ℝ) i = 1
  simp [root_apply]

/-- the height of `ρ(a, b)` is `b - a` -/
theorem height_intervalRoot {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≤ b) :
    height (intervalRoot n a b) = ((b - a : ℤ) : ℝ) := by
  rw [map_intervalRoot hn hab]
  simp only [height_root, Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
  have := Int.toNat_of_nonneg (show 0 ≤ b - a by omega)
  exact_mod_cast this

/-! ## The Gram matrix of `affMatrix n` -/

theorem gram_affMatrix (n : ℕ) (i j : Fin n) : gram (affMatrix n) i j =
    if i = j then 2 else if affNbr n i j then (if n = 2 then -2 else -1) else 0 := by
  unfold gram
  rw [affMatrix_apply]
  split_ifs <;> simp [Real.cos_pi_div_three, Real.cos_pi_div_two]

theorem succ_mod_eq {n x : ℕ} (hx : x < n) : (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-! ## The action of a simple reflection -/

/-- the action of `s_i` on `ρ(p, p+1)`: `s_i · ρ(p, p+1) = ρ(s_i p, s_i (p+1))` -/
theorem action_simple_intervalRoot_succ {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (p : ℤ) :
    action (affMatrix n) (affCox n hn) ((affCox n hn).simple i) (intervalRoot n p (p + 1)) =
      intervalRoot n (affSimple n ((i : ℕ) : ℤ) p) (affSimple n ((i : ℕ) : ℤ) (p + 1)) := by
  have hn0 : 0 < n := by omega
  rw [affSimple_apply hn, affSimple_apply hn]
  unfold affSimpleFun
  obtain ⟨r, hr⟩ : ∃ r : Fin n, p % (n : ℤ) = ((r : ℕ) : ℤ) :=
    ⟨affRes n hn0 p, (affRes_val n hn0 p).symm⟩
  rw [intervalRoot_succ hn0 p r hr, action_simple, normal_root, gram_affMatrix]
  have hIn : ((i : ℕ) : ℤ) % (n : ℤ) = ((i : ℕ) : ℤ) := natCast_emod_fin i
  have hrn : ((r : ℕ) : ℤ) % (n : ℤ) = p % (n : ℤ) := by rw [natCast_emod_fin, hr]
  have hiv := i.2
  have hrv := r.2
  have sI := succ_mod_eq hiv
  have sR := succ_mod_eq hrv
  have cA : p % (n : ℤ) = ((i : ℕ) : ℤ) % (n : ℤ) ↔ r = i := by
    rw [hIn, hr, Nat.cast_inj, Fin.val_inj]
  have cB : p % (n : ℤ) = (((i : ℕ) : ℤ) + 1) % (n : ℤ) ↔ ((i : ℕ) + 1) % n = r := by
    rw [← hrn]; exact fin_emod_eq_succ_iff i r
  have hp1 : (((r : ℕ) : ℤ) + 1) % (n : ℤ) = (p + 1) % (n : ℤ) := Int.ModEq.add_right 1 hrn
  have cC : (p + 1) % (n : ℤ) = ((i : ℕ) : ℤ) % (n : ℤ) ↔ ((r : ℕ) + 1) % n = i := by
    rw [← hp1, eq_comm]; exact fin_emod_eq_succ_iff r i
  have cD : (p + 1) % (n : ℤ) = (((i : ℕ) : ℤ) + 1) % (n : ℤ) ↔ r = i := by
    rw [Int.emod_add_cancel_right]; exact cA
  have hrne : ∀ h : r ≠ i, (r : ℕ) ≠ (i : ℕ) := fun h e => h (Fin.ext e)
  by_cases hA : r = i
  · -- p ≡ i: s_i p = p + 1, s_i (p + 1) = p
    have hC' : ¬ ((r : ℕ) + 1) % n = i := by rw [sR, ← hA]; split_ifs <;> omega
    rw [ite_eq_left (cA.2 hA), ite_eq_right (fun h => hC' (cC.1 h)), ite_eq_left (cD.2 hA),
      ite_eq_left hA.symm, add_sub_cancel_right, intervalRoot_swap, intervalRoot_succ hn0 p r hr,
      hA, two_smul]
    abel
  have hgA : ¬ i = r := fun h => hA h.symm
  rw [ite_eq_right (fun h => hA (cA.1 h)), ite_eq_right (fun h => hA (cD.1 h)), ite_eq_right hgA]
  by_cases hB : ((i : ℕ) + 1) % n = r
  · -- p ≡ i + 1: s_i p = p - 1
    have hpm : (p - 1) % (n : ℤ) = ((i : ℕ) : ℤ) := by
      have := (Int.emod_sub_cancel_right 1).2 (cB.2 hB)
      rwa [add_sub_cancel_right, hIn] at this
    rw [ite_eq_left (cB.2 hB), ite_eq_left (show affNbr n i r from Or.inr hB)]
    by_cases h2 : n = 2
    · have hC : ((r : ℕ) + 1) % n = i := by
        have := hrne hA; rw [sR]; rw [sI] at hB; split_ifs at hB ⊢ <;> omega
      have hp1i : (p + 1) % (n : ℤ) = ((i : ℕ) : ℤ) := by rw [cC.2 hC, hIn]
      rw [ite_eq_left (cC.2 hC), ite_eq_left h2, ← intervalRoot_add n (p - 1) p (p + 1 + 1),
        ← intervalRoot_add n p (p + 1) (p + 1 + 1), intervalRoot_pred hn0 p i hpm,
        intervalRoot_succ hn0 p r hr, intervalRoot_succ hn0 (p + 1) i hp1i]
      funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have hC' : ¬ ((r : ℕ) + 1) % n = i := by
        have := hrne hA; rw [sR]; rw [sI] at hB; split_ifs at hB ⊢ <;> omega
      rw [ite_eq_right (fun h => hC' (cC.1 h)), ite_eq_right h2,
        ← intervalRoot_add n (p - 1) p (p + 1), intervalRoot_pred hn0 p i hpm,
        intervalRoot_succ hn0 p r hr]
      funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [ite_eq_right (fun h => hB (cB.1 h))]
  by_cases hC : ((r : ℕ) + 1) % n = i
  · -- p + 1 ≡ i: s_i p = p, s_i (p + 1) = p + 2
    have h2 : ¬ n = 2 := by
      intro h2; apply hB; have := hrne hA; rw [sI]; rw [sR] at hC; split_ifs at hC ⊢ <;> omega
    have hp1i : (p + 1) % (n : ℤ) = ((i : ℕ) : ℤ) := by rw [cC.2 hC, hIn]
    rw [ite_eq_left (cC.2 hC), ite_eq_left (show affNbr n i r from Or.inl hC), ite_eq_right h2,
      ← intervalRoot_add n p (p + 1) (p + 1 + 1), intervalRoot_succ hn0 p r hr,
      intervalRoot_succ hn0 (p + 1) i hp1i]
    funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · -- s_i fixes p and p + 1
    have hN : ¬ affNbr n i r := by
      unfold affNbr; exact fun h => h.elim hC hB
    rw [ite_eq_right (fun h => hC (cC.1 h)), ite_eq_right hN, intervalRoot_succ hn0 p r hr, zero_smul,
      sub_zero]

/-! ## The action of the whole group -/

/-- if a linear map sends every `ρ(p, p+1)` to `ρ(g p, g (p+1))`, it sends every `ρ(a, b)` to
`ρ(g a, g b)` -/
theorem map_intervalRoot_of_succ {n : ℕ} (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (g : ℤ → ℤ)
    (h : ∀ p, F (intervalRoot n p (p + 1)) = intervalRoot n (g p) (g (p + 1))) (a b : ℤ) :
    F (intervalRoot n a b) = intervalRoot n (g a) (g b) := by
  have h0 : ∀ b, F (intervalRoot n 0 b) = intervalRoot n (g 0) (g b) := by
    intro b
    induction b using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [← intervalRoot_add n 0 k (k + 1), map_add, ih, h, intervalRoot_add]
    | pred k ih =>
      have hk := h (-(k : ℤ) - 1)
      rw [sub_add_cancel] at hk
      rw [show intervalRoot n 0 (-(k : ℤ) - 1) =
          intervalRoot n 0 (-(k : ℤ)) - intervalRoot n (-(k : ℤ) - 1) (-(k : ℤ)) by
            rw [← intervalRoot_add n 0 (-(k : ℤ) - 1) (-(k : ℤ))]; abel,
        map_sub, ih, hk, ← intervalRoot_add n (g 0) (g (-(k : ℤ) - 1)) (g (-(k : ℤ)))]
      abel
  rw [← intervalRoot_sub_left n a b 0, map_sub, h0, h0, intervalRoot_sub_left]

/-- **The action formula**: `w · ρ(a, b) = ρ(w a, w b)` for every affine permutation `w` -/
theorem action_intervalRoot {n : ℕ} (hn : 2 ≤ n) (w : affPerm n) (a b : ℤ) :
    action (affMatrix n) (affCox n hn) w (intervalRoot n a b) =
      intervalRoot n ((w : Equiv.Perm ℤ) a) ((w : Equiv.Perm ℤ) b) := by
  induction w using (affCox n hn).simple_induction generalizing a b with
  | simple i =>
    have e : (((affCox n hn).simple i : affPerm n) : Equiv.Perm ℤ) = affSimple n ((i : ℕ) : ℤ) := by
      rw [affCox_simple]
    rw [e]
    exact map_intervalRoot_of_succ (action (affMatrix n) (affCox n hn) ((affCox n hn).simple i)).toLinearMap
      _ (action_simple_intervalRoot_succ hn i) a b
  | one => simp
  | mul w w' hw hw' =>
    rw [map_mul]
    exact (congrArg (action (affMatrix n) (affCox n hn) w) (hw' a b)).trans (hw _ _)

/-! ## The positive root of an affine transposition -/

/-- two affine transpositions agree only if their pairs agree up to order and a common shift -/
theorem affRefl_eq_affRefl {n : ℕ} {a b x y : ℤ} (hab : ¬ a % (n : ℤ) = b % (n : ℤ))
    (hxy : ¬ x % (n : ℤ) = y % (n : ℤ)) (h : affRefl n x y = affRefl n a b) :
    ∃ k : ℤ, (x = a + k * n ∧ y = b + k * n) ∨ (x = b + k * n ∧ y = a + k * n) := by
  have e : affRefl n a b x = y := by rw [← h, affRefl_apply_left hxy]
  rw [affRefl_apply hab] at e
  unfold affReflFun at e
  by_cases h1 : x % (n : ℤ) = a % (n : ℤ)
  · rw [ite_eq_left h1] at e
    obtain ⟨k, hk⟩ : (n : ℤ) ∣ x - a := Int.ModEq.dvd h1.symm
    exact ⟨k, Or.inl ⟨by linarith [mul_comm (n : ℤ) k], by linarith [mul_comm (n : ℤ) k]⟩⟩
  · rw [ite_eq_right h1] at e
    by_cases h2 : x % (n : ℤ) = b % (n : ℤ)
    · rw [ite_eq_left h2] at e
      obtain ⟨k, hk⟩ : (n : ℤ) ∣ x - b := Int.ModEq.dvd h2.symm
      exact ⟨k, Or.inr ⟨by linarith [mul_comm (n : ℤ) k], by linarith [mul_comm (n : ℤ) k]⟩⟩
    · rw [ite_eq_right h2] at e
      exact absurd (e ▸ rfl) hxy

/-- **Positive root of `t_{a,b}`**: for `a < b`, `a ≢ b (mod n)`, the positive root of the
reflection `affRefl n a b` of `affCox n hn` is `intervalRoot n a b`. -/
theorem positiveRoot_affRefl {n : ℕ} (hn : 2 ≤ n) {a b : ℤ} (hab : a < b) (hmod : ¬ a ≡ b [ZMOD n])
    (t : {t : affPerm n // (affCox n hn).IsReflection t})
    (ht : ((t.val : affPerm n) : Equiv.Perm ℤ) = affRefl n a b) :
    (positiveRoot (affMatrix n) (affCox n hn) t).val = intervalRoot n a b := by
  have hn0 : 0 < n := by omega
  have hmod' : ¬ a % (n : ℤ) = b % (n : ℤ) := hmod
  obtain ⟨g, hg, i', hi'⟩ := (isAffRefl_iff hn _).2 ⟨a, b, hmod, rfl⟩
  set i : Fin n := affRes n hn0 i' with hi_def
  set I : ℤ := ((i : ℕ) : ℤ) with hI_def
  have hsi : affSimple n i' = affSimple n I := by
    apply affSimple_congr
    rw [hI_def, hi_def, affRes_val, Int.emod_emod_of_dvd _ (dvd_refl _)]
  rw [hsi] at hi'
  set G : affPerm n := ⟨g, hg⟩ with hG
  have hGc : ((G : affPerm n) : Equiv.Perm ℤ) = g := rfl
  have hsc : (((affCox n hn).simple i : affPerm n) : Equiv.Perm ℤ) = affSimple n I := by
    rw [affCox_simple]
  have hconj : affRefl n a b = affRefl n (g I) (g (I + 1)) := by
    rw [hi', affSimple_eq_affRefl hn, hg.per.conj_affRefl]
  have hxy : ¬ g I % (n : ℤ) = g (I + 1) % (n : ℤ) := by
    rw [hg.per.emod_eq_iff]; exact emod_add_one_ne hn I
  have hroot : TitsSpace.root i = intervalRoot n I (I + 1) :=
    (intervalRoot_succ hn0 I i (natCast_emod_fin i)).symm
  obtain ⟨k, hk⟩ := affRefl_eq_affRefl hmod' hxy hconj.symm
  rcases hk with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hval : action (affMatrix n) (affCox n hn) G (TitsSpace.root i) = intervalRoot n a b := by
      rw [hroot, action_intervalRoot, hGc, hx, hy, intervalRoot_add_mul n hn0]
    rw [← hval]
    apply positiveRoot_val_eq (affCox n hn) t.property G i
    · apply Subtype.ext
      rw [ht, hi']
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hGc, hsc]
    · rw [hval]; exact intervalRoot_nonneg hn0 hab.le
  · set G' : affPerm n := G * (affCox n hn).simple i with hG'
    have hG'c : ∀ p, ((G' : affPerm n) : Equiv.Perm ℤ) p = g (affSimple n I p) := by
      intro p; rw [hG', Subgroup.coe_mul, Equiv.Perm.mul_apply, hsc, hGc]
    have hval : action (affMatrix n) (affCox n hn) G' (TitsSpace.root i) = intervalRoot n a b := by
      rw [hroot, action_intervalRoot, hG'c, hG'c, affSimple_apply_self hn, affSimple_apply_succ hn,
        hx, hy, intervalRoot_add_mul n hn0]
    rw [← hval]
    apply positiveRoot_val_eq (affCox n hn) t.property G' i
    · apply Subtype.ext
      rw [ht, hi', hG']
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, hGc, hsc, mul_assoc,
        affSimple_inv, ← mul_assoc (affSimple n I) (affSimple n I), affSimple_mul_self, one_mul]
    · rw [hval]; exact intervalRoot_nonneg hn0 hab.le

/-- the label of a right edge `(u, u t_{a,b})`, `a < b`, `a ≢ b`, is `intervalRoot n a b` -/
theorem rightLabel_affRefl {n : ℕ} (hn : 2 ≤ n) (e : RightEdge (affCox n hn)) {a b : ℤ} (hab : a < b)
    (hmod : ¬ a ≡ b [ZMOD n])
    (he : ((((rsource (affCox n hn) e)⁻¹ * rtarget (affCox n hn) e : affPerm n)) : Equiv.Perm ℤ) =
      affRefl n a b) :
    (rightLabel (affCox n hn) e).val = intervalRoot n a b :=
  positiveRoot_affRefl hn hab hmod (rightRefl (affCox n hn) e) he

/-! ## Values of functionals on normalised roots -/

/-- the functional with prescribed values `c i` on the simple roots -/
def coeffFunctional (n : ℕ) (c : Fin n → ℝ) : Module.Dual ℝ (Fin n → ℝ) :=
  ∑ i, c i • LinearMap.proj i

@[simp] theorem coeffFunctional_apply (n : ℕ) (c : Fin n → ℝ) (v : Fin n → ℝ) :
    coeffFunctional n c v = ∑ i, c i * v i := by
  simp [coeffFunctional, LinearMap.sum_apply]

@[simp] theorem coeffFunctional_root (n : ℕ) (c : Fin n → ℝ) (k : Fin n) :
    coeffFunctional n c (TitsSpace.root k) = c k := by
  simp [root_apply]

/-- every linear functional is a `coeffFunctional` -/
theorem eq_coeffFunctional {n : ℕ} (f : Module.Dual ℝ (Fin n → ℝ)) :
    f = coeffFunctional n (fun k => f (TitsSpace.root k)) := by
  apply LinearMap.ext; intro v
  rw [coeffFunctional_apply]
  conv_lhs => rw [show v = ∑ i, v i • (TitsSpace.root i : Fin n → ℝ) by
    funext j; simp [root_apply, Finset.sum_apply]]
  rw [map_sum]
  simp [mul_comm]

/-- the value of a functional on the normalised positive root of a reflection `t = t_{a,b}`:
`f (α / ht α) = (∑_{a ≤ j < b} f (α_{j mod n})) / (b - a)` -/
theorem dual_normalizedRoot_affRefl {n : ℕ} (hn : 2 ≤ n) {a b : ℤ} (hab : a < b)
    (hmod : ¬ a ≡ b [ZMOD n]) (t : {t : affPerm n // (affCox n hn).IsReflection t})
    (ht : ((t.val : affPerm n) : Equiv.Perm ℤ) = affRefl n a b) (f : Module.Dual ℝ (Fin n → ℝ)) :
    f (normalizedRoot (positiveRoot (affMatrix n) (affCox n hn) t)) =
      (∑ j ∈ Finset.Ico a b, f (TitsSpace.root (affRes n (by omega) j))) / ((b - a : ℤ) : ℝ) := by
  rw [dual_normalizedRoot, positiveRoot_affRefl hn hab hmod t ht, height_intervalRoot (by omega) hab.le,
    map_intervalRoot (by omega) hab.le]

/-- the same for a right-edge label -/
theorem dual_normalizedRoot_rightLabel {n : ℕ} (hn : 2 ≤ n) (e : RightEdge (affCox n hn)) {a b : ℤ}
    (hab : a < b) (hmod : ¬ a ≡ b [ZMOD n])
    (he : ((((rsource (affCox n hn) e)⁻¹ * rtarget (affCox n hn) e : affPerm n)) : Equiv.Perm ℤ) =
      affRefl n a b) (f : Module.Dual ℝ (Fin n → ℝ)) :
    f (normalizedRoot (rightLabel (affCox n hn) e)) =
      (∑ j ∈ Finset.Ico a b, f (TitsSpace.root (affRes n (by omega) j))) / ((b - a : ℤ) : ℝ) :=
  dual_normalizedRoot_affRefl hn hab hmod (rightRefl (affCox n hn) e) he f

/-- with coefficients: `(∑_{a ≤ j < b} c (j mod n)) / (b - a)` -/
theorem coeffFunctional_normalizedRoot_affRefl {n : ℕ} (hn : 2 ≤ n) {a b : ℤ} (hab : a < b)
    (hmod : ¬ a ≡ b [ZMOD n]) (t : {t : affPerm n // (affCox n hn).IsReflection t})
    (ht : ((t.val : affPerm n) : Equiv.Perm ℤ) = affRefl n a b) (c : Fin n → ℝ) :
    coeffFunctional n c (normalizedRoot (positiveRoot (affMatrix n) (affCox n hn) t)) =
      (∑ j ∈ Finset.Ico a b, c (affRes n (by omega) j)) / ((b - a : ℤ) : ℝ) := by
  rw [dual_normalizedRoot_affRefl hn hab hmod t ht]
  simp only [coeffFunctional_root]

/-! ## All positive roots, and a genericity criterion -/

/-- every positive root of `affCox n hn` is `intervalRoot n a b` for some `a < b`, `a ≢ b` -/
theorem exists_interval_of_positiveRoot {n : ℕ} (hn : 2 ≤ n)
    (α : PositiveRoot (affMatrix n) (affCox n hn)) :
    ∃ a b : ℤ, a < b ∧ ¬ a ≡ b [ZMOD n] ∧ α.val = intervalRoot n a b := by
  have hn0 : 0 < n := by omega
  obtain ⟨⟨w, i, hw⟩, hpos⟩ := α.property
  set I : ℤ := ((i : ℕ) : ℤ)
  have hroot : TitsSpace.root i = intervalRoot n I (I + 1) :=
    (intervalRoot_succ hn0 I i (natCast_emod_fin i)).symm
  rw [hroot, action_intervalRoot] at hw
  set x := (w : Equiv.Perm ℤ) I
  set y := (w : Equiv.Perm ℤ) (I + 1)
  have hxy : ¬ x ≡ y [ZMOD n] := by
    show ¬ x % (n : ℤ) = y % (n : ℤ)
    rw [w.2.per.emod_eq_iff]; exact emod_add_one_ne hn I
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨x, y, h, hxy, hw⟩
  · exact absurd (h ▸ Int.ModEq.refl x) hxy
  · exfalso
    have hz : intervalRoot n y x = 0 := by
      funext j
      have h1 := hpos j
      rw [hw, intervalRoot_swap, Pi.neg_apply] at h1
      have h2 := intervalRoot_nonneg hn0 h.le j
      simp only [Pi.zero_apply]; linarith
    have := height_intervalRoot hn0 h.le
    rw [hz, map_zero] at this
    have h3 : ((x - y : ℤ) : ℝ) > 0 := by exact_mod_cast (show (0 : ℤ) < x - y by omega)
    linarith

/-- **Genericity criterion**: a functional `f` is injective on normalised positive roots as soon as
equal ratios `f(ρ(a,b))/(b-a)` force the interval roots to be proportional with the heights as
factors -/
theorem injective_of_interval {n : ℕ} (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ))
    (h : ∀ a b a' b' : ℤ, a < b → ¬ a ≡ b [ZMOD n] → a' < b' → ¬ a' ≡ b' [ZMOD n] →
      f (intervalRoot n a b) / ((b - a : ℤ) : ℝ) = f (intervalRoot n a' b') / ((b' - a' : ℤ) : ℝ) →
      ((b' - a' : ℤ) : ℝ) • intervalRoot n a b = ((b - a : ℤ) : ℝ) • intervalRoot n a' b') :
    Function.Injective (fun α : PositiveRoot (affMatrix n) (affCox n hn) => f (normalizedRoot α)) := by
  have hn0 : 0 < n := by omega
  intro α β hαβ
  simp only [dual_normalizedRoot] at hαβ
  obtain ⟨a, b, hab, hm, ha⟩ := exists_interval_of_positiveRoot hn α
  obtain ⟨a', b', hab', hm', hb⟩ := exists_interval_of_positiveRoot hn β
  rw [ha, hb, height_intervalRoot hn0 hab.le, height_intervalRoot hn0 hab'.le] at hαβ
  have key := h a b a' b' hab hm hab' hm' hαβ
  apply normalizedRoot_injective
  unfold normalizedRoot
  rw [ha, hb, height_intervalRoot hn0 hab.le, height_intervalRoot hn0 hab'.le]
  have d1 : ((b - a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show b - a ≠ 0 by omega)
  have d2 : ((b' - a' : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show b' - a' ≠ 0 by omega)
  have := congrArg (fun v => (((b - a : ℤ) : ℝ) * ((b' - a' : ℤ) : ℝ))⁻¹ • v) key
  simp only [smul_smul] at this
  rw [show (((b - a : ℤ) : ℝ) * ((b' - a' : ℤ) : ℝ))⁻¹ * ((b' - a' : ℤ) : ℝ) = ((b - a : ℤ) : ℝ)⁻¹ by
      field_simp,
    show (((b - a : ℤ) : ℝ) * ((b' - a' : ℤ) : ℝ))⁻¹ * ((b - a : ℤ) : ℝ) = ((b' - a' : ℤ) : ℝ)⁻¹ by
      field_simp] at this
  exact this

end TiltedCore
