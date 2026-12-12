import conjectures.queue_by_stack.Basic

/-!
Existence of the residues of the graph half of the written proof: a list of `64 m` residues modulo `2 ^ m`
for which every nontrivial character has mean of modulus at most `1/2` (condition (1)).
One can sample them at random and use Hoeffding's inequality and a union bound; a
counting form of the same argument is enough.

Here: for a real function `c` with `|c| ≤ 1` and zero sum, the number of lists `S` with
`∑ i, c (S i) ≥ T` is at most `n ^ d * exp (d l ^ 2 / 2 - l T)` (exponential moment
counting), and a union bound over `k ≠ 0` and the four functions `± cos, ± sin` leaves a
good list.
-/

namespace QueueByStack.Analysis.SpectralSet

open Finset

/-- Convexity of `exp`: `exp (l x) ≤ cosh l + x sinh l` for `|x| ≤ 1`. -/
lemma exp_mul_le_cosh_add (l x : ℝ) (hx : |x| ≤ 1) :
    Real.exp (l * x) ≤ Real.cosh l + x * Real.sinh l := by
  have hx' := abs_le.mp hx
  have ha : 0 ≤ (1 + x) / 2 := by linarith
  have hb : 0 ≤ (1 - x) / 2 := by linarith
  have hab : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
  have h := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l)) ha hb hab
  simp only [smul_eq_mul] at h
  have e1 : (1 + x) / 2 * l + (1 - x) / 2 * -l = l * x := by ring
  rw [e1] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

/-- Exponential moment of one coordinate. -/
lemma sum_exp_le {α : Type*} [Fintype α] (c : α → ℝ) (hc : ∀ s, |c s| ≤ 1)
    (hsum : ∑ s, c s = 0) (l : ℝ) :
    ∑ s, Real.exp (l * c s) ≤ (Fintype.card α : ℝ) * Real.exp (l ^ 2 / 2) := by
  calc ∑ s, Real.exp (l * c s) ≤ ∑ s, (Real.cosh l + c s * Real.sinh l) :=
        sum_le_sum fun s _ => exp_mul_le_cosh_add l (c s) (hc s)
    _ = (Fintype.card α : ℝ) * Real.cosh l := by
        rw [sum_add_distrib, ← sum_mul, hsum]; simp
    _ ≤ (Fintype.card α : ℝ) * Real.exp (l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq l) (by positivity)

/-- Counting form of the Chernoff bound. -/
lemma count_bound {α : Type*} [Fintype α] (c : α → ℝ) (hc : ∀ s, |c s| ≤ 1)
    (hsum : ∑ s, c s = 0) (d : ℕ) (l T : ℝ) (hl : 0 ≤ l) :
    ((univ.filter fun S : Fin d → α => T ≤ ∑ i, c (S i)).card : ℝ) * Real.exp (l * T) ≤
      (Fintype.card α : ℝ) ^ d * Real.exp (d * (l ^ 2 / 2)) := by
  classical
  calc ((univ.filter fun S : Fin d → α => T ≤ ∑ i, c (S i)).card : ℝ) * Real.exp (l * T)
        = ∑ S ∈ univ.filter (fun S : Fin d → α => T ≤ ∑ i, c (S i)), Real.exp (l * T) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ univ.filter (fun S : Fin d → α => T ≤ ∑ i, c (S i)),
          Real.exp (l * ∑ i, c (S i)) := by
          apply sum_le_sum
          intro S hS
          rw [mem_filter] at hS
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS.2 hl)
    _ ≤ ∑ S : Fin d → α, Real.exp (l * ∑ i, c (S i)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact filter_subset _ _
          · intro _ _ _; exact (Real.exp_pos _).le
    _ = ∑ S : Fin d → α, ∏ i, Real.exp (l * c (S i)) := by
          congr 1; ext S; rw [mul_sum, Real.exp_sum]
    _ = (∑ s, Real.exp (l * c s)) ^ d :=
          (Fintype.sum_pow (fun s => Real.exp (l * c s)) d).symm
    _ ≤ ((Fintype.card α : ℝ) * Real.exp (l ^ 2 / 2)) ^ d :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le)
            (sum_exp_le c hc hsum l) d
    _ = (Fintype.card α : ℝ) ^ d * Real.exp (d * (l ^ 2 / 2)) := by
          rw [mul_pow, Real.exp_nat_mul]

/-- A nontrivial character of `ZMod (2 ^ m)` sums to zero, in the form used by `Spectral`. -/
lemma char_sum (m : ℕ) (k : Pt m) (hk : k ≠ 0) :
    ∑ s : Pt m, Complex.exp (2 * Real.pi * Complex.I * ((k.val * s.val : ℕ) : ℂ) / (2 ^ m : ℂ))
      = 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod (2 ^ m)) ℂ)) k
    (ZMod.isPrimitive_stdAddChar _)
  simp only [hk, ↓reduceIte, CharP.cast_eq_zero] at h
  rw [← h]
  refine sum_congr rfl fun s _ => ?_
  have e : s * k = ((k.val * s.val : ℕ) : ZMod (2 ^ m)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
  rw [e, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  ring_nf

/-- The angle of the character `k` at the residue `s`. -/
noncomputable def θ (m : ℕ) (k s : Pt m) : ℝ := 2 * Real.pi * ((k.val * s.val : ℕ) : ℝ) / 2 ^ m

lemma exp_eq (m : ℕ) (k s : Pt m) :
    Complex.exp (2 * Real.pi * Complex.I * ((k.val * s.val : ℕ) : ℂ) / (2 ^ m : ℂ)) =
      Complex.exp ((θ m k s : ℂ) * Complex.I) := by
  congr 1
  unfold θ
  push_cast
  ring

lemma sum_cos (m : ℕ) (k : Pt m) (hk : k ≠ 0) : ∑ s, Real.cos (θ m k s) = 0 := by
  have := congrArg Complex.re (char_sum m k hk)
  simpa only [exp_eq, Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using this

lemma sum_sin (m : ℕ) (k : Pt m) (hk : k ≠ 0) : ∑ s, Real.sin (θ m k s) = 0 := by
  have := congrArg Complex.im (char_sum m k hk)
  simpa only [exp_eq, Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

/-- The four test functions `± cos θ`, `± sin θ`. -/
noncomputable def cf (m : ℕ) (k : Pt m) (j : Bool × Bool) (s : Pt m) : ℝ :=
  (if j.1 then -1 else 1) * (if j.2 then Real.sin (θ m k s) else Real.cos (θ m k s))

lemma cf_abs (m : ℕ) (k : Pt m) (j : Bool × Bool) (s : Pt m) : |cf m k j s| ≤ 1 := by
  rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [cf, Real.abs_sin_le_one, Real.abs_cos_le_one]

lemma cf_sum (m : ℕ) (k : Pt m) (hk : k ≠ 0) (j : Bool × Bool) : ∑ s, cf m k j s = 0 := by
  rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [cf, sum_cos m k hk, sum_sin m k hk, sum_neg_distrib]

lemma count_cf (m : ℕ) (k : Pt m) (hk : k ≠ 0) (j : Bool × Bool) :
    ((univ.filter fun S : Fin (64 * m) → Pt m =>
        ((64 * m : ℕ) : ℝ) / 3 ≤ ∑ i, cf m k j (S i)).card : ℝ) ≤
      (2 ^ m : ℝ) ^ (64 * m) * Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) := by
  have h := count_bound (cf m k j) (cf_abs m k j) (cf_sum m k hk j) (64 * m) (1 / 3)
    (((64 * m : ℕ) : ℝ) / 3) (by norm_num)
  rw [ZMod.card] at h
  push_cast at h
  have e : Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) * Real.exp (1 / 3 * (((64 * m : ℕ) : ℝ) / 3)) =
      Real.exp (((64 * m : ℕ) : ℝ) * ((1 / 3) ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  push_cast at e
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (1 / 3 * (((64 * m : ℕ) : ℝ) / 3)))
  push_cast
  rw [mul_assoc, e]
  exact h

lemma numeric (m : ℕ) (hm : 1 ≤ m) :
    4 * (2 : ℝ) ^ m * Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) < 1 := by
  have h3 : (16 : ℝ) < Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (16 : ℝ) < 2.7 ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hpow : (16 : ℝ) ^ m ≤ Real.exp 3 ^ m := pow_le_pow_left₀ (by norm_num) h3.le m
  have h8 : (8 : ℝ) ≤ 8 ^ m := by
    calc (8 : ℝ) = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have h16 : (16 : ℝ) ^ m = 2 ^ m * 8 ^ m := by rw [← mul_pow]; norm_num
  have hexp : Real.exp 3 ^ m ≤ Real.exp (((64 * m : ℕ) : ℝ) / 18) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    linarith
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  nlinarith

end QueueByStack.Analysis.SpectralSet

namespace QueueByStack.Analysis

open Finset

theorem exists_spectral (m : ℕ) (hm : 1 ≤ m) : ∃ S : Fin (64 * m) → Pt m, Spectral m S := by
  classical
  let K : Finset (Pt m) := univ.filter fun k => k ≠ 0
  let bad : Pt m → Bool × Bool → Finset (Fin (64 * m) → Pt m) := fun k j =>
    univ.filter fun S => ((64 * m : ℕ) : ℝ) / 3 ≤ ∑ i, SpectralSet.cf m k j (S i)
  have key : ∃ S : Fin (64 * m) → Pt m, ∀ k ∈ K, ∀ j, S ∉ bad k j := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (Fin (64 * m) → Pt m)) ⊆
        K.biUnion (fun k => univ.biUnion (bad k)) := by
      intro S _
      obtain ⟨k, hk, j, hj⟩ := hcon S
      simp only [mem_biUnion]
      exact ⟨k, hk, j, mem_univ _, hj⟩
    have h1 := card_le_card hsub
    have h2 : (K.biUnion fun k => univ.biUnion (bad k)).card ≤
        ∑ k ∈ K, ∑ j, (bad k j).card :=
      card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le)
    have hcard : (univ : Finset (Fin (64 * m) → Pt m)).card = (2 ^ m) ^ (64 * m) := by
      simp [Finset.card_univ, ZMod.card]
    have h3 : ((∑ k ∈ K, ∑ j, (bad k j).card : ℕ) : ℝ) ≤
        ∑ k ∈ K, ∑ _j : Bool × Bool,
          (2 ^ m : ℝ) ^ (64 * m) * Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro k hk
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro j _
      exact SpectralSet.count_cf m k (mem_filter.mp hk).2 j
    rw [sum_const, sum_const, card_univ] at h3
    have hK : (K.card : ℝ) ≤ 2 ^ m := by
      have : K.card ≤ (univ : Finset (Pt m)).card := card_le_card (filter_subset _ _)
      rw [card_univ, ZMod.card] at this
      exact_mod_cast this
    have h4 : ((2 ^ m) ^ (64 * m) : ℝ) ≤
        (K.card : ℝ) * (4 * ((2 ^ m : ℝ) ^ (64 * m) *
          Real.exp (-(((64 * m : ℕ) : ℝ) / 18)))) := by
      have h12 := h1.trans h2
      rw [hcard] at h12
      have h12' : (((2 ^ m) ^ (64 * m) : ℕ) : ℝ) ≤ ((∑ k ∈ K, ∑ j, (bad k j).card : ℕ) : ℝ) :=
        by exact_mod_cast h12
      have hc4 : Fintype.card (Bool × Bool) = 4 := rfl
      rw [hc4] at h3
      simp only [nsmul_eq_mul] at h3
      push_cast at h12' h3 ⊢
      linarith
    have hn := SpectralSet.numeric m hm
    have hP : (0 : ℝ) < (2 ^ m : ℝ) ^ (64 * m) := by positivity
    have hE : (0 : ℝ) < Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) := Real.exp_pos _
    have h5 : (K.card : ℝ) * (4 * ((2 ^ m : ℝ) ^ (64 * m) *
          Real.exp (-(((64 * m : ℕ) : ℝ) / 18)))) ≤
        4 * (2 : ℝ) ^ m * Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) * (2 ^ m : ℝ) ^ (64 * m) := by
      calc (K.card : ℝ) * (4 * ((2 ^ m : ℝ) ^ (64 * m) *
            Real.exp (-(((64 * m : ℕ) : ℝ) / 18))))
          ≤ (2 : ℝ) ^ m * (4 * ((2 ^ m : ℝ) ^ (64 * m) *
            Real.exp (-(((64 * m : ℕ) : ℝ) / 18)))) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = 4 * (2 : ℝ) ^ m * Real.exp (-(((64 * m : ℕ) : ℝ) / 18)) * (2 ^ m : ℝ) ^ (64 * m) := by
            ring
    nlinarith
  obtain ⟨S, hS⟩ := key
  refine ⟨S, fun k hk => ?_⟩
  have hk' : k ∈ K := mem_filter.mpr ⟨mem_univ _, hk⟩
  have hlt : ∀ j, ∑ i, SpectralSet.cf m k j (S i) < ((64 * m : ℕ) : ℝ) / 3 := fun j => by
    have := hS k hk' j
    simpa [bad] using this
  set z := ∑ i, Complex.exp (2 * Real.pi * Complex.I * ((k.val * (S i).val : ℕ) : ℂ) /
    (2 ^ m : ℂ)) with hz
  have hre : z.re = ∑ i, Real.cos (SpectralSet.θ m k (S i)) := by
    simp only [hz, Complex.re_sum, SpectralSet.exp_eq, Complex.exp_ofReal_mul_I_re]
  have him : z.im = ∑ i, Real.sin (SpectralSet.θ m k (S i)) := by
    simp only [hz, Complex.im_sum, SpectralSet.exp_eq, Complex.exp_ofReal_mul_I_im]
  have c1 := hlt (false, false)
  have c2 := hlt (true, false)
  have s1 := hlt (false, true)
  have s2 := hlt (true, true)
  simp only [SpectralSet.cf, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    sum_neg_distrib] at c1 c2 s1 s2
  rw [← hre] at c1 c2
  rw [← him] at s1 s2
  have hd : (0 : ℝ) < ((64 * m : ℕ) : ℝ) := by
    have : 0 < 64 * m := by omega
    exact_mod_cast this
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd]
  have hsq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg z]

end QueueByStack.Analysis
