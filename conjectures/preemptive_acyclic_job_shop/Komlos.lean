import conjectures.preemptive_acyclic_job_shop.Cube
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Komlos theorem, in the form needed here

`komlos` is the theorem itself, with constant 101, after Karingula and Lovett (arXiv:2609.20979).
`choose_options` is what the schedule needs: each of finitely many players picks one of `2 ^ n`
options, and in every coordinate the sum of the picks is close to the sum of the averages.
-/

namespace JobShop

open Function Finset

theorem one_sub_sum_le_prod {κ : Type} (s : Finset κ) (c : κ → ℝ) (h0 : ∀ k, 0 ≤ c k)
    (h1 : ∀ k, c k ≤ 1) : 1 - ∑ k ∈ s, c k ≤ ∏ k ∈ s, (1 - c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h2 : ∏ k ∈ s, (1 - c k) ≤ 1 := prod_le_one₀ (fun k _ => by linarith [h1 k])
      fun k _ => by linarith [h0 k]
    nlinarith [h0 a, h1 a, mul_nonneg (h0 a) (sub_nonneg.2 h2)]

theorem min_sq_ge (a b : ℝ) :
    3 * (a * b) - 13 / 12 * (a ^ 2 + b ^ 2) ≤ min (a ^ 2) (b ^ 2) := by
  refine le_min ?_ ?_ <;>
    nlinarith [sq_nonneg (a - 18 / 25 * b), sq_nonneg (b - 18 / 25 * a), sq_nonneg a, sq_nonneg b]

theorem tsum_unit {X : Type} (f : X × Unit → ℝ) : ∑' p, f p = ∑' x, f (x, ()) :=
  ((Equiv.prodPUnit X).symm.tsum_eq f).symm

section grid

variable {κ : Type} [Fintype κ]

/-- The product of tents. -/
noncomputable def box (M : ℕ) (x : κ → ℤ) : ℝ := ∏ k, hat M (x k)

theorem box_nonneg (M : ℕ) (x : κ → ℤ) : 0 ≤ box M x := prod_nonneg fun _ _ => hat_nonneg _ _

theorem box_zero [DecidableEq κ] {M : ℕ} {x : κ → ℤ}
    (h : x ∉ Fintype.piFinset fun _ => Icc (-(M : ℤ)) M) : box M x = 0 := by
  rw [Fintype.mem_piFinset, not_forall] at h
  obtain ⟨k, hk⟩ := h
  exact prod_eq_zero (mem_univ k) (hat_zero hk)

theorem box_fin (M : ℕ) : (support (box (κ := κ) M)).Finite := by
  classical
  refine (Fintype.piFinset fun _ : κ => Icc (-(M : ℤ)) M).finite_toSet.subset ?_
  intro x hx
  by_contra h
  exact hx (box_zero h)

theorem box_sum [DecidableEq κ] (M : ℕ) (g : κ → ℤ → ℝ) :
    ∑' x : κ → ℤ, box M x * ∏ k, g k (x k) =
      ∏ k, ∑ t ∈ Icc (-(M : ℤ)) M, hat M t * g k t := by
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ => Icc (-(M : ℤ)) M)
    fun x hx => by rw [box_zero hx, zero_mul], prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [box, prod_mul_distrib]

/-- Nearly invariant weights in a cube. -/
theorem box_near {N : ℕ} (hN : 0 < N) (z : κ → ℤ) (hz : ∑ k, (z k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2) :
    17 / 18 * hatSq (100 * N) ^ Fintype.card κ ≤
      ∑' x : κ → ℤ, box (100 * N) x * box (100 * N) (x - 6 • z) := by
  classical
  have h1 := box_sum (κ := κ) (100 * N) fun k t => hat (100 * N) (t - 6 * z k)
  have h2 : ∀ x : κ → ℤ, box (100 * N) (x - 6 • z) = ∏ k, hat (100 * N) (x k - 6 * z k) := by
    intro x; simp [box]
  simp only [h2]
  rw [h1]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hzk : ∀ k, (z k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := fun k =>
    (single_le_sum (f := fun k => (z k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans hz
  have hB : 0 ≤ hatSq (100 * N) := sum_nonneg fun _ _ => sq_nonneg _
  let c : κ → ℝ := fun k => 10 * ((6 * z k : ℤ) : ℝ) ^ 2 / ((100 * N : ℕ) : ℝ) ^ 2
  have hc : ∀ k, c k = 360 / 10000 * ((z k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    intro k; simp only [c]; push_cast; field_simp; ring
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [c]; positivity
  have hc1 : ∀ k, c k ≤ 1 := fun k => by
    rw [hc]
    have := div_le_one_of_le₀ (hzk k) (by positivity)
    linarith
  have hcs : ∑ k, c k ≤ 1 / 18 := by
    simp only [hc]
    rw [← mul_sum, ← sum_div]
    have := div_le_one_of_le₀ hz (by positivity)
    linarith
  calc 17 / 18 * hatSq (100 * N) ^ Fintype.card κ
      ≤ (∏ k, (1 - c k)) * hatSq (100 * N) ^ Fintype.card κ := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB _)
        have := one_sub_sum_le_prod univ c hc0 hc1
        linarith
    _ = ∏ k, hatSq (100 * N) * (1 - c k) := by
        rw [prod_mul_distrib, prod_const, card_univ, mul_comm]
    _ ≤ _ := by
        refine prod_le_prod₀ (fun k _ => mul_nonneg hB (by linarith [hc1 k])) fun k _ => ?_
        refine hat_corr hN ?_
        have h3 : |(z k : ℝ)| ≤ N := abs_le_of_sq_le_sq (hzk k) hN'.le
        have h4 : |z k| ≤ (N : ℤ) := by exact_mod_cast h3
        rw [abs_mul]; push_cast; norm_num; omega

/-- The Komlos theorem for integer vectors. -/
theorem komlos_int {N : ℕ} (hN : 0 < N) (n : ℕ) (z : Fin n → κ → ℤ)
    (hz : ∀ j, ∑ k, (z j k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ k, |∑ j, ε j * z j k| ≤ 100 * N := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = 100 * N := ⟨_, rfl⟩
  have hB : 0 < hatSq M := by
    rw [hM]; refine lt_of_lt_of_le ?_ (hatSq_big N); positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = hatSq M ^ Fintype.card κ := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hf := box_fin (κ := κ) M
  have hf2 : (support fun x : κ → ℤ => box M x ^ 2).Finite := fin_of_le hf fun x hx => by simp [hx]
  have hZ1 : ∑' x : κ → ℤ, box M x ^ 2 = Z := by
    have := box_sum (κ := κ) M fun _ t => hat M t
    rw [hZ, hatSq]
    simp only [← sq, prod_const, card_univ] at this
    rw [← this]
    congr 1; funext x; rw [sq, box]
  let P : (κ → ℤ) × Unit → ℝ := fun p => box M p.1 ^ 2 / Z
  have hP0 : ∀ p, 0 ≤ P p := fun p => by simp only [P]; positivity
  have hPf : (support P).Finite := by
    refine (hf2.prod (Set.finite_univ (α := Unit))).subset ?_
    rintro ⟨x, u⟩ hx
    refine ⟨?_, trivial⟩
    intro h
    apply hx
    simp only at h
    simp only [P, h, zero_div]
  have hP1 : ∑' p, P p = 1 := by
    rw [tsum_unit]; simp only [P]; rw [tsum_div_const, hZ1, div_self hZ0.ne']
  obtain ⟨ε, hε, R, r0, rP, hR⟩ := signs n Unit P hP0 hPf hP1 z (by
    intro j
    have h1 := box_near hN (z j) (hz j)
    rw [← hM, ← hZ] at h1
    rw [tsum_unit]
    have g2 : (support fun x : κ → ℤ => box M (x - 6 • z j) ^ 2).Finite := by
      refine (hf2.image fun t => t + 6 • z j).subset ?_
      intro t ht
      exact ⟨t - 6 • z j, ht, by simp⟩
    have g2s : ∑' x : κ → ℤ, box M (x - 6 • z j) ^ 2 = Z := by
      rw [← hZ1, ← (Equiv.subRight (6 • z j)).tsum_eq fun t => box M t ^ 2]
      rfl
    have g3 : (support fun x : κ → ℤ => box M x * box M (x - 6 • z j)).Finite := fin_mul hf _
    have g4 := fin_mul' g3 fun _ => 3 / Z
    have g5 := fin_mul' (fin_add hf2 g2) fun _ => 13 / 12 / Z
    calc (2 / 3 : ℝ) = 3 / Z * (17 / 18 * Z) - 13 / 12 / Z * (Z + Z) := by field_simp; norm_num
      _ ≤ 3 / Z * (∑' x, box M x * box M (x - 6 • z j)) - 13 / 12 / Z * (Z + Z) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 / Z)
          linarith
      _ = ∑' x : κ → ℤ, (3 / Z * (box M x * box M (x - 6 • z j)) -
            13 / 12 / Z * (box M x ^ 2 + box M (x - 6 • z j) ^ 2)) := by
          rw [Summable.tsum_sub (summable_of_fin g4) (summable_of_fin g5), tsum_mul_left,
            tsum_mul_left, Summable.tsum_add (summable_of_fin hf2) (summable_of_fin g2), hZ1, g2s]
      _ ≤ _ := by
          refine Summable.tsum_le_tsum ?_
            ((summable_of_fin g4).sub (summable_of_fin g5)) (summable_of_fin ?_)
          · intro x
            have := min_sq_ge (box M x) (box M (x - 6 • z j))
            simp only [P]
            rw [min_div_div_right hZ0.le, le_div_iff₀ hZ0]
            refine le_trans (le_of_eq ?_) this
            field_simp
          · refine fin_of_le hf2 fun x hx => ?_
            simp only [P, hx, zero_div]
            exact min_eq_left (by positivity))
  refine ⟨ε, hε, fun k => ?_⟩
  have hRf : (support R).Finite := fin_of_le hPf rP
  -- the coordinate `k` as an additive map
  let φ : (κ → ℤ) →+ ℝ := (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom (fun _ => ℤ) k)
  have h1 := hR φ 0
  have h2 := hR 0 1
  simp only [AddMonoidHom.zero_apply, Pi.one_apply, zero_add, mul_one, mul_zero,
    sum_const_zero, add_zero, hP1] at h2
  have h3 : ∑' p : (κ → ℤ) × Unit, P p * (φ p.1 + (0 : Unit → ℝ) p.2) = 0 := by
    rw [tsum_unit]
    have h4 : ∑' x : κ → ℤ, P (x, ()) * (φ x + 0) = ∑' x : κ → ℤ, -(P (x, ()) * (φ x + 0)) := by
      rw [← (Equiv.neg (κ → ℤ)).tsum_eq]
      congr 1; funext x
      have : box M (-x) = box M x := by simp [box, hat_neg]
      simp only [P, Equiv.neg_apply, this, map_neg]; ring
    rw [tsum_neg] at h4
    simp only [Pi.zero_apply]
    linarith
  rw [h3, zero_add] at h1
  have h5 : ∑ j, ε j * φ (z j) = ∑ j, ε j * (z j k : ℝ) := rfl
  rw [← h5, ← h1]
  have h6 : ∀ p, |R p * (φ p.1 + (0 : Unit → ℝ) p.2)| ≤ R p * (100 * N) := by
    intro p
    rw [abs_mul, abs_of_nonneg (r0 p)]
    by_cases h : R p = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_left ?_ (r0 p)
      have h7 : box M p.1 ≠ 0 := by
        intro h8; apply h; apply rP; simp [P, h8]
      have h8 : p.1 k ∈ Icc (-(M : ℤ)) M := by
        by_contra h9
        exact h7 (prod_eq_zero (mem_univ k) (hat_zero h9))
      rw [mem_Icc] at h8
      have h9 : |p.1 k| ≤ (M : ℤ) := abs_le.2 h8
      have h10 : |(p.1 k : ℝ)| ≤ M := by exact_mod_cast h9
      have h11 : (M : ℝ) = 100 * N := by rw [hM]; push_cast; ring
      simpa [φ, h11] using h10
  have hs := summable_of_fin (fin_mul hRf fun p => φ p.1 + (0 : Unit → ℝ) p.2)
  calc |∑' p, R p * (φ p.1 + (0 : Unit → ℝ) p.2)|
      ≤ ∑' p, |R p * (φ p.1 + (0 : Unit → ℝ) p.2)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun p => R p * (φ p.1 + (0 : Unit → ℝ) p.2)) (by simpa [Real.norm_eq_abs] using hs.abs)
    _ ≤ ∑' p, R p * (100 * N) := Summable.tsum_le_tsum h6 hs.abs
        (summable_of_fin (fin_mul hRf _))
    _ = 100 * N := by rw [tsum_mul_right, h2, one_mul]

end grid

/-- Rounding towards zero. -/
theorem exists_round (r : ℝ) : ∃ z : ℤ, |(z : ℝ)| ≤ |r| ∧ |r - z| ≤ 1 := by
  rcases le_total 0 r with h | h
  · refine ⟨⌊r⌋, ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ ⌊r⌋ := by exact_mod_cast Int.floor_nonneg.2 h
      rw [abs_of_nonneg h1, abs_of_nonneg h]
      exact Int.floor_le r
    · rw [abs_le]; constructor <;> linarith [Int.floor_le r, Int.lt_floor_add_one r]
  · refine ⟨⌈r⌉, ?_, ?_⟩
    · have h1 : (⌈r⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using h)
      rw [abs_of_nonpos h1, abs_of_nonpos h]
      linarith [Int.le_ceil r]
    · rw [abs_le]; constructor <;> linarith [Int.le_ceil r, Int.ceil_lt_add_one r]

/-- **The Komlos theorem**, with constant 101. -/
theorem komlos {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → κ → ℝ)
    (hv : ∀ i, ∑ k, v i k ^ 2 ≤ 1) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k, |∑ i, ε i * v i k| ≤ 101 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι := ⟨_, rfl⟩
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hn.symm
  obtain ⟨N, hN⟩ : ∃ N, N = n + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN0
  choose z hz1 hz2 using fun (j : Fin n) (k : κ) => exists_round (N * v (e.symm j) k)
  obtain ⟨ε, hε, hk⟩ := komlos_int hN0 n z (by
    intro j
    calc ∑ k, (z j k : ℝ) ^ 2 ≤ ∑ k, (N * v (e.symm j) k) ^ 2 :=
          sum_le_sum fun k _ => sq_le_sq.2 (hz1 j k)
      _ = (N : ℝ) ^ 2 * ∑ k, v (e.symm j) k ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ (N : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hv _) (by positivity)
      _ = _ := mul_one _)
  refine ⟨fun i => ε (e i), fun i => hε _, fun k => ?_⟩
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  have h1 : |∑ j, ε j * (N * v (e.symm j) k - z j k)| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |ε j * (N * v (e.symm j) k - z j k)| ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          rcases hε j with h | h <;> rw [h] <;> simpa using hz2 j k
      _ ≤ N := by simp [hN]
  have h2 : (N : ℝ) * ∑ j, ε j * v (e.symm j) k =
      ∑ j, ε j * (N * v (e.symm j) k - z j k) + ∑ j, ε j * z j k := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h3 : |(N : ℝ) * ∑ j, ε j * v (e.symm j) k| ≤ N * 101 := by
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    linarith [hk k]
  rw [abs_mul, abs_of_pos hN1] at h3
  exact le_of_mul_le_mul_left h3 hN1

/-- The same for any set of coordinates, finite or not. -/
theorem komlos_any {ι X : Type} [Fintype ι] (v : ι → X → ℝ)
    (hv : ∀ i, ∀ F : Finset X, ∑ x ∈ F, v i x ^ 2 ≤ 1) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x, |∑ i, ε i * v i x| ≤ 101 := by
  classical
  let s : (ι → Bool) → ι → ℝ := fun b i => if b i then 1 else -1
  have hs : ∀ b i, s b i = 1 ∨ s b i = -1 := fun b i => by
    by_cases h : b i <;> simp [s, h]
  by_contra hcon
  have h1 : ∀ b : ι → Bool, ∃ x, ¬ |∑ i, s b i * v i x| ≤ 101 := by
    intro b
    by_contra h
    push Not at h
    exact hcon ⟨s b, hs b, h⟩
  choose x hx using h1
  let F : Finset X := univ.image x
  obtain ⟨ε, hε, h2⟩ := komlos (ι := ι) (κ := F) (fun i y => v i y) (fun i => by
    have := hv i F
    rwa [← sum_coe_sort F] at this)
  let b : ι → Bool := fun i => decide (ε i = 1)
  have h3 : s b = ε := by
    funext i
    rcases hε i with h | h <;> simp only [s, b, h] <;> norm_num
  apply hx b
  rw [h3]
  exact h2 ⟨x b, mem_image_of_mem x (mem_univ b)⟩

/-- Each player `i` picks one of `2 ^ n` options. In every coordinate the sum of the picks is within
`101 * n` of the sum of the averages. -/
theorem choose_options (n : ℕ) : ∀ {Ω : Type} [Fintype Ω], Fintype.card Ω = 2 ^ n →
    ∀ {ι X : Type} [Fintype ι] (v : ι → Ω → X → ℝ),
    (∀ i ω, ∀ F : Finset X, ∑ x ∈ F, v i ω x ^ 2 ≤ 1) →
    ∃ c : ι → Ω, ∀ x, |∑ i, v i (c i) x - ∑ i, (∑ ω, v i ω x) / 2 ^ n| ≤ 101 * n := by
  classical
  induction n with
  | zero =>
    intro Ω _ hΩ ι X _ v hv
    obtain ⟨ω, hω⟩ := Fintype.card_eq_one_iff.1 (by simpa using hΩ)
    refine ⟨fun _ => ω, fun x => ?_⟩
    have : ∀ i, ∑ ω, v i ω x = v i ω x := fun i => by
      rw [show (univ : Finset Ω) = {ω} from by ext y; simp [hω y], sum_singleton]
    simp [this]
  | succ n ih =>
    intro Ω _ hΩ ι X _ v hv
    have hc : Fintype.card Ω = Fintype.card (Bool × Fin (2 ^ n)) := by
      rw [hΩ]; simp [pow_succ, mul_comm]
    let e : Bool × Fin (2 ^ n) ≃ Ω := (Fintype.equivOfCardEq hc).symm
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    let A : ι → Bool → X → ℝ := fun i b x => (∑ y, v i (e (b, y)) x) / 2 ^ n
    have hA : ∀ i b, ∀ F : Finset X, ∑ x ∈ F, A i b x ^ 2 ≤ 1 := by
      intro i b F
      have h1 : ∀ x, A i b x ^ 2 ≤ (∑ y, v i (e (b, y)) x ^ 2) / 2 ^ n := by
        intro x
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (2 ^ n))))
          (f := fun y => v i (e (b, y)) x)
        simp only [card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
        simp only [A]
        rw [div_pow, div_le_div_iff₀ (by positivity) h2n]
        nlinarith
      calc ∑ x ∈ F, A i b x ^ 2 ≤ ∑ x ∈ F, (∑ y, v i (e (b, y)) x ^ 2) / 2 ^ n :=
            sum_le_sum fun x _ => h1 x
        _ = (∑ y, ∑ x ∈ F, v i (e (b, y)) x ^ 2) / 2 ^ n := by rw [← sum_div, sum_comm]
        _ ≤ (∑ _y : Fin (2 ^ n), (1 : ℝ)) / 2 ^ n :=
            div_le_div_of_nonneg_right (sum_le_sum fun y _ => hv i _ F) h2n.le
        _ = 1 := by simp
    obtain ⟨ε, hε, h1⟩ := komlos_any (fun i x => (A i true x - A i false x) / 2) (by
      intro i F
      have h2 : ∀ x, ((A i true x - A i false x) / 2) ^ 2 ≤ (A i true x ^ 2 + A i false x ^ 2) / 2 :=
        fun x => by nlinarith [sq_nonneg (A i true x + A i false x)]
      refine (sum_le_sum fun x _ => h2 x).trans ?_
      rw [← sum_div, sum_add_distrib]
      linarith [hA i true F, hA i false F])
    let b : ι → Bool := fun i => decide (ε i = 1)
    have hb : ∀ i x, A i (b i) x = (A i true x + A i false x) / 2 +
        ε i * ((A i true x - A i false x) / 2) := by
      intro i x
      rcases hε i with h | h
      · have : b i = true := by simp [b, h]
        rw [this, h]; ring
      · have : b i = false := by simp only [b, h]; norm_num
        rw [this, h]; ring
    obtain ⟨c, h3⟩ := ih (Ω := Fin (2 ^ n)) (by simp) (fun i y => v i (e (b i, y)))
      (fun i y F => hv i _ F)
    refine ⟨fun i => e (b i, c i), fun x => ?_⟩
    have h4 : ∀ i, (∑ ω, v i ω x) / 2 ^ (n + 1) = (A i true x + A i false x) / 2 := by
      intro i
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, A]
      rw [pow_succ]; field_simp
    have h5 : ∑ i, (∑ y, v i (e (b i, y)) x) / 2 ^ n =
        ∑ i, (A i true x + A i false x) / 2 + ∑ i, ε i * ((A i true x - A i false x) / 2) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => hb i x
    have h6 := abs_le.1 (h3 x)
    rw [h5] at h6
    have h7 := abs_le.1 (h1 x)
    simp only [h4]
    push_cast
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

end JobShop
