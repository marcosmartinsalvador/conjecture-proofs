import conjectures.shuffle_sorting.Prob
import conjectures.shuffle_sorting.Count
import conjectures.shuffle_sorting.Net
import conjectures.shuffle_sorting.Split

/-! Gadget A: two rounds push nearly all of a few strangers to the ends of a bag. -/

namespace ShuffleSort

open Finset

/-- The opposite word. -/
def neg {k : ℕ} (v : V k) : V k := fun i => !v i

@[simp] lemma neg_neg' {k : ℕ} (v : V k) : neg (neg v) = v := by funext i; simp [neg]

/-- The zeros of a group that has at least sixteen of them. -/
def crowd {A : Type*} [Fintype A] (z : A → Bool) : ℕ := if 16 ≤ zr z then zr z else 0

lemma miss_zero {g : ℕ} (E0 : Finset (V g)) (hE : ∀ v ∉ E0, 4 ≤ wt v ∧ 4 ≤ wt (neg v)) (z : V g → Bool) :
    #{v | bf g z v = false ∧ v ∉ E0} ≤ crowd z := by
  unfold crowd
  split_ifs with h
  · rw [← zr_bf g z]
    exact card_le_card fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    rintro v - ⟨h1, h2⟩
    have h3 := two_pow_wt_le z v h1
    have h4 : 2 ^ 4 ≤ 2 ^ wt v := Nat.pow_le_pow_right (by norm_num) (hE v h2).1
    omega

lemma zr_not {A : Type*} [Fintype A] (z : A → Bool) : zr (fun a => !z a) = on z := by
  unfold zr on; congr 1; ext a; simp

lemma negE_aux {k : ℕ} : Function.Involutive (neg (k := k)) := neg_neg'

lemma miss_one {g : ℕ} (E0 : Finset (V g)) (hE : ∀ v ∉ E0, 4 ≤ wt v ∧ 4 ≤ wt (neg v)) (z : V g → Bool) :
    #{v | bf g z v = true ∧ v ∉ E0} ≤ crowd (fun v => !z v) := by
  unfold crowd
  rw [zr_not]
  split_ifs with h
  · have h1 : on (bf g z) = on z := by
      have := zr_bf g z; have := zr_add_on z; have := zr_add_on (bf g z); omega
    rw [← h1]
    exact card_le_card fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    rintro v - ⟨h1, h2⟩
    have h0 := bf_not g z (neg v)
    have h5 : (fun i => !(neg v) i) = v := neg_neg' v
    rw [h5, h1] at h0
    have h3 := two_pow_wt_le _ (neg v) h0
    have h6 : zr (fun u : V g => !z (fun i => !u i)) = on z := by
      rw [← zr_not]
      exact zr_comp negE_aux.toPerm (fun v => !z v)
    rw [h6] at h3
    have h4 : 2 ^ 4 ≤ 2 ^ wt (neg v) := Nat.pow_le_pow_right (by norm_num) (hE v h2).2
    omega

/-- The generating function of `crowd` in one group. -/
lemma sum_mu_crowd {g : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (hpt : 2 ^ g * p ≤ t ^ 2) :
    ∑ z : V g → Bool, mu p z * (1 / t) ^ crowd z ≤ 1 + 3 * t ^ 16 := by
  have h1 : ∀ z : V g → Bool, mu p z * (1 / t) ^ crowd z ≤ mu p z * 1 ^ zr z + t ^ 16 * (mu p z * ((1 / t ^ 2)) ^ zr z) := by
    intro z
    have hmu := mu_nonneg hp0 hp1 z
    rw [one_pow, mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hmu
    unfold crowd
    split_ifs with h
    · have : (1 / t) ^ zr z ≤ t ^ 16 * (1 / t ^ 2) ^ zr z := by
        obtain ⟨a, ha⟩ : ∃ a, zr z = 16 + a := ⟨zr z - 16, by omega⟩
        rw [ha]
        have e1 : t ^ 16 * (1 / t ^ 2) ^ (16 + a) = (1 / t) ^ (16 + a) * (1 / t) ^ a := by
          have : (1 / t ^ 2) = (1 / t) * (1 / t) := by field_simp
          rw [this, mul_pow, pow_add (1 / t) 16 a]
          have h16 : t ^ 16 * (1 / t) ^ 16 = 1 := by rw [← mul_pow, mul_one_div_cancel ht0.ne', one_pow]
          calc _ = (t ^ 16 * (1 / t) ^ 16) * ((1 / t) ^ a * ((1 / t) ^ 16 * (1 / t) ^ a)) := by ring
            _ = _ := by rw [h16]; ring
        rw [e1]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by rw [le_div_iff₀ ht0]; linarith))
      linarith
    · have : 0 ≤ t ^ 16 * (1 / t ^ 2) ^ zr z := by positivity
      rw [pow_zero]; linarith
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_mu_pow, sum_mu_pow]
  have h2 : (1 - p + p * (1 / t ^ 2)) ^ Fintype.card (V g) ≤ 3 := by
    have hc : (Fintype.card (V g) : ℝ) = 2 ^ g := by simp
    have h3 : 1 - p + p * (1 / t ^ 2) ≤ Real.exp (p * (1 / t ^ 2)) := by
      have := Real.add_one_le_exp (p * (1 / t ^ 2)); linarith
    have h4 : 0 ≤ 1 - p + p * (1 / t ^ 2) := by
      have : 0 ≤ p * (1 / t ^ 2) := by positivity
      linarith
    calc _ ≤ Real.exp (p * (1 / t ^ 2)) ^ Fintype.card (V g) := pow_le_pow_left₀ h4 h3 _
      _ = Real.exp (Fintype.card (V g) * (p * (1 / t ^ 2))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          rw [hc, ← mul_assoc, mul_one_div, div_le_one (by positivity)]
          exact hpt
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ 16 by positivity)
  simp only [mul_one, sub_add_cancel, one_pow]
  linarith

section relabel
variable {P : Type} [Fintype P] [DecidableEq P] {J1 : Type} [Fintype J1] [DecidableEq J1] {g : ℕ}

/-- The zeros in crowded groups after the relabelling `e`. -/
def crowded (x : P → Bool) (e : P ≃ J1 × V g) : ℕ := ∑ j, crowd (fun v => x (e.symm (j, v)))

lemma few_bad (hc : Fintype.card P = Fintype.card J1 * 2 ^ g) (hJ : 0 < Fintype.card J1) (ε : ℝ) (x : P → Bool) (m : ℕ) (hm : 0 < m)
    (hx : zr x ≤ m) (hmJ : m ≤ Fintype.card J1) :
    (#{e : P ≃ J1 × V g | ε * m < crowded x e} : ℝ) ≤ Fintype.card (P ≃ J1 × V g) *
      ((Fintype.card J1 * 2 ^ g + 1) * Real.exp (3 * (m / Fintype.card J1 : ℝ) ^ 7 * m) * (m / Fintype.card J1 : ℝ) ^ (ε * m / 2)) := by
  have hJR : (0 : ℝ) < Fintype.card J1 := by exact_mod_cast hJ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set θ : ℝ := m / Fintype.card J1 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hJR]; exact_mod_cast hmJ
  set t := √θ with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hθ0
  have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hθ1
  have ht2 : t ^ 2 = θ := Real.sq_sqrt hθ0.le
  have hcT : Fintype.card (J1 × V g) = Fintype.card J1 * 2 ^ g := by simp
  have hcP : Fintype.card P = Fintype.card (J1 × V g) := by rw [hc, hcT]
  let f : (J1 × V g → Bool) → ℝ := fun y => ∏ j, (1 / t) ^ crowd (fun v => y (j, v))
  have hf : ∀ y, 0 ≤ f y := fun y => prod_nonneg fun j _ => by positivity
  have h1 := avg_le x hcP (by rw [hcT]; positivity) f hf
  set p : ℝ := zr x / Fintype.card (J1 × V g) with hp
  have hp0 : 0 ≤ p := by positivity
  have hpt : 2 ^ g * p ≤ t ^ 2 := by
    rw [ht2, hp, hcT, hθ]
    push_cast
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hJR]
    have : (zr x : ℝ) ≤ m := by exact_mod_cast hx
    have h3 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ g * Fintype.card J1 by positivity)
    linarith
  have hp1 : p ≤ 1 := by
    have h3 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
    have h4 : t ^ 2 ≤ 1 := by rw [ht2]; exact hθ1
    nlinarith
  have e1 : ∑ y, mu p y * f y = (∑ z : V g → Bool, mu p z * (1 / t) ^ crowd z) ^ Fintype.card J1 :=
    sum_mu_prod (J := J1) (A := V g) p (fun z => (1 / t) ^ crowd z)
  have h2 : ∑ y, mu p y * f y ≤ Real.exp (3 * θ ^ 7 * m) := by
    rw [e1]
    calc _ ≤ (1 + 3 * t ^ 16) ^ Fintype.card J1 := pow_le_pow_left₀ (sum_nonneg fun z _ => mul_nonneg (mu_nonneg hp0 hp1 z) (by positivity))
            (sum_mu_crowd hp0 hp1 ht0 ht1 hpt) _
      _ ≤ Real.exp (3 * t ^ 16) ^ Fintype.card J1 := pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp (3 * t ^ 16); linarith) _
      _ = Real.exp (3 * θ ^ 7 * m) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have h16 : t ^ 16 = θ ^ 8 := by rw [← ht2]; ring
          have h17 : (Fintype.card J1 : ℝ) * θ = m := by rw [hθ]; field_simp
          rw [h16, ← h17]; ring
  set S : Finset (P ≃ J1 × V g) := {e | ε * m < crowded x e} with hS
  have h3 : (#S : ℝ) * (1 / t) ^ (ε * m) ≤ ∑ e : P ≃ J1 × V g, f (x ∘ e.symm) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum S (fun e => f (x ∘ e.symm)) _ fun e he => ?_).trans (sum_le_univ_sum_of_nonneg fun e => hf _)
    simp only [hS, mem_filter, mem_univ, true_and] at he
    have h4 : f (x ∘ e.symm) = (1 / t) ^ (crowded x e : ℝ) := by
      simp only [f, crowded]
      rw [prod_pow_eq_pow_sum, Real.rpow_natCast]
      rfl
    rw [h4]
    exact Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ ht0]; linarith) he.le
  have h5 : (1 / t) ^ (ε * m) * θ ^ (ε * m / 2) = 1 := by
    have : θ ^ (ε * m / 2) = t ^ (ε * m) := by
      rw [← ht2, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [this, ← Real.mul_rpow (by positivity) ht0.le, one_div_mul_cancel ht0.ne', Real.one_rpow]
  calc (#S : ℝ) = (#S : ℝ) * (1 / t) ^ (ε * m) * θ ^ (ε * m / 2) := by rw [mul_assoc, h5, mul_one]
    _ ≤ (Fintype.card (P ≃ J1 × V g) * (Fintype.card (J1 × V g) + 1) * Real.exp (3 * θ ^ 7 * m)) * θ ^ (ε * m / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    _ = _ := by rw [hcT]; push_cast; ring

/-- A family of contents, sorted by a size `m`; most relabellings are good for all of them. -/
lemma few_bad_all (hc : Fintype.card P = Fintype.card J1 * 2 ^ g) (hJ : 0 < Fintype.card J1) (ε : ℝ) (lo mmax : ℕ) (hlo : 0 < lo)
    (hmJ : mmax ≤ Fintype.card J1) (Cnt : ℕ → ℕ) (Fm : ℕ → Finset (P → Bool)) (hP : ∀ m, #(Fm m) ≤ Cnt m) (hz : ∀ m, ∀ x ∈ Fm m, zr x ≤ m)
    (hnum : ∑ m ∈ Icc lo mmax, (Cnt m : ℝ) * ((Fintype.card J1 * 2 ^ g + 1) * Real.exp (3 * (m / Fintype.card J1 : ℝ) ^ 7 * m) *
      (m / Fintype.card J1 : ℝ) ^ (ε * m / 2)) < 1 / 2) :
    (#{e : P ≃ J1 × V g | ∃ m ∈ Icc lo mmax, ∃ x ∈ Fm m, ε * m < crowded x e} : ℝ) * 2 < Fintype.card (P ≃ J1 × V g) := by
  classical
  have hE : (0 : ℝ) < Fintype.card (P ≃ J1 × V g) := by
    have : Nonempty (P ≃ J1 × V g) := ⟨Fintype.equivOfCardEq (by rw [hc]; simp)⟩
    exact_mod_cast Fintype.card_pos
  have h1 : ({e : P ≃ J1 × V g | ∃ m ∈ Icc lo mmax, ∃ x ∈ Fm m, ε * m < crowded x e} : Finset _) ⊆
      (Icc lo mmax).biUnion fun m => (Fm m).biUnion fun x => {e : P ≃ J1 × V g | ε * m < crowded x e} := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    obtain ⟨m, hm, x, hx, h⟩ := he
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨m, hm, x, hx, h⟩
  have h2 : (#{e : P ≃ J1 × V g | ∃ m ∈ Icc lo mmax, ∃ x ∈ Fm m, ε * m < crowded x e} : ℝ) ≤
      ∑ m ∈ Icc lo mmax, ∑ x ∈ Fm m, (#{e : P ≃ J1 × V g | ε * m < crowded x e} : ℝ) := by
    have := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun m _ => card_biUnion_le))
    exact_mod_cast this
  have h3 : ∑ m ∈ Icc lo mmax, ∑ x ∈ Fm m, (#{e : P ≃ J1 × V g | ε * m < crowded x e} : ℝ) ≤
      Fintype.card (P ≃ J1 × V g) * ∑ m ∈ Icc lo mmax, (Cnt m : ℝ) * ((Fintype.card J1 * 2 ^ g + 1) *
        Real.exp (3 * (m / Fintype.card J1 : ℝ) ^ 7 * m) * (m / Fintype.card J1 : ℝ) ^ (ε * m / 2)) := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    rw [mem_Icc] at hm
    refine (sum_le_sum fun x hx => few_bad hc hJ ε x m (by omega) (hz m x hx) (by omega)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h4 : (#(Fm m) : ℝ) ≤ Cnt m := by exact_mod_cast hP m
    calc _ ≤ (Cnt m : ℝ) * _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  have h5 := mul_lt_mul_of_pos_left hnum hE
  linarith

lemma few_bad_set (hc : Fintype.card P = Fintype.card J1 * 2 ^ g) (hJ : 0 < Fintype.card J1) (ε : ℝ) (lo mmax : ℕ) (hlo : 0 < lo)
    (hmJ : mmax ≤ Fintype.card J1) (Cnt : ℕ → ℕ) (Fm : ℕ → Finset (P → Bool)) (hP : ∀ m, #(Fm m) ≤ Cnt m) (hz : ∀ m, ∀ x ∈ Fm m, zr x ≤ m)
    (hnum : ∑ m ∈ Icc lo mmax, (Cnt m : ℝ) * ((Fintype.card J1 * 2 ^ g + 1) * Real.exp (3 * (m / Fintype.card J1 : ℝ) ^ 7 * m) *
      (m / Fintype.card J1 : ℝ) ^ (ε * m / 2)) < 1 / 2) :
    ∃ S : Finset (P ≃ J1 × V g), (#S : ℝ) * 2 < Fintype.card (P ≃ J1 × V g) ∧
      ∀ e ∉ S, ∀ m ∈ Icc lo mmax, ∀ x ∈ Fm m, (crowded x e : ℝ) ≤ ε * m := by
  refine ⟨_, few_bad_all hc hJ ε lo mmax hlo hmJ Cnt Fm hP hz hnum, fun e he m hm x hx => ?_⟩
  by_contra hcon
  exact he (mem_filter.2 ⟨mem_univ _, m, hm, x, hx, not_le.1 hcon⟩)

end relabel

end ShuffleSort
