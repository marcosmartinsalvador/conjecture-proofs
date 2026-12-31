import conjectures.shuffle_sorting.Bf

/-! Finite probability: independent zeros, and a random relabelling against independent zeros. -/

namespace ShuffleSort

open Finset

variable {W : Type*} [Fintype W]

/-- The weight of `x` when each place is a zero with probability `p`, independently. -/
def mu (p : ℝ) (x : W → Bool) : ℝ := ∏ w, if x w = false then p else 1 - p

lemma mu_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : W → Bool) : 0 ≤ mu p x :=
  prod_nonneg fun w _ => by split <;> linarith

lemma mu_eq (p : ℝ) (x : W → Bool) : mu p x = p ^ zr x * (1 - p) ^ (Fintype.card W - zr x) := by
  have h := zr_add_on x
  have h2 : Fintype.card W - zr x = on x := by omega
  rw [h2, mu, prod_ite, prod_const, prod_const]
  simp [zr, on]

lemma sum_prod_bool [DecidableEq W] (f : W → Bool → ℝ) : ∑ x : W → Bool, ∏ w, f w (x w) = ∏ w, ∑ b, f w b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The generating function of the number of zeros. -/
lemma sum_mu_pow [DecidableEq W] (p z : ℝ) : ∑ x : W → Bool, mu p x * z ^ zr x = (1 - p + p * z) ^ Fintype.card W := by
  have h : ∀ x : W → Bool, mu p x * z ^ zr x = ∏ w, (if x w = false then p * z else 1 - p) := by
    intro x
    rw [mu, zr, ← prod_const, ← prod_filter_mul_prod_filter_not univ (fun w => x w = false),
      ← prod_filter_mul_prod_filter_not univ (fun w => x w = false) (fun w => if x w = false then p * z else 1 - p)]
    have a1 : ∀ w ∈ ({w | x w = false} : Finset W), (if x w = false then p else 1 - p) = p := by
      intro w hw; simp at hw; simp [hw]
    have a2 : ∀ w ∈ ({w | ¬ x w = false} : Finset W), (if x w = false then p else 1 - p) = 1 - p := by
      intro w hw; simp at hw; simp [hw]
    have a3 : ∀ w ∈ ({w | x w = false} : Finset W), (if x w = false then p * z else 1 - p) = p * z := by
      intro w hw; simp at hw; simp [hw]
    have a4 : ∀ w ∈ ({w | ¬ x w = false} : Finset W), (if x w = false then p * z else 1 - p) = 1 - p := by
      intro w hw; simp at hw; simp [hw]
    rw [prod_congr rfl a1, prod_congr rfl a2, prod_congr rfl a3, prod_congr rfl a4]
    simp only [prod_const, mul_pow]
    ring
  simp only [h]
  rw [sum_prod_bool (fun _ b => if b = false then p * z else 1 - p)]
  simp

lemma sum_mu [DecidableEq W] (p : ℝ) : ∑ x : W → Bool, mu p x = 1 := by
  have := sum_mu_pow (W := W) p 1
  simpa using this

/-- Independent groups. -/
lemma sum_mu_prod {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A] (p : ℝ) (Φ : (A → Bool) → ℝ) :
    ∑ y : J × A → Bool, mu p y * ∏ j, Φ (fun a => y (j, a)) = (∑ x : A → Bool, mu p x * Φ x) ^ Fintype.card J := by
  rw [← (Equiv.curry J A Bool).symm.sum_comp]
  have h : ∀ y : J → A → Bool, mu p ((Equiv.curry J A Bool).symm y) * ∏ j, Φ (fun a => (Equiv.curry J A Bool).symm y (j, a)) =
      ∏ j, (mu p (y j) * Φ (y j)) := by
    intro y
    rw [prod_mul_distrib]
    congr 1
    unfold mu
    rw [Fintype.prod_prod_type]
    rfl
  simp only [h]
  have := Finset.prod_univ_sum (fun _ : J => (univ : Finset (A → Bool))) (fun _ x => mu p x * Φ x)
  rw [prod_const] at this
  simp only [Fintype.piFinset_univ] at this
  rw [← this, card_univ]

/-- The most likely number of zeros is the mean. -/
lemma mode_aux (n s : ℕ) (hs : s ≤ n) (j : ℕ) (hj : j ≤ n) :
    n.choose j * s ^ j * (n - s) ^ (n - j) ≤ n.choose s * s ^ s * (n - s) ^ (n - s) := by
  have step : ∀ j < n, (n.choose (j + 1) * s ^ (j + 1) * (n - s) ^ (n - (j + 1))) * ((j + 1) * (n - s)) =
      (n.choose j * s ^ j * (n - s) ^ (n - j)) * ((n - j) * s) := by
    intro j hj
    have h1 := Nat.choose_succ_right_eq n j
    have h2 : n - j = (n - (j + 1)) + 1 := by omega
    calc _ = (n.choose (j + 1) * (j + 1)) * s ^ (j + 1) * ((n - s) ^ (n - (j + 1)) * (n - s)) := by ring
      _ = _ := by rw [h1, ← pow_succ, ← h2]; ring
  rcases Nat.lt_or_ge s n with hsn | hsn
  swap
  · obtain rfl : s = n := le_antisymm hs hsn
    rcases Nat.lt_or_ge j s with h | h
    · rw [Nat.sub_self, zero_pow (by omega)]; simp
    · obtain rfl : j = s := le_antisymm hj h
      exact le_rfl
  have hpos : ∀ j, 0 < (j + 1) * (n - s) := fun j => Nat.mul_pos (by omega) (by omega)
  rcases Nat.le_total j s with h | h
  · suffices H : ∀ a, a ≤ s → n.choose (s - a) * s ^ (s - a) * (n - s) ^ (n - (s - a)) ≤ n.choose s * s ^ s * (n - s) ^ (n - s) by
      have := H (s - j) (by omega)
      rwa [Nat.sub_sub_self h] at this
    intro a
    induction a with
    | zero => intro _; exact le_rfl
    | succ c ih' =>
    intro hc
    have ih := ih' (by omega)
    obtain ⟨i, hi⟩ : ∃ i, i = s - (c + 1) := ⟨_, rfl⟩
    rw [show s - c = i + 1 by omega] at ih
    rw [← hi]
    clear ih' hj
    refine le_trans ?_ ih
    refine Nat.le_of_mul_le_mul_right ?_ (hpos i)
    rw [step i (by omega)]
    refine Nat.mul_le_mul_left _ ?_
    obtain ⟨a, rfl⟩ : ∃ a, s = i + 1 + a := ⟨s - (i + 1), by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = i + 1 + a + b := ⟨n - (i + 1 + a), by omega⟩
    rw [show i + 1 + a + b - (i + 1 + a) = b by omega, show i + 1 + a + b - i = 1 + a + b by omega]
    nlinarith [Nat.zero_le (a * b), Nat.zero_le a, Nat.zero_le (a * i), Nat.zero_le (a * a)]
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      refine le_trans ?_ (ih (by omega))
      refine Nat.le_of_mul_le_mul_right ?_ (hpos i)
      rw [step i (by omega)]
      refine Nat.mul_le_mul_left _ ?_
      obtain ⟨a, rfl⟩ : ∃ a, i = s + a := ⟨i - s, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = s + a + b := ⟨n - (s + a), by omega⟩
      rw [show s + a + b - s = a + b by omega, show s + a + b - (s + a) = b by omega]
      nlinarith [Nat.zero_le (a * b), Nat.zero_le a, Nat.zero_le (a * s), Nat.zero_le (a * a)]

lemma mode (n s : ℕ) (hs : s ≤ n) : n ^ n ≤ (n + 1) * (n.choose s * s ^ s * (n - s) ^ (n - s)) := by
  have h := add_pow s (n - s) n
  rw [Nat.add_sub_cancel' hs] at h
  rw [h]
  calc _ ≤ ∑ _j ∈ range (n + 1), (n.choose s * s ^ s * (n - s) ^ (n - s)) :=
        sum_le_sum fun j hj => by
          have := mode_aux n s hs j (by simp at hj; omega)
          calc _ = n.choose j * s ^ j * (n - s) ^ (n - j) := by push_cast; ring
            _ ≤ _ := this
    _ = _ := by simp

lemma card_zr_eq [DecidableEq W] (s : ℕ) : #{y : W → Bool | zr y = s} = (Fintype.card W).choose s := by
  rw [← card_univ (α := W), ← card_powersetCard]
  refine card_bij' (fun y _ => ({w | y w = false} : Finset W)) (fun S _ => fun w => decide (w ∉ S)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simpa [mem_powersetCard, zr] using hy
  · intro S hS
    rw [mem_powersetCard] at hS
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [zr, ← hS.2]
    congr 1
    ext w
    simp
  · intro y _
    funext w
    simp
  · intro S _
    ext w
    simp

variable {P T : Type*} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

omit [DecidableEq T] in
lemma exists_relabel (y y' : T → Bool) (h : zr y = zr y') : ∃ τ : T ≃ T, y' ∘ τ = y := by
  have h1 : on y = on y' := by have := zr_add_on y; have := zr_add_on y'; omega
  have hc : ∀ b, Fintype.card {t // y t = b} = Fintype.card {t // y' t = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases b
    · exact h
    · exact h1
  let τ : T ≃ T := (Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (hc b)).trans (Equiv.sigmaFiberEquiv y'))
  refine ⟨τ, funext fun t => ?_⟩
  exact ((Fintype.equivOfCardEq (hc (y t))) ⟨t, rfl⟩).2

/-- A random relabelling costs at most a factor `n + 1` against independent zeros with the same mean. -/
lemma avg_le (x : P → Bool) (hc : Fintype.card P = Fintype.card T) (hn : 0 < Fintype.card T) (f : (T → Bool) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ e : P ≃ T, f (x ∘ e.symm) ≤
      Fintype.card (P ≃ T) * (Fintype.card T + 1) * ∑ y, mu (zr x / Fintype.card T : ℝ) y * f y := by
  set n := Fintype.card T with hndef
  set s := zr x with hs
  have hsn : s ≤ n := by have := zr_add_on x; omega
  set p : ℝ := s / n with hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hnR]; exact_mod_cast hsn
  have hz : ∀ e : P ≃ T, zr (x ∘ e.symm) = s := fun e => zr_comp e.symm x
  let N : (T → Bool) → ℕ := fun y => #{e : P ≃ T | x ∘ e.symm = y}
  have hN : ∀ y y' : T → Bool, zr y = zr y' → N y ≤ N y' := by
    intro y y' h
    obtain ⟨τ, hτ⟩ := exists_relabel y y' h
    refine card_le_card_of_injOn (fun e => e.trans τ) ?_ ?_
    · intro e he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
      funext t
      have : (e.trans τ).symm t = e.symm (τ.symm t) := rfl
      simp only [Function.comp, this]
      have h2 := congrFun he (τ.symm t)
      simp only [Function.comp] at h2
      rw [h2, ← hτ]; simp
    · intro e _ e' _ h
      ext t
      have := congrArg (fun g : P ≃ T => g t) h
      simpa using this
  -- sum over fibres
  have h1 : ∑ e : P ≃ T, f (x ∘ e.symm) = ∑ y ∈ ({y : T → Bool | zr y = s} : Finset _), (N y : ℝ) * f y := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := ({y : T → Bool | zr y = s} : Finset _)) (g := fun e : P ≃ T => x ∘ e.symm)
      (fun e _ => by simp [hz e])]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl (g := fun _ => f y) (fun e he => by simp only [mem_filter] at he; rw [he.2])]
    simp [N]
  have h2 : (Fintype.card (P ≃ T) : ℝ) = ∑ y ∈ ({y : T → Bool | zr y = s} : Finset _), (N y : ℝ) := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (P ≃ T))) (t := ({y : T → Bool | zr y = s} : Finset _))
      (f := fun e : P ≃ T => x ∘ e.symm) (fun e _ => by simp [hz e])
    rw [card_univ] at this
    rw [this]; push_cast; rfl
  obtain ⟨y0, hy0⟩ : ∃ y0 : T → Bool, zr y0 = s := by
    exact ⟨x ∘ (Fintype.equivOfCardEq hc).symm, hz _⟩
  have h3 : ∀ y ∈ ({y : T → Bool | zr y = s} : Finset _), (N y : ℝ) = N y0 := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    exact_mod_cast le_antisymm (hN y y0 (by omega)) (hN y0 y (by omega))
  rw [sum_congr rfl h3, sum_const, card_zr_eq, nsmul_eq_mul, ← hndef] at h2
  rw [h1, sum_congr rfl (fun y hy => by rw [h3 y hy]), ← mul_sum, h2]
  set w : ℝ := p ^ s * (1 - p) ^ (n - s) with hw
  have h4 : ∑ y ∈ ({y : T → Bool | zr y = s} : Finset _), w * f y ≤ ∑ y, mu p y * f y := by
    refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_))
      (sum_le_univ_sum_of_nonneg fun y => mul_nonneg (mu_nonneg hp0 hp1 y) (hf y))
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [mu_eq, hy]
  rw [← mul_sum] at h4
  have h5 : 1 ≤ ((n : ℝ) + 1) * (n.choose s * w) := by
    have h6 := mode n s hsn
    have h7 : ((n : ℝ)) ^ n ≤ (n + 1) * (n.choose s * (s : ℝ) ^ s * (n - s : ℝ) ^ (n - s)) := by
      have : (((n - s : ℕ)) : ℝ) = (n : ℝ) - s := by push_cast [Nat.cast_sub hsn]; rfl
      rw [← this]; exact_mod_cast h6
    have h8 : w * (n : ℝ) ^ n = (s : ℝ) ^ s * (n - s : ℝ) ^ (n - s) := by
      have e1 : (n : ℝ) ^ n = (n : ℝ) ^ s * (n : ℝ) ^ (n - s) := by rw [← pow_add]; congr 1; omega
      rw [hw, e1]
      have e2 : p * n = s := by rw [hp]; field_simp
      have e3 : (1 - p) * n = n - s := by rw [sub_mul, e2, one_mul]
      calc _ = (p * n) ^ s * ((1 - p) * n) ^ (n - s) := by rw [mul_pow, mul_pow]; ring
        _ = _ := by rw [e2, e3]
    have h9 : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    have : 1 * (n : ℝ) ^ n ≤ (((n : ℝ) + 1) * (n.choose s * w)) * (n : ℝ) ^ n := by
      calc 1 * (n : ℝ) ^ n ≤ (n + 1) * (n.choose s * (s : ℝ) ^ s * (n - s : ℝ) ^ (n - s)) := by rw [one_mul]; exact h7
        _ = ((n : ℝ) + 1) * (n.choose s * (w * (n : ℝ) ^ n)) := by rw [h8]; ring
        _ = _ := by ring
    exact le_of_mul_le_mul_right this h9
  set A := ∑ y ∈ ({y : T → Bool | zr y = s} : Finset _), f y with hA
  have hA0 : 0 ≤ A := sum_nonneg fun y _ => hf y
  have hN0 : (0 : ℝ) ≤ N y0 := by positivity
  calc (N y0 : ℝ) * A ≤ (N y0 : ℝ) * A * (((n : ℝ) + 1) * (n.choose s * w)) := le_mul_of_one_le_right (by positivity) h5
    _ = (n.choose s * N y0) * (n + 1) * (w * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end ShuffleSort
