import conjectures.queue_by_stack.Ent4

/-!
# Entropy toolkit, part 5: binary digits on `Pt m`

Bits are numbered `1, …, m`, most significant first (the set-up and entropy part of the written proof).
* `bitB j x`: the bit `b_j` of `x`.
* `lowB k x`: the bits `b_{k+1}, …, b_m` of `x`, as the number `x mod 2^(m-k)`.

Uniformity of `X_j` and of `Y_j` (for a bijective rank `Y`), the partition identities that
the chain rules need, the factorisation of `chi r`, and its truncation to `X_k`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4

noncomputable section

namespace Ent5

variable {m : ℕ}

/-- The bit `b_j` of `x` (`1 ≤ j ≤ m`). -/
def bitB (j : ℕ) (x : Pt m) : ℕ := (x.val / 2 ^ (m - j)) % 2

/-- The bits `b_{k+1}, …, b_m` of `x`. -/
def lowB (k : ℕ) (x : Pt m) : ℕ := x.val % 2 ^ (m - k)

/-! ## Arithmetic of prefixes -/

theorem Xb_zero (x : Pt m) : Xb 0 x = 0 := by
  unfold Xb
  simp only [Nat.sub_zero]
  exact Nat.div_eq_of_lt (ZMod.val_lt x)

theorem Xb_lt {j : ℕ} (hj : j ≤ m) (x : Pt m) : Xb j x < 2 ^ j := by
  unfold Xb
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show j + (m - j) = m by omega]
  exact ZMod.val_lt x

theorem Xb_eq_div {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) (x : Pt m) :
    Xb j x = Xb k x / 2 ^ (k - j) := by
  unfold Xb
  rw [Nat.div_div_eq_div_mul, ← pow_add, show m - k + (k - j) = m - j by omega]

theorem Yb_eq_div (Y : Pt m → ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) (x : Pt m) :
    Yb Y j x = Yb Y k x / 2 ^ (k - j) := by
  unfold Yb
  rw [Nat.div_div_eq_div_mul, ← pow_add, show m - k + (k - j) = m - j by omega]

theorem bitB_lt (j : ℕ) (x : Pt m) : bitB j x < 2 := by
  exact Nat.mod_lt _ two_pos

theorem Xb_succ {j : ℕ} (hj : j + 1 ≤ m) (x : Pt m) : Xb (j + 1) x = 2 * Xb j x + bitB (j + 1) x := by
  have h1 : Xb j x = Xb (j + 1) x / 2 := by
    rw [Xb_eq_div (Nat.le_succ j) hj x]; simp
  have h2 : bitB (j + 1) x = Xb (j + 1) x % 2 := rfl
  rw [h1, h2]
  exact (Nat.div_add_mod _ _).symm

/-! ## Partition identities -/

/-- `X_{j+1}` and `(X_j, b_{j+1})` have the same fibres. -/
theorem Xb_succ_iff {j : ℕ} (hj : j + 1 ≤ m) (x y : Pt m) :
    Xb (j + 1) x = Xb (j + 1) y ↔ pr (Xb j) (bitB (j + 1)) x = pr (Xb j) (bitB (j + 1)) y := by
  have h1 : ∀ z : Pt m, Xb j z = Xb (j + 1) z / 2 := fun z => by
    rw [Xb_eq_div (Nat.le_succ j) hj z]; simp
  have h2 : ∀ z : Pt m, bitB (j + 1) z = Xb (j + 1) z % 2 := fun z => rfl
  simp only [pr, Prod.mk.injEq, h1, h2]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩; omega

/-- `(X_a, lowB (k+1), b_{k+1})` and `(X_a, lowB k)` have the same fibres, for `a ≤ k`. -/
theorem lowB_succ_iff {a k : ℕ} (hak : a ≤ k) (hk : k + 1 ≤ m) (x y : Pt m) :
    pr (pr (Xb a) (lowB (k + 1))) (bitB (k + 1)) x =
        pr (pr (Xb a) (lowB (k + 1))) (bitB (k + 1)) y ↔
      pr (Xb a) (lowB k) x = pr (Xb a) (lowB k) y := by
  have he : m - k = (m - (k + 1)) + 1 := by omega
  have key : ∀ z : Pt m, lowB k z =
      lowB (k + 1) z + 2 ^ (m - (k + 1)) * bitB (k + 1) z := by
    intro z; unfold lowB bitB; rw [he]; exact Nat.mod_pow_succ
  have k1 : ∀ z : Pt m, lowB (k + 1) z = lowB k z % 2 ^ (m - (k + 1)) := by
    intro z; unfold lowB; rw [he, Nat.mod_mod_of_dvd]; exact pow_dvd_pow 2 (Nat.le_succ _)
  have k2 : ∀ z : Pt m, bitB (k + 1) z = lowB k z / 2 ^ (m - (k + 1)) := by
    intro z; unfold lowB bitB; rw [he, pow_succ, Nat.mod_mul_right_div_self]
  simp only [pr, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, by rw [key, key y, hb, hc]⟩
  · rintro ⟨ha, hb⟩; exact ⟨⟨ha, by rw [k1, k1 y, hb]⟩, by rw [k2, k2 y, hb]⟩

theorem lowB_self (x : Pt m) : lowB m x = 0 := by
  unfold lowB; simp [Nat.mod_one]

/-- `(X_a, lowB a)` determines the point. -/
theorem pr_Xb_lowB_injective (a : ℕ) : Function.Injective (pr (Xb a) (lowB a) : Pt m → ℕ × ℕ) := by
  intro x y h
  simp only [pr, Prod.mk.injEq] at h
  apply ZMod.val_injective
  unfold Xb lowB at h
  rw [← Nat.div_add_mod x.val (2 ^ (m - a)), ← Nat.div_add_mod y.val (2 ^ (m - a)), h.1, h.2]

/-- Adding `2^e` to a number whose bit at `2^e` is `0`. -/
private theorem add_pow_bits (n e : ℕ) (h0 : n / 2 ^ e % 2 = 0) :
    (n + 2 ^ e) / 2 ^ e % 2 = 1 ∧ (n + 2 ^ e) % 2 ^ e = n % 2 ^ e ∧
      (n + 2 ^ e) / 2 ^ e / 2 = n / 2 ^ e / 2 := by
  have h1 : (n + 2 ^ e) / 2 ^ e = n / 2 ^ e + 1 := Nat.add_div_right n (by positivity)
  refine ⟨?_, Nat.add_mod_right n _, ?_⟩ <;> rw [h1] <;> omega

private theorem div_split (n e c : ℕ) : n / 2 ^ (e + 1 + c) = n / 2 ^ e / 2 / 2 ^ c := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, pow_add, pow_succ, mul_assoc]

/-- The data `(X_a, lowB (k+1), b_{k+1})` of `x` in terms of `x.val`. -/
private theorem data_eq {a k : ℕ} (hak : a ≤ k) (hk : k + 1 ≤ m) (x : Pt m) :
    Xb a x = x.val / 2 ^ (m - (k + 1)) / 2 / 2 ^ (k - a) ∧
      lowB (k + 1) x = x.val % 2 ^ (m - (k + 1)) ∧
      bitB (k + 1) x = x.val / 2 ^ (m - (k + 1)) % 2 := by
  refine ⟨?_, rfl, rfl⟩
  unfold Xb
  rw [← div_split, show m - (k + 1) + 1 + (k - a) = m - a by omega]

private theorem val_add_pow {e : ℕ} (y : Pt m) (h : y.val + 2 ^ e < 2 ^ m) :
    (y + ((2 ^ e : ℕ) : Pt m)).val = y.val + 2 ^ e := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 ^ e < 2 ^ m),
    Nat.mod_eq_of_lt h]

/-- On each fibre of `(X_a, lowB (k+1))` with `a ≤ k` the bit `b_{k+1}` is fair. -/
theorem even_split {a k : ℕ} (hak : a ≤ k) (hk : k + 1 ≤ m) (x : Pt m) :
    2 * (univ.filter fun y : Pt m => pr (Xb a) (lowB (k + 1)) y = pr (Xb a) (lowB (k + 1)) x ∧
        bitB (k + 1) y = 0).card = fibreCard (pr (Xb a) (lowB (k + 1))) x := by
  set e := m - (k + 1) with he
  have hd := fun z => data_eq (m := m) hak hk z
  set F := univ.filter fun y : Pt m => pr (Xb a) (lowB (k + 1)) y = pr (Xb a) (lowB (k + 1)) x
  have hF : ∀ y, y ∈ F ↔ Xb a y = Xb a x ∧ lowB (k + 1) y = lowB (k + 1) x := by
    intro y; simp [F, pr]
  set F0 := univ.filter fun y : Pt m =>
    pr (Xb a) (lowB (k + 1)) y = pr (Xb a) (lowB (k + 1)) x ∧ bitB (k + 1) y = 0
  set F1 := F.filter fun y => ¬ bitB (k + 1) y = 0
  have hsplit : F0.card + F1.card = F.card := by
    rw [← card_filter_add_card_filter_not (s := F) (fun y => bitB (k + 1) y = 0)]
    congr 2
    ext y; simp [F0, F]
  have hm : 2 ^ m = 2 ^ e * (2 * 2 ^ k) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ e := by positivity
  -- the map `y ↦ y + 2^e` sends `F0` into `F1`
  have h01 : F0.card ≤ F1.card := by
    refine card_le_card_of_injOn (fun y => y + ((2 ^ e : ℕ) : Pt m)) ?_ ?_
    · intro y hy
      simp only [F0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
      have hy' := (hF y).1 (by simpa [F, pr] using hy.1)
      have hb : y.val / 2 ^ e % 2 = 0 := by rw [← (hd y).2.2]; exact hy.2
      have hlt : y.val + 2 ^ e < 2 ^ m := by
        have h1 : y.val / 2 ^ e < 2 * 2 ^ k := by
          rw [Nat.div_lt_iff_lt_mul hpos, mul_comm, ← hm]; exact ZMod.val_lt y
        have h2 : (y.val + 2 ^ e) / 2 ^ e < 2 * 2 ^ k := by
          rw [Nat.add_div_right _ hpos]; omega
        rwa [Nat.div_lt_iff_lt_mul hpos, mul_comm, ← hm] at h2
      obtain ⟨c1, c2, c3⟩ := add_pow_bits y.val e hb
      have hv := val_add_pow (e := e) y hlt
      simp only [F1, coe_filter, Set.mem_ofPred_eq]
      rw [hF, (hd _).1, (hd _).2.1, (hd _).2.2, hv, ← hy'.1, ← hy'.2, (hd y).1, (hd y).2.1]
      exact ⟨⟨by rw [c3], c2⟩, by rw [c1]; omega⟩
    · intro y _ z _ h; exact add_right_cancel h
  have h10 : F1.card ≤ F0.card := by
    refine card_le_card_of_injOn (fun y => y - ((2 ^ e : ℕ) : Pt m)) ?_ ?_
    · intro y hy
      simp only [F1, coe_filter, Set.mem_ofPred_eq] at hy
      have hy' := (hF y).1 hy.1
      have hb : y.val / 2 ^ e % 2 = 1 := by rw [← (hd y).2.2]; have := bitB_lt (k + 1) y; omega
      have hge : 2 ^ e ≤ y.val := by
        by_contra hc
        rw [Nat.div_eq_of_lt (by omega)] at hb; simp at hb
      have hlt : 2 ^ e < 2 ^ m := lt_of_le_of_lt hge (ZMod.val_lt y)
      have hv : (y - ((2 ^ e : ℕ) : Pt m)).val = y.val - 2 ^ e := by
        rw [ZMod.val_sub (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact hge),
          ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hb0 : (y.val - 2 ^ e) / 2 ^ e % 2 = 0 := by
        have : (y.val - 2 ^ e + 2 ^ e) / 2 ^ e = (y.val - 2 ^ e) / 2 ^ e + 1 :=
          Nat.add_div_right _ hpos
        rw [Nat.sub_add_cancel hge] at this; omega
      obtain ⟨c1, c2, c3⟩ := add_pow_bits (y.val - 2 ^ e) e hb0
      rw [Nat.sub_add_cancel hge] at c1 c2 c3
      simp only [F0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, pr, Prod.mk.injEq]
      rw [(hd _).1, (hd _).2.1, (hd _).2.2, hv, ← hy'.1, ← hy'.2, (hd y).1, (hd y).2.1]
      exact ⟨⟨by rw [c3], c2.symm⟩, hb0⟩
    · intro y _ z _ h; exact sub_left_injective h
  unfold fibreCard
  change 2 * F0.card = F.card
  omega

/-! ## Uniformity -/

private theorem mem_Ico_iff_div {n d q : ℕ} (hd : 0 < d) : n / d = q ↔ n ∈ Ico (q * d) ((q + 1) * d) := by
  rw [mem_Ico]
  constructor
  · rintro rfl
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n hd
    refine ⟨Nat.div_mul_le_self n d, ?_⟩
    rw [add_mul, one_mul]; linarith [mul_comm d (n / d)]
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).2 h2)
    · exact (Nat.le_div_iff_mul_le hd).2 h1

private theorem image_univ_eq (f : Pt m → ℕ) (hf : Function.Injective f) (hlt : ∀ x, f x < 2 ^ m) :
    univ.image f = range (2 ^ m) := by
  apply eq_of_subset_of_card_le
  · intro n hn; obtain ⟨y, _, rfl⟩ := mem_image.1 hn; exact mem_range.2 (hlt y)
  · rw [card_image_of_injective _ hf, card_range, card_univ, ZMod.card]

private theorem card_filter_div (f : Pt m → ℕ) (hf : Function.Injective f) (hlt : ∀ x, f x < 2 ^ m)
    {d q : ℕ} (hd : 0 < d) (hq : (q + 1) * d ≤ 2 ^ m) :
    (univ.filter fun y => f y / d = q).card = d := by
  rw [← card_image_of_injective _ hf, ← filter_image (p := fun n => n / d = q),
    image_univ_eq f hf hlt]
  have : (range (2 ^ m)).filter (fun n => n / d = q) = Ico (q * d) ((q + 1) * d) := by
    ext n
    simp only [mem_filter, mem_range]
    rw [mem_Ico_iff_div hd]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨lt_of_lt_of_le (mem_Ico.1 h).2 hq, h⟩
  rw [this, Nat.card_Ico]
  rw [add_mul, one_mul]; omega

private theorem ent_of_fibreCard {α : Type} [DecidableEq α] (W : Pt m → α) {j : ℕ} (hj : j ≤ m)
    (h : ∀ x, fibreCard W x = 2 ^ (m - j)) : ent W = j := by
  unfold ent
  have hx : ∀ x, Real.logb 2 ((2 ^ m : ℝ) / (fibreCard W x : ℝ)) = j := by
    intro x
    rw [h x, show (2 : ℝ) ^ m = 2 ^ j * 2 ^ (m - j) by rw [← pow_add]; congr 1; omega]
    push_cast
    rw [mul_div_cancel_right₀ _ (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  simp only [hx, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

theorem fibreCard_Xb {j : ℕ} (hj : j ≤ m) (x : Pt m) : fibreCard (Xb j) x = 2 ^ (m - j) := by
  unfold fibreCard
  have hq : (Xb j x + 1) * 2 ^ (m - j) ≤ 2 ^ m := by
    calc (Xb j x + 1) * 2 ^ (m - j) ≤ 2 ^ j * 2 ^ (m - j) :=
          Nat.mul_le_mul_right _ (Xb_lt hj x)
      _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
  exact card_filter_div (fun y : Pt m => y.val) (ZMod.val_injective _) ZMod.val_lt (by positivity) hq

theorem ent_Xb {j : ℕ} (hj : j ≤ m) : ent (Xb j : Pt m → ℕ) = j := by
  exact ent_of_fibreCard _ hj (fibreCard_Xb hj)

theorem fibreCard_Yb (Y : Pt m → ℕ) (hY : Function.Injective Y) (hlt : ∀ x, Y x < 2 ^ m)
    {j : ℕ} (hj : j ≤ m) (x : Pt m) : fibreCard (Yb Y j) x = 2 ^ (m - j) := by
  unfold fibreCard
  have hq : (Yb Y j x + 1) * 2 ^ (m - j) ≤ 2 ^ m := by
    have hl : Yb Y j x < 2 ^ j := by
      unfold Yb
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show j + (m - j) = m by omega]
      exact hlt x
    calc (Yb Y j x + 1) * 2 ^ (m - j) ≤ 2 ^ j * 2 ^ (m - j) := Nat.mul_le_mul_right _ hl
      _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
  exact card_filter_div Y hY hlt (by positivity) hq

theorem ent_Yb (Y : Pt m → ℕ) (hY : Function.Injective Y) (hlt : ∀ x, Y x < 2 ^ m)
    {j : ℕ} (hj : j ≤ m) : ent (Yb Y j) = j := by
  exact ent_of_fibreCard _ hj (fibreCard_Yb Y hY hlt hj)

/-- On a fibre of `Y_a`, the prefix `Y_t` takes at most `2^(t-a)` values. -/
theorem nvals_Yb_le (Y : Pt m → ℕ) {a t : ℕ} (hat : a ≤ t) (ht : t ≤ m) (x : Pt m) :
    nvals (Yb Y t) (Yb Y a) x ≤ 2 ^ (t - a) := by
  unfold nvals
  set q := Yb Y a x
  calc _ ≤ (Ico (q * 2 ^ (t - a)) ((q + 1) * 2 ^ (t - a))).card := by
        apply card_le_card
        intro n hn
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hn
        rw [mem_filter] at hy
        rw [← mem_Ico_iff_div (by positivity), ← Yb_eq_div Y hat ht]
        exact hy.2
    _ = 2 ^ (t - a) := by rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

/-! ## The character -/

/-- `chi r = (-1)^{b_{r+1}} · (a phase depending only on the later bits)`. -/
theorem chi_eq {r : ℕ} (hr : r + 1 ≤ m) (x : Pt m) :
    chi r x = (-1 : ℂ) ^ bitB (r + 1) x *
      Complex.exp (2 * Real.pi * Complex.I * (lowB (r + 1) x : ℂ) / (2 ^ (m - r) : ℂ)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold chi bitB lowB
  rw [show r + 1 + e - (r + 1) = e by omega, show r + 1 + e - r = e + 1 by omega]
  set n := x.val
  set X := n / 2 ^ e / 2
  set b := n / 2 ^ e % 2
  set l := n % 2 ^ e
  have hnat : n = 2 ^ e * (2 * X + b) + l := by
    have h1 := Nat.div_add_mod n (2 ^ e)
    have h2 := Nat.div_add_mod (n / 2 ^ e) 2
    rw [← h2] at h1
    exact h1.symm
  have hn : (n : ℂ) = 2 ^ e * (2 * (X : ℂ) + (b : ℂ)) + (l : ℂ) := by
    rw [hnat]; push_cast; ring
  have harg : 2 * Real.pi * Complex.I * ((2 ^ r * n : ℕ) : ℂ) / (2 ^ (r + 1 + e) : ℂ) =
      (X : ℂ) * (2 * Real.pi * Complex.I) + (b : ℂ) * (Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * (l : ℂ) / (2 ^ (e + 1) : ℂ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hn]
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, one_mul]

theorem norm_chi (r : ℕ) (x : Pt m) : ‖chi r x‖ = 1 := by
  unfold chi
  have : 2 * Real.pi * Complex.I * ((2 ^ r * x.val : ℕ) : ℂ) / (2 ^ m : ℂ) =
      ((2 * Real.pi * ((2 ^ r * x.val : ℕ) : ℝ) / 2 ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Truncating `chi r` to the first `k` bits costs at most `2π 2^r / 2^k`. -/
theorem norm_chi_sub_trunc {k : ℕ} (hk : k ≤ m) (r : ℕ) (x : Pt m) :
    ‖chi r x - Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * Xb k x : ℕ) : ℂ) / (2 ^ k : ℂ))‖
      ≤ 2 * Real.pi * 2 ^ r / 2 ^ k := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hc : k + c - k = c := by omega
  set n := x.val
  set X := Xb k x
  set l := n % 2 ^ c
  have hX : X = n / 2 ^ c := by simp only [X, Xb, hc]; rfl
  have hnat : n = 2 ^ c * X + l := by rw [hX]; exact (Nat.div_add_mod n _).symm
  have hl : l < 2 ^ c := Nat.mod_lt _ (by positivity)
  set θ : ℝ := 2 * Real.pi * 2 ^ r * (l : ℝ) / 2 ^ (k + c)
  set T := Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * X : ℕ) : ℂ) / (2 ^ k : ℂ))
  have hsplit : chi r x = T * Complex.exp (Complex.I * (θ : ℂ)) := by
    unfold chi
    rw [← Complex.exp_add]
    congr 1
    have hn : (n : ℂ) = 2 ^ c * (X : ℂ) + (l : ℂ) := by rw [hnat]; push_cast; ring
    simp only [θ]
    push_cast
    rw [hn]
    field_simp
    ring
  have hT : ‖T‖ = 1 := by
    have : 2 * Real.pi * Complex.I * ((2 ^ r * X : ℕ) : ℂ) / (2 ^ k : ℂ) =
        ((2 * Real.pi * ((2 ^ r * X : ℕ) : ℝ) / 2 ^ k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [T]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hθ0 : 0 ≤ θ := by positivity
  have hθ : θ ≤ 2 * Real.pi * 2 ^ r / 2 ^ k := by
    simp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have hl' : (l : ℝ) ≤ 2 ^ c := by exact_mod_cast hl.le
    have : 0 ≤ 2 * Real.pi * 2 ^ r * (2 : ℝ) ^ k := by positivity
    nlinarith
  rw [hsplit, show T * Complex.exp (Complex.I * (θ : ℂ)) - T =
    T * (Complex.exp (Complex.I * (θ : ℂ)) - 1) by ring, norm_mul, hT, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg hθ0]
  exact hθ

end Ent5

end

end QueueByStack.Analysis
