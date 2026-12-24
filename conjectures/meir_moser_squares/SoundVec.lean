import conjectures.meir_moser_squares.SoundWords
import conjectures.meir_moser_squares.Stop

/-!
**The checker is right, part 6**: numbers in base `2^96` as vectors of 32 fields.
-/

namespace MeirMoser.Check

open Finset

/-- The number with the fields `f 0, ..., f (n - 1)` in base `y`. -/
def vec (y n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ m ∈ range n, f m * y ^ m

section
variable {y : ℕ}

theorem vec_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ m < n, f m = g m) : vec y n f = vec y n g :=
  sum_congr rfl fun m hm => by rw [h m (mem_range.1 hm)]
theorem vec_add (n : ℕ) (f g : ℕ → ℕ) : vec y n f + vec y n g = vec y n fun m => f m + g m := by
  simp only [vec, add_mul, sum_add_distrib]
theorem vec_mul (n c : ℕ) (f : ℕ → ℕ) : c * vec y n f = vec y n fun m => c * f m := by
  simp only [vec, mul_sum, mul_assoc]
theorem vec_split (a b : ℕ) (f : ℕ → ℕ) : vec y (a + b) f = vec y a f + y ^ a * vec y b fun m => f (a + m) := by
  simp only [vec, sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ => by rw [pow_add]; ring

theorem vec_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ m < n, f m < y) : vec y n f < y ^ n := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    have h1 := ih fun m hm => h m (by omega)
    have h2 := h n (by omega)
    have e : vec y (n + 1) f = vec y n f + f n * y ^ n := sum_range_succ _ _
    have h3 : (f n + 1) * y ^ n ≤ y * y ^ n := Nat.mul_le_mul_right _ h2
    rw [e, pow_succ']
    nlinarith

/-- Cut out fields. -/
theorem vec_cut {a b n : ℕ} {f : ℕ → ℕ} (hy : 0 < y) (hn : a + b ≤ n) (h : ∀ m < a + b, f m < y) :
    vec y n f / y ^ a % y ^ b = vec y b fun m => f (a + m) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_assoc, vec_split, Nat.add_mul_div_left _ _ (pow_pos hy a), Nat.div_eq_of_lt (vec_lt fun m hm => h m (by omega)), zero_add, vec_split,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (vec_lt fun m hm => h (a + m) (by omega))]

/-- A shifted row of ones. -/
theorem ones_shift (n i : ℕ) (hi : i ≤ n) : y ^ i * (vec y n fun _ => 1) = (∑ m ∈ Ico i n, y ^ m) + y ^ n * vec y i fun _ => 1 := by
  have h1 : vec y (i + n) (fun _ => 1) = vec y (n + i) fun _ => 1 := by rw [add_comm]
  rw [vec_split, vec_split] at h1
  have h2 : vec y n (fun _ => 1) = vec y i (fun _ => 1) + ∑ m ∈ Ico i n, y ^ m := by
    simp only [vec, one_mul]; exact (sum_range_add_sum_Ico _ hi).symm
  omega

/-- Sums from the lowest field on. -/
theorem pre_core {f : ℕ → ℕ} (n b : ℕ) (h : ∀ m < n, ∑ i ∈ range (m + 1), f i < y) :
    vec y n f * vec y n (fun _ => 1) % y ^ n + b * vec y n (fun _ => 1) = vec y n fun m => b + ∑ i ∈ range (m + 1), f i := by
  have h1 : vec y n f * vec y n (fun _ => 1) = vec y n (fun m => ∑ i ∈ range (m + 1), f i) + y ^ n * ∑ i ∈ range n, f i * vec y i fun _ => 1 := by
    calc vec y n f * vec y n (fun _ => 1) = ∑ i ∈ range n, f i * (y ^ i * vec y n fun _ => 1) := by
          rw [vec, sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ range n, (f i * (∑ m ∈ Ico i n, y ^ m) + y ^ n * (f i * vec y i fun _ => 1)) :=
          sum_congr rfl fun i hi => by rw [ones_shift n i (mem_range.1 hi).le]; ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          congr 1
          simp only [vec, mul_sum, sum_mul]
          rw [sum_sigma', sum_sigma']
          refine sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨a, b⟩ hp; simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢; omega
          · rintro ⟨a, b⟩ hp; simp only [mem_sigma, mem_range, mem_Ico] at hp ⊢; omega
          · rintro ⟨a, b⟩ _; rfl
          · rintro ⟨a, b⟩ _; rfl
          · rintro ⟨a, b⟩ _; rfl
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (vec_lt h), vec_mul, vec_add]
  exact vec_congr fun m _ => by ring

theorem vec_le {n M : ℕ} {f : ℕ → ℕ} (h : ∀ m < n, f m ≤ M) : vec y n f ≤ M * vec y n fun _ => 1 := by
  rw [vec_mul]
  exact sum_le_sum fun m hm => Nat.mul_le_mul_right _ (by simpa using h m (mem_range.1 hm))

theorem vec_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ → ℕ) : ∑ i ∈ s, vec y n (f i) = vec y n fun m => ∑ i ∈ s, f i m := by
  simp only [vec, sum_mul]; exact sum_comm

/-- Sixteen fields added up at a time. -/
theorem mid16_core {F : ℕ → ℕ} {M : ℕ} (hy : 0 < y) (hM : 16 * M < y) (h : ∀ m < 64, F m ≤ M) :
    vec y 64 F * vec y 16 (fun _ => 1) / y ^ 15 % y ^ 32 = vec y 32 fun m => ∑ j ∈ range 16, F (j + m) := by
  -- one shift
  have h1 : ∀ j ∈ range 16, vec y 64 F * y ^ (15 - j) = y ^ (15 - j) * vec y j F + y ^ 15 * vec y 32 (fun m => F (j + m)) +
      y ^ 15 * y ^ 32 * vec y (32 - j) fun m => F (j + (32 + m)) := by
    intro j hj
    have hj := mem_range.1 hj
    have e : vec y 64 F = vec y (j + (32 + (32 - j))) F := by rw [show j + (32 + (32 - j)) = 64 by omega]
    have e2 : y ^ 15 = y ^ (15 - j) * y ^ j := by rw [← pow_add, show 15 - j + j = 15 by omega]
    rw [e, vec_split, vec_split, e2]
    generalize vec y j F = u₁
    generalize vec y 32 (fun m => F (j + m)) = u₂
    generalize vec y (32 - j) (fun m => F (j + (32 + m))) = u₃
    generalize y ^ (15 - j) = A
    generalize y ^ j = B
    generalize y ^ 32 = C
    ring
  have h2 : vec y 64 F * vec y 16 (fun _ => 1) = ∑ j ∈ range 16, vec y 64 F * y ^ (15 - j) := by
    have h0 : ∑ j ∈ range 16, y ^ (15 - j) = vec y 16 fun _ => 1 := by
      unfold vec; simp only [one_mul]
      exact sum_range_reflect (fun j => y ^ j) 16
    rw [← mul_sum, h0]
  have h3 : ∑ j ∈ range 16, y ^ (15 - j) * vec y j F < y ^ 15 := by
    have a1 : ∀ j ∈ range 16, y ^ (15 - j) * vec y j F ≤ M * vec y 15 fun _ => 1 := by
      intro j hj
      have hj := mem_range.1 hj
      have b1 : vec y j F ≤ M * vec y j fun _ => 1 := vec_le fun m hm => h m (by omega)
      have b2 : y ^ (15 - j) * vec y j (fun _ => 1) ≤ vec y 15 fun _ => 1 := by
        have : vec y 15 (fun _ => 1) = vec y ((15 - j) + j) fun _ => 1 := by rw [show 15 - j + j = 15 by omega]
        rw [this, vec_split]; exact Nat.le_add_left _ _
      calc y ^ (15 - j) * vec y j F ≤ y ^ (15 - j) * (M * vec y j fun _ => 1) := Nat.mul_le_mul_left _ b1
        _ = M * (y ^ (15 - j) * vec y j fun _ => 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ b2
    refine (sum_le_sum a1).trans_lt ?_
    rw [sum_const, card_range, smul_eq_mul, ← mul_assoc, vec_mul]
    exact vec_lt fun m _ => by simpa using hM
  have h4 : ∀ m < 32, ∑ j ∈ range 16, F (j + m) < y := by
    intro m hm
    refine (sum_le_card_nsmul _ _ M fun j hj => h _ (by have := mem_range.1 hj; omega)).trans_lt ?_
    simpa using hM
  rw [h2, sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, vec_sum, add_assoc, mul_assoc, ← mul_add,
    Nat.add_mul_div_left _ _ (pow_pos hy 15), Nat.div_eq_of_lt h3, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (vec_lt h4)]

/-- One field. -/
theorem vec_digit {n m : ℕ} {f : ℕ → ℕ} (hy : 0 < y) (hm : m < n) (h : ∀ i ≤ m, f i < y) : vec y n f / y ^ m % y = f m := by
  have := vec_cut (a := m) (b := 1) (n := n) (f := f) hy (by omega) fun i hi => h i (by omega)
  simpa [vec] using this

end

theorem Y_pos : 0 < Y := by positivity
theorem YY_eq : YY = Y ^ 32 := by decide +kernel
theorem Y31_eq : Y31 = Y ^ 31 := by decide +kernel
theorem Y15_eq : Y15 = Y ^ 15 := by decide +kernel
theorem ON_eq : ON = vec Y 32 fun _ => 1 := by decide +kernel
theorem ON16_eq : ON16 = vec Y 16 fun _ => 1 := by decide +kernel
theorem ON8_eq : ON8 = vec Y 8 fun _ => 1 := by decide +kernel
theorem HI_eq : HI = vec Y 32 fun _ => 2 ^ 95 := by decide +kernel

theorem pre_eq {f : ℕ → ℕ} {b : ℕ} (h : ∀ m < 32, ∑ i ∈ range (m + 1), f i < Y) : pre (vec Y 32 f) b = vec Y 32 fun m => b + ∑ i ∈ range (m + 1), f i := by
  have e : pre (vec Y 32 f) b = vec Y 32 f * ON % YY + b * ON := rfl
  rw [e, YY_eq, ON_eq]
  exact pre_core 32 b h

theorem hif_eq {f : ℕ → ℕ} (h : ∀ m < 32, f m < Y) : hif (vec Y 32 f) = f 31 := by
  have e : hif (vec Y 32 f) = vec Y 32 f / Y31 := rfl
  have h1 : vec Y 32 f < Y ^ 32 := vec_lt h
  have h2 := vec_cut (y := Y) (a := 31) (b := 1) (n := 32) (f := f) Y_pos (by omega) fun m hm => h m (by omega)
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h1))] at h2
  rw [e, Y31_eq, h2]; simp [vec]

/-- Two words side by side. -/
theorem vec_two (F : ℕ → ℕ) : vec Y 32 F + YY * vec Y 32 (fun m => F (32 + m)) = vec Y 64 F := by rw [YY_eq]; exact (vec_split 32 32 F).symm

theorem mid_eq {F : ℕ → ℕ} (h : ∀ m < 47, F m < Y) : mid (vec Y 32 F) (vec Y 32 fun m => F (32 + m)) = vec Y 32 fun m => F (15 + m) := by
  have e : mid (vec Y 32 F) (vec Y 32 fun m => F (32 + m)) = (vec Y 32 F + YY * vec Y 32 (fun m => F (32 + m))) / Y15 % YY := rfl
  rw [e, vec_two, YY_eq, Y15_eq]
  exact vec_cut Y_pos (by omega) h

theorem mid16_eq {F : ℕ → ℕ} {M : ℕ} (hM : 16 * M < Y) (h : ∀ m < 64, F m ≤ M) :
    mid16 (vec Y 32 F) (vec Y 32 fun m => F (32 + m)) = vec Y 32 fun m => ∑ j ∈ range 16, F (j + m) := by
  have e : mid16 (vec Y 32 F) (vec Y 32 fun m => F (32 + m)) = (vec Y 32 F + YY * vec Y 32 (fun m => F (32 + m))) * ON16 / Y15 % YY := rfl
  rw [e, vec_two, YY_eq, Y15_eq, ON16_eq]
  exact mid16_core Y_pos hM h

theorem mid_eq' {F G H : ℕ → ℕ} (h : ∀ m < 47, F m < Y) (hG : ∀ m < 32, G m = F (32 + m)) (hH : ∀ m < 32, F (15 + m) = H m) :
    mid (vec Y 32 F) (vec Y 32 G) = vec Y 32 H := by rw [vec_congr hG, mid_eq h, vec_congr hH]
theorem mid16_eq' {F G H : ℕ → ℕ} {M : ℕ} (hM : 16 * M < Y) (h : ∀ m < 64, F m ≤ M) (hG : ∀ m < 32, G m = F (32 + m))
    (hH : ∀ m < 32, ∑ j ∈ range 16, F (j + m) = H m) : mid16 (vec Y 32 F) (vec Y 32 G) = vec Y 32 H := by rw [vec_congr hG, mid16_eq hM h, vec_congr hH]

theorem vec_five (y : ℕ) (f : ℕ → ℕ) : vec y 5 f = f 0 + y * f 1 + y ^ 2 * f 2 + y ^ 3 * f 3 + y ^ 4 * f 4 := by
  simp only [vec, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one, mul_comm]
theorem blk32_vec (f : ℕ → ℕ) (i : ℕ) : blk32 f i = vec Y 32 fun m => f (32 * i + m) := rfl

theorem lef_sound {f g : ℕ → ℕ} (hf : ∀ m < 32, f m ≤ 2 ^ 95) (hg : ∀ m < 32, g m < 2 ^ 95) (h : lef (vec Y 32 f) (vec Y 32 g) = true) : ∀ m < 32, f m ≤ g m := by
  have h1 : Nat.land (vec Y 32 g + HI - vec Y 32 f) HI = HI := beq_iff.1 h
  have h2 : vec Y 32 g + HI - vec Y 32 f = vec Y 32 fun m => g m + 2 ^ 95 - f m := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [HI_eq, vec_add, vec_add]
    exact vec_congr fun m hm => by have := hf m hm; omega
  have hY : Y = 2 ^ 95 + 2 ^ 95 := by norm_num [Y]
  have hlt : ∀ m < 32, g m + 2 ^ 95 - f m < Y := fun m hm => by
    have := hg m hm; omega
  have bit : ∀ (v m : ℕ), v.testBit (96 * m + 95) = (v / Y ^ m % Y).testBit 95 := fun v m => by
    rw [show Y = 2 ^ 96 from rfl, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, add_comm]; simp
  intro m hm
  have h3 : HI.testBit (96 * m + 95) = true := by
    rw [bit, HI_eq, vec_digit Y_pos hm fun i _ => by omega]; decide +kernel
  have h4 : (Nat.land (vec Y 32 g + HI - vec Y 32 f) HI).testBit (96 * m + 95) = ((vec Y 32 g + HI - vec Y 32 f).testBit (96 * m + 95) && HI.testBit (96 * m + 95)) :=
    Nat.testBit_land _ _ _
  rw [h1, h3, Bool.and_true, h2, bit, vec_digit Y_pos hm fun i hi => hlt i (by omega)] at h4
  have := Nat.ge_two_pow_of_testBit h4.symm
  have := hf m hm
  omega

/-- The cap in the field `m`. -/
def capf (o m : ℕ) : ℕ := o / 2 ^ (192 * (m / 2)) % 2 ^ 17

theorem land_split {s a c : ℕ} (b d : ℕ) (ha : a < 2 ^ s) (hc : c < 2 ^ s) : (2 ^ s * b + a) &&& (2 ^ s * d + c) = 2 ^ s * (b &&& d) + (a &&& c) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hc)]
  split_ifs <;> rw [Nat.testBit_and]

/-- Every field of a mask leaves the lowest bits of a field. -/
theorem land_mask {s k : ℕ} (hk : k ≤ s) (n : ℕ) (o : ℕ) :
    o &&& vec (2 ^ s) n (fun _ => 2 ^ k - 1) = vec (2 ^ s) n fun j => o / 2 ^ (s * j) % 2 ^ k := by
  induction n generalizing o with
  | zero => simp [vec]
  | succ n ih =>
    have e : ∀ f : ℕ → ℕ, vec (2 ^ s) (n + 1) f = 2 ^ s * vec (2 ^ s) n (fun j => f (j + 1)) + f 0 := fun f => by
      rw [add_comm n 1, vec_split]; simp [vec, add_comm]
    have h1 : 2 ^ k - 1 < 2 ^ s := (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) hk)
    rw [e, e]
    conv_lhs => rw [← Nat.div_add_mod o (2 ^ s)]
    rw [land_split _ _ (Nat.mod_lt _ (by positivity)) h1, ih, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk)]
    congr 2
    · exact vec_congr fun j _ => by rw [Nat.div_div_eq_div_mul, ← pow_add, show s + s * j = s * (j + 1) by ring]
    · simp

theorem vec_dbl (y : ℕ) (c : ℕ → ℕ) : ∀ n, vec (y ^ 2) n c * (1 + y) = vec y (2 * n) fun m => c (m / 2) := by
  intro n
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    have e1 : vec (y ^ 2) (n + 1) c = vec (y ^ 2) n c + c n * (y ^ 2) ^ n := sum_range_succ _ _
    have e2 : vec y (2 * (n + 1)) (fun m => c (m / 2)) = vec y (2 * n) (fun m => c (m / 2)) + c (2 * n / 2) * y ^ (2 * n) + c ((2 * n + 1) / 2) * y ^ (2 * n + 1) := by
      show vec y (2 * n + 1 + 1) _ = _
      unfold vec; rw [sum_range_succ, sum_range_succ]
    rw [e1, e2, add_mul, ih, show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]; ring

theorem MK_eq : MK = vec (2 ^ 192) 16 fun _ => 2 ^ 17 - 1 := by decide +kernel
theorem TW_eq : TW = 1 + Y := by decide +kernel

theorem capv_eq (o : ℕ) : capv o = vec Y 32 (capf o) := by
  have e : capv o = (o &&& MK) * TW := rfl
  rw [e, MK_eq, TW_eq, land_mask (by norm_num), show (2 : ℕ) ^ 192 = Y ^ 2 from (pow_mul 2 96 2)]
  exact vec_dbl Y _ 16

end MeirMoser.Check
