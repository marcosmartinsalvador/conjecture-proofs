import conjectures.hibbard_deletion.Count

/-! The keys in equal cells: rarely too many in one cell. -/

namespace HD

open Finset Function

variable {n M q L : ℕ}

/-- The average of a product over the slots. -/
lemma cav_prod (A : Fin n → Finset ℕ) (f : ℕ → ℝ) :
    cav A (fun c => ∏ k, f (c k)) = ∏ k, ((∑ a ∈ A k, f a) / (A k).card) := by
  rw [cav, prod_div_distrib, prod_univ_sum]

/-- The number of keys with a property. -/
def num (c : Fin n → ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ := (univ.filter fun k => P (c k)).card

lemma num_le (c : Fin n → ℕ) (P : ℕ → Prop) [DecidablePred P] : num c P ≤ n := by
  simpa [num] using card_filter_le (univ : Finset (Fin n)) (fun k => P (c k))

lemma cav_pow (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P] (r : ℝ) :
    cav (full n M) (fun c => r ^ num c P) =
      (1 + (r - 1) * (((Icc 1 M).filter P).card / M)) ^ n := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∀ c : Fin n → ℕ, r ^ num c P = ∏ k, (fun a => if P a then r else 1) (c k) := by
    intro c
    rw [prod_ite, prod_const, prod_const_one, mul_one, num]
  refine (congrArg _ (funext h1)).trans ((cav_prod _ (fun a => if P a then r else 1)).trans ?_)
  have h2 : ∀ k : Fin n, (∑ a ∈ full n M k, if P a then r else 1) / ((full n M k).card : ℝ) =
      1 + (r - 1) * (((Icc 1 M).filter P).card / M) := by
    intro k
    have h3 : ∀ a, (if P a then r else 1) = 1 + (r - 1) * (if P a then 1 else 0) := by
      intro a; split_ifs <;> ring
    simp only [full, h3, sum_add_distrib, ← mul_sum, sum_boole, sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    field_simp
  rw [prod_congr rfl fun k _ => h2 k, prod_const, card_univ, Fintype.card_fin]

/-- The key `a` is in the cell number `s`. -/
def InCell (L s a : ℕ) : Prop := s * L < a ∧ a ≤ (s + 1) * L

instance (L s : ℕ) : DecidablePred (InCell L s) := fun _ => by unfold InCell; infer_instance

lemma card_cell {q L s : ℕ} (hs : s < q) (hM : M = q * L) :
    ((Icc 1 M).filter (InCell L s)).card = L := by
  have : (Icc 1 M).filter (InCell L s) = Ioc (s * L) ((s + 1) * L) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_Ioc, InCell]
    have h1 : (s + 1) * L ≤ q * L := Nat.mul_le_mul_right _ hs
    omega
  rw [this, Nat.card_Ioc, Nat.succ_mul, Nat.add_sub_cancel_left]

lemma pow_five_le (q : ℕ) : q ^ 5 ≤ 2 * 5 ^ q := by
  rcases Nat.lt_or_ge q 3 with h | h
  · interval_cases q <;> norm_num
  · induction q, h using Nat.le_induction with
    | base => norm_num
    | succ q hq ih =>
      have h1 : (3 * (q + 1)) ^ 5 ≤ (4 * q) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have h2 : (4 * q) ^ 5 = 1024 * q ^ 5 := by ring
      have h3 : (3 * (q + 1)) ^ 5 = 243 * (q + 1) ^ 5 := by ring
      rw [h2, h3] at h1
      rw [pow_succ 5 q]
      omega

/-- Some cell has more than `4 q` keys. -/
def Crowded (q L : ℕ) (c : Fin n → ℕ) : Prop := ∃ s ∈ range q, 4 * q < num c (InCell L s)

open Classical in
/-- Crowded cells are very rare. -/
lemma crowded (hq : 0 < q) (hL : 0 < L) (hM : M = q * L) (hn : n ≤ q ^ 2) :
    (n : ℝ) ^ 2 * cav (full n M) (fun c => if Crowded q L c then 1 else 0) ≤ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 < M := by rw [hM]; positivity
  have hn' : (n : ℝ) ≤ q ^ 2 := by exact_mod_cast hn
  have h1 : ∀ c : Fin n → ℕ, (if Crowded q L c then (1 : ℝ) else 0) ≤
      ∑ s ∈ range q, (1 / 2 ^ (4 * q)) * (2 : ℝ) ^ num c (InCell L s) := by
    intro c
    split_ifs with h
    · obtain ⟨s, hs, h⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun s => (1 / 2 ^ (4 * q)) *
        (2 : ℝ) ^ num c (InCell L s)) (fun s _ => by positivity) hs)
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) h.le
    · positivity
  have h2 : ∀ s ∈ range q, cav (full n M) (fun c => (2 : ℝ) ^ num c (InCell L s)) ≤ 3 ^ q := by
    intro s hs
    rw [cav_pow hM0, card_cell (mem_range.1 hs) hM]
    have e : (L : ℝ) / M = 1 / q := by rw [hM]; push_cast; field_simp
    rw [e]
    calc (1 + ((2 : ℝ) - 1) * (1 / q)) ^ n ≤ Real.exp (1 / q) ^ n := by
          gcongr
          have := Real.add_one_le_exp (1 / (q : ℝ)); linarith
      _ = Real.exp (n * (1 / q)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (q * 1) := by
          refine Real.exp_le_exp.2 ?_
          rw [mul_one, mul_one_div, div_le_iff₀ hq']; nlinarith
      _ = Real.exp 1 ^ q := by rw [Real.exp_nat_mul]
      _ ≤ 3 ^ q := by gcongr; exact Real.exp_one_lt_three.le
  have h3 : cav (full n M) (fun c => if Crowded q L c then (1 : ℝ) else 0) ≤ q / 5 ^ q := by
    refine (cav_mono fun c _ => h1 c).trans ?_
    rw [cav_sum]
    calc _ ≤ ∑ _s ∈ range q, (1 / 2 ^ (4 * q)) * (3 : ℝ) ^ q :=
          sum_le_sum fun s hs => by rw [cav_const_mul]; gcongr; exact h2 s hs
      _ = q * ((3 : ℝ) / 16) ^ q := by
          rw [sum_const, card_range, nsmul_eq_mul, div_pow, pow_mul]; norm_num; ring_nf; tauto
      _ ≤ q * ((1 : ℝ) / 5) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hq'.le
      _ = _ := by rw [div_pow, one_pow]; ring
  have h4 : 0 ≤ cav (full n M) (fun c => if Crowded q L c then (1 : ℝ) else 0) :=
    cav_nonneg fun c _ => by split_ifs <;> simp
  calc _ ≤ ((q : ℝ) ^ 2) ^ 2 * (q / 5 ^ q) := by gcongr
    _ = (q : ℝ) ^ 5 / 5 ^ q := by ring
    _ ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast pow_five_le q

end HD
