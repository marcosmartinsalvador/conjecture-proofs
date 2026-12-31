import conjectures.permutation_discrepancy.Kernel

/-! The three cyclic orders on ternary strings of length `h`, and the energy of a family of colourings, by induction on `h`. -/

namespace PermDisc

/-- `1` if `p' < p`, `-1` if `p < p'`, `0` if they are equal. -/
def sg (p p' : ℕ) : ℤ := (if p' < p then 1 else 0) - (if p < p' then 1 else 0)

lemma sg_lex {κ κ' g g' M : ℕ} (hg : g < M) (hg' : g' < M) :
    sg (κ * M + g) (κ' * M + g') = if κ = κ' then sg g g' else sg κ κ' := by
  rcases lt_trichotomy κ κ' with h | h | h
  · have : κ * M + M ≤ κ' * M := by nlinarith
    simp only [sg, h.ne, ite_false]
    rw [ite_eq_right (show ¬ κ' * M + g' < κ * M + g by omega), ite_eq_left (show κ * M + g < κ' * M + g' by omega),
      ite_eq_right h.not_gt, ite_eq_left h]
  · subst h; simp [sg]
  · have : κ' * M + M ≤ κ * M := by nlinarith
    simp only [sg, h.ne', ite_false]
    rw [ite_eq_left (show κ' * M + g' < κ * M + g by omega), ite_eq_right (show ¬ κ * M + g < κ' * M + g' by omega),
      ite_eq_left h, ite_eq_right h.not_gt]

lemma sg_eq_zero {p p' : ℕ} : sg p p' = 0 ↔ p = p' := by
  unfold sg
  rcases lt_trichotomy p p' with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

lemma cyc (s t : ZMod 3) : s ≠ t → ∑ i : ZMod 3, sg (s + i).val (t + i).val = chi (s - t) := by
  revert s t; decide

/-- What the induction carries: a set `Q` with `3^h` elements, three orders of it (as injective ranks below `M`), the kernel `K`
that is their sum, and the energy bound for the class sums of an odd colouring of `V m × Q`. -/
structure Tern (m h : ℕ) where
  Q : Type
  fin : Fintype Q
  dec : DecidableEq Q
  K : Q → Q → ℤ
  M : ℕ
  g : ZMod 3 → Q → ℕ
  card : Fintype.card Q = 3 ^ h
  lt : ∀ i q, g i q < M
  inj : ∀ i, Function.Injective (g i)
  ker : ∀ q q', ∑ i, sg (g i q) (g i q') = K q q'
  zero : ∀ q', ∑ q, K q q' = 0
  energy : ∀ x : V m → Q → ℤ, (∀ z q, Odd (x z q)) →
    3 ^ h * (16 * h * (3 ^ m * 3 ^ m) - 3 * ∑ j, cls (fun z => ∑ q, x z q) j ^ 2) ≤
      9 * ∑ j, ∑ q, (∑ q', K q q' * cls (fun z => x z q') j) ^ 2

def tern0 (m : ℕ) : Tern m 0 where
  Q := Unit
  fin := inferInstance
  dec := inferInstance
  K := fun _ _ => 0
  M := 1
  g := fun _ _ => 0
  card := by simp
  lt := by simp
  inj := fun _ _ _ _ => rfl
  ker := by simp [sg]
  zero := by simp
  energy := by
    intro x hx
    have : 0 ≤ ∑ j, cls (fun z => ∑ q, x z q) j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    simp only [pow_zero, one_mul, zero_mul, Finset.sum_const_zero, Nat.cast_zero, mul_zero]
    simpa using this

lemma odd_sum {ι : Type*} [Fintype ι] (hc : Odd (Fintype.card ι)) (x : ι → ℤ) (hx : ∀ i, Odd (x i)) : Odd (∑ i, x i) := by
  classical
  have h1 : ∑ i, x i = ∑ i, (x i - 1) + Fintype.card ι := by simp [Finset.sum_sub_distrib]
  rw [h1]
  refine Even.add_odd ?_ (by exact_mod_cast hc)
  exact Finset.even_sum _ fun i _ => (hx i).sub_odd odd_one

lemma node (s : ZMod 3 → ℤ) : ∑ c, (∑ c', chi (c - c') * s c') ^ 2 = 3 * ∑ c, s c ^ 2 - (∑ c, s c) ^ 2 := by
  have h : ∀ f : ZMod 3 → ℤ, ∑ c, f c = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  have e1 : chi (0 - 0) = 0 := by decide
  have e2 : chi (0 - 1) = -1 := by decide
  have e3 : chi (0 - 2) = 1 := by decide
  have e4 : chi (1 - 0) = 1 := by decide
  have e5 : chi (1 - 1) = 0 := by decide
  have e6 : chi (1 - 2) = -1 := by decide
  have e7 : chi (2 - 0) = -1 := by decide
  have e8 : chi (2 - 1) = 1 := by decide
  have e9 : chi (2 - 2) = 0 := by decide
  simp only [h, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  ring

lemma cls_sum {m : ℕ} {ι : Type*} [Fintype ι] (x : ι → V m → ℤ) (j : V m × ZMod 3) :
    cls (fun z => ∑ i, x i z) j = ∑ i, cls (x i) j := by
  unfold cls
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

lemma energy_step {m h : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (K : Q → Q → ℤ)
    (card : Fintype.card Q = 3 ^ h) (zero : ∀ q', ∑ q, K q q' = 0)
    (energy : ∀ x : V m → Q → ℤ, (∀ z q, Odd (x z q)) →
      3 ^ h * (16 * h * (3 ^ m * 3 ^ m) - 3 * ∑ j, cls (fun z => ∑ q, x z q) j ^ 2) ≤
        9 * ∑ j, ∑ q, (∑ q', K q q' * cls (fun z => x z q') j) ^ 2)
    (x : V m → ZMod 3 × Q → ℤ) (hx : ∀ z p, Odd (x z p)) :
    3 ^ (h + 1) * (16 * ((h + 1 : ℕ) : ℤ) * (3 ^ m * 3 ^ m) - 3 * ∑ j, cls (fun z => ∑ p, x z p) j ^ 2) ≤
      9 * ∑ j, ∑ p : ZMod 3 × Q, (∑ p' : ZMod 3 × Q,
        ((if p.1 = p'.1 then K p.2 p'.2 else 0) + chi (p.1 - p'.1)) * cls (fun z => x z p') j) ^ 2 := by
  set s : V m × ZMod 3 → ZMod 3 → ℤ := fun j c => cls (fun z => ∑ q, x z (c, q)) j with hs
  set F : V m × ZMod 3 → ZMod 3 → Q → ℤ := fun j c q => ∑ q', K q q' * cls (fun z => x z (c, q')) j with hF
  set T : V m × ZMod 3 → ZMod 3 → ℤ := fun j c => ∑ c', chi (c - c') * s j c' with hT
  have hcQ : (Fintype.card Q : ℤ) = 3 ^ h := by rw [card]; push_cast; rfl
  have h1 : ∀ j (p : ZMod 3 × Q), ∑ p' : ZMod 3 × Q,
      ((if p.1 = p'.1 then K p.2 p'.2 else 0) + chi (p.1 - p'.1)) * cls (fun z => x z p') j = F j p.1 p.2 + T j p.1 := by
    rintro j ⟨c, q⟩
    simp only [add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_eq_single c]
      · simp [hF]
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    · simp only [hT, hs]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [cls_sum (fun q z => x z (c', q)), Finset.mul_sum]
  have hF0 : ∀ j c, ∑ q, F j c q = 0 := by
    intro j c
    simp only [hF]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, zero, zero_mul, Finset.sum_const_zero]
  have h2 : ∀ j c, ∑ q, (F j c q + T j c) ^ 2 = ∑ q, F j c q ^ 2 + 3 ^ h * T j c ^ 2 := by
    intro j c
    have : ∀ q, (F j c q + T j c) ^ 2 = F j c q ^ 2 + 2 * T j c * F j c q + T j c ^ 2 := fun q => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hF0]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcQ]
    ring
  have h3 : ∑ j, ∑ p : ZMod 3 × Q, (∑ p' : ZMod 3 × Q,
        ((if p.1 = p'.1 then K p.2 p'.2 else 0) + chi (p.1 - p'.1)) * cls (fun z => x z p') j) ^ 2 =
      ∑ c, ∑ j, ∑ q, F j c q ^ 2 + 3 ^ h * (3 * ∑ c, ∑ j, s j c ^ 2 - ∑ j, (∑ c, s j c) ^ 2) := by
    have h4 : ∀ j, ∑ c, T j c ^ 2 = 3 * ∑ c, s j c ^ 2 - (∑ c, s j c) ^ 2 := fun j => node (s j)
    have h5 : ∀ j, ∑ p : ZMod 3 × Q, (∑ p' : ZMod 3 × Q,
        ((if p.1 = p'.1 then K p.2 p'.2 else 0) + chi (p.1 - p'.1)) * cls (fun z => x z p') j) ^ 2 =
        ∑ c, ∑ q, F j c q ^ 2 + 3 ^ h * (3 * ∑ c, s j c ^ 2 - (∑ c, s j c) ^ 2) := by
      intro j
      rw [Finset.sum_congr rfl fun p _ => by rw [h1 j p], Fintype.sum_prod_type, Finset.sum_congr rfl fun c _ => h2 j c,
        Finset.sum_add_distrib, ← Finset.mul_sum, h4]
    rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_comm, Finset.sum_comm (f := fun j c => s j c ^ 2)]
  have h5 : ∀ j, cls (fun z => ∑ p, x z p) j = ∑ c, s j c := by
    intro j
    simp only [hs, Fintype.sum_prod_type]
    exact cls_sum (fun c z => ∑ q, x z (c, q)) j
  have h6 : 3 ^ h * (48 * h * (3 ^ m * 3 ^ m) - 3 * ∑ c, ∑ j, s j c ^ 2) ≤ 9 * ∑ c, ∑ j, ∑ q, F j c q ^ 2 := by
    calc _ = ∑ c, (3 ^ h * (16 * h * (3 ^ m * 3 ^ m) - 3 * ∑ j, s j c ^ 2)) := by
          have h7 : ∑ c, 3 * ∑ j, s j c ^ 2 = 3 * ∑ c, ∑ j, s j c ^ 2 := (Finset.mul_sum _ _ _).symm
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, h7, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          push_cast; ring
      _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c _ => energy (fun z q => x z (c, q)) fun z q => hx _ _
  have h7 : ∀ c, 2 * (3 ^ m * 3 ^ m) ≤ 3 * ∑ j, s j c ^ 2 := by
    intro c
    refine cls_large _ fun z => odd_sum ?_ _ fun q => hx _ _
    rw [card]
    exact Odd.pow (by decide)
  have h8 : 6 * ((3 : ℤ) ^ m * 3 ^ m) ≤ 3 * ∑ c, ∑ j, s j c ^ 2 := by
    calc 6 * ((3 : ℤ) ^ m * 3 ^ m) = ∑ _c : ZMod 3, 2 * ((3 : ℤ) ^ m * 3 ^ m) := by simp [ZMod.card]; ring
      _ ≤ ∑ c, 3 * ∑ j, s j c ^ 2 := Finset.sum_le_sum fun c _ => h7 c
      _ = _ := by rw [Finset.mul_sum]
  rw [h3]
  simp only [h5]
  have hn : (1 : ℤ) ≤ 3 ^ h := one_le_pow₀ (by norm_num)
  generalize ∑ c, ∑ j, ∑ q, F j c q ^ 2 = B at *
  generalize ∑ c, ∑ j, s j c ^ 2 = S at *
  generalize ∑ j, (∑ c, s j c) ^ 2 = σ at *
  rw [pow_succ]
  push_cast
  generalize (3 : ℤ) ^ h = n at *
  generalize (3 : ℤ) ^ m * 3 ^ m = b at *
  have h9 : 0 ≤ n * (3 * S - 6 * b) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h6, h9]

/-- One more digit in front. -/
def ternS {m h : ℕ} (T : Tern m h) : Tern m (h + 1) :=
  letI := T.fin
  letI := T.dec
  { Q := ZMod 3 × T.Q
    fin := inferInstance
    dec := inferInstance
    K := fun p p' => (if p.1 = p'.1 then T.K p.2 p'.2 else 0) + chi (p.1 - p'.1)
    M := 3 * T.M
    g := fun i p => (p.1 + i).val * T.M + T.g i p.2
    card := by rw [Fintype.card_prod, T.card, pow_succ, mul_comm, ZMod.card]
    lt := by
      intro i p
      have h1 := T.lt i p.2
      have h2 : (p.1 + i).val < 3 := ZMod.val_lt _
      nlinarith
    inj := by
      intro i p p' hp
      have h1 := sg_eq_zero.mpr hp
      rw [sg_lex (T.lt _ _) (T.lt _ _)] at h1
      split_ifs at h1 with h2
      · exact Prod.ext (add_right_cancel (ZMod.val_injective 3 h2)) (T.inj i (sg_eq_zero.mp h1))
      · exact absurd (sg_eq_zero.mp h1) h2
    ker := by
      intro p p'
      have h1 : ∀ i, sg ((p.1 + i).val * T.M + T.g i p.2) ((p'.1 + i).val * T.M + T.g i p'.2) =
          if p.1 = p'.1 then sg (T.g i p.2) (T.g i p'.2) else sg (p.1 + i).val (p'.1 + i).val := by
        intro i
        rw [sg_lex (T.lt _ _) (T.lt _ _)]
        have : (p.1 + i).val = (p'.1 + i).val ↔ p.1 = p'.1 :=
          ⟨fun h => add_right_cancel (ZMod.val_injective 3 h), fun h => by rw [h]⟩
        simp only [this]
      simp only [h1]
      by_cases h : p.1 = p'.1
      · simp only [h, ite_true, T.ker, sub_self, chi_zero, add_zero]
      · simp only [h, ite_false, cyc _ _ h, zero_add]
    zero := by
      intro p'
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have h1 : ∑ c : ZMod 3, ∑ q : T.Q, (if c = p'.1 then T.K q p'.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h : c = p'.1
        · simp only [h, ite_true, T.zero]
        · simp [h]
      have h2 : ∑ c : ZMod 3, chi (c - p'.1) = 0 := by
        generalize p'.1 = t
        revert t; decide
      simp only [h1, Finset.sum_const, zero_add, nsmul_eq_mul, ← Finset.mul_sum, h2, mul_zero]
    energy := fun x hx => energy_step T.K T.card T.zero T.energy x hx }

/-- All of them exist. -/
def tern (m : ℕ) : (h : ℕ) → Tern m h
  | 0 => tern0 m
  | h + 1 => ternS (tern m h)

end PermDisc
