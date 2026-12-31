import conjectures.shuffle_sorting.Prob

/-! What one butterfly does to independent zeros: nearly every output is nearly decided. -/

namespace ShuffleSort

open Finset

/-- The probability of a zero at the output on side `b` of a comparator with two independent inputs. -/
def phi (b : Bool) (p : ℝ) : ℝ := if b then p ^ 2 else 2 * p - p ^ 2

/-- The probability of a zero at output `v` of the butterfly. -/
def Q : (k : ℕ) → ℝ → V k → ℝ
  | 0, p, _ => p
  | k + 1, p, v => Q k (phi (v (Fin.last k)) p) (Fin.init v)

lemma phi_mem (b : Bool) {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) : phi b p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h
  cases b <;> simp only [phi, Set.mem_Icc, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> nlinarith

lemma phi_mono (b : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (h : p ≤ q) : phi b p ≤ phi b q := by
  cases b <;> simp only [phi] <;> simp <;> nlinarith

lemma Q_mem : ∀ (k : ℕ) {p : ℝ} (_ : p ∈ Set.Icc (0 : ℝ) 1) (v : V k), Q k p v ∈ Set.Icc (0 : ℝ) 1
  | 0, _, h, _ => h
  | k + 1, _, h, _ => Q_mem k (phi_mem _ h) _

lemma Q_mono : ∀ (k : ℕ) {p q : ℝ} (_ : 0 ≤ p) (_ : q ≤ 1) (_ : p ≤ q) (v : V k), Q k p v ≤ Q k q v
  | 0, _, _, _, _, h, _ => h
  | k + 1, _, _, hp, hq, h, _ =>
    Q_mono k (phi_mem _ ⟨hp, h.trans hq⟩).1 (phi_mem _ ⟨hp.trans h, hq⟩).2 (phi_mono _ hp hq h) _

lemma sum_Q : ∀ (k : ℕ) (p : ℝ), ∑ v, Q k p v = 2 ^ k * p
  | 0, p => by simp [Q]
  | k + 1, p => by
    rw [sum_snoc]
    simp only [Q, Fin.snoc_last, Fin.init_snoc, sum_Q k, Fintype.sum_bool, phi]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

/-- How undecided a probability is. -/
noncomputable def hh (q : ℝ) : ℝ := √(q * (1 - q))

lemma hh_step {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : hh (phi true p) + hh (phi false p) ≤ √3 * hh p := by
  have e1 : hh (phi true p) = √p * √(1 + p) * hh p := by
    simp only [hh, phi, ite_true]
    rw [← Real.sqrt_mul h0, ← Real.sqrt_mul (by nlinarith)]
    congr 1; ring
  have e2 : hh (phi false p) = √(1 - p) * √(2 - p) * hh p := by
    simp only [hh, phi, Bool.false_eq_true, ite_false]
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by nlinarith)]
    congr 1; ring
  rw [e1, e2, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have a1 := Real.sq_sqrt h0
  have a2 := Real.sq_sqrt (show 0 ≤ 1 + p by linarith)
  have a3 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have a4 := Real.sq_sqrt (show 0 ≤ 2 - p by linarith)
  have key : (√p * √(1 + p) + √(1 - p) * √(2 - p)) ^ 2 + (√p * √(2 - p) - √(1 - p) * √(1 + p)) ^ 2 =
      (√p ^ 2 + √(1 - p) ^ 2) * (√(1 + p) ^ 2 + √(2 - p) ^ 2) := by ring
  rw [a1, a2, a3, a4] at key
  nlinarith [sq_nonneg (√p * √(2 - p) - √(1 - p) * √(1 + p))]

lemma sum_hh : ∀ (k : ℕ) {p : ℝ} (_ : p ∈ Set.Icc (0 : ℝ) 1), ∑ v, hh (Q k p v) ≤ √3 ^ k * hh p
  | 0, p, _ => by simp [Q]
  | k + 1, p, h => by
    rw [sum_snoc, Fintype.sum_bool]
    simp only [Q, Fin.snoc_last, Fin.init_snoc]
    calc _ ≤ √3 ^ k * hh (phi true p) + √3 ^ k * hh (phi false p) :=
          add_le_add (sum_hh k (phi_mem _ h)) (sum_hh k (phi_mem _ h))
      _ = √3 ^ k * (hh (phi true p) + hh (phi false p)) := by ring
      _ ≤ √3 ^ k * (√3 * hh p) := mul_le_mul_of_nonneg_left (hh_step h.1 h.2) (by positivity)
      _ = _ := by ring

lemma hh_le_half {q : ℝ} : hh q ≤ 1 / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (q - 1 / 2)]⟩

/-- For `q ≤ 1/2` the probability itself is at most `hh q`. -/
lemma le_hh {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) : q ≤ hh q :=
  Real.le_sqrt_of_sq_le (by nlinarith)

lemma hh_symm (q : ℝ) : hh (1 - q) = hh q := by unfold hh; congr 1; ring

/-- The law of the outputs. -/
lemma sum_mu_bf : ∀ (k : ℕ) (p : ℝ) (v : V k),
    ∑ x : V k → Bool, mu p x * (if bf k x v = false then 1 else 0) = Q k p v
  | 0, p, v => by
    have := sum_mu_pow (W := V 0) p 0
    simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, pow_one, mul_zero, add_zero] at this
    have h2 := sum_mu (W := V 0) p
    have h3 : ∀ x : V 0 → Bool, mu p x * (if bf 0 x v = false then 1 else 0) = mu p x - mu p x * 0 ^ zr x := by
      intro x
      have hz : zr x = if x v = false then 1 else 0 := by
        rw [zr_eq_sum, Fintype.sum_eq_single v (fun w hw => absurd (Subsingleton.elim w v) hw)]
      rw [hz]
      by_cases h : x v = false <;> simp [bf, h]
    simp only [h3, sum_sub_distrib, h2, this, Q]
    ring
  | k + 1, p, v => by
    rw [Q, ← sum_mu_bf k]
    set b := v (Fin.last k) with hb
    -- push the first layer forward
    let e : (V k → Bool × Bool) ≃ (V (k + 1) → Bool) :=
      { toFun := fun g w => if w (Fin.last k) then (g (Fin.init w)).2 else (g (Fin.init w)).1
        invFun := fun x u => (x (Fin.snoc u false), x (Fin.snoc u true))
        left_inv := fun g => by funext u; simp
        right_inv := fun x => by
          funext w
          have : x w = x (Fin.snoc (Fin.init w) (w (Fin.last k))) := by rw [Fin.snoc_init_self]
          rcases h : w (Fin.last k) <;> rw [h] at this <;> simp [h, this] }
    rw [← e.sum_comp]
    have h1 : ∀ g : V k → Bool × Bool, mu p (e g) =
        ∏ u, ((if (g u).1 = false then p else 1 - p) * (if (g u).2 = false then p else 1 - p)) := by
      intro g
      unfold mu
      rw [← (snocE k).prod_comp, Fintype.prod_prod_type]
      refine prod_congr rfl fun u _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      simp [e, snocE]
    have h2 : ∀ g : V k → Bool × Bool, bf (k + 1) (e g) v = bf k (fun u => cmp b (g u).1 (g u).2) (Fin.init v) := by
      intro g
      simp only [bf, ← hb]
      congr 1
      funext u
      simp [e]
    simp only [h1, h2]
    -- fibres of the push-forward
    rw [← Finset.sum_fiberwise (univ : Finset (V k → Bool × Bool)) (fun g u => cmp b (g u).1 (g u).2)]
    refine sum_congr rfl fun y _ => ?_
    have h3 : ∀ g ∈ ({g | (fun u => cmp b (g u).1 (g u).2) = y} : Finset (V k → Bool × Bool)),
        (∏ u, ((if (g u).1 = false then p else 1 - p) * (if (g u).2 = false then p else 1 - p))) *
          (if bf k (fun u => cmp b (g u).1 (g u).2) (Fin.init v) = false then 1 else 0) =
        (∏ u, ((if (g u).1 = false then p else 1 - p) * (if (g u).2 = false then p else 1 - p))) *
          (if bf k y (Fin.init v) = false then 1 else 0) := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      rw [hg]
    rw [sum_congr rfl h3, ← sum_mul]
    congr 1
    have h4 : ({g | (fun u => cmp b (g u).1 (g u).2) = y} : Finset (V k → Bool × Bool)) =
        Fintype.piFinset fun u => ({c | cmp b c.1 c.2 = y u} : Finset (Bool × Bool)) := by
      ext g
      simp [funext_iff]
    rw [h4, ← Finset.prod_univ_sum (fun u => ({c | cmp b c.1 c.2 = y u} : Finset (Bool × Bool)))
      (fun _ c => (if c.1 = false then p else 1 - p) * (if c.2 = false then p else 1 - p))]
    unfold mu
    refine prod_congr rfl fun u _ => ?_
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases b <;> cases y u <;> simp [cmp, phi] <;> ring

end ShuffleSort
