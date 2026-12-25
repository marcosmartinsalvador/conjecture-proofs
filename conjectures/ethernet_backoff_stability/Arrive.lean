import conjectures.ethernet_backoff_stability.Mean

/-! The arrivals, and the drift of a whole step. -/

namespace EthernetBackoff

variable {n : ℕ}

/-- stations without a message have collision counter 0 -/
def Good (x : State n) : Prop := ∀ i, (x i).1 = 0 → (x i).2 = 0

theorem good_zero : Good (0 : State n) := fun _ _ => rfl

theorem good_arrive {x : State n} (h : Good x) (Z) : Good (arrive x Z) := by
  intro i hi
  unfold arrive at hi ⊢
  by_cases hZ : i ∈ Z
  · simp [hZ] at hi
  · simp only [hZ, ite_false] at hi ⊢; exact h i hi

theorem good_resolve {y : State n} (h : Good y) {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, (y i).1 ≠ 0) : Good (resolve y S) := by
  intro i hi
  unfold resolve at hi ⊢
  by_cases hiS : i ∈ S
  · by_cases h1 : S = {i}
    · simp only [hiS, ite_true, if_pos h1]
    · simp only [hiS, ite_true, if_neg h1] at hi
      exact absurd hi (hS i hiS)
  · simp only [hiS, ite_false] at hi ⊢; exact h i hi

theorem one_le_totA {x : State n} (h : Good x) (h0 : x ≠ 0) : 1 ≤ tot gA x := by
  have : ∃ i, (x i).1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext fun i => Prod.ext (hc i) (h i (hc i)))
  obtain ⟨i, hi⟩ := this
  have : gA (x i) ≤ tot gA x :=
    Finset.single_le_sum (f := fun i => gA (x i)) (fun _ _ => gA_nonneg _) (Finset.mem_univ i)
  simpa [gA, hi] using this

/-- arrivals at stations that have a message already -/
noncomputable def busyArr (x : State n) (Z : Finset (Fin n)) : ℝ := ∑ i, gA (x i) * if i ∈ Z then 1 else 0

theorem tot_arrive (g : ℕ × ℕ → ℝ) (x : State n) (Z : Finset (Fin n)) :
    tot g (arrive x Z) = tot g x + ∑ i, (if i ∈ Z then g ((x i).1 + 1, (x i).2) - g (x i) else 0) := by
  unfold tot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold arrive; split_ifs <;> ring

theorem busyArr_nonneg (x : State n) (Z) : 0 ≤ busyArr x Z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (gA_nonneg _) (by split_ifs <;> norm_num)

theorem busyArr_le (x : State n) (Z : Finset (Fin n)) : busyArr x Z ≤ Z.card := by
  have : (Z.card : ℝ) = ∑ i, if i ∈ Z then (1 : ℝ) else 0 := by simp
  rw [this]; unfold busyArr
  refine Finset.sum_le_sum fun i _ => ?_
  have := gA_le (x i); have := gA_nonneg (x i)
  split_ifs <;> linarith

/-- how the arrivals change the potential -/
theorem W_arrive (k : ℕ) {x : State n} (h : Good x) (Z : Finset (Fin n)) :
    W k (arrive x Z) ≤ W k x + (2 * n * (k + 1) + 1) * busyArr x Z
      + (2 * k + 2) * Z.card + (2 * k + 1) * (2 * tot gA x * Z.card + (Z.card : ℝ) ^ 2) := by
  have cZ : (Z.card : ℝ) = ∑ i, if i ∈ Z then (1 : ℝ) else 0 := by simp
  have eA : tot gA (arrive x Z) = tot gA x + (Z.card - busyArr x Z) := by
    rw [tot_arrive, cZ]; unfold busyArr; rw [← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [gA]
  have eB : tot gB (arrive x Z) = tot gB x + (Z.card - busyArr x Z) := by
    rw [tot_arrive, cZ]; unfold busyArr; rw [← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : (x i).1 = 0
    · split_ifs <;> simp [gA, gB, h0, h i h0]
    · split_ifs <;> simp [gA, gB, h0]
  have eQ : tot gQ (arrive x Z) = tot gQ x + busyArr x Z := by
    rw [tot_arrive]; unfold busyArr
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : (x i).1 = 0
    · split_ifs <;> simp [gA, gQ, h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      split_ifs <;> simp [gA, gQ, hm]
  have eU : tot (gU k) (arrive x Z) = tot (gU k) x := by
    rw [tot_arrive, Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases h0 : (x i).1 = 0
    · split_ifs <;> simp [gU, h0, h i h0]
    · split_ifs <;> simp [gU, h0]
  have b0 := busyArr_nonneg x Z
  have b1 := busyArr_le x Z
  have hA0 := totA_nonneg x
  have hU0 := totU_nonneg k x
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold W rest
  rw [eA, eB, eQ, eU]
  set c : ℝ := (Z.card : ℝ)
  set m := busyArr x Z
  have hν : 0 ≤ c - m := by linarith
  have hν' : c - m ≤ c := by linarith
  have h1 : 0 ≤ (c - m) * tot (gU k) x := mul_nonneg hν hU0
  have h2 : (c - m) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hν hν' 2
  have h3 : tot gA x * (c - m) ≤ tot gA x * c := mul_le_mul_of_nonneg_left hν' hA0
  have h4 : (2 * (k : ℝ) + 1) * (2 * (tot gA x * (c - m)) + (c - m) ^ 2 + (c - m))
      ≤ (2 * k + 1) * (2 * (tot gA x * c) + c ^ 2 + c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

theorem EP_card_sq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    EP (fun _ : Fin n => p) (fun Z => (Z.card : ℝ) ^ 2) ≤ n * p * (1 + n * p) := by
  have e : (fun Z : Finset (Fin n) => (Z.card : ℝ) ^ 2)
      = fun Z => ∑ i, if i ∈ Z then (fun T : Finset (Fin n) => (1 : ℝ) + T.card) (Z.erase i) else 0 := by
    funext Z
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have : ∀ i ∈ Z, (fun T : Finset (Fin n) => (1 : ℝ) + T.card) (Z.erase i) = Z.card := by
      intro i hi
      have := Finset.card_erase_add_one hi
      simp only; rw [← this]; push_cast; ring
    rw [Finset.sum_congr rfl this]; simp [sq]
  rw [e, EP_sum]
  have hb : ∀ i : Fin n, EP (fun _ : Fin n => p) (fun Z => (1 : ℝ) + (Z.erase i).card) ≤ 1 + n * p := by
    intro i
    calc _ ≤ EP (fun _ : Fin n => p) (fun Z => (1 : ℝ) + Z.card) :=
          EP_mono (fun _ => h0) (fun _ => h1) fun Z _ => by
            have : ((Z.erase i).card : ℝ) ≤ Z.card := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset i Z)
            linarith
      _ = 1 + n * p := by rw [EP_add, EP_const, EP_card]; simp
  calc _ ≤ ∑ _i : Fin n, p * (1 + n * p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := EP_mem (fun _ : Fin n => p) i (fun T : Finset (Fin n) => (1 : ℝ) + T.card)
        exact h.trans_le (mul_le_mul_of_nonneg_left (hb i) h0)
    _ = _ := by simp; ring

/-- the mean of the potential after a whole step -/
noncomputable def next (p : ℝ) (f : State n → ℝ) (x : State n) : ℝ :=
  EP (fun _ => p) fun Z => EP (sendProb (arrive x Z)) fun S => f (resolve (arrive x Z) S)

theorem next_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : State n → ℝ} {x : State n} (hx : Good x)
    (h : ∀ y, Good y → f y ≤ g y) : next p f x ≤ next p g x :=
  EP_mono (fun _ => h0) (fun _ => h1) fun Z _ =>
    EP_mono (send_nonneg _) (send_le _) fun _ hS =>
      h _ (good_resolve (good_arrive hx Z) (active_of_pick hS))

/-- one step changes the mean of the potential by at most this -/
theorem next_W {k : ℕ} (hk : 8 * (n : ℝ) ≤ 2 ^ k) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {x : State n} (hx : Good x) :
    next p (W k) x ≤ W k x - 3 / 4 * tot gA x + (2 * n * (k + 1) + 1) * (p * tot gA x)
      + (2 * k + 2) * (n * p) + (2 * k + 1) * (2 * tot gA x * (n * p) + n * p * (1 + n * p)) := by
  have hb : EP (fun _ : Fin n => p) (busyArr x) = p * tot gA x := by
    unfold busyArr; rw [EP_sum]; unfold tot; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EP_mul, EP_ind]; ring
  have hc : EP (fun _ : Fin n => p) (fun Z => (Z.card : ℝ)) = n * p := by rw [EP_card]; simp
  have hs := EP_card_sq (n := n) h0 h1
  have step1 : next p (W k) x ≤ EP (fun _ => p) (fun Z => (W k x - 3 / 4 * tot gA x) +
      ((2 * n * (k + 1) + 1) * busyArr x Z + ((2 * k + 2) * (Z.card : ℝ)
        + ((2 * k + 1) * (2 * tot gA x) * (Z.card : ℝ) + (2 * k + 1) * (Z.card : ℝ) ^ 2)))) := by
    refine EP_mono (fun _ => h0) (fun _ => h1) fun Z _ => ?_
    have a := send_drift hk (arrive x Z)
    have b := W_arrive k hx Z
    have c : tot gA x ≤ tot gA (arrive x Z) := by
      unfold tot; refine Finset.sum_le_sum fun i _ => ?_
      unfold arrive; split_ifs
      · simpa [gA] using gA_le (x i)
      · exact le_rfl
    linarith
  rw [EP_add, EP_const, EP_add, EP_mul, EP_add, EP_mul, EP_add, EP_mul, EP_mul] at step1
  change _ ≤ _ + ((2 * n * (k + 1) + 1) * EP (fun _ : Fin n => p) (busyArr x) + _) at step1
  rw [hb, hc] at step1
  have : (2 * (k : ℝ) + 1) * EP (fun _ : Fin n => p) (fun Z => (Z.card : ℝ) ^ 2)
      ≤ (2 * k + 1) * (n * p * (1 + n * p)) := mul_le_mul_of_nonneg_left hs (by positivity)
  linarith

end EthernetBackoff
