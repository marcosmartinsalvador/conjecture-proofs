import conjectures.ethernet_backoff_stability.Proof

/-! Small facts that would fail if a definition were wrong. The proof does not use them. -/

namespace EthernetBackoff

variable {n : ℕ}

/-- the chances of all the sets of senders add up to 1 -/
theorem sum_pick (w : Fin n → ℝ) : ∑ S, pick w S = 1 := by
  have := EP_one w
  simpa [EP] using this

/-- `noReturn` is a chance -/
theorem noReturn_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) (x : State n) :
    noReturn p t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp [noReturn]
  | succ t ih =>
    rw [noReturn_succ]
    have h : ∀ Z, EP (sendProb (arrive x Z)) (fun S =>
        if resolve (arrive x Z) S = 0 then 0 else noReturn p t (resolve (arrive x Z) S)) ≤ 1 := by
      intro Z
      refine (EP_mono (g := fun _ => (1 : ℝ)) (send_nonneg _) (send_le _) fun S _ => ?_).trans
        (EP_one _).le
      split_ifs
      · exact zero_le_one
      · exact ih _
    exact (EP_mono (fun _ => h0) (fun _ => h1) fun Z _ => h Z).trans (EP_one _).le

/-- two stations that send at the same time both count a collision and keep their messages -/
example : resolve (fun _ : Fin 2 => ((1, 0) : ℕ × ℕ)) Finset.univ = fun _ => (1, 1) := by
  funext i; fin_cases i <;> simp [resolve] <;> decide

/-- a station that sends alone gets rid of its message, and the next one starts at 0 -/
example : resolve (fun _ : Fin 2 => ((3, 5) : ℕ × ℕ)) {0} = ![(2, 0), (3, 5)] := by
  funext i; fin_cases i <;> simp [resolve]

/-- one station alone never waits: its message leaves in the step in which it arrives -/
theorem noReturn_one_station (p : ℝ) : noReturn p 1 (0 : State 1) = 0 := by
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h0 : ({0} : Finset (Fin 1)) ≠ ∅ := by decide
  have e1 : resolve (arrive (0 : State 1) {0}) {0} = 0 := by
    funext i; fin_cases i; simp [resolve, arrive]
  have e2 : resolve (arrive (0 : State 1) ∅) ∅ = 0 := by funext i; simp [resolve, arrive]
  have e3 : pick (sendProb (arrive (0 : State 1) ∅)) {0} = 0 := by simp [pick, sendProb, arrive]
  have e4 : pick (sendProb (arrive (0 : State 1) {0})) ∅ = 0 := by simp [pick, sendProb, arrive]
  simp only [noReturn, hu, Finset.sum_pair h0.symm, e1, e2, e3, e4, ite_true, mul_zero, zero_mul,
    add_zero]

end EthernetBackoff
