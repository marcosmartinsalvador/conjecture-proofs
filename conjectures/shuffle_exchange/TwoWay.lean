import conjectures.shuffle_exchange.CoreTwo
import conjectures.shuffle_exchange.Columns
import conjectures.shuffle_exchange.OrderTwo

/-!
Two letters: `2n - 1` stages cannot realise the permutation `order k` of the words of length `n = k + 5`.
-/

open scoped Pointwise

namespace ShuffleExchange

/-- Any `n` consecutive columns tell the words apart. -/
lemma window_inj {k t : ℕ} {c : ℕ → Word 2 (k + 5) → Fin 2}
    (h : Function.Bijective (fun x (i : Fin (k + 4 + 1)) => c (t + i) x)) {e e' : Word 2 (k + 5)}
    (H : ∀ j, t ≤ j → j < t + k + 5 → c j e = c j e') : e = e' :=
  h.1 (funext fun i => H _ (by omega) (by omega))

/-- Any `n` consecutive columns take all values. -/
lemma window_surj {k t : ℕ} {c : ℕ → Word 2 (k + 5) → Fin 2}
    (h : Function.Bijective (fun x (i : Fin (k + 4 + 1)) => c (t + i) x)) (f : ℕ → Fin 2) :
    ∃ e, ∀ j, t ≤ j → j < t + k + 5 → c j e = f j := by
  obtain ⟨e, he⟩ := h.2 (fun i => f (t + i))
  refine ⟨e, fun j h1 h2 => ?_⟩
  have := congrFun he ⟨j - t, by omega⟩
  simpa [Nat.add_sub_cancel' h1] using this

/-- the letters: `s0` at the places `k+7 … 2k+6`, and `g` elsewhere -/
def fill {k : ℕ} (s0 : Fin k → Fin 2) (g : ℕ → Fin 2) : ℕ → Fin 2 := fun j =>
  if h : k + 7 ≤ j ∧ j < 2 * k + 7 then s0 ⟨j - (k + 7), by omega⟩ else g j

lemma fill_s {k : ℕ} (s0 : Fin k → Fin 2) (g : ℕ → Fin 2) (i : Fin k) : fill s0 g (k + 7 + i) = s0 i := by
  have : k + 7 ≤ k + 7 + (i : ℕ) ∧ k + 7 + (i : ℕ) < 2 * k + 7 := by omega
  simp [fill, this]

lemma fill_g {k : ℕ} (s0 : Fin k → Fin 2) (g : ℕ → Fin 2) (j : ℕ) (h : ¬ (k + 7 ≤ j ∧ j < 2 * k + 7)) :
    fill s0 g j = g j := by simp only [fill, h, dite_false]

lemma mid {k : ℕ} {c : ℕ → Word 2 (k + 5) → Fin 2} {e e' : Word 2 (k + 5)}
    (h : (fun i : Fin k => c (k + 7 + i) e) = fun i : Fin k => c (k + 7 + i) e') (j : ℕ) (h1 : k + 7 ≤ j)
    (h2 : j < 2 * k + 7) : c j e = c j e' := by
  have := congrFun h ⟨j - (k + 7), by omega⟩
  simpa [Nat.add_sub_cancel' h1] using this

theorem order_not_routable (k : ℕ) :
    order k ∉ (exchange 2 (k + 5) * {shuffle 2 (k + 5)}) ^ (2 * (k + 5) - 1) := by
  intro hP
  obtain ⟨c, c1, c2, c3⟩ := columns 2 (k + 4) (2 * (k + 5) - 1) (order k) hP
  have cin : ∀ x (i : ℕ) (h : i < k + 5), c i x = x ⟨i, h⟩ := fun x i h => c1 x ⟨i, h⟩
  have cout : ∀ x (i j : ℕ) (h : i < k + 5), j = 2 * k + 9 + i → c j x = order k x ⟨i, h⟩ := by
    rintro x i j h rfl
    rw [← c2 x ⟨i, h⟩]
    congr 1
  have w1 := c3 (k + 4) (by omega)
  have w2 := c3 (k + 5) (by omega)
  have w3 := c3 (k + 3) (by omega)
  have w4 := c3 (k + 6) (by omega)
  have w5 := c3 (k + 2) (by omega)
  have w6 := c3 (k + 7) (by omega)
  have cp : ∀ e, c (k + 2) e = lp e := fun e => cin e _ (by omega)
  have cq : ∀ e, c (k + 3) e = lq e := fun e => cin e _ (by omega)
  have cr : ∀ e, c (k + 4) e = lr e := fun e => cin e _ (by omega)
  have b1 : ∀ e, c (2 * k + 9) e = be e := by
    intro e
    rw [cout e 0 _ (by omega) (by omega)]
    by_cases hx : e = wx k
    · rw [hx, order_x, pre_0]; simp
    by_cases hy : e = wy k
    · rw [hy, order_y, pre_0]; simp
    rw [order_of_ne hx hy, pre_0]
  have b2 : ∀ e, c (2 * k + 10) e = order k e ⟨1, by omega⟩ := fun e => cout e 1 _ (by omega) (by omega)
  have b3 : ∀ e, c (2 * k + 11) e = order k e ⟨2, by omega⟩ := fun e => cout e 2 _ (by omega) (by omega)
  refine core (E := Word 2 (k + 5)) (K := Fin k → Fin 2) (c (k + 2)) (c (k + 3)) (c (k + 4)) (c (k + 5)) (c (k + 6))
    (c (2 * k + 7)) (c (2 * k + 8)) (c (2 * k + 9)) (c (2 * k + 10)) (c (2 * k + 11))
    (fun e i => c (k + 7 + i) e) (wx k) (wy k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e e' h1 h2 h3 h4 h5 h6
    refine window_inj w1 fun j j1 j2 => ?_
    by_cases hj : k + 7 ≤ j ∧ j < 2 * k + 7
    · exact mid h4 j hj.1 hj.2
    obtain rfl | rfl | rfl | rfl | rfl :
      j = k + 4 ∨ j = k + 5 ∨ j = k + 6 ∨ j = 2 * k + 7 ∨ j = 2 * k + 8 := by omega
    all_goals assumption
  · intro r0 a0 h0 s0 l0 z0
    obtain ⟨e, he⟩ := window_surj w1 (fill s0 fun j => if j = k + 4 then r0 else if j = k + 5 then a0 else
      if j = k + 6 then h0 else if j = 2 * k + 7 then l0 else z0)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [he _ (by omega) (by omega), fill_s])
      | (rw [he _ (by omega) (by omega), fill_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro e e' h1 h2 h3 h4 h5 h6
    refine window_inj w2 fun j j1 j2 => ?_
    by_cases hj : k + 7 ≤ j ∧ j < 2 * k + 7
    · exact mid h3 j hj.1 hj.2
    obtain rfl | rfl | rfl | rfl | rfl :
      j = k + 5 ∨ j = k + 6 ∨ j = 2 * k + 7 ∨ j = 2 * k + 8 ∨ j = 2 * k + 9 := by omega
    all_goals assumption
  · intro a0 h0 s0 l0 z0 b0
    obtain ⟨e, he⟩ := window_surj w2 (fill s0 fun j => if j = k + 5 then a0 else
      if j = k + 6 then h0 else if j = 2 * k + 7 then l0 else if j = 2 * k + 8 then z0 else b0)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [he _ (by omega) (by omega), fill_s])
      | (rw [he _ (by omega) (by omega), fill_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro e e' h1 h2 h3 h4 h5 h6
    refine window_inj w3 fun j j1 j2 => ?_
    by_cases hj : k + 7 ≤ j ∧ j < 2 * k + 7
    · exact mid h5 j hj.1 hj.2
    obtain rfl | rfl | rfl | rfl | rfl :
      j = k + 3 ∨ j = k + 4 ∨ j = k + 5 ∨ j = k + 6 ∨ j = 2 * k + 7 := by omega
    all_goals assumption
  · intro q0 r0 a0 h0 s0 l0
    obtain ⟨e, he⟩ := window_surj w3 (fill s0 fun j => if j = k + 3 then q0 else if j = k + 4 then r0 else
      if j = k + 5 then a0 else if j = k + 6 then h0 else l0)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [he _ (by omega) (by omega), fill_s])
      | (rw [he _ (by omega) (by omega), fill_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro e e' h1 h2 h3 h4 h5 h6
    refine window_inj w4 fun j j1 j2 => ?_
    by_cases hj : k + 7 ≤ j ∧ j < 2 * k + 7
    · exact mid h2 j hj.1 hj.2
    obtain rfl | rfl | rfl | rfl | rfl :
      j = k + 6 ∨ j = 2 * k + 7 ∨ j = 2 * k + 8 ∨ j = 2 * k + 9 ∨ j = 2 * k + 10 := by omega
    all_goals assumption
  · intro e e' h1 h2 h3 h4 h5 h6
    refine window_inj w5 fun j j1 j2 => ?_
    by_cases hj : k + 7 ≤ j ∧ j < 2 * k + 7
    · exact mid h6 j hj.1 hj.2
    obtain rfl | rfl | rfl | rfl | rfl :
      j = k + 2 ∨ j = k + 3 ∨ j = k + 4 ∨ j = k + 5 ∨ j = k + 6 := by omega
    all_goals assumption
  · intro p0 q0 r0 a0 h0 s0
    obtain ⟨e, he⟩ := window_surj w5 (fill s0 fun j => if j = k + 2 then p0 else if j = k + 3 then q0 else
      if j = k + 4 then r0 else if j = k + 5 then a0 else h0)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [he _ (by omega) (by omega), fill_s])
      | (rw [he _ (by omega) (by omega), fill_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro e e' h1 h2 h3 h4 h5 h6
    refine window_inj w6 fun j j1 j2 => ?_
    by_cases hj : k + 7 ≤ j ∧ j < 2 * k + 7
    · exact mid h1 j hj.1 hj.2
    obtain rfl | rfl | rfl | rfl | rfl :
      j = 2 * k + 7 ∨ j = 2 * k + 8 ∨ j = 2 * k + 9 ∨ j = 2 * k + 10 ∨ j = 2 * k + 11 := by omega
    all_goals assumption
  · intro s0 l0 z0 u1 u2 u3
    obtain ⟨e, he⟩ := window_surj w6 (fill s0 fun j => if j = 2 * k + 7 then l0 else if j = 2 * k + 8 then z0 else
      if j = 2 * k + 9 then u1 else if j = 2 * k + 10 then u2 else u3)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [he _ (by omega) (by omega), fill_s])
      | (rw [he _ (by omega) (by omega), fill_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro e
    rw [b1, cr, cq, cp, be]
  · intro e h1 h2
    rw [b2, b1, cr, cq, cp, order_of_ne h1 h2, pre_1, ga]
  · intro e h1 h2
    rw [b3, b1, cr, cq, cp, order_of_ne h1 h2, pre_2, ga]
  · rw [cp, lp_x]
  · rw [cq, lq_x]
  · rw [cr, lr_x]
  · rw [cp, lp_y]
  · rw [cq, lq_y]
  · rw [cr, lr_y]
  · rw [b2, order_y, pre_1]; simp
  · rw [b3, order_y, pre_2]; simp

end ShuffleExchange
