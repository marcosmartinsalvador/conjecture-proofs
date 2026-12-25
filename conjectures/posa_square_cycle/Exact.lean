import conjectures.posa_square_cycle.Link

/-!
The interval lemma with equality: `c = 2L + 6` and four intervals of both edges in a period.
Then both edges see two windows of three places, `L + 3` places apart.
-/

namespace Posa

open Finset

theorem per_four {φ : ℕ → Prop} (h : ∀ k, φ (k + 4) → φ k) (K : ℕ)
    (h4 : φ K ∧ φ (K + 1) ∧ φ (K + 2) ∧ φ (K + 3)) (h' : ∀ k, φ k → φ (k + 4)) (k : ℕ) : φ k := by
  have up : ∀ m, φ (K + 4 * m) ∧ φ (K + 4 * m + 1) ∧ φ (K + 4 * m + 2) ∧ φ (K + 4 * m + 3) := by
    intro m
    induction m with
    | zero => simpa using h4
    | succ m ih =>
      obtain ⟨a, b, c, d⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := h' _ a; rwa [show K + 4 * (m + 1) = K + 4 * m + 4 by ring]
      · have := h' _ b; rwa [show K + 4 * (m + 1) + 1 = K + 4 * m + 1 + 4 by ring]
      · have := h' _ c; rwa [show K + 4 * (m + 1) + 2 = K + 4 * m + 2 + 4 by ring]
      · have := h' _ d; rwa [show K + 4 * (m + 1) + 3 = K + 4 * m + 3 + 4 by ring]
  have down : ∀ m k, φ (k + 4 * m) → φ k := by
    intro m
    induction m with
    | zero => intro k h; simpa using h
    | succ m ih =>
      intro k hk; exact ih k (h _ (by rwa [show k + 4 * m + 4 = k + 4 * (m + 1) by ring]))
  apply down (K + 1)
  obtain ⟨m, hm⟩ : ∃ m, k + 4 * (K + 1) = K + 4 * m ∨ k + 4 * (K + 1) = K + 4 * m + 1 ∨
      k + 4 * (K + 1) = K + 4 * m + 2 ∨ k + 4 * (K + 1) = K + 4 * m + 3 :=
    ⟨(k + 4 * (K + 1) - K) / 4, by omega⟩
  obtain ⟨u0, u1, u2, u3⟩ := up m
  rcases hm with e | e | e | e <;> rw [e] <;> assumption

theorem Two.exact {c L : ℕ} {a b a' b' : ℕ → ℕ} (h : Two c L 4 4 a b a' b') (hL : 4 ≤ L)
    (hc : c = 2 * L + 6) : (∀ k, b (k + 2) = b k + (L + 3)) ∧ (∀ j, a' (j + 2) = a' j + (L + 3)) ∧
      ∃ J K, a' (J + 1) = a' J + 1 ∧ b K = a' J + 1 ∧ b (K + 1) = a' J + 2 := by
  obtain ⟨j, k, h1, h2, h3⟩ := h.hole
  obtain ⟨J, hJ⟩ : ∃ J, J = j + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = k + 1 := ⟨_, rfl⟩
  rw [← hJ] at h2 h3
  rw [← hK] at h3
  have pbk := h.pb k
  have paj := h.pa' j
  have e1 : b (K + 3) = b k + c := by rw [← pbk, hK]
  have e2 : a' (J + 3) = a' j + c := by rw [← paj, hJ]
  have h4 : a' (J + 3) ≤ b (K + 3) := by omega
  have pb0 := h.pb K
  have pb1 := h.pb (K + 1)
  have pa0 := h.pa' J
  have pa1 := h.pa' (J + 1)
  have lt0 := h.lt K
  have lt1 := h.lt (K + 1)
  have lt2 := h.lt (K + 2)
  have lt3 := h.lt (K + 3)
  have lt4 := h.lt (K + 4)
  have le0 := h.le K
  have le1 := h.le (K + 1)
  have le2 := h.le (K + 2)
  have le3 := h.le (K + 3)
  have lt0' := h.lt' J
  have lt1' := h.lt' (J + 1)
  have lt2' := h.lt' (J + 2)
  have lt3' := h.lt' (J + 3)
  have le0' := h.le' J
  have le1' := h.le' (J + 1)
  have le2' := h.le' (J + 2)
  simp only [add_assoc, Nat.reduceAdd] at pb1 pa1 le1 le2 le3 le1' le2'
  -- the conclusion from the shape 2 + 2
  have fin : a' (J + 1) = a' J + 1 → b K = a' J + 1 → b (K + 1) = a' J + 2 →
      a' (J + 2) = a' J + (L + 3) → a' (J + 3) = a' J + (L + 4) → b (K + 2) = a' J + (L + 4) →
      b (K + 3) = a' J + (L + 5) →
      (∀ k, b (k + 2) = b k + (L + 3)) ∧ (∀ j, a' (j + 2) = a' j + (L + 3)) ∧
        ∃ J K, a' (J + 1) = a' J + 1 ∧ b K = a' J + 1 ∧ b (K + 1) = a' J + 2 := by
    intro q1 q2 q3 q4 q5 q6 q7
    refine ⟨?_, ?_, J, K, q1, q2, q3⟩
    · have pp : ∀ k, b (k + 4 + 2) = b (k + 2) + c := fun k => by
        rw [show k + 4 + 2 = k + 2 + 4 by ring, h.pb]
      refine per_four (fun k hk => ?_) K ⟨by omega, ?_, ?_, ?_⟩ (fun k hk => ?_)
      · have := pp k; have := h.pb k; omega
      · simp only [add_assoc, Nat.reduceAdd]; omega
      · simp only [add_assoc, Nat.reduceAdd]; omega
      · simp only [add_assoc, Nat.reduceAdd]; omega
      · have := pp k; have := h.pb k; omega
    · have pp : ∀ k, a' (k + 4 + 2) = a' (k + 2) + c := fun k => by
        rw [show k + 4 + 2 = k + 2 + 4 by ring, h.pa']
      refine per_four (fun k hk => ?_) J ⟨by omega, ?_, ?_, ?_⟩ (fun k hk => ?_)
      · have := pp k; have := h.pa' k; omega
      · simp only [add_assoc, Nat.reduceAdd]; omega
      · simp only [add_assoc, Nat.reduceAdd]; omega
      · simp only [add_assoc, Nat.reduceAdd]; omega
      · have := pp k; have := h.pa' k; omega
  rcases h.split h3 h4 with h5 | ⟨i, i', hi, hi', h6, h7, h8⟩
  · exfalso
    have := (h.block (by omega) (s' := 3) h5).2.2.1 (by omega) (by omega)
    omega
  · have hb := h.block (by omega) (s' := i') h6
    obtain ⟨B, hB1, hB2⟩ := h.arc hL (3 - i - 1) (3 - i' - 1) (J + i + 1) (K + i' + 1) h8
      (by rw [show J + i + 1 + (3 - i - 1) = J + 3 by omega,
            show K + i' + 1 + (3 - i' - 1) = K + 3 by omega]; exact h4)
    rw [show K + i' + 1 + (3 - i' - 1) = K + 3 by omega] at hB1 hB2
    have c1 : ((3 - i - 1 : ℕ) : ℤ) = 2 - i := by omega
    have c2 : ((3 - i' - 1 : ℕ) : ℤ) = 2 - i' := by omega
    rw [c1, c2] at hB1 hB2
    have hB0 : B = 0 := by
      by_contra h0
      have : (1 : ℤ) * (L - 1) ≤ B * (L - 1) := by
        apply mul_le_mul_of_nonneg_right <;> omega
      omega
    subst hB0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hB1 hB2
    have : (i = 1 ∧ i' = 1) ∨ (i = 0 ∧ i' = 2) ∨ (i = 2 ∧ i' = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [add_assoc, Nat.reduceAdd] at *
      have g1 := h.g (J + 3) (K + 2)
      exact fin (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exfalso
      simp only [add_assoc, Nat.reduceAdd, add_zero] at *
      have g1 := h.g' (J + 1) (K + 4)
      have g2 := h.g' (J + 2) (K + 4)
      omega
    · exfalso
      simp only [add_assoc, Nat.reduceAdd, add_zero] at *
      have g1 := h.g' J (K + 1)
      have g2 := h.g' (J + 1) (K + 1)
      omega

/-- differences alternate between `1` and `D - 1` -/
theorem alt {φ : ℕ → ℕ} {D : ℕ} (h : ∀ k, φ (k + 2) = φ k + D) (K : ℕ) (hK : φ (K + 1) = φ K + 1)
    (k : ℕ) : φ (k + 1) = φ k + 1 ∨ φ (k + 1) + 1 = φ k + D := by
  have mul : ∀ m k, φ (k + 2 * m) = φ k + m * D := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih => intro k; rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring, h, ih]; ring
  obtain ⟨m, m', hm⟩ : ∃ m m', k + 2 * m = K + 2 * m' ∨ k + 2 * m = K + 1 + 2 * m' :=
    ⟨K, (k + K) / 2, by omega⟩
  have e1 := mul m k
  have e2 := mul m (k + 1)
  rcases hm with hm | hm
  · left
    have e3 := mul m' K
    have e4 := mul m' (K + 1)
    rw [hm] at e1
    rw [show k + 1 + 2 * m = K + 1 + 2 * m' by omega] at e2
    omega
  · right
    have e3 := mul m' (K + 1)
    have e4 := mul m' (K + 2)
    have := h K
    rw [hm] at e1
    rw [show k + 1 + 2 * m = K + 2 + 2 * m' by omega] at e2
    omega

/-- **The two windows.** -/
theorem windows {c L : ℕ} {a b a' b' : ℕ → ℕ} (h : Two c L 4 4 a b a' b')
    (h' : Two c L 4 4 a' b' a b) (hL : 4 ≤ L) (hc : c = 2 * L + 6) : (∀ k, b (k + 2) = b k + (L + 3)) ∧
    (∃ K, b (K + 1) = b K + 1) ∧ ∃ N, ∀ K, N ≤ K → b (K + 1) = b K + 1 →
      a K + 1 = b K ∧ a (K + 1) = b K ∧ a (K + 2) = b K + (L + 2) ∧
        ∃ J, a' J + 1 = b K ∧ b' J = b K ∧ b' (J + 1) = b K + 1 := by
  obtain ⟨p1, p2, J₀, K₀, p3, p4, p5⟩ := h.exact hL hc
  obtain ⟨q1, q2, J₁, K₁, q3, q4, q5⟩ := h'.exact hL hc
  refine ⟨p1, ⟨K₀, by omega⟩, K₀, fun K hK hb => ?_⟩
  have mul : ∀ {φ : ℕ → ℕ}, (∀ k, φ (k + 2) = φ k + (L + 3)) → ∀ m k, φ (k + 2 * m) = φ k + m * (L + 3) := by
    intro φ h m
    induction m with
    | zero => intro k; simp
    | succ m ih => intro k; rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring, h, ih]; ring
  obtain ⟨m, hm⟩ : ∃ m, K = K₀ + 2 * m ∨ K = K₀ + 1 + 2 * m := ⟨(K - K₀) / 2, by omega⟩
  rcases hm with rfl | rfl
  swap
  · exfalso
    have e1 := mul p1 m (K₀ + 1)
    have e2 := mul p1 m (K₀ + 2)
    have e3 := p1 K₀
    rw [show K₀ + 1 + 2 * m + 1 = K₀ + 2 + 2 * m by ring] at hb
    omega
  · have e1 := mul p1 m K₀
    have e2 := mul p2 m J₀
    have e3 := mul p2 m (J₀ + 1)
    set K := K₀ + 2 * m with hK'
    set J := J₀ + 2 * m with hJ'
    rw [show J₀ + 1 + 2 * m = J + 1 by omega] at e3
    have l1 := h.lt' J
    have l2 := h.le' J
    have l3 := h.lt (K + 1)
    have l4 := h.le K
    have r1 := q2 K
    have r2 := q2 (K + 1)
    have r3 := q1 J
    have r4 := q1 (J + 1)
    simp only [add_assoc, Nat.reduceAdd] at r2 r4
    have g1 := h.g' J (K + 2)
    have g2 := h.g' (J + 1) (K + 3)
    have s1 := alt q2 J₁ q3 K
    have s2 := alt q1 K₁ (by omega) J
    refine ⟨by omega, by omega, by omega, J, by omega, by omega, by omega⟩

end Posa
