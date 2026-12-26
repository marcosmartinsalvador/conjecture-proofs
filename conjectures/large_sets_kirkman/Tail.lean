import conjectures.large_sets_kirkman.Bit

/-! All sizes from some point on. -/
namespace Kirk

/-- all sizes from `E + 1` to `X` -/
def Upto (E X : ℕ) : Prop := ∀ n, E < n → n ≤ X → L n

theorem climb {E X u w : ℕ} {ps : List ℕ} (H : Upto E X) (hE : E < w) (hw : w ≤ X) (hX : u * w + E ≤ X)
    (h : ∀ r, r ≤ w → Ok F1 u w [r] ps) (h2 : F2 u) (h3 : F2 (u + 1)) : Upto E (u * w + w) := by
  intro n h4 h5
  by_cases h6 : n ≤ X
  · exact H n h4 h6
  · have := num_L (h (n - u * w) (by omega)) (fun k a b => by
      have : k = u ∨ k = u + 1 := by simp at b; omega
      rcases this with rfl | rfl <;> assumption) (H w hE hw) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact H _ (by omega) (by omega))
    simpa [Nat.add_sub_cancel' (by omega : u * w ≤ n)] using this

/-- a chain of such steps, checked -/
def climbs (A1 A2 E : ℕ) : List (ℕ × List ℕ) → ℕ → ℕ
  | [], X => X
  | (u, ps) :: l, X => let w := ps.prod
    climbs A1 A2 E l (bif chk A1 ⟨0, u, 1, false, ps⟩ w && rng A2 u 2 && Nat.blt E w && Nat.ble w X && Nat.ble (u * w + E) X then u * w + w else X)

theorem climbs_ok {A1 A2 E : ℕ} (h1 : Inv F1 A1) (h2 : Inv F2 A2) : ∀ (l : List (ℕ × List ℕ)) {X}, Upto E X → Upto E (climbs A1 A2 E l X) := by
  intro l
  induction l with
  | nil => exact id
  | cons a l ih =>
    obtain ⟨u, ps⟩ := a
    intro X H
    rw [climbs]
    refine ih ?_
    cases h : (chk A1 ⟨0, u, 1, false, ps⟩ ps.prod && rng A2 u 2 && Nat.blt E ps.prod && Nat.ble ps.prod X && Nat.ble (u * ps.prod + E) X) with
    | false => exact H
    | true =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
      exact climb H (by simpa [Nat.blt] using c) (Nat.le_of_ble_eq_true d) (Nat.le_of_ble_eq_true e)
        (fun r hr => (chk_ok h1 (i := ⟨0, u, 1, false, ps⟩) rfl a (rs := [r]) rfl (by simpa using hr)).1) (h2 _ (rng_ok b le_rfl (by omega))) (h2 _ (rng_ok b (by omega) (by omega)))

theorem Upto.mono {E X Y : ℕ} (H : Upto E X) (h : Y ≤ X) : Upto E Y := fun n a b => H n a (b.trans h)

/-- from `8 * 9 ^ 17` on, with layers of size `8 ^ a * 9 ^ b` -/
theorem forever {E : ℕ} (h1 : ∀ k, 6 ≤ k → k ≤ 10 → F1 k) (h2 : F2 7) (h3 : F2 8) (hE : 8 * E < 8 ^ 17) (H : Upto E (8 * 9 ^ 17)) : ∀ n, E < n → L n := by
  have step : ∀ m, 17 ≤ m → Upto E (8 * 9 ^ m) → Upto E (8 * 9 ^ (m + 1)) := by
    intro m hm H
    have big : 7 * 8 ^ (m + 1) + E ≤ 8 * 9 ^ m := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have a : (8 : ℕ) ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by norm_num) d
      have b : 1 ≤ (8 : ℕ) ^ d := Nat.one_le_pow _ _ (by norm_num)
      have c : 7 * 8 ^ 18 + 8 ^ 17 ≤ 8 * 9 ^ 17 := by norm_num
      calc 7 * 8 ^ (17 + d + 1) + E ≤ 7 * 8 ^ (17 + d + 1) + 8 ^ 17 * 8 ^ d := by nlinarith
        _ = (7 * 8 ^ 18 + 8 ^ 17) * 8 ^ d := by ring
        _ ≤ (8 * 9 ^ 17) * 9 ^ d := Nat.mul_le_mul c a
        _ = _ := by ring
    have small : 8 * E < 8 ^ m := hE.trans_le (Nat.pow_le_pow_right (by norm_num) hm)
    have ok : ∀ j ≤ m + 1, ∀ r, r ≤ 9 ^ j * 8 ^ (m + 1 - j) → Ok F1 7 (9 ^ j * 8 ^ (m + 1 - j)) [r] (List.replicate j 9 ++ List.replicate (m + 1 - j) 8) := by
      intro j hj r hr
      have mm : ∀ p ∈ List.replicate j 9 ++ List.replicate (m + 1 - j) 8, p = 9 ∨ p = 8 := by
        intro p hp
        rcases List.mem_append.mp hp with h | h
        exacts [.inl (List.eq_of_mem_replicate h), .inr (List.eq_of_mem_replicate h)]
      refine Ok.any (by norm_num) (by simp) ?_ ?_ (by simpa using hr) ?_
      · rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (.inr le_rfl), List.pairwise_replicate.mpr (.inr le_rfl), fun a ha b hb => ?_⟩
        rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]; norm_num
      · intro p hp
        rcases mm p hp with rfl | rfl
        · exact ⟨pp_ok 9 (by decide), by simp⟩
        · exact ⟨pp_ok 8 (by decide), by simp⟩
      · intro p hp k a b
        rcases mm p hp with rfl | rfl <;> exact h1 k (by omega) (by omega)
    have all : ∀ j, j ≤ m + 1 → Upto E (8 * (9 ^ j * 8 ^ (m + 1 - j))) := by
      intro j
      induction j with
      | zero =>
        intro _
        have := climb (u := 7) (w := 9 ^ 0 * 8 ^ (m + 1 - 0)) H (by rw [pow_zero, one_mul, Nat.sub_zero, pow_succ]; omega) (by rw [pow_zero, one_mul, Nat.sub_zero]; omega)
          (by rw [pow_zero, one_mul, Nat.sub_zero]; exact big) (ok 0 (by omega)) h2 h3
        exact this.mono (by omega)
      | succ j ih =>
        intro hj
        have e : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
        have H' := ih (by omega)
        have e1 : 9 ^ j * 8 ^ (m + 1 - j) = 8 * (9 ^ j * 8 ^ (m + 1 - (j + 1))) := by rw [e, pow_succ]; ring
        have e2 : 9 ^ (j + 1) * 8 ^ (m + 1 - (j + 1)) = 9 * (9 ^ j * 8 ^ (m + 1 - (j + 1))) := by rw [pow_succ]; ring
        have e3 : 8 ^ m ≤ 9 ^ j * 8 ^ (m + 1 - (j + 1)) := by
          calc 8 ^ m = 8 ^ j * 8 ^ (m + 1 - (j + 1)) := by rw [← pow_add]; congr 1; omega
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) j)
        have := climb (u := 7) (w := 9 ^ (j + 1) * 8 ^ (m + 1 - (j + 1))) H' (by rw [e2]; omega) (by rw [e1, e2]; omega) (by rw [e1, e2]; omega) (ok (j + 1) hj) h2 h3
        exact this.mono (by omega)
    have := all (m + 1) le_rfl
    simpa using this
  have : ∀ d, Upto E (8 * 9 ^ (17 + d)) := by
    intro d
    induction d with
    | zero => exact H
    | succ d ih => exact step (17 + d) (Nat.le_add_right 17 d) ih
  intro n hn
  refine this n n hn ?_
  have a : n < 9 ^ n := Nat.lt_pow_self (by norm_num)
  have b : 9 ^ n ≤ 9 ^ (17 + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem Inv.bit {P : ℕ → Prop} {k : ℕ} (h : P k) : Inv P (1 <<< k) := by
  intro i hi
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
  rwa [show i = k by omega]

end Kirk
