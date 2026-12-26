import conjectures.large_sets_kirkman.Plain
import conjectures.large_sets_kirkman.Tail

/-! From the count to the plain statement. The sizes that are not reached are given as runs `(a, k)`: `a, ..., a + k - 1`. -/
namespace Kirk

/-- the runs as bits -/
def runs : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => ((1 <<< x.2 - 1) <<< x.1) ||| runs l

/-- the runs as a set -/
def exc : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | x :: l => Finset.Ico x.1 (x.1 + x.2) ∪ exc l

/-- how many numbers, if all runs end at `E` or before -/
def tot (E : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => bif Nat.ble (x.1 + x.2) (E + 1) then x.2 + tot E l else 1 <<< 100

theorem runs_mem : ∀ {l : List (ℕ × ℕ)} {n}, (runs l).testBit n = true → n ∈ exc l := by
  intro l
  induction l with
  | nil => intro n h; simp [runs] at h
  | cons x l ih =>
    intro n h
    rw [runs, Nat.testBit_or, Bool.or_eq_true] at h
    refine Finset.mem_union.mpr (h.imp (fun h => ?_) ih)
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at h
    exact Finset.mem_Ico.mpr (by omega)

theorem exc_card (E : ℕ) : ∀ l : List (ℕ × ℕ), (exc l).card ≤ tot E l ∨ 1 <<< 100 ≤ tot E l := by
  intro l
  induction l with
  | nil => left; simp [exc, tot]
  | cons x l ih =>
    rw [tot]
    cases h : Nat.ble (x.1 + x.2) (E + 1)
    · right; simp
    · rw [Bool.cond_true]
      refine ih.imp (fun ih => ?_) (fun ih => by omega)
      have := Finset.card_union_le (Finset.Ico x.1 (x.1 + x.2)) (exc l)
      rw [Nat.card_Ico] at this
      rw [exc]; omega

theorem exc_le (E : ℕ) : ∀ l : List (ℕ × ℕ), tot E l < 1 <<< 100 → ∀ n ∈ exc l, n ≤ E := by
  intro l
  induction l with
  | nil => intro _ n h; simp [exc] at h
  | cons x l ih =>
    intro h n hn
    rw [tot] at h
    cases h1 : Nat.ble (x.1 + x.2) (E + 1)
    · rw [h1, Bool.cond_false] at h; omega
    · rw [h1, Bool.cond_true] at h
      have := Nat.le_of_ble_eq_true h1
      rcases Finset.mem_union.mp hn with k | k
      · have := Finset.mem_Ico.mp k; omega
      · exact ih (by omega) n k

/-- every size outside the runs, from the bits `A` up to `E` and from `E + 1` on -/
theorem all_but {A E : ℕ} {l : List (ℕ × ℕ)} (hA : Inv L A) (h : rng (A ||| runs l) 0 (E + 1) = true) (hE : ∀ n, E < n → L n) :
    ∀ n, n ∉ exc l → L n := by
  intro n hn
  by_cases h1 : E < n
  · exact hE n h1
  · have := rng_ok h (Nat.zero_le n) (by omega)
    rw [Nat.testBit_or, Bool.or_eq_true] at this
    exact this.elim (hA n) (fun k => absurd (runs_mem k) hn)

theorem plain_of {E c : ℕ} {l : List (ℕ × ℕ)} (h : ∀ n, n ∉ exc l → L n) (hc : tot E l = c) (h1 : c < 1 <<< 100) :
    ∃ X : Finset ℕ, X.card ≤ c ∧ (∀ v ∈ X, v ≤ 6 * E + 3) ∧ ∀ v, v % 6 = 3 → v ∉ X → ∃ S, IsLargeSet v S := by
  subst hc
  refine ⟨(exc l).image fun n => 6 * n + 3, Finset.card_image_le.trans ((exc_card E l).resolve_right (by omega)), ?_, ?_⟩
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    have := exc_le E l h1 n hn
    omega
  · intro v hv hl
    have e : v = 6 * ((v - 3) / 6) + 3 := by omega
    rw [e]
    exact (h _ fun k => hl (Finset.mem_image.mpr ⟨_, k, e.symm⟩)).plain

end Kirk
