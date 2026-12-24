import conjectures.normality_measure_minimum.Statement
import conjectures.normality_measure_minimum.Windows

/-! A sequence with normality measure at most `3 * m`, for `m` a power of two with `log₂ N ≤ m`. -/

namespace NormalityMeasure

open Finset

/-- The digits of the block written one after the other. -/
def D (m p : ℕ) : ZMod 2 := dig m (p / m) (p % m)

lemma D_add {m n i : ℕ} (hi : i < m) : D m (n * m + i) = dig m n i := by
  have h0 : 0 < m := by omega
  unfold D
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hi, Nat.add_comm, Nat.add_mul_div_right _ _ h0,
    Nat.div_eq_of_lt hi, Nat.zero_add]

/-- One offset `i`: among the first `q` words, `X` starts there `q / 2 ^ k` times, up to two. -/
lemma offset_err {a m k i : ℕ} (hm : m = 2 ^ a) (hk : k ≤ m) (hi : i < m) (X : Fin k → ZMod 2) (q : ℕ) :
    |(((range q).filter fun n => (fun s : Fin k => D m (n * m + i + s)) = X).card : ℝ) - q / 2 ^ k| ≤ 2 := by
  rcases le_or_gt (i + k) m with h | h
  · have e : ∀ n, (fun s : Fin k => D m (n * m + i + s)) = fun s : Fin k => dig m n (i + s) := by
      intro n; funext s
      rw [Nat.add_assoc, D_add (by have := s.2; omega)]
    simp only [e]
    refine (count_err (fun n (s : Fin k) => dig m n (i + s)) X (fun n n' hn hw => ?_) q).trans (by norm_num)
    exact inside_inj hk hn fun s hs => congrFun hw ⟨s, hs⟩
  · set w : ℕ → Fin k → ZMod 2 := fun n s =>
      if (s : ℕ) < m - i then dig m (n + 2 ^ m - 1) (i + s) else dig m n (i + s - m) with hw
    have e : ∀ n, (fun s : Fin k => D m (n * m + i + s)) = w (n + 1) := by
      intro n; funext s
      have hs := s.2
      simp only [hw]
      split_ifs with c
      · rw [Nat.add_assoc, D_add (by omega)]
        apply dig_congr
        have p := Nat.one_le_two_pow (n := m)
        rw [show n + 1 + 2 ^ m - 1 = n + 2 ^ m by omega, Nat.add_mod_right]
      · rw [show n * m + i + s = (n + 1) * m + (i + s - m) by rw [add_mul, one_mul]; omega,
          D_add (by omega)]
    simp only [e]
    have b := count_err w X (fun n n' hn hE => ?_) (q + 1)
    · have c : (((range (q + 1)).filter fun n => w n = X).card)
          = ((range q).filter fun n => w (n + 1) = X).card + if w 0 = X then 1 else 0 := by
        simp only [card_filter]; rw [sum_range_succ']
      rw [c] at b
      have p1 : (0 : ℝ) < 1 / 2 ^ k := by positivity
      have p2 : (1 : ℝ) / 2 ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have s : ((q + 1 : ℕ) : ℝ) / 2 ^ k = q / 2 ^ k + 1 / 2 ^ k := by push_cast; ring
      rw [s] at b
      rw [abs_le] at b ⊢
      push_cast at b
      split_ifs at b <;> constructor <;> linarith [b.1, b.2]
    · refine across_inj (r := m - i) hm hk (by omega) hn (fun s hs => ?_) (fun s hs => ?_)
      · have := congrFun hE ⟨s, by omega⟩
        simp only [hw, hs, ite_true] at this
        rwa [show m - (m - i) + s = i + s by omega]
      · have := congrFun hE ⟨m - i + s, by omega⟩
        simp only [hw, show ¬ (m - i + s < m - i) by omega, ite_false] at this
        rwa [show i + (m - i + s) - m = s by omega] at this

lemma card_words (P : ℕ → Prop) [DecidablePred P] (m q : ℕ) :
    ((range (q * m)).filter P).card = ∑ i ∈ range m, ((range q).filter fun n => P (n * m + i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  induction q with
  | zero => simp
  | succ q ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]

/-- All offsets together, and an unfinished word. -/
lemma stream_err {a m k : ℕ} (hm : m = 2 ^ a) (hk : k ≤ m) (X : Fin k → ZMod 2) (M : ℕ) :
    |(((range M).filter fun p => (fun s : Fin k => D m (p + s)) = X).card : ℝ) - M / 2 ^ k| ≤ 3 * m := by
  have h0 : 0 < m := by rw [hm]; positivity
  set P : ℕ → Prop := fun p => (fun s : Fin k => D m (p + s)) = X with hP
  set q := M / m
  have hM : M = q * m + M % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod M m).symm
  have hr : M % m < m := Nat.mod_lt _ h0
  have a1 : |(((range (q * m)).filter P).card : ℝ) - (q * m : ℕ) / 2 ^ k| ≤ 2 * m := by
    rw [card_words]
    have : ((∑ i ∈ range m, ((range q).filter fun n => P (n * m + i)).card : ℕ) : ℝ) - (q * m : ℕ) / 2 ^ k
        = ∑ i ∈ range m, ((((range q).filter fun n => P (n * m + i)).card : ℝ) - q / 2 ^ k) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      offset_err hm hk (mem_range.1 hi) X q).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; linarith
  have c1 : ((range (q * m)).filter P).card ≤ ((range M).filter P).card :=
    card_le_card (filter_subset_filter _ (range_mono (by omega)))
  have c2 : ((range M).filter P).card ≤ ((range (q * m)).filter P).card + M % m := by
    have : ((range M).filter P) ⊆ ((range (q * m)).filter P) ∪ Ico (q * m) M := by
      intro p hp
      simp only [mem_union, mem_filter, mem_range, mem_Ico] at hp ⊢
      rcases lt_or_ge p (q * m) with h | h
      · exact Or.inl ⟨h, hp.2⟩
      · exact Or.inr ⟨h, hp.1⟩
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Ico]; omega
  have c1' : (((range (q * m)).filter P).card : ℝ) ≤ ((range M).filter P).card := by exact_mod_cast c1
  have c2' : (((range M).filter P).card : ℝ) ≤ ((range (q * m)).filter P).card + (M % m : ℕ) := by
    exact_mod_cast c2
  have r1 : ((M % m : ℕ) : ℝ) ≤ m := by exact_mod_cast hr.le
  have r0 : (0 : ℝ) ≤ (M % m : ℕ) := Nat.cast_nonneg _
  have r2 : ((M % m : ℕ) : ℝ) / 2 ^ k ≤ (M % m : ℕ) := div_le_self r0 (one_le_pow₀ (by norm_num))
  have r3 : (0 : ℝ) ≤ ((M % m : ℕ) : ℝ) / 2 ^ k := by positivity
  have e : (M : ℝ) / 2 ^ k = (q * m : ℕ) / 2 ^ k + ((M % m : ℕ) : ℝ) / 2 ^ k := by
    rw [← add_div]; congr 1; exact_mod_cast hM
  rw [e]
  rw [abs_le] at a1 ⊢
  constructor <;> linarith [a1.1, a1.2]

/-- The first `N` digits of the block of order `m`. -/
def seq (m N : ℕ) : List Bool := (List.range N).map fun p => decide (D m p = 1)

lemma seq_length (m N : ℕ) : (seq m N).length = N := by simp [seq]

lemma zmod_two (b : Bool) (z : ZMod 2) : decide (z = 1) = b ↔ z = if b then 1 else 0 := by
  revert z; cases b <;> decide

lemma T_seq {m N M : ℕ} (X : List Bool) (h : M + X.length ≤ N + 1) :
    T (seq m N) M X = ((range M).filter fun p =>
      (fun s : Fin X.length => D m (p + s)) = fun s : Fin X.length => if X[s] then 1 else 0).card := by
  unfold T
  congr 1
  refine filter_congr fun n hn => ?_
  have hn := mem_range.1 hn
  rw [List.prefix_iff_eq_take, funext_iff]
  constructor
  · intro e s
    have hs := s.2
    have : X[(s : ℕ)] = decide (D m (n + s) = 1) := by
      rw [List.getElem_of_eq e hs]; simp [seq]
    exact (zmod_two _ _).1 this.symm
  · intro e
    apply List.ext_getElem
    · simp [seq]; omega
    · intro s hs _
      have := (zmod_two _ _).2 (e ⟨s, hs⟩)
      simpa [seq] using this.symm

lemma seq_measure {a m N : ℕ} (hm : m = 2 ^ a) (hN : N < 2 ^ (m + 1)) :
    normalityMeasure (seq m N) ≤ 3 * m := by
  refine Real.sSup_le ?_ (by positivity)
  rintro d ⟨k, M, X, -, h2, h3, -, h5, rfl⟩
  rw [seq_length] at h2 h5
  subst h3
  rw [T_seq X h5]
  refine stream_err hm ?_ _ M
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans_lt hN)
  omega

end NormalityMeasure
