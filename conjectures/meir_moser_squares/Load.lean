import conjectures.meir_moser_squares.Start
import conjectures.meir_moser_squares.Window

/-!
**The load of the start**, counted in families of rows.

`Acc R D p e`: in the window that starts at bin `l`, the rows `R` have total width at most `∑ (D j * (b j - b (j+1)) + p j) + e l`, the sum
over the sixteen bins from `l`. `D` is a density (families spread evenly), `p` a width in one bin (single rows), `e` a width in one window.
-/

namespace MeirMoser

open Finset

def Acc (R : Multiset (ℝ × ℝ)) (D p e : ℕ → ℝ) : Prop :=
  ∀ l, 2 ^ 15 ≤ l → widthIn R l ≤ ∑ j ∈ Ico l (l + 16), (D j * (b j - b (j + 1)) + p j) + e l

theorem widthIn_add (R S : Multiset (ℝ × ℝ)) (l : ℕ) : widthIn (R + S) l = widthIn R l + widthIn S l := by
  simp [widthIn, Multiset.filter_add]

theorem widthIn_zero (l : ℕ) : widthIn 0 l = 0 := by simp [widthIn]

theorem b_step {j : ℕ} (hj : 1 ≤ j) : 0 ≤ b j - b (j + 1) := sub_nonneg.2 (b_anti hj (Nat.le_succ j))

theorem Acc.zero : Acc 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) := fun l _ => by simp [widthIn_zero]

theorem Acc.add {R S : Multiset (ℝ × ℝ)} {D p e D' p' e' : ℕ → ℝ} (h : Acc R D p e) (h' : Acc S D' p' e') :
    Acc (R + S) (fun j => D j + D' j) (fun j => p j + p' j) (fun j => e j + e' j) := fun l hl => by
  rw [widthIn_add]
  have h1 := h l hl
  have h2 := h' l hl
  have : ∑ j ∈ Ico l (l + 16), ((D j + D' j) * (b j - b (j + 1)) + (p j + p' j)) =
      ∑ j ∈ Ico l (l + 16), (D j * (b j - b (j + 1)) + p j) + ∑ j ∈ Ico l (l + 16), (D' j * (b j - b (j + 1)) + p' j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [this]; linarith

theorem Acc.mono {R : Multiset (ℝ × ℝ)} {D p e D' p' e' : ℕ → ℝ} (h : Acc R D p e) (hD : ∀ j, 2 ^ 15 ≤ j → D j ≤ D' j)
    (hp : ∀ j, 2 ^ 15 ≤ j → p j ≤ p' j) (he : ∀ j, 2 ^ 15 ≤ j → e j ≤ e' j) : Acc R D' p' e' := fun l hl => by
  refine (h l hl).trans (add_le_add (sum_le_sum fun j hj => ?_) (he l hl))
  have hj' := hl.trans (mem_Ico.1 hj).1
  exact add_le_add (mul_le_mul_of_nonneg_right (hD j hj') (b_step (by omega))) (hp j hj')

/-- One row in bin `j`. -/
theorem Acc.single {w h : ℝ} {j : ℕ} (hw : 0 ≤ w) (h1 : b (j + 1) < h) (h2 : h ≤ b j) (hj : 1 ≤ j) :
    Acc {(w, h)} (fun _ => 0) (fun i => if i = j then w else 0) (fun _ => 0) := fun l hl => by
  have e1 : ∑ i ∈ Ico l (l + 16), ((0 : ℝ) * (b i - b (i + 1)) + if i = j then w else 0) = if j ∈ Ico l (l + 16) then w else 0 := by
    simp only [zero_mul, zero_add]; exact sum_ite_eq' _ _ _
  rw [e1, add_zero, widthIn, Multiset.filter_singleton]
  by_cases c : b (l + 16) < h ∧ h ≤ b l
  · have c1 : l ≤ j := by
      by_contra hc
      have := b_anti (show 1 ≤ j + 1 by omega) (show j + 1 ≤ l by omega)
      linarith [c.2]
    have c2 : j < l + 16 := by
      by_contra hc
      have := b_anti (show 1 ≤ l + 16 by omega) (show l + 16 ≤ j by omega)
      linarith [c.1]
    simp [c.1, c.2, c1, c2]
  · rw [ite_eq_right c]
    have : (0 : ℝ) ≤ if j ∈ Ico l (l + 16) then w else 0 := by positivity
    simpa using this

/-- The width of a family in one window, as a sum over the rows of the family that lie there. -/
theorem widthIn_family (k : ℕ) (W H : ℕ → ℝ) (l : ℕ) :
    widthIn ((range k).val.map fun i => (W i, H i)) l = ∑ i ∈ (range k).filter (fun i => b (l + 16) < H i ∧ H i ≤ b l), W i := by
  rw [widthIn, Multiset.filter_map, Multiset.map_map]; rfl

/-- A short family: all of it may lie in one window. -/
theorem Acc.short {k : ℕ} {W H : ℕ → ℝ} {w : ℝ} {J₁ J₂ : ℕ} (hw : 0 ≤ w) (hW : ∀ i < k, W i ≤ w)
    (hH : ∀ i < k, b (J₂ + 1) < H i ∧ H i ≤ b J₁) :
    Acc ((range k).val.map fun i => (W i, H i)) (fun _ => 0) (fun _ => 0) (fun l => if l ≤ J₂ ∧ J₁ < l + 16 then k * w else 0) := fun l hl => by
  rw [widthIn_family]
  have e1 : ∑ j ∈ Ico l (l + 16), ((0 : ℝ) * (b j - b (j + 1)) + 0) = 0 := sum_eq_zero fun j _ => by ring
  rw [e1, zero_add]
  rcases ((range k).filter fun i => b (l + 16) < H i ∧ H i ≤ b l).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, sum_empty]; positivity
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hi
    obtain ⟨h4, h5⟩ := hH i (mem_range.1 h1)
    have c1 : l ≤ J₂ := by
      by_contra hc
      have := b_anti (show 1 ≤ J₂ + 1 by omega) (show J₂ + 1 ≤ l by omega)
      linarith
    have c2 : J₁ < l + 16 := by
      by_contra hc
      have := b_anti (show 1 ≤ l + 16 by omega) (show l + 16 ≤ J₁ by omega)
      linarith
    beta_reduce
    rw [ite_eq_left (⟨c1, c2⟩ : l ≤ J₂ ∧ J₁ < l + 16)]
    refine (sum_le_card_nsmul _ _ w fun i hi => hW i (mem_range.1 (mem_filter.1 hi).1)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hw
    exact_mod_cast (card_filter_le _ _).trans (card_range k).le

theorem steps_apart {k : ℕ} {H : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (hstep : ∀ i, i + 1 < k → H i + d ≤ H (i + 1)) {i j : ℕ} (hij : i < j) (hj : j < k) :
    H i + d ≤ H j := by
  induction j, hij using Nat.le_induction with
  | base => exact hstep i hj
  | succ j h ih => have := ih (by omega); have := hstep j hj; linarith

/-- A family whose heights go up by at least `d` each time: `k` rows of width at most `w`, all in the bins `J₁` to `J₂`. -/
theorem Acc.family {k : ℕ} {W H : ℕ → ℝ} {w d : ℝ} {J₁ J₂ : ℕ} (hw : 0 ≤ w) (hd : 0 < d) (hW : ∀ i < k, W i ≤ w) (hJ₁ : 1 ≤ J₁)
    (hH : ∀ i < k, b (J₂ + 1) < H i ∧ H i ≤ b J₁) (hstep : ∀ i, i + 1 < k → H i + d ≤ H (i + 1)) :
    Acc ((range k).val.map fun i => (W i, H i)) (fun j => if J₁ ≤ j ∧ j ≤ J₂ then w / d else 0) (fun _ => 0)
      (fun l => if l ≤ J₂ ∧ J₁ < l + 16 then w else 0) := fun l hl => by
  rw [widthIn_family]
  have hnn : 0 ≤ ∑ j ∈ Ico l (l + 16), ((if J₁ ≤ j ∧ j ≤ J₂ then w / d else 0) * (b j - b (j + 1)) + 0) :=
    sum_nonneg fun j hj => by
      have := b_step (j := j) (by have := (mem_Ico.1 hj).1; omega)
      positivity
  rcases ((range k).filter fun i => b (l + 16) < H i ∧ H i ≤ b l).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, sum_empty]; positivity
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hi
    obtain ⟨h4, h5⟩ := hH i (mem_range.1 h1)
    have c1 : l ≤ J₂ := by
      by_contra hc
      have := b_anti (show 1 ≤ J₂ + 1 by omega) (show J₂ + 1 ≤ l by omega)
      linarith
    have c2 : J₁ < l + 16 := by
      by_contra hc
      have := b_anti (show 1 ≤ l + 16 by omega) (show l + 16 ≤ J₁ by omega)
      linarith
    have c3 : J₁ ≤ J₂ := by
      by_contra hc
      have := b_anti (show 1 ≤ J₂ + 1 by omega) (show J₂ + 1 ≤ J₁ by omega)
      linarith
    beta_reduce
    rw [ite_eq_left (⟨c1, c2⟩ : l ≤ J₂ ∧ J₁ < l + 16)]
    set u := max l J₁ with hu
    set v := min (l + 16) (J₂ + 1) with hv
    have huv : u ≤ v := by omega
    -- the part of the window where the family is
    have e1 : ∑ j ∈ Ico l (l + 16), ((if J₁ ≤ j ∧ j ≤ J₂ then w / d else 0) * (b j - b (j + 1)) + 0) = w / d * (b u - b v) := by
      have e2 : Ico u v = (Ico l (l + 16)).filter fun j => J₁ ≤ j ∧ j ≤ J₂ := by
        ext j; simp only [mem_Ico, mem_filter]; omega
      have e3 : ∑ j ∈ Ico u v, (b j - b (j + 1)) = b u - b v := by
        rw [← neg_inj, ← sum_neg_distrib, neg_sub, ← sum_Ico_sub b huv]
        exact sum_congr rfl fun j _ => by ring
      rw [← e3, mul_sum, e2, sum_filter]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [e1]
    have hbu : b u = min (b l) (b J₁) := by
      rcases le_total l J₁ with h | h
      · rw [hu, max_eq_right h, min_eq_right (b_anti (by omega) h)]
      · rw [hu, max_eq_left h, min_eq_left (b_anti hJ₁ h)]
    have hbv : b v = max (b (l + 16)) (b (J₂ + 1)) := by
      rcases le_total (l + 16) (J₂ + 1) with h | h
      · rw [hv, min_eq_left h, max_eq_left (b_anti (by omega) h)]
      · rw [hv, min_eq_right h, max_eq_right (b_anti (by omega) h)]
    have hbuv : b v ≤ b u := b_anti (by omega) huv
    have hc := card_separated ((range k).filter fun i => b (l + 16) < H i ∧ H i ≤ b l) H hd hbuv
      (fun i hi => by
        obtain ⟨g1, g2, g3⟩ := mem_filter.1 hi
        obtain ⟨g4, g5⟩ := hH i (mem_range.1 g1)
        exact ⟨by rw [hbv]; exact max_lt g2 g4, by rw [hbu]; exact le_min g3 g5⟩)
      (fun i hi j hj hij => by
        have gi := mem_range.1 (mem_filter.1 hi).1
        have gj := mem_range.1 (mem_filter.1 hj).1
        rcases lt_or_gt_of_ne hij with h | h
        · have := steps_apart hd hstep h gj
          rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        · have := steps_apart hd hstep h gi
          exact le_trans (by linarith) (le_abs_self _))
    refine (sum_le_card_nsmul _ _ w fun i hi => hW i (mem_range.1 (mem_filter.1 hi).1)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc hw).trans (le_of_eq (by ring))

/-- An increasing row of numbers with steps of at least `δ` has at most `m` members in a half-open interval of length `m δ`. -/
theorem card_steps {k m : ℕ} {H : ℕ → ℝ} {d x z : ℝ} (hd : 0 < d) (hstep : ∀ i, i + 1 < k → H i + d ≤ H (i + 1)) (hz : z - x ≤ m * d)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i < k ∧ x < H i ∧ H i ≤ z) : s.card ≤ m := by
  by_contra hc
  have hne : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨a1, a2, a3⟩ := hs _ (s.min'_mem hne)
  obtain ⟨c1, c2, c3⟩ := hs _ (s.max'_mem hne)
  have h1 : s.card ≤ s.max' hne - s.min' hne + 1 := by
    refine (card_le_card (t := Icc (s.min' hne) (s.max' hne)) fun i hi => mem_Icc.2 ⟨s.min'_le i hi, s.le_max' i hi⟩).trans ?_
    rw [Nat.card_Icc]; have := s.min'_le _ (s.max'_mem hne); omega
  have h2 : ∀ t, s.min' hne + t < k → H (s.min' hne) + t * d ≤ H (s.min' hne + t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have := ih (by omega); have := hstep (s.min' hne + t) (by omega)
      push_cast; rw [← add_assoc]; linarith
  have h3 := h2 (s.max' hne - s.min' hne) (by have := s.min'_le _ (s.max'_mem hne); omega)
  rw [Nat.add_sub_cancel' (s.min'_le _ (s.max'_mem hne))] at h3
  have h4 : (m : ℝ) ≤ ((s.max' hne - s.min' hne : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ s.max' hne - s.min' hne)
  have := mul_le_mul_of_nonneg_right h4 hd.le
  linarith

/-- A family with few rows in each window: its heights go up by at least `d` each time, and `m d` is at least the height of a window below `b J₁`. -/
theorem Acc.sparse {k m : ℕ} {W H : ℕ → ℝ} {w d : ℝ} {J₁ J₂ : ℕ} (hw : 0 ≤ w) (hd : 0 < d) (hW : ∀ i < k, W i ≤ w) (hJ₁ : 1 ≤ J₁)
    (hH : ∀ i < k, b (J₂ + 1) < H i ∧ H i ≤ b J₁) (hstep : ∀ i, i + 1 < k → H i + d ≤ H (i + 1)) (hm : 196608 / (J₁ : ℝ) ^ 4 ≤ m * d) :
    Acc ((range k).val.map fun i => (W i, H i)) (fun _ => 0) (fun _ => 0) (fun l => if l ≤ J₂ ∧ J₁ < l + 16 then m * w else 0) := fun l hl => by
  rw [widthIn_family]
  have e1 : ∑ j ∈ Ico l (l + 16), ((0 : ℝ) * (b j - b (j + 1)) + 0) = 0 := sum_eq_zero fun j _ => by ring
  rw [e1, zero_add]
  rcases ((range k).filter fun i => b (l + 16) < H i ∧ H i ≤ b l).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, sum_empty]; positivity
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hi
    obtain ⟨h4, h5⟩ := hH i (mem_range.1 h1)
    have c1 : l ≤ J₂ := by
      by_contra hc
      have := b_anti (show 1 ≤ J₂ + 1 by omega) (show J₂ + 1 ≤ l by omega)
      linarith
    have c2 : J₁ < l + 16 := by
      by_contra hc
      have := b_anti (show 1 ≤ l + 16 by omega) (show l + 16 ≤ J₁ by omega)
      linarith
    beta_reduce
    rw [ite_eq_left (⟨c1, c2⟩ : l ≤ J₂ ∧ J₁ < l + 16)]
    -- the window below `b J₁`
    have hu1 : 1 ≤ max l J₁ := by omega
    have g1 : b (max l J₁) - b (l + 16) ≤ m * d := by
      have a1 := b_sub_le (i := max l J₁) (d := 16) hu1
      have a2 : b (max l J₁ + 16) ≤ b (l + 16) := b_anti (by omega) (by omega)
      have a3 : 12288 / ((max l J₁ : ℕ) : ℝ) ^ 4 ≤ 12288 / (J₁ : ℝ) ^ 4 := by
        have : (J₁ : ℝ) ≤ ((max l J₁ : ℕ) : ℝ) := by exact_mod_cast le_max_right l J₁
        have : (0 : ℝ) < J₁ := by exact_mod_cast hJ₁
        gcongr
      have a4 : 16 * (12288 / (J₁ : ℝ) ^ 4) = 196608 / (J₁ : ℝ) ^ 4 := by ring
      push_cast at a1 a3 ⊢
      linarith
    have hc := card_steps hd hstep g1 ((range k).filter fun i => b (l + 16) < H i ∧ H i ≤ b l) fun i hi => by
      obtain ⟨g2, g3, g4⟩ := mem_filter.1 hi
      refine ⟨mem_range.1 g2, g3, ?_⟩
      rcases le_total l J₁ with h | h
      · rw [max_eq_right h]; exact (hH i (mem_range.1 g2)).2
      · rw [max_eq_left h]; exact g4
    refine (sum_le_card_nsmul _ _ w fun i hi => hW i (mem_range.1 (mem_filter.1 hi).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hw

/-- The load condition of a good start, from the account. -/
theorem Acc.load {R : Multiset (ℝ × ℝ)} {D p e : ℕ → ℝ} (h : Acc R D p e)
    (hc : ∀ l : ℕ, 2 ^ 15 ≤ l → ((l : ℝ) + 15) * (∑ j ∈ Ico l (l + 16), (D j * (b j - b (j + 1)) + p j) + e l) ≤ 0.85 * 48) :
    ∀ l : ℕ, 2 ^ 15 ≤ l → ((l : ℝ) + 15) / 48 * widthIn R l ≤ 0.85 := fun l hl => by
  have h1 := h l hl
  have h2 := hc l hl
  have h3 : ((l : ℝ) + 15) * widthIn R l ≤ 0.85 * 48 := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; exact h3

end MeirMoser
