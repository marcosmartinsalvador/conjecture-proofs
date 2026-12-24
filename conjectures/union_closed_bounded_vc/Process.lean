import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Field

/-! Entropy of a sequence of yes/no answers, by counting. -/

namespace UCL
open Finset Real

variable {Ω γ δ : Type*} [DecidableEq γ] [DecidableEq δ]

/-- members of `s` with the same history as `w` -/
def cls (s : Finset Ω) (H : Ω → γ) (w : Ω) : Finset Ω := s.filter (fun v => H v = H w)

/-- members of `s` with the same history and the same answer as `w` -/
def ans (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) (w : Ω) : Finset Ω :=
  s.filter (fun v => H v = H w ∧ o v = o w)

lemma cls_pos {s : Finset Ω} {H : Ω → γ} {w : Ω} (hw : w ∈ s) : 0 < ((cls s H w).card : ℝ) := by
  have : w ∈ cls s H w := by simp [cls, hw]
  exact_mod_cast card_pos.2 ⟨w, this⟩

lemma ans_pos {s : Finset Ω} {H : Ω → γ} {o : Ω → Bool} {w : Ω} (hw : w ∈ s) :
    0 < ((ans s H o w).card : ℝ) := by
  have : w ∈ ans s H o w := by simp [ans, hw]
  exact_mod_cast card_pos.2 ⟨w, this⟩

lemma cls_congr {s : Finset Ω} {H : Ω → γ} {v w : Ω} (h : H v = H w) : cls s H v = cls s H w := by
  simp [cls, h]

lemma ans_congr {s : Finset Ω} {H : Ω → γ} {o : Ω → Bool} {v w : Ω} (h : H v = H w)
    (h' : o v = o w) : ans s H o v = ans s H o w := by
  simp [ans, h, h']

lemma al1 (p c m : ℝ) (hc : c ≠ 0) : p / m = p * (c / m) / c := by field_simp

lemma al2 (p c m c' : ℝ) : p * (c / m) * c' = p * c * (c' / m) := by ring

/-- one step of the peeling -/
lemma peel_step (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) (b : Bool) (g : Ω → ℝ)
    (hg0 : ∀ w ∈ s, 0 ≤ g w) (hg : ∀ v ∈ s, ∀ w ∈ s, H v = H w → g v = g w) :
    ∑ w ∈ s.filter (fun w => o w = b), g w / (ans s H o w).card ≤
      ∑ w ∈ s, g w / (cls s H w).card := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := s.filter (fun w => o w = b)) (t := s.image H) (g := H)
      (fun w hw => mem_image_of_mem H (mem_filter.1 hw).1),
    ← sum_fiberwise_of_maps_to (s := s) (t := s.image H) (g := H)
      (fun w hw => mem_image_of_mem H hw)]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨w0, hw0, rfl⟩ := mem_image.1 hc
  have hR : ∑ w ∈ s.filter (fun w => H w = H w0), g w / ((cls s H w).card : ℝ) = g w0 := by
    have : ∀ w ∈ s.filter (fun w => H w = H w0),
        g w / ((cls s H w).card : ℝ) = g w0 / ((cls s H w0).card : ℝ) := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_filter.1 hw
      rw [hg w h1 w0 hw0 h2, cls_congr h2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have h0 := cls_pos (H := H) hw0
    change ((cls s H w0).card : ℝ) * _ = _
    field_simp
  rw [hR]
  rcases ((s.filter (fun w => o w = b)).filter (fun w => H w = H w0)).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]; exact hg0 w0 hw0
  · obtain ⟨w1, hw1⟩ := h
    obtain ⟨h1, h2⟩ := mem_filter.1 hw1
    obtain ⟨h1, h3⟩ := mem_filter.1 h1
    have : ∀ w ∈ (s.filter (fun w => o w = b)).filter (fun w => H w = H w0),
        g w / ((ans s H o w).card : ℝ) = g w0 / ((ans s H o w1).card : ℝ) := by
      intro w hw
      obtain ⟨h4, h5⟩ := mem_filter.1 hw
      obtain ⟨h4, h6⟩ := mem_filter.1 h4
      rw [hg w h4 w0 hw0 h5, ans_congr (h5.trans h2.symm) (h6.trans h3.symm)]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have e : (s.filter (fun w => o w = b)).filter (fun w => H w = H w0) = ans s H o w1 := by
      ext w; simp only [ans, mem_filter, h2, h3]; tauto
    rw [e]
    have h0 := ans_pos (H := H) (o := o) h1
    apply le_of_eq
    field_simp

/-- the running product -/
noncomputable def W (s : Finset Ω) (H : ℕ → Ω → γ) (o : ℕ → Ω → Bool) (k : ℕ) (w : Ω) : ℝ :=
  ∏ i ∈ range k, ((cls s (H (i + 1)) w).card : ℝ) / (ans s (H i) (o i) w).card

structure Proc (s : Finset Ω) (H : ℕ → Ω → γ) (o : ℕ → Ω → Bool) (n : ℕ) : Prop where
  start : ∀ v ∈ s, ∀ w ∈ s, H 0 v = H 0 w
  hist : ∀ i < n, ∀ v ∈ s, ∀ w ∈ s, H (i + 1) v = H (i + 1) w → H i v = H i w
  answ : ∀ i < n, ∀ v ∈ s, ∀ w ∈ s, H (i + 1) v = H (i + 1) w → o i v = o i w
  inj : ∀ v ∈ s, ∀ w ∈ s, H n v = H n w → v = w

variable {s : Finset Ω} {H : ℕ → Ω → γ} {o : ℕ → Ω → Bool} {n : ℕ}

omit [DecidableEq γ] in
lemma Proc.down (P : Proc s H o n) {v w : Ω} (hv : v ∈ s) (hw : w ∈ s) :
    ∀ k ≤ n, H k v = H k w → ∀ i ≤ k, H i v = H i w := by
  intro k
  induction k with
  | zero => intro _ h i hi; obtain rfl : i = 0 := by omega
            exact h
  | succ k ih =>
    intro hk h i hi
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · exact ih (by omega) (P.hist k (by omega) v hv w hw h) i (by omega)
    · obtain rfl : i = k + 1 := by omega
      exact h

omit [DecidableEq γ] in
lemma Proc.downo (P : Proc s H o n) {v w : Ω} (hv : v ∈ s) (hw : w ∈ s) {k : ℕ} (hk : k ≤ n)
    (h : H k v = H k w) (i : ℕ) (hi : i < k) : o i v = o i w :=
  P.answ i (by omega) v hv w hw (P.down hv hw k hk h (i + 1) (by omega))

lemma W_nonneg (k : ℕ) (w : Ω) : 0 ≤ W s H o k w := by
  unfold W; positivity

lemma Proc.W_congr (P : Proc s H o n) {k : ℕ} (hk : k ≤ n) {v w : Ω} (hv : v ∈ s) (hw : w ∈ s)
    (h : H k v = H k w) : W s H o k v = W s H o k w := by
  unfold W
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [cls_congr (P.down hv hw k hk h (i + 1) (by omega)),
    ans_congr (P.down hv hw k hk h i (by omega)) (P.downo hv hw hk h i hi)]

lemma Proc.peel (P : Proc s H o n) (hs : s.Nonempty) (t : Ω) : ∀ k ≤ n,
    ∑ w ∈ s.filter (fun w => ∀ i < k, o i w = o i t), W s H o k w / (cls s (H k) w).card ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun w _ _ => div_nonneg (W_nonneg 0 w) (Nat.cast_nonneg _))) ?_
    have : ∀ w ∈ s, W s H o 0 w / ((cls s (H 0) w).card : ℝ) = 1 / (s.card : ℝ) := by
      intro w hw
      have e : cls s (H 0) w = s := by
        ext v; simp only [cls, mem_filter, and_iff_left_iff_imp]; exact fun hv => P.start v hv w hw
      rw [e]; simp only [W, range_zero, prod_empty]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have h0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    apply le_of_eq; field_simp
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    set g : Ω → ℝ := fun w => if ∀ i < k, o i w = o i t then W s H o k w else 0 with hgdef
    have key := peel_step s (H k) (o k) (o k t) g
      (fun w _ => by simp only [hgdef]; split_ifs; exacts [W_nonneg k w, le_rfl])
      (by
        intro v hv w hw h
        have h1 : (∀ i < k, o i v = o i t) ↔ (∀ i < k, o i w = o i t) := by
          constructor <;> intro h2 i hi
          · rw [← P.downo hv hw (by omega) h i hi]; exact h2 i hi
          · rw [P.downo hv hw (by omega) h i hi]; exact h2 i hi
        simp only [hgdef, h1, P.W_congr (by omega) hv hw h])
    have e2 : ∑ w ∈ s, g w / ((cls s (H k) w).card : ℝ) =
        ∑ w ∈ s.filter (fun w => ∀ i < k, o i w = o i t),
          W s H o k w / ((cls s (H k) w).card : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun w _ => ?_
      simp only [hgdef]; split_ifs <;> simp
    have e1 : ∑ w ∈ s.filter (fun w => o k w = o k t), g w / ((ans s (H k) (o k) w).card : ℝ) =
        ∑ w ∈ s.filter (fun w => ∀ i < k + 1, o i w = o i t),
          W s H o (k + 1) w / ((cls s (H (k + 1)) w).card : ℝ) := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun w hw => ?_
      have h3 : (∀ i < k + 1, o i w = o i t) ↔ (o k w = o k t ∧ ∀ i < k, o i w = o i t) := by
        constructor
        · intro h; exact ⟨h k (by omega), fun i hi => h i (by omega)⟩
        · rintro ⟨h, h'⟩ i hi
          rcases Nat.lt_or_ge i k with h4 | h4
          · exact h' i h4
          · obtain rfl : i = k := by omega
            exact h
      simp only [hgdef, h3]
      by_cases h4 : o k w = o k t <;> by_cases h5 : ∀ i < k, o i w = o i t
      · rw [ite_eq_left h4, ite_eq_left h5, ite_eq_left ⟨h4, h5⟩]
        have c0 := cls_pos (H := H (k + 1)) hw
        unfold W
        rw [prod_range_succ]
        exact al1 _ _ _ c0.ne'
      · simp [h4, h5]
      · simp [h4]
      · simp [h4]
    rw [← e1, ← e2]; exact key

/-- the entropy of the answers is at most the average code length of the outcomes -/
theorem Proc.entropy_le (P : Proc s H o n) (hs : s.Nonempty) (out : Ω → δ)
    (hout : ∀ v ∈ s, ∀ w ∈ s, out v = out w → ∀ i < n, o i v = o i w)
    (t : δ → ℝ) (ht : ∀ c ∈ s.image out, 0 < t c) (ht1 : ∑ c ∈ s.image out, (t c)⁻¹ ≤ 1) :
    ∑ i ∈ range n, ∑ w ∈ s, log ((cls s (H i) w).card / (ans s (H i) (o i) w).card) ≤
      ∑ w ∈ s, log (t (out w)) := by
  have h0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set X : Ω → ℝ := fun w => ∏ i ∈ range n,
    ((cls s (H i) w).card : ℝ) / (ans s (H i) (o i) w).card with hX
  have hXpos : ∀ w ∈ s, 0 < X w := fun w hw =>
    prod_pos fun i _ => div_pos (cls_pos hw) (ans_pos hw)
  have hXeq : ∀ w ∈ s, X w = s.card * (W s H o n w / (cls s (H n) w).card) := by
    intro w hw
    have e : cls s (H 0) w = s := by
      ext v; simp only [cls, mem_filter, and_iff_left_iff_imp]; exact fun hv => P.start v hv w hw
    have : ∀ k, (∏ i ∈ range k, ((cls s (H i) w).card : ℝ) / (ans s (H i) (o i) w).card) *
        (cls s (H k) w).card = s.card * W s H o k w := by
      intro k
      induction k with
      | zero => rw [e]; simp only [W, range_zero, prod_empty, one_mul, mul_one]
      | succ k ih =>
        have h1 := ans_pos (H := H k) (o := o k) hw
        have : W s H o (k + 1) w = W s H o k w *
            (((cls s (H (k + 1)) w).card : ℝ) / (ans s (H k) (o k) w).card) := by
          unfold W; rw [prod_range_succ]
        rw [this, prod_range_succ, ← mul_assoc, ← ih]
        exact al2 _ _ _ _
    have h2 := cls_pos (H := H n) hw
    have h3 := this n
    simp only [hX]
    rw [← mul_div_assoc, eq_div_iff h2.ne', h3]
  have htw : ∀ w ∈ s, 0 < t (out w) := fun w hw => ht _ (mem_image_of_mem out hw)
  have hsum : ∑ w ∈ s, X w / t (out w) ≤ s.card := by
    rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image out) (g := out)
      (fun w hw => mem_image_of_mem out hw)]
    calc _ ≤ ∑ c ∈ s.image out, s.card * (t c)⁻¹ := by
          refine sum_le_sum fun c hc => ?_
          have hc0 := ht c hc
          obtain ⟨w0, hw0, rfl⟩ := mem_image.1 hc
          have e : ∑ w ∈ s.filter (fun w => out w = out w0), X w / t (out w) =
              s.card * (t (out w0))⁻¹ *
                ∑ w ∈ s.filter (fun w => out w = out w0), W s H o n w / (cls s (H n) w).card := by
            rw [mul_sum]
            refine sum_congr rfl fun w hw => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hw
            rw [hXeq w h1, h2]; ring
          rw [e]
          have hp : ∑ w ∈ s.filter (fun w => out w = out w0),
              W s H o n w / ((cls s (H n) w).card : ℝ) ≤ 1 := by
            refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (P.peel hs w0 n le_rfl)
            · intro w hw
              obtain ⟨h1, h2⟩ := mem_filter.1 hw
              exact mem_filter.2 ⟨h1, hout w h1 w0 hw0 h2⟩
            · intro w _ _
              exact div_nonneg (W_nonneg n w) (Nat.cast_nonneg _)
          have : 0 ≤ (s.card : ℝ) * (t (out w0))⁻¹ := by positivity
          nlinarith
      _ = s.card * ∑ c ∈ s.image out, (t c)⁻¹ := by rw [mul_sum]
      _ ≤ _ := by nlinarith
  rw [sum_comm]
  have hlog : ∀ w ∈ s, ∑ i ∈ range n, log (((cls s (H i) w).card : ℝ) / (ans s (H i) (o i) w).card)
      = log (X w) := by
    intro w hw
    simp only [hX]
    rw [log_prod]
    intro i _
    exact (div_pos (cls_pos hw) (ans_pos hw)).ne'
  rw [sum_congr rfl hlog]
  have hj : ∀ w ∈ s, log (X w) ≤ X w / t (out w) - 1 + log (t (out w)) := by
    intro w hw
    have := log_le_sub_one_of_pos (div_pos (hXpos w hw) (htw w hw))
    rw [log_div (hXpos w hw).ne' (htw w hw).ne'] at this
    linarith
  calc _ ≤ ∑ w ∈ s, (X w / t (out w) - 1 + log (t (out w))) := sum_le_sum hj
    _ = (∑ w ∈ s, X w / t (out w)) - s.card + ∑ w ∈ s, log (t (out w)) := by
        rw [sum_add_distrib, sum_sub_distrib]; simp
    _ ≤ _ := by linarith

end UCL
