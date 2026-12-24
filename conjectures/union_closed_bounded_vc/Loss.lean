import conjectures.union_closed_bounded_vc.Defs
import conjectures.union_closed_bounded_vc.LCommon

/-! The loss lemma: if `A` shatters no `d + 1` of the first `n` questions, then `∑_{i < n} (c A X i)²` is
bounded by a number that depends only on `d`. -/

namespace UCL.Loss
open Finset Real

section
variable {ι : Type} [Fintype ι] {X : ι → ℕ → Bool} {w : ι → ℝ} {i t n : ℕ} {x y : ι}

/-- both answers can be reached from a cell that is split -/
lemma both (hw : ∀ x, 0 ≤ w x) (hy : 0 < w y) (hs : 0 < s X w i y) (b : Bool) :
    ∃ z ∈ cl X i y, 0 < w z ∧ X z i = b ∧ s X w i z = s X w i y := by
  classical
  by_cases h : X y i = b
  · exact ⟨y, self_cl, hy, h, rfl⟩
  have h1 := (sg_pos (ms_nonneg hw) (sub_nonneg.2 (ms_anti hw (Nat.le_succ i))) hs).2
  have h2 : ms X w i y - ms X w (i + 1) y = ∑ z ∈ cl X i y \ cl X (i + 1) y, w z := by
    unfold ms; rw [sub_eq_iff_eq_add, sum_sdiff (cl_anti (Nat.le_succ i))]
  rw [h2] at h1
  obtain ⟨z, hz, hz'⟩ := exists_lt_of_sum_lt (s := cl X i y \ cl X (i + 1) y) (f := fun _ => (0 : ℝ))
    (g := w) (by simpa using h1)
  obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
  have hne : X z i ≠ X y i := fun e => hz2 (mem_cl_succ.2 ⟨hz1, e⟩)
  refine ⟨z, hz1, hz', ?_, ?_⟩
  · cases h3 : X z i <;> cases h4 : X y i <;> cases b <;> simp_all
  · unfold s
    rw [ms_other hz1 hne, ms_congr hz1, sub_sub_cancel, sg_comm]

end

/-- after `k` rounds: `k` questions whose answers can be chosen freely, each choice at a small cost -/
def State {ι : Type} [Fintype ι] (X : ι → ℕ → Bool) (n : ℕ) (w : ι → ℝ) (K P : ℝ) (k : ℕ) : Prop :=
  ∃ t ≤ n, ∃ I ⊆ range t, I.card = k ∧ ∑ i ∈ range t, cc X w i ^ 2 ≤ K ∧
    ∃ xs : Finset ℕ → ι, ∀ T ⊆ I, 0 < w (xs T) ∧ (∀ i ∈ I, X (xs T) i = true ↔ i ∈ T) ∧
      PP X w t (xs T) ≤ P

lemma window (c : ℕ → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) {t n : ℕ} {R : ℝ} (hR : 0 < R)
    (h : R ≤ ∑ i ∈ Ico t n, c i ^ 2) :
    ∃ e, t ≤ e ∧ e ≤ n ∧ R ≤ ∑ i ∈ Ico t e, c i ^ 2 ∧ ∑ i ∈ Ico t e, c i ^ 2 ≤ R + 1 := by
  classical
  have hex : ∃ e, R ≤ ∑ i ∈ Ico t e, c i ^ 2 := ⟨n, h⟩
  have h1 := Nat.find_spec hex
  have hle : Nat.find hex ≤ n := Nat.find_min' hex h
  have hlt : t < Nat.find hex := by
    by_contra h2
    rw [Ico_eq_empty_of_le (not_lt.1 h2), sum_empty] at h1
    linarith
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h2 := Nat.find_min hex (m := m) (by omega)
  refine ⟨Nat.find hex, hlt.le, hle, h1, ?_⟩
  rw [hm, sum_Ico_succ_top (by omega)]
  have h3 : c m ^ 2 ≤ 1 := pow_le_one₀ (hc0 m) (hc1 m)
  push Not at h2
  linarith

lemma rounds (k : ℕ) : ∃ K P : ℝ, 0 ≤ K ∧ 1 ≤ P ∧ ∀ (ι : Type) [Fintype ι] (X : ι → ℕ → Bool) (n : ℕ)
    (w : ι → ℝ), Best X n w → K < KK X n w → State X n w K P k := by
  classical
  induction k with
  | zero =>
    refine ⟨0, 1, le_rfl, le_rfl, fun ι _ X n w B _ => ?_⟩
    obtain ⟨x, -, hx⟩ := exists_lt_of_sum_lt (s := (univ : Finset ι)) (f := fun _ => (0 : ℝ))
      (g := w) (by rw [B.total]; simp)
    refine ⟨0, Nat.zero_le _, ∅, empty_subset _, card_empty, by simp, fun _ => x, fun T _ => ⟨hx, ?_, ?_⟩⟩
    · intro i hi; simp at hi
    · simp [PP]
  | succ k ih =>
    obtain ⟨K, P, hK, hP, ih⟩ := ih
    set R := 32 * ((2 ^ k : ℕ) : ℝ) ^ 2 * P with hR
    have hR0 : 0 < R := by positivity
    refine ⟨K + R + 1, 2480 * ((2 ^ k : ℕ) : ℝ) * (R + 1) + 12, by positivity,
      by have : 0 ≤ 2480 * ((2 ^ k : ℕ) : ℝ) * (R + 1) := by positivity
         linarith, fun ι _ X n w B hlt => ?_⟩
    obtain ⟨t, htn, I, hI, hIc, hKt, xs, hxs⟩ := ih ι X n w B (by linarith)
    have hw := B.nonneg
    have hc1 : ∀ i, cc X w i ≤ 1 := fun i => (cc_le hw).trans B.total.le
    have htail : R ≤ ∑ i ∈ Ico t n, cc X w i ^ 2 := by
      have := sum_range_add_sum_Ico (fun i => cc X w i ^ 2) htn
      unfold KK at hlt
      linarith
    obtain ⟨e, hte, hen, hRe, hRe'⟩ := window (cc X w) (fun _ => cc_nonneg hw) hc1 hR0 htail
    have hcard : I.powerset.card = 2 ^ k := by rw [card_powerset, hIc]
    obtain ⟨i, hi, hsp⟩ := B.common I.powerset xs ⟨∅, empty_mem_powerset _⟩ hte hen rfl hP
      (fun T hT => (hxs T (mem_powerset.1 hT)).1) (fun T hT => (hxs T (mem_powerset.1 hT)).2.2)
      (by rw [hcard]; exact hRe)
    obtain ⟨hti, hie⟩ := mem_Ico.1 hi
    have hiI : i ∉ I := fun h => by have := mem_range.1 (hI h); omega
    have hnew : ∀ T ⊆ insert i I, ∃ z, 0 < w z ∧ (∀ j ∈ insert i I, X z j = true ↔ j ∈ T) ∧
        PP X w (i + 1) z ≤ 2480 * ((2 ^ k : ℕ) : ℝ) * (R + 1) + 12 := by
      intro T hT
      have hT' : T.erase i ⊆ I := by
        intro j hj
        obtain ⟨h1, h2⟩ := mem_erase.1 hj
        exact (mem_insert.1 (hT h2)).resolve_left h1
      obtain ⟨y, hy, hwy, hsy, hPy⟩ := hsp _ (mem_powerset.2 hT')
      have hs0 : 0 < s X w i y := lt_of_le_of_lt (by have := cc_nonneg (X := X) (i := i) hw; positivity) hsy
      obtain ⟨z, hz, hwz, hzi, hsz⟩ := both hw hwy hs0 (decide (i ∈ T))
      refine ⟨z, hwz, fun j hj => ?_, ?_⟩
      · rcases mem_insert.1 hj with rfl | hj
        · rw [hzi]; simp
        · have hjt := mem_range.1 (hI hj)
          have hne : j ≠ i := by omega
          rw [mem_cl.1 hz j (by omega), mem_cl.1 hy j hjt, (hxs _ hT').2.1 j hj, mem_erase]
          exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
      · rw [PP_succ, PP_congr hz]
        have h1 : cc X w i * D X w i z ≤ 12 := by
          refine cost_le (ms_nonneg hw) (sub_nonneg.2 (ms_anti hw (Nat.le_succ i))) (cc_nonneg hw) ?_
          rw [← hsz] at hsy; exact hsy
        rw [hcard] at hPy
        have h2 : 2480 * ((2 ^ k : ℕ) : ℝ) * ∑ i ∈ Ico t e, cc X w i ^ 2 ≤
            2480 * ((2 ^ k : ℕ) : ℝ) * (R + 1) := by gcongr
        linarith
    have : Nonempty ι := ⟨xs ∅⟩
    choose! zs hzs using hnew
    refine ⟨i + 1, by omega, insert i I, ?_, by rw [card_insert_of_notMem hiI, hIc], ?_, zs, hzs⟩
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · simp
      · have := mem_range.1 (hI hj); rw [mem_range]; omega
    · have h1 := sum_range_add_sum_Ico (fun i => cc X w i ^ 2) hte
      have h2 : ∑ j ∈ range (i + 1), cc X w j ^ 2 ≤ ∑ j ∈ range e, cc X w j ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => sq_nonneg _
      linarith

/-- the two ways of writing the average agree -/
lemma c_eq {ι : Type} [DecidableEq ι] (A : Finset ι) (X : ι → ℕ → Bool) (hA : A.Nonempty) (i : ℕ) :
    c A X i = cc (fun x : A => X x) (fun _ => (A.card : ℝ)⁻¹) i := by
  classical
  have hr : (0 : ℝ) < (A.card : ℝ)⁻¹ := by
    have := hA.card_pos; positivity
  set r := (A.card : ℝ)⁻¹ with hrdef
  set Y : A → ℕ → Bool := fun x => X x
  have hm : ∀ j x, ms Y (fun _ => r) j x = r * (cl Y j x).card := fun j x => by
    unfold ms; rw [sum_const, nsmul_eq_mul, mul_comm]
  have hcell : ∀ j (x : A), ((cl Y j x).map (Function.Embedding.subtype _)) = cell A X j x := by
    intro j x
    ext y
    simp only [mem_map, mem_cl, cell, mem_filter, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨z, h, rfl⟩; exact ⟨z.2, h⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2, rfl⟩
  unfold c cc
  rw [div_eq_mul_inv, sum_mul, ← sum_coe_sort A]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  congr 1
  unfold s sg
  rw [add_sub_cancel, hm, hm]
  have hn : (0 : ℝ) < (cl Y i x).card := by exact_mod_cast card_pos.2 ⟨x, self_cl⟩
  set N : ℝ := ((cl Y i x).card : ℝ) with hN
  have hu : u A X i x = (((cl Y i x).filter fun y => Y y i = true).card : ℝ) / N := by
    unfold u
    rw [← hcell i x, filter_map, card_map, card_map]
    rfl
  have hsum : (((cl Y i x).filter fun y => Y y i = true).card : ℝ) +
      ((cl Y i x).filter fun y => ¬ Y y i = true).card = N := by
    rw [hN]; exact_mod_cast card_filter_add_card_filter_not (s := cl Y i x) (fun y => Y y i = true)
  have hdiv : ∀ a : ℝ, min (r * a) (r * N - r * a) / (r * N) = min (a / N) (1 - a / N) := by
    intro a
    rw [← mul_sub, ← mul_min_of_nonneg _ _ hr.le, mul_div_mul_left _ _ hr.ne',
      ← min_div_div_right hn.le, sub_div, div_self hn.ne']
  rw [hdiv, hu]
  congr 1
  cases hx : Y x i
  · have e : cl Y (i + 1) x = (cl Y i x).filter fun y => ¬ Y y i = true := by
      ext y; rw [mem_cl_succ, mem_filter, hx]; simp
    rw [e]
    have : (((cl Y i x).filter fun y => ¬ Y y i = true).card : ℝ) / N =
        1 - (((cl Y i x).filter fun y => Y y i = true).card : ℝ) / N := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, hsum, div_self hn.ne']
    rw [this, sub_sub_cancel, min_comm]
  · have e : cl Y (i + 1) x = (cl Y i x).filter fun y => Y y i = true := by
      ext y; rw [mem_cl_succ, mem_filter, hx]
    rw [e]

end UCL.Loss

namespace UCL
open Finset

theorem loss_bound (d : ℕ) : ∃ K : ℝ, ∀ (ι : Type) [DecidableEq ι] (A : Finset ι) (X : ι → ℕ → Bool) (n : ℕ),
    A.Nonempty →
    (∀ S ⊆ range n, S.card = d + 1 → ∃ T ⊆ S, ∀ x ∈ A, ∃ i ∈ S, ¬ (X x i = true ↔ i ∈ T)) →
      ∑ i ∈ range n, c A X i ^ 2 ≤ K := by
  obtain ⟨K, P, -, -, h⟩ := Loss.rounds (d + 1)
  refine ⟨K, fun ι _ A X n hA hsh => ?_⟩
  have : Nonempty A := hA.to_subtype
  obtain ⟨w, hw, h1, hmax⟩ := Loss.exists_max (fun x : A => X x) n
  have hr : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h2 := hmax (fun _ => (A.card : ℝ)⁻¹) (fun _ => by positivity)
  have h3 : ∑ _x : A, (A.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, mul_inv_cancel₀ hr.ne']
  rw [h3, one_pow, mul_one] at h2
  have h4 : ∑ i ∈ range n, c A X i ^ 2 = Loss.KK (fun x : A => X x) n (fun _ => (A.card : ℝ)⁻¹) :=
    sum_congr rfl fun i _ => by rw [Loss.c_eq A X hA i]
  rw [h4]
  refine h2.trans (le_of_not_gt fun h5 => ?_)
  obtain ⟨t, htn, I, hI, hIc, -, xs, hxs⟩ := h A (fun x : A => X x) n w ⟨hw, h1, hmax⟩ h5
  obtain ⟨T, hT, h6⟩ := hsh I (hI.trans (range_subset_range.2 htn)) hIc
  obtain ⟨i, hi, h7⟩ := h6 (xs T) (xs T).2
  exact h7 ((hxs T hT).2.1 i hi)

end UCL
