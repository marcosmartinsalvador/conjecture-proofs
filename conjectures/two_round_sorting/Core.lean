import conjectures.two_round_sorting.Second

/-!
One order. `f` leads forward, `g` leads backward. A pair of places `p` reaches the pairs in `R f g l p`.
If no short list of pairs reaches much outside `T`, then few pairs reach nothing in `T`.
-/

namespace TwoRound

open Finset

variable {n r : ℕ}

/-- The pairs reached from `p` by words that stay in their half. -/
def R (f g : Fin r → Fin n → Option (Fin n)) (l : ℕ) (p : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {q | (W f l p.1 q.1 ≠ 0 ∧ 2 * ((q.1 : ℤ) - p.1) < (p.2 : ℤ) - p.1) ∧
    (W g l p.2 q.2 ≠ 0 ∧ 2 * ((p.2 : ℤ) - q.2) < (p.2 : ℤ) - p.1)}

lemma A_nonneg (s : Fin r → Fin n → Option (Fin n)) (i : ℕ) (u : Fin n) : 0 ≤ A s i u := by
  induction i with
  | zero => simp [A]
  | succ i ih =>
    simp only [A]
    have : 0 ≤ ∑ y, (W s i u y : ℤ) * ∑ j, gap s j y :=
      sum_nonneg fun y _ => mul_nonneg (by positivity) (sum_nonneg fun j _ => gap_nonneg s j y)
    have h2 : 0 ≤ (r : ℤ) * A s i u := mul_nonneg (by positivity) ih
    linarith

/-- Few places are near a given one. -/
lemma near_one (u : Fin n) (S : Finset (Fin n)) (a b : ℤ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : ∀ v ∈ S, v ≠ u ∧ a * |(v : ℤ) - u| < b)
    (hs : (∀ v ∈ S, u < v) ∨ (∀ v ∈ S, v < u)) : a * #S ≤ b := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hb
  -- the distances are different numbers from 1 on
  have h1 : #S ≤ S.sup fun v : Fin n => ((v : ℤ) - u).natAbs := by
    calc #S = #(S.image fun v : Fin n => ((v : ℤ) - u).natAbs) := by
          refine (card_image_of_injOn ?_).symm
          intro v hv w hw hvw
          simp only at hvw
          apply Fin.ext
          rcases hs with hs | hs
          · have a1 := Fin.lt_def.mp (hs v hv); have a2 := Fin.lt_def.mp (hs w hw); omega
          · have a1 := Fin.lt_def.mp (hs v hv); have a2 := Fin.lt_def.mp (hs w hw); omega
      _ ≤ #(Icc 1 (S.sup fun v : Fin n => ((v : ℤ) - u).natAbs)) := by
          refine card_le_card fun d hd => ?_
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
          rw [mem_Icc]
          refine ⟨?_, le_sup (f := fun v : Fin n => ((v : ℤ) - u).natAbs) hv⟩
          have := (h v hv).1
          have : (v : ℕ) ≠ u := fun h' => this (Fin.ext h')
          omega
      _ = _ := by simp
  obtain ⟨v, hv, hv'⟩ := exists_mem_eq_sup S hne fun v : Fin n => ((v : ℤ) - u).natAbs
  rw [hv'] at h1
  have h2 := (h v hv).2
  have h3 : (#S : ℤ) ≤ |(v : ℤ) - u| := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have := mul_le_mul_of_nonneg_left h3 ha
  linarith

lemma near {s : Fin r → Fin n → Option (Fin n)} (hs : Inj s) (hr : 1 ≤ r) {Λ : ℤ}
    (hΛ : ∀ j, ∑ y, gap s j y ≤ Λ) (l : ℕ) (S : Finset (Fin n × Fin n))
    (h : ∀ p ∈ S, p.1 ≠ p.2 ∧ (r : ℤ) ^ l * |(p.2 : ℤ) - p.1| < 16 * A s l p.1)
    (hS : (∀ p ∈ S, p.1 < p.2) ∨ (∀ p ∈ S, p.2 < p.1)) : (#S : ℤ) ≤ 16 * l * Λ := by
  classical
  have hr' : (0 : ℤ) < (r : ℤ) ^ l := by positivity
  have h1 : ∀ u, (r : ℤ) ^ l * #{v | (u, v) ∈ S} ≤ 16 * A s l u := by
    intro u
    refine near_one u _ _ _ (by have := A_nonneg s l u; positivity) hr'.le (fun v hv => ?_) ?_
    · simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨(h _ hv).1.symm, (h _ hv).2⟩
    · rcases hS with hS | hS
      · left; intro v hv; simp only [mem_filter, mem_univ, true_and] at hv; exact hS _ hv
      · right; intro v hv; simp only [mem_filter, mem_univ, true_and] at hv; exact hS _ hv
  have h2 : (#S : ℤ) = ∑ u, (#{v | (u, v) ∈ S} : ℤ) := by
    have : #S = ∑ u, #{v | (u, v) ∈ S} := by
      have e : #S = #{p : Fin n × Fin n | p ∈ S} := by simp
      rw [e, card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun u _ => (card_filter _ _).symm
    rw [this]; push_cast; rfl
  have h3 : (r : ℤ) ^ l * #S ≤ (r : ℤ) ^ l * (16 * l * Λ) := by
    rw [h2, mul_sum]
    calc ∑ u, (r : ℤ) ^ l * #{v | (u, v) ∈ S} ≤ ∑ u, 16 * A s l u := sum_le_sum fun u _ => h1 u
      _ = 16 * ∑ u, A s l u := (mul_sum _ _ _).symm
      _ ≤ 16 * (l * r ^ l * Λ) := by linarith [A_sum hs hΛ l]
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hr'

/-- Most words from `u` stay close to `u`. -/
lemma good_mass (s : Fin r → Fin n → Option (Fin n)) (l : ℕ) (u : Fin n) (d : ℤ) (hd : 0 < d) (hdn : d ≤ n)
    (h : 16 * A s l u ≤ (r : ℤ) ^ l * d) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ x, ¬ P x → d ≤ 2 * |(x : ℤ) - u|) :
    7 * (r : ℤ) ^ l ≤ 8 * ∑ x with P x, (W s l u x : ℤ) := by
  have h1 := A_bound s l u
  have h2 : ∑ x, (W s l u x : ℤ) = ∑ x with P x, (W s l u x : ℤ) + ∑ x with ¬ P x, (W s l u x : ℤ) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have h3 : d * ∑ x with ¬ P x, (W s l u x : ℤ) ≤ 2 * ∑ x, (W s l u x : ℤ) * |(x : ℤ) - u| := by
    rw [mul_sum, mul_sum, sum_filter]
    refine sum_le_sum fun x _ => ?_
    have h0 : (0 : ℤ) ≤ W s l u x := by positivity
    by_cases hx : P x
    · rw [ite_eq_right (not_not.mpr hx)]
      exact mul_nonneg zero_le_two (mul_nonneg h0 (abs_nonneg _))
    · rw [ite_eq_left hx]
      nlinarith [hP x hx]
  have h4 : ∑ x, (W s l u x : ℤ) ≤ (r : ℤ) ^ l := by exact_mod_cast W_row s l u
  have h5 : d * ((r : ℤ) ^ l - ∑ x, (W s l u x : ℤ)) ≤ n * ((r : ℤ) ^ l - ∑ x, (W s l u x : ℤ)) :=
    mul_le_mul_of_nonneg_right hdn (by linarith)
  have h6 : 0 ≤ d * ((r : ℤ) ^ l - ∑ x, (W s l u x : ℤ)) := mul_nonneg hd.le (by linarith)
  have h7 : d * (8 * ((r : ℤ) ^ l - ∑ x with P x, (W s l u x : ℤ))) ≤ d * (r : ℤ) ^ l := by
    have : (r : ℤ) ^ l - ∑ x with P x, (W s l u x : ℤ) =
        ((r : ℤ) ^ l - ∑ x, (W s l u x : ℤ)) + ∑ x with ¬ P x, (W s l u x : ℤ) := by rw [h2]; ring
    rw [this]
    nlinarith
  have := le_of_mul_le_mul_left h7 hd
  linarith

/-- Both conditions that make `p` a far pair. -/
def Far (f g : Fin r → Fin n → Option (Fin n)) (l : ℕ) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ 16 * A f l p.1 ≤ (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) ∧ 16 * A g l p.2 ≤ (r : ℤ) ^ l * ((p.2 : ℤ) - p.1)

lemma far_mass {f g : Fin r → Fin n → Option (Fin n)} {l : ℕ} {p : Fin n × Fin n} (h : Far f g l p) :
    3 * ((r : ℤ) ^ l) ^ 2 ≤ 4 * ∑ q ∈ R f g l p, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 := by
  classical
  have hlt := Fin.lt_def.mp h.1
  have hn := p.2.isLt
  have h1 := good_mass f l p.1 ((p.2 : ℤ) - p.1) (by omega) (by omega) h.2.1
    (fun x => 2 * ((x : ℤ) - p.1) < (p.2 : ℤ) - p.1) (fun x hx => by
      have := le_abs_self ((x : ℤ) - p.1); simp only [not_lt] at hx; linarith)
  have h2 := good_mass g l p.2 ((p.2 : ℤ) - p.1) (by omega) (by omega) h.2.2
    (fun y => 2 * ((p.2 : ℤ) - y) < (p.2 : ℤ) - p.1) (fun y hy => by
      have := neg_le_abs ((y : ℤ) - p.2); simp only [not_lt] at hy; linarith)
  have h3 : ∑ q ∈ R f g l p, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 =
      (∑ x ∈ ({x | 2 * ((x : ℤ) - p.1) < (p.2 : ℤ) - p.1} : Finset (Fin n)), (W f l p.1 x : ℤ)) *
      ∑ y ∈ ({y | 2 * ((p.2 : ℤ) - y) < (p.2 : ℤ) - p.1} : Finset (Fin n)), (W g l p.2 y : ℤ) := by
    rw [sum_mul_sum, ← sum_product', R]
    refine sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, mem_product] at hq ⊢
      exact ⟨hq.1.2, hq.2.2⟩
    · intro q hq
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_product, not_and] at hq
      by_contra hne
      have a1 : W f l p.1 q.1 ≠ 0 := fun h0 => hne (by simp [h0])
      have a2 : W g l p.2 q.2 ≠ 0 := fun h0 => hne (by simp [h0])
      exact hq.2 ⟨a1, hq.1.1⟩ a2 hq.1.2
  rw [h3]
  have h0 : (0 : ℤ) ≤ (r : ℤ) ^ l := by positivity
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

/-- A small set of pairs receives few pairs of words. -/
lemma small_mass {f g : Fin r → Fin n → Option (Fin n)} (hf : Inj f) (hg : Inj g) {E : ℕ} (hEf : Sparse f E)
    (hEg : Sparse g E) {l τ : ℕ} (hl : 2 * r ^ l ≤ E) (hr : 1 ≤ r) (hτ : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l))
    (p : Fin n × Fin n) (S : Finset (Fin n × Fin n)) (hS : #S ≤ τ) :
    4 * ∑ q ∈ S, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 ≤ ((r : ℤ) ^ l) ^ 2 := by
  classical
  have h1 : (∑ q ∈ S, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 ≤
      #S * ∑ q ∈ S, ((W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ q ∈ S, ((W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 ≤
      (∑ x, (W f l p.1 x : ℤ) ^ 2) * ∑ y, (W g l p.2 y : ℤ) ^ 2 := by
    rw [sum_mul_sum, ← sum_product', univ_product_univ]
    calc ∑ q ∈ S, ((W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2
        ≤ ∑ q, ((W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = _ := sum_congr rfl fun q _ => by ring
  have h3 : ∑ x, (W f l p.1 x : ℤ) ^ 2 ≤ (24 * r) ^ l := by exact_mod_cast W_sq hf hEf hr p.1 l hl
  have h4 : ∑ x, (W g l p.2 x : ℤ) ^ 2 ≤ (24 * r) ^ l := by exact_mod_cast W_sq hg hEg hr p.2 l hl
  have h5 : (∑ q ∈ S, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 ≤ τ * ((24 * r) ^ l * (24 * r) ^ l) := by
    refine h1.trans ?_
    refine mul_le_mul (by exact_mod_cast hS) (h2.trans (mul_le_mul h3 h4 (by positivity) (by positivity)))
      (by positivity) (by positivity)
  have h6 : (4 * ∑ q ∈ S, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 ≤ (((r : ℤ) ^ l) ^ 2) ^ 2 := by
    have h7 : (16 * τ * 24 ^ (2 * l) : ℤ) ≤ (r : ℤ) ^ (2 * l) := by exact_mod_cast hτ
    calc (4 * ∑ q ∈ S, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2
        = 16 * (∑ q ∈ S, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2) ^ 2 := by rw [mul_pow]; norm_num
      _ ≤ 16 * ((τ : ℤ) * ((24 * r) ^ l * (24 * r) ^ l)) := by linarith
      _ = (16 * (τ : ℤ) * 24 ^ (2 * l)) * (r : ℤ) ^ (2 * l) := by rw [mul_pow]; ring
      _ ≤ (r : ℤ) ^ (2 * l) * (r : ℤ) ^ (2 * l) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq h6 (by positivity)

/-- A pair `q` is hit by few pairs of words. -/
lemma col_mass {f g : Fin r → Fin n → Option (Fin n)} (hf : Inj f) (hg : Inj g) (l : ℕ)
    (Q Z : Finset (Fin n × Fin n)) :
    ∑ p ∈ Q, ∑ q ∈ Z, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 ≤ #Z * ((r : ℤ) ^ l) ^ 2 := by
  have e : ∀ q : Fin n × Fin n, ∑ p : Fin n × Fin n, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 =
      (∑ u, (W f l u q.1 : ℤ)) * ∑ v, (W g l v q.2 : ℤ) := fun q => by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  have e2 : ∀ q : Fin n × Fin n, ∑ p ∈ Q, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 ≤ ((r : ℤ) ^ l) ^ 2 := by
    intro q
    have a1 : ∑ u, (W f l u q.1 : ℤ) ≤ (r : ℤ) ^ l := by exact_mod_cast W_col hf l q.1
    have a2 : ∑ v, (W g l v q.2 : ℤ) ≤ (r : ℤ) ^ l := by exact_mod_cast W_col hg l q.2
    calc ∑ p ∈ Q, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2
        ≤ ∑ p : Fin n × Fin n, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun p _ _ =>
            mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      _ = _ := e q
      _ ≤ (r : ℤ) ^ l * (r : ℤ) ^ l :=
          mul_le_mul a1 a2 (sum_nonneg fun _ _ => Int.natCast_nonneg _) (by positivity)
      _ = _ := (sq _).symm
  rw [sum_comm]
  calc ∑ q ∈ Z, ∑ p ∈ Q, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 ≤ ∑ _q ∈ Z, ((r : ℤ) ^ l) ^ 2 :=
        sum_le_sum fun q _ => e2 q
    _ = _ := by simp

/-- The far pairs that reach nothing in `T` are few. -/
lemma far_count {f g : Fin r → Fin n → Option (Fin n)} (hf : Inj f) (hg : Inj g) {E : ℕ} (hEf : Sparse f E)
    (hEg : Sparse g E) {l τ : ℕ} (hl : 2 * r ^ l ≤ E) (hr : 1 ≤ r) (hτ : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l))
    (Q : Finset (Fin n × Fin n))
    (hQ : ∀ F ⊆ Q, #F ≤ n → #(F.biUnion (R f g l)) < n * τ) (hfar : ∀ p ∈ Q, Far f g l p) :
    #Q ≤ 2 * (n * τ) := by
  classical
  -- a list that cannot be made longer
  obtain ⟨F, hF, hmax⟩ := exists_max_image (Q.powerset.filter fun F => #F ≤ n ∧ #F * τ ≤ #(F.biUnion (R f g l)))
    (fun F => #F) ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hF hmax
  set Z := F.biUnion (R f g l) with hZ
  have hZn : #Z < n * τ := hQ F hF.1 hF.2.1
  have hFn : #F < n := by
    by_contra h
    have : n * τ ≤ #F * τ := Nat.mul_le_mul_right _ (not_lt.mp h)
    have := hF.2.2; omega
  have hout : ∀ p ∈ Q, #(R f g l p \ Z) ≤ τ := by
    intro p hp
    by_contra h
    push Not at h
    have hpF : p ∉ F := by
      intro hpF
      have : R f g l p \ Z = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_biUnion_of_mem _ hpF)
      rw [this] at h; simp at h
    have h1 := hmax (insert p F) ⟨insert_subset hp hF.1, by rw [card_insert_of_notMem hpF]; omega, by
      rw [card_insert_of_notMem hpF, biUnion_insert, ← hZ, ← sdiff_union_self_eq_union,
        card_union_of_disjoint sdiff_disjoint]
      have := hF.2.2
      rw [add_mul]; omega⟩
    rw [card_insert_of_notMem hpF] at h1; omega
  have hr0 : (0 : ℤ) < ((r : ℤ) ^ l) ^ 2 := by positivity
  have h1 : ∀ p ∈ Q, ((r : ℤ) ^ l) ^ 2 ≤ 2 * ∑ q ∈ Z, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 := by
    intro p hp
    have a1 := far_mass (hfar p hp)
    have a2 := small_mass hf hg hEf hEg hl hr hτ p _ (hout p hp)
    have a3 : ∑ q ∈ R f g l p, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 ≤
        ∑ q ∈ R f g l p \ Z, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 + ∑ q ∈ Z, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 := by
      rw [← sum_union sdiff_disjoint, sdiff_union_self_eq_union]
      exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => by positivity
    linarith
  have h2 := col_mass hf hg l Q Z
  have h3 : (#Q : ℤ) * ((r : ℤ) ^ l) ^ 2 ≤ (2 * #Z) * ((r : ℤ) ^ l) ^ 2 := by
    calc (#Q : ℤ) * ((r : ℤ) ^ l) ^ 2 = ∑ _p ∈ Q, ((r : ℤ) ^ l) ^ 2 := by simp
      _ ≤ ∑ p ∈ Q, 2 * ∑ q ∈ Z, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 := sum_le_sum h1
      _ = 2 * ∑ p ∈ Q, ∑ q ∈ Z, (W f l p.1 q.1 : ℤ) * W g l p.2 q.2 := (mul_sum _ _ _).symm
      _ ≤ 2 * (#Z * ((r : ℤ) ^ l) ^ 2) := by linarith
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_right h3 hr0
  have h5 : #Q ≤ 2 * #Z := by exact_mod_cast h4
  omega

/-- All pairs that reach nothing in `T` are few. -/
theorem core {f g : Fin r → Fin n → Option (Fin n)} (hf : Inj f) (hg : Inj g) {E : ℕ} (hEf : Sparse f E)
    (hEg : Sparse g E) {l τ Λ : ℕ} (hl : 2 * r ^ l ≤ E) (hr : 1 ≤ r) (hτ : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l))
    (hΛf : ∀ j, ∑ y, gap f j y ≤ Λ) (hΛg : ∀ j, ∑ y, gap g j y ≤ Λ) (Q : Finset (Fin n × Fin n))
    (hQ : ∀ F ⊆ Q, #F ≤ n → #(F.biUnion (R f g l)) < n * τ) (hlt : ∀ p ∈ Q, p.1 < p.2) :
    #Q ≤ 32 * l * Λ + 2 * (n * τ) := by
  classical
  have h1 : (#{p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A f l p.1} : ℤ) ≤ 16 * l * Λ := by
    refine near hf hr hΛf l _ (fun p hp => ?_) (Or.inl fun p hp => hlt p (mem_filter.mp hp).1)
    have a1 := mem_filter.mp hp
    have a2 := Fin.lt_def.mp (hlt p a1.1)
    refine ⟨(hlt p a1.1).ne, ?_⟩
    rw [abs_of_nonneg (by omega)]; exact a1.2
  have h2 : (#{p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A g l p.2} : ℤ) ≤ 16 * l * Λ := by
    have e : #{p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A g l p.2} =
        #(({p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A g l p.2}).image Prod.swap) :=
      (card_image_of_injective _ Prod.swap_injective).symm
    rw [e]
    refine near hg hr hΛg l _ (fun p hp => ?_) (Or.inr fun p hp => ?_)
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have a1 := mem_filter.mp hq
      have a2 := Fin.lt_def.mp (hlt q a1.1)
      refine ⟨(hlt q a1.1).ne', ?_⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [abs_of_nonpos (by omega)]
      have := a1.2
      linarith
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact hlt q (mem_filter.mp hq).1
  have h3 : #{p ∈ Q | Far f g l p} ≤ 2 * (n * τ) :=
    far_count hf hg hEf hEg hl hr hτ _ (fun F hF => hQ F (hF.trans (filter_subset _ _)))
      fun p hp => (mem_filter.mp hp).2
  have h4 : Q ⊆ ({p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A f l p.1} ∪
      {p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A g l p.2}) ∪ {p ∈ Q | Far f g l p} := by
    intro p hp
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter]
    by_cases a1 : (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A f l p.1
    · exact Or.inl (Or.inl ⟨hp, a1⟩)
    by_cases a2 : (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A g l p.2
    · exact Or.inl (Or.inr ⟨hp, a2⟩)
    exact Or.inr ⟨hp, hlt p hp, not_lt.mp a1, not_lt.mp a2⟩
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h1' : #{p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A f l p.1} ≤ 16 * l * Λ := by exact_mod_cast h1
  have h2' : #{p ∈ Q | (r : ℤ) ^ l * ((p.2 : ℤ) - p.1) < 16 * A g l p.2} ≤ 16 * l * Λ := by exact_mod_cast h2
  have : 32 * l * Λ = 16 * l * Λ + 16 * l * Λ := by ring
  omega

end TwoRound
