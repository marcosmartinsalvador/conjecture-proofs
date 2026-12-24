import conjectures.hibbard_deletion_coin.Cross
import conjectures.hibbard_deletion_coin.Survive

/-! Three walkers in order, until two of them meet: sums over the time until then. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

/-- Two walkers keep their order. -/
lemma le_hop (out : ℤ → Bool) {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {i k : ι}
    (hle : (s i).loc ≤ (s k).loc) {a : ι} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ}
    (hl : Leaf (s a).loc b A A' z) :
    (mv out (slot n (s a).loc) (sg b * z) s i).loc ≤
      (mv out (slot n (s a).loc) (sg b * z) s k).loc := by
  have h1 := hl.one
  by_cases hi : slot n (s i).loc = slot n (s a).loc
  · by_cases hk : slot n (s k).loc = slot n (s a).loc
    · rw [mv_loc_eq out _ hi, mv_loc_eq out _ hk]; linarith
    · rw [mv_loc_eq out _ hi, mv_loc_ne out _ hk]
      have hlt : (s i).loc < (s k).loc := lt_of_le_of_ne hle fun hh => hk (by rw [← hh, hi])
      obtain ⟨t, ht⟩ := loc_eq h hi
      cases b
      · simp only [sg]; simp; omega
      · by_contra hc
        push Not at hc
        simp only [sg, if_true, one_mul] at hc
        have hy : 1 ≤ ((s k).loc - (s i).loc).toNat := by omega
        have h2 := hl.swept _ hy (by omega)
        have e : (s a).loc + sg true * (((s k).loc - (s i).loc).toNat : ℤ) =
            (s k).loc + n * M * (-t) := by
          rw [Int.toNat_of_nonneg (by omega)]; simp only [sg, if_true]; rw [ht]; ring
        rw [e, slot_add_mul, lev_add_mul, sub_singleton (hl.sub _) (h.occ k) (hl.ne _)] at h2
        simp at h2
  · by_cases hk : slot n (s k).loc = slot n (s a).loc
    · rw [mv_loc_ne out _ hi, mv_loc_eq out _ hk]
      have hlt : (s i).loc < (s k).loc := lt_of_le_of_ne hle fun hh => hi (by rw [hh, hk])
      obtain ⟨t, ht⟩ := loc_eq h hk
      cases b
      · by_contra hc
        push Not at hc
        simp only [sg] at hc
        have hy : 1 ≤ ((s k).loc - (s i).loc).toNat := by omega
        have h2 := hl.swept _ hy (by simp at hc; omega)
        have e : (s a).loc + sg false * (((s k).loc - (s i).loc).toNat : ℤ) =
            (s i).loc + n * M * (-t) := by
          rw [Int.toNat_of_nonneg (by omega)]; simp only [sg]; simp; linarith
        rw [e, slot_add_mul, lev_add_mul, sub_singleton (hl.sub _) (h.occ i) (hl.ne _)] at h2
        simp at h2
      · simp only [sg]; simp; omega
    · rw [mv_loc_ne out _ hi, mv_loc_ne out _ hk]; exact hle

/-- Two walkers in the same slot stay together. -/
lemma same_hop (out : ℤ → Bool) {s : ι → Walker} {i k a : ι}
    (h2 : slot n (s i).loc = slot n (s k).loc) (d : ℤ) :
    slot n (mv out (slot n (s a).loc) d s i).loc = slot n (mv out (slot n (s a).loc) d s k).loc := by
  by_cases h3 : slot n (s i).loc = slot n (s a).loc
  · rw [mv_loc_eq out _ h3, mv_loc_eq out _ (h2 ▸ h3)]
    rw [slot_eq_iff] at h2 ⊢
    have : (s i).loc + d - ((s k).loc + d) = (s i).loc - (s k).loc := by ring
    rwa [this]
  · rw [mv_loc_ne out _ h3, mv_loc_ne out _ (h2 ▸ h3)]; exact h2

/-- Three walkers in order. -/
structure Tr (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : Prop where
  ok : Ok A s
  wf : Wf s
  l01 : (s 0).loc ≤ (s 1).loc
  l12 : (s 1).loc ≤ (s 2).loc

lemma tr_closed (out : ℤ → Bool) :
    Closed out (Tr : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → Prop) where
  ok h := h.ok
  fresh h j hj := ⟨h.ok.fresh fun hh => hj (mem_slots.2 hh), h.wf, h.l01, h.l12⟩
  hop h _ _ _ _ hl := ⟨h.ok.hop out hl, h.wf.mv out _ _, le_hop out h.ok h.l01 hl,
    le_hop out h.ok h.l12 hl⟩

/-- No two of the three walkers have met. -/
def Al (n : ℕ) [NeZero n] (s : Fin 3 → Walker) : Prop :=
  slot n (s 0).loc ≠ slot n (s 1).loc ∧ slot n (s 1).loc ≠ slot n (s 2).loc ∧
    slot n (s 0).loc ≠ slot n (s 2).loc

open Classical in
/-- One as long as no two of the three walkers have met. -/
noncomputable def al (n : ℕ) [NeZero n] (s : Fin 3 → Walker) : ℝ := if Al n s then 1 else 0

lemma al_one {s : Fin 3 → Walker} (h : Al n s) : al n s = 1 := by unfold al; rw [ite_eq_left h]
lemma al_zero {s : Fin 3 → Walker} (h : ¬ Al n s) : al n s = 0 := by unfold al; rw [ite_eq_right h]
lemma al_nonneg (s : Fin 3 → Walker) : 0 ≤ al n s := by unfold al; split_ifs <;> norm_num
lemma al_le (s : Fin 3 → Walker) : al n s ≤ 1 := by unfold al; split_ifs <;> norm_num

lemma Al.ne {s : Fin 3 → Walker} (h : Al n s) : ∀ i k, i ≠ k →
    slot n (s i).loc ≠ slot n (s k).loc := by
  obtain ⟨h1, h2, h3⟩ := h
  intro i k hik
  fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | assumption | (exact Ne.symm (by assumption))

lemma dead_closed (out : ℤ → Bool) : Closed (n := n) (M := M) out
    (fun A (s : Fin 3 → Walker) => Ok A s ∧ ¬ Al n s) := by
  refine ⟨fun h => h.1, fun h j hj => ⟨h.1.fresh fun hh => hj (mem_slots.2 hh), h.2⟩, ?_⟩
  rintro A s ⟨h1, h2⟩ a b A' z hl
  refine ⟨h1.hop out hl, fun h3 => h2 ⟨fun h => h3.1 ?_, fun h => h3.2.1 ?_, fun h => h3.2.2 ?_⟩⟩
  all_goals exact same_hop out h _

lemma T_sum {κ : Type*} (s' : Finset κ) (o : Way)
    (B : κ → (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker) : T o (fun A s => ∑ k ∈ s', B k A s) A s = ∑ k ∈ s', T o (B k) A s := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp [T_const]
  | insert k s' hk ih => simp only [sum_insert hk]; rw [T_add, ih]

end

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The sum over the first `W` updates, until two of the three walkers meet. -/
noncomputable def SS (o : Way) (W : ℕ)
    (g : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 3 → Walker) : ℝ :=
  ∑ t ∈ range W, (itr T o t (fun A s => al n s * g t A s)) A s

lemma T_dead (hn : 2 ≤ n) (o : Way) (B : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hs : ¬ Al n s) (t : ℕ) :
    (itr T o t (fun A s => al n s * B A s)) A s = 0 := by
  apply le_antisymm
  · have := T_iter_class hn (dead_closed (M := M) o) t (B := fun A s => al n s * B A s)
      (B' := fun _ _ => 0) (fun A s h => by rw [al_zero h.2, zero_mul]) A s ⟨h, hs⟩
    rwa [T_iter_const] at this
  · have := T_iter_class hn (dead_closed (M := M) o) t (B := fun _ _ => 0)
      (B' := fun A s => al n s * B A s) (fun A s h => by rw [al_zero h.2, zero_mul]) A s ⟨h, hs⟩
    rwa [T_iter_const] at this

/-- **A sum is bounded by what a potential loses.** -/
lemma lyap (hn : 2 ≤ n) (W : ℕ) : ∀ (o : Way)
    (B g : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ),
    (∀ t < W, ∀ A s, Tr A s → Al n s →
      T (o.at t) (fun A s => al n s * B (t + 1) A s) A s ≤ B t A s - g t A s) →
    ∀ A s, Tr A s → SS o W g A s + (itr T o W (fun A s => al n s * B W A s)) A s ≤
      al n s * B 0 A s := by
  induction W with
  | zero => intro o B g _ A s _; simp [SS, itr_zero]
  | succ W ih =>
    intro o B g h A s hs
    have h1 := fun A s hs => ih o.sw (fun t => B (t + 1)) (fun t => g (t + 1))
      (fun t ht A s h' ha => h (t + 1) (by omega) A s h' ha) A s hs
    have e1 : SS o (W + 1) g A s + (itr T o (W + 1) (fun A s => al n s * B (W + 1) A s)) A s =
        al n s * g 0 A s + T o (fun A s => SS o.sw W (fun t => g (t + 1)) A s +
          (itr T o.sw W (fun A s => al n s * B (W + 1) A s)) A s) A s := by
      unfold SS
      rw [T_add, T_sum, sum_range_succ', itr_zero]
      simp only [itr_succ]
      ring
    rw [e1]
    have h2 : T o (fun A s => SS o.sw W (fun t => g (t + 1)) A s +
          (itr T o.sw W (fun A s => al n s * B (W + 1) A s)) A s) A s ≤
        T o (fun A s => al n s * B 1 A s) A s := T_class hn (tr_closed o) h1 hs
    by_cases ha : Al n s
    · rw [al_one ha, one_mul, one_mul]
      have h3 := h 0 (by omega) A s hs ha
      rw [Way.at_zero] at h3
      linarith
    · have h4 := T_dead hn o (B 1) hs.ok ha 1
      rw [itr_succ, itr_zero] at h4
      rw [al_zero ha, zero_mul, zero_mul]
      linarith

lemma SS_mono (hn : 2 ≤ n) (o : Way) (W : ℕ)
    {g g' : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ}
    (h : ∀ t < W, ∀ A s, Tr A s → Al n s → g t A s ≤ g' t A s) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (hs : Tr A s) : SS o W g A s ≤ SS o W g' A s := by
  refine sum_le_sum fun t ht => T_iter_class hn (tr_closed o) t (fun A s h' => ?_) A s hs
  by_cases ha : Al n s
  · rw [al_one ha, one_mul, one_mul]; exact h t (mem_range.1 ht) A s h' ha
  · rw [al_zero ha, zero_mul, zero_mul]

lemma SS_add (o : Way) (W : ℕ) (g g' : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) :
    SS o W (fun t A s => g t A s + g' t A s) A s = SS o W g A s + SS o W g' A s := by
  unfold SS
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_add]
  exact congrFun (congrFun (T_iter_add o t (fun A s => al n s * g t A s)
    (fun A s => al n s * g' t A s)) A) s

lemma SS_mul (o : Way) (W : ℕ) (c : ℝ) (g : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) :
    SS o W (fun t A s => c * g t A s) A s = c * SS o W g A s := by
  unfold SS
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_left_comm (al n _)]
  exact congrFun (congrFun (T_iter_mul o t c (fun A s => al n s * g t A s)) A) s

lemma SS_nonneg (hn : 2 ≤ n) (o : Way) (W : ℕ)
    {g : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ}
    (h : ∀ t < W, ∀ A s, Tr A s → Al n s → 0 ≤ g t A s) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (hs : Tr A s) : 0 ≤ SS o W g A s := by
  have h1 := SS_mono hn o W (g := fun _ _ _ => 0) (g' := g) h hs
  have h2 : SS o W (fun _ _ _ => (0 : ℝ)) A s = 0 := by
    unfold SS
    simp only [mul_zero, T_iter_const, sum_const_zero]
  linarith

/-- A quantity that forgets its past stays bounded. -/
lemma forget (hn : 2 ≤ n) (o : Way) (W : ℕ) {β : ℝ}
    {B b : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (hs : Tr A s) (hB0 : 0 ≤ B A s) (hβ : 0 ≤ β)
    (h : ∀ t < W, ∀ A s, Tr A s → T (o.at t) B A s ≤ (1 - 1 / (n : ℝ)) * B A s + 1 / n * b A s)
    (hb : ∀ t < W, (itr T o t b) A s ≤ β) : (itr T o W B) A s ≤ B A s + β := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  obtain ⟨q0, q1⟩ := one_sub_inv n
  induction W with
  | zero => rw [itr_zero]; linarith
  | succ W ih =>
    rw [itr_last]
    have h1 := T_iter_class hn (tr_closed o) W (h W (by omega)) A s hs
    refine h1.trans ?_
    rw [T_iter_add o W (fun A s => (1 - 1 / (n : ℝ)) * B A s) (fun A s => 1 / (n : ℝ) * b A s),
      T_iter_mul, T_iter_mul]
    have h2 := ih (fun t ht => h t (by omega)) fun t ht => hb t (by omega)
    have h3 := hb W (by omega)
    have h4 := mul_le_mul_of_nonneg_left h2 q0
    have h5 : 1 / (n : ℝ) * (itr T o W b) A s ≤ 1 / n * β := by gcongr
    nlinarith

end

end Coin
