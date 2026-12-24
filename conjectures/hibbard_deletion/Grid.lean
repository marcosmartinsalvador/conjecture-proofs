import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Random keys on a grid. A configuration gives a key in `{1, ..., M}` to each of `n` slots. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-- The next key after `x`, or `M + 1` if there is none. -/
def nxt (M : ℕ) (c : Fin n → ℕ) (x : ℕ) : ℕ :=
  (univ.filter fun k => x < c k).fold min (M + 1) c

lemma lt_nxt {c : Fin n → ℕ} {x a : ℕ} :
    a < nxt M c x ↔ a ≤ M ∧ ∀ k, x < c k → a < c k := by
  simp [nxt, Finset.lt_fold_min]

lemma nxt_le {c : Fin n → ℕ} {x : ℕ} : nxt M c x ≤ M + 1 := by
  by_contra h
  have := (lt_nxt.1 (not_le.1 h)).1
  omega

lemma nxt_le_key {c : Fin n → ℕ} {x : ℕ} {k : Fin n} (h : x < c k) : nxt M c x ≤ c k := by
  by_contra h'
  exact absurd ((lt_nxt.1 (not_le.1 h')).2 k h) (lt_irrefl _)

lemma self_lt_nxt {c : Fin n → ℕ} {x : ℕ} (h : x ≤ M) : x < nxt M c x :=
  lt_nxt.2 ⟨h, fun _ h => h⟩

lemma nxt_eq {c : Fin n → ℕ} {x : ℕ} (h : nxt M c x ≤ M) :
    ∃ k, x < c k ∧ c k = nxt M c x := by
  by_contra hc
  push Not at hc
  have : nxt M c x < nxt M c x := by
    rw [lt_nxt]
    exact ⟨h, fun k hk => lt_of_le_of_ne (nxt_le_key hk) (hc k hk).symm⟩
  exact absurd this (lt_irrefl _)

lemma nxt_eq_of {c : Fin n → ℕ} {x : ℕ} {k : Fin n} (hk : c k ≤ M) (h : x < c k)
    (h' : ∀ l, x < c l → c k ≤ c l) : nxt M c x = c k := by
  refine le_antisymm (nxt_le_key h) ?_
  by_contra h2
  obtain ⟨l, hl, hl'⟩ := nxt_eq (M := M) (c := c) (x := x) (by omega)
  have := h' l hl
  omega

/-! ### Averages over configurations -/

/-- The average of `G` when the key of slot `k` is uniform on `A k`, independently. -/
noncomputable def cav (A : Fin n → Finset ℕ) (G : (Fin n → ℕ) → ℝ) : ℝ :=
  (∑ c ∈ Fintype.piFinset A, G c) / ∏ k, ((A k).card : ℝ)

lemma cav_mono {A : Fin n → Finset ℕ} {G H : (Fin n → ℕ) → ℝ}
    (h : ∀ c ∈ Fintype.piFinset A, G c ≤ H c) : cav A G ≤ cav A H := by
  unfold cav
  gcongr with c hc
  exact h c hc

lemma cav_add (A : Fin n → Finset ℕ) (G H : (Fin n → ℕ) → ℝ) :
    cav A (fun c => G c + H c) = cav A G + cav A H := by
  simp only [cav, sum_add_distrib, add_div]

lemma cav_const_mul (A : Fin n → Finset ℕ) (a : ℝ) (G : (Fin n → ℕ) → ℝ) :
    cav A (fun c => a * G c) = a * cav A G := by
  simp only [cav, ← mul_sum, mul_div_assoc]

lemma cav_sum {ι : Type*} (A : Fin n → Finset ℕ) (s : Finset ι)
    (G : ι → (Fin n → ℕ) → ℝ) :
    cav A (fun c => ∑ i ∈ s, G i c) = ∑ i ∈ s, cav A (G i) := by
  simp only [cav]
  rw [sum_comm, sum_div]

lemma prod_card_ne {A : Fin n → Finset ℕ} (hA : ∀ k, (A k).Nonempty) :
    (∏ k, ((A k).card : ℝ)) ≠ 0 :=
  prod_ne_zero_iff.2 fun k _ => by exact_mod_cast (hA k).card_pos.ne'

lemma cav_const {A : Fin n → Finset ℕ} (hA : ∀ k, (A k).Nonempty) (a : ℝ) :
    cav A (fun _ => a) = a := by
  have h := prod_card_ne hA
  rw [cav, sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  push_cast
  field_simp

lemma cav_nonneg {A : Fin n → Finset ℕ} {G : (Fin n → ℕ) → ℝ}
    (h : ∀ c ∈ Fintype.piFinset A, 0 ≤ G c) : 0 ≤ cav A G :=
  div_nonneg (sum_nonneg h) (prod_nonneg fun _ _ => by positivity)

/-- Refilling slot `i` gives it a fresh key. -/
lemma sum_update (A : Fin n → Finset ℕ) (B : Finset ℕ) (i : Fin n)
    (G : (Fin n → ℕ) → ℝ) :
    ∑ c ∈ Fintype.piFinset A, ∑ u ∈ B, G (update c i u) =
      (A i).card * ∑ c ∈ Fintype.piFinset (update A i B), G c := by
  rw [mul_sum]
  simp only [← nsmul_eq_mul, ← sum_const]
  rw [← sum_product', ← sum_product']
  refine sum_nbij' (fun p => (update p.1 i p.2, p.1 i)) (fun p => (update p.1 i p.2, p.1 i))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, u⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, h.1 i⟩
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · simpa [hk] using h.1 k
  · rintro ⟨c, u⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, by simpa using h.1 i⟩
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · simpa [hk] using h.1 k
  · rintro ⟨c, u⟩ _; simp
  · rintro ⟨c, u⟩ _; simp
  · rintro ⟨c, u⟩ _; simp

lemma cav_update {A : Fin n → Finset ℕ} {B : Finset ℕ} {i : Fin n} (hi : (A i).Nonempty)
    (G : (Fin n → ℕ) → ℝ) :
    cav A (fun c => (∑ u ∈ B, G (update c i u)) / B.card) = cav (update A i B) G := by
  have h1 : ((A i).card : ℝ) ≠ 0 := by exact_mod_cast hi.card_pos.ne'
  have h2 : ∏ k, ((A k).card : ℝ) = (A i).card * ∏ k ∈ univ.erase i, ((A k).card : ℝ) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have h3 : ∏ k, ((update A i B k).card : ℝ) =
      B.card * ∏ k ∈ univ.erase i, ((A k).card : ℝ) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · refine prod_congr rfl fun k hk => ?_
      rw [update_of_ne (ne_of_mem_erase hk)]
  rw [cav, ← sum_div, sum_update, cav, h2, h3]
  rw [mul_div_assoc, mul_div_mul_left _ _ h1, div_div]

/-- The chance of a gap: no key in the `z` places after `x`. -/
noncomputable def gapP (A : Fin n → Finset ℕ) (x z : ℕ) : ℝ :=
  ∏ k, (((A k \ Ioc x (x + z)).card : ℝ) / (A k).card)

lemma gapP_nonneg (A : Fin n → Finset ℕ) (x z : ℕ) : 0 ≤ gapP A x z :=
  prod_nonneg fun _ _ => by positivity

lemma cav_gap (A : Fin n → Finset ℕ) {x z : ℕ} (h : x + z ≤ M) :
    cav A (fun c => if x + z < nxt M c x then 1 else 0) = gapP A x z := by
  have e : (Fintype.piFinset A).filter (fun c => x + z < nxt M c x) =
      Fintype.piFinset fun k => A k \ Ioc x (x + z) := by
    ext c
    simp only [mem_filter, Fintype.mem_piFinset, lt_nxt, h, true_and, mem_sdiff, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩ k
      exact ⟨h1 k, fun h3 => absurd (h2 k h3.1) (not_lt.2 h3.2)⟩
    · intro h1
      refine ⟨fun k => (h1 k).1, fun k hk => ?_⟩
      by_contra h2
      exact (h1 k).2 ⟨hk, not_lt.1 h2⟩
  rw [cav, sum_ite, sum_const_zero, add_zero, sum_const, e, Fintype.card_piFinset, gapP,
    prod_div_distrib]
  simp

/-- The average of a function of the next key, by summation by parts. -/
lemma cav_nxt {A : Fin n → Finset ℕ} (hA : ∀ k, (A k).Nonempty) {x : ℕ} (hx : x ≤ M)
    (F : ℕ → ℝ) :
    cav A (fun c => F (nxt M c x)) =
      F x + ∑ z ∈ range (M + 1 - x), gapP A x z * (F (x + z + 1) - F (x + z)) := by
  have h1 : ∀ c : Fin n → ℕ, F (nxt M c x) = F x + ∑ z ∈ range (M + 1 - x),
      (F (x + z + 1) - F (x + z)) * (if x + z < nxt M c x then 1 else 0) := by
    intro c
    have h2 := self_lt_nxt (M := M) (c := c) hx
    have h3 := nxt_le (M := M) (c := c) (x := x)
    have h4 : (range (M + 1 - x)).filter (fun z => x + z < nxt M c x) =
        range (nxt M c x - x) := by
      ext z
      simp only [mem_filter, mem_range]
      omega
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, h4]
    have h5 := sum_range_sub (fun z => F (x + z)) (nxt M c x - x)
    simp only [Nat.add_zero, ← Nat.add_assoc] at h5
    rw [h5, Nat.add_sub_cancel' h2.le]
    ring
  simp only [h1]
  rw [cav_add, cav_const hA, cav_sum]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [mem_range] at hz
  rw [cav_const_mul, cav_gap A (by omega), mul_comm]

/-- What is known after the walker has hopped from `x` to the key `y` of slot `k`. -/
def hopped (A : Fin n → Finset ℕ) (x y : ℕ) (k : Fin n) : Fin n → Finset ℕ :=
  update (fun l => A l \ Ioc x y) k {y}

/-- Split according to the slot that holds the next key. -/
lemma cav_hop {A : Fin n → Finset ℕ} {x : ℕ} {G : ℕ → (Fin n → ℕ) → ℝ} {F : ℕ → ℝ}
    (hF : ∀ y k, x < y → y ≤ M → y ∈ A k → cav (hopped A x y k) (G y) ≤ F y)
    (hE : ∀ c ∈ Fintype.piFinset A, nxt M c x = M + 1 → G (M + 1) c ≤ F (M + 1))
    (hi : ∀ y c, ¬ Injective c → G y c = 0)
    (hF0 : ∀ y, x < y → y ≤ M → 0 ≤ F y) (hx : x ≤ M) :
    cav A (fun c => G (nxt M c x) c) ≤ cav A (fun c => F (nxt M c x)) := by
  classical
  unfold cav
  gcongr ?_ / _
  have hmap : ∀ c ∈ Fintype.piFinset A, nxt M c x ∈ Ioc x (M + 1) := fun c _ =>
    mem_Ioc.2 ⟨self_lt_nxt hx, nxt_le⟩
  rw [← sum_fiberwise_of_maps_to hmap, ← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun y hy => ?_
  rw [mem_Ioc] at hy
  by_cases hyM : y = M + 1
  · subst hyM
    refine sum_le_sum fun c hc => ?_
    rw [mem_filter] at hc
    rw [hc.2]
    exact hE c hc.1 hc.2
  have hyM : y ≤ M := by omega
  set S := (Fintype.piFinset A).filter fun c => nxt M c x = y with hS
  have hc1 : ∀ k, y ∈ A k → ∀ c ∈ Fintype.piFinset (hopped A x y k),
      c ∈ S ∧ c k = y ∧ ∀ l ≠ k, c l ≠ y := by
    intro k hk c hc
    rw [Fintype.mem_piFinset] at hc
    have h1 : c k = y := by simpa [hopped] using hc k
    have h2 : ∀ l ≠ k, c l ∈ A l ∧ ¬ (x < c l ∧ c l ≤ y) := by
      intro l hl
      simpa [hopped, hl] using hc l
    refine ⟨?_, h1, fun l hl h3 => (h2 l hl).2 ⟨by omega, by omega⟩⟩
    rw [hS, mem_filter, Fintype.mem_piFinset]
    constructor
    · intro l
      by_cases hl : l = k
      · subst hl; rwa [h1]
      · exact (h2 l hl).1
    · rw [← h1]
      refine nxt_eq_of (by omega) (by omega) fun l hl => ?_
      by_cases hlk : l = k
      · subst hlk; exact le_rfl
      · have := (h2 l hlk).2
        omega
  have hc2 : ∀ c ∈ S, Injective c → ∃ k, y ∈ A k ∧ c ∈ Fintype.piFinset (hopped A x y k) := by
    intro c hc hinj
    rw [hS, mem_filter, Fintype.mem_piFinset] at hc
    obtain ⟨k, hk1, hk2⟩ := nxt_eq (M := M) (c := c) (x := x) (by omega)
    rw [hc.2] at hk2
    refine ⟨k, hk2 ▸ hc.1 k, ?_⟩
    rw [Fintype.mem_piFinset]
    intro l
    by_cases hl : l = k
    · subst hl; simp [hopped, hk2]
    · have h3 : c l ≠ y := fun h => hl (hinj (h.trans hk2.symm))
      have h4 : x < c l → y ≤ c l := fun h => hc.2 ▸ nxt_le_key h
      have h5 : c l ∈ A l ∧ ¬ (x < c l ∧ c l ≤ y) := by
        refine ⟨hc.1 l, fun h => ?_⟩
        have := h4 h.1
        omega
      simpa [hopped, hl] using h5
  set K := (univ : Finset (Fin n)).filter fun k => y ∈ A k with hK
  have hdis : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (Fintype.piFinset (hopped A x y k))
      (Fintype.piFinset (hopped A x y l)) := by
    intro k hk l hl hkl
    rw [hK, mem_filter] at hk hl
    rw [disjoint_left]
    intro c h1 h2
    exact (hc1 l hl.2 c h2).2.2 k hkl (hc1 k hk.2 c h1).2.1
  have hsub : K.biUnion (fun k => Fintype.piFinset (hopped A x y k)) ⊆ S := by
    intro c hc
    rw [mem_biUnion] at hc
    obtain ⟨k, hk, hc⟩ := hc
    rw [hK, mem_filter] at hk
    exact (hc1 k hk.2 c hc).1
  calc ∑ c ∈ S, G (nxt M c x) c = ∑ c ∈ S, G y c := by
        refine sum_congr rfl fun c hc => ?_
        rw [hS, mem_filter] at hc
        rw [hc.2]
    _ = ∑ c ∈ K.biUnion (fun k => Fintype.piFinset (hopped A x y k)), G y c := by
        symm
        refine sum_subset hsub fun c hc hc' => hi y c fun hinj => hc' ?_
        obtain ⟨k, hk, hk'⟩ := hc2 c hc hinj
        exact mem_biUnion.2 ⟨k, by rw [hK, mem_filter]; exact ⟨mem_univ _, hk⟩, hk'⟩
    _ = ∑ k ∈ K, ∑ c ∈ Fintype.piFinset (hopped A x y k), G y c := sum_biUnion hdis
    _ ≤ ∑ k ∈ K, ∑ c ∈ Fintype.piFinset (hopped A x y k), F y := by
        refine sum_le_sum fun k hk => ?_
        rw [hK, mem_filter] at hk
        have h := hF y k hy.1 hyM hk.2
        rw [sum_const, nsmul_eq_mul]
        rcases Finset.eq_empty_or_nonempty (Fintype.piFinset (hopped A x y k)) with he | he
        · simp [he]
        · have hpos : (0 : ℝ) < ((Fintype.piFinset (hopped A x y k)).card : ℝ) := by
            exact_mod_cast he.card_pos
          rw [cav, ← Nat.cast_prod, ← Fintype.card_piFinset, div_le_iff₀ hpos] at h
          linarith
    _ = ∑ c ∈ K.biUnion (fun k => Fintype.piFinset (hopped A x y k)), F y :=
        (sum_biUnion hdis).symm
    _ ≤ ∑ c ∈ S, F y :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hF0 y hy.1 hyM
    _ = ∑ c ∈ S, F (nxt M c x) := by
        refine sum_congr rfl fun c hc => ?_
        rw [hS, mem_filter] at hc
        rw [hc.2]

lemma cav_of_empty {A : Fin n → Finset ℕ} {k : Fin n} (h : A k = ∅) (G : (Fin n → ℕ) → ℝ) :
    cav A G = 0 := by
  have : ∏ k, ((A k).card : ℝ) = 0 := prod_eq_zero (mem_univ k) (by simp [h])
  rw [cav, this, div_zero]

/-! ### Values: averages over the updates still to come -/

open Classical in
/-- The average of `ψ` at the end of `w` more updates, for walkers in state `s` now. Runs in which
two keys are ever equal count as `0`. -/
noncomputable def val {S : Type*} (M : ℕ) (hop : (Fin n → ℕ) → Fin n → S → S) (ψ : S → ℝ) :
    ℕ → (Fin n → ℕ) → S → ℝ
  | 0, c, s => if Injective c then ψ s else 0
  | w + 1, c, s => if Injective c then
      (∑ i, (∑ u ∈ Icc 1 M, val M hop ψ w (update c i u) (hop c i s)) / M) / n else 0

lemma val_nonneg {S : Type*} {hop : (Fin n → ℕ) → Fin n → S → S} {ψ : S → ℝ}
    (hψ : ∀ s, 0 ≤ ψ s) (w : ℕ) (c : Fin n → ℕ) (s : S) : 0 ≤ val M hop ψ w c s := by
  induction w generalizing c s with
  | zero => unfold val; split_ifs <;> simp [hψ]
  | succ w ih =>
    unfold val
    split_ifs
    · exact div_nonneg (sum_nonneg fun i _ => div_nonneg (sum_nonneg fun u _ => ih _ _)
        (by positivity)) (by positivity)
    · exact le_rfl

lemma val_eq_zero {S : Type*} {hop : (Fin n → ℕ) → Fin n → S → S} {ψ : S → ℝ} {w : ℕ}
    {c : Fin n → ℕ} (hc : ¬ Injective c) (s : S) : val M hop ψ w c s = 0 := by
  cases w <;> simp [val, hc]

/-- If a set of states is never left and `ψ ≤ a` on it, the value there is at most `a`. -/
lemma val_le_of_closed {S : Type*} {hop : (Fin n → ℕ) → Fin n → S → S} {ψ : S → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (P : S → Prop) (hP : ∀ s, P s → ψ s ≤ a)
    (hop_P : ∀ c i s, (∀ k, c k ∈ Icc 1 M) → P s → P (hop c i s))
    (w : ℕ) (c : Fin n → ℕ) (hc : ∀ k, c k ∈ Icc 1 M) (s : S) (hs : P s) :
    val M hop ψ w c s ≤ a := by
  induction w generalizing c s with
  | zero => unfold val; split_ifs; exacts [hP s hs, ha]
  | succ w ih =>
    unfold val
    split_ifs
    · have h1 : ∀ i, (∑ u ∈ Icc 1 M, val M hop ψ w (update c i u) (hop c i s)) / M ≤ a := by
        intro i
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · simpa using ha
        · rw [div_le_iff₀ (by exact_mod_cast hM)]
          calc _ ≤ ∑ u ∈ Icc 1 M, a := by
                refine sum_le_sum fun u hu => ih _ (fun k => ?_) _ (hop_P c i s hc hs)
                by_cases hk : k = i
                · subst hk; simpa using hu
                · simpa [hk] using hc k
            _ = a * M := by simp [mul_comm]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using ha
      · rw [div_le_iff₀ (by exact_mod_cast hn)]
        calc _ ≤ ∑ _i : Fin n, a := sum_le_sum fun i _ => h1 i
          _ = a * n := by simp [mul_comm]
    · exact ha

end HD
