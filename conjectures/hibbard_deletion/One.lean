import conjectures.hibbard_deletion.Sums

/-! One walker: it is not much faster and not much slower than one grid in `n ^ 2` updates. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-- A walker on the key `x` hops to the next key when the key of its slot is deleted. -/
def hop1 (M : ℕ) (c : Fin n → ℕ) (i : Fin n) (x : ℕ) : ℕ := if c i = x then nxt M c x else x

/-- What may be known when the walker sits on the key `x` of slot `j`: the key of slot `k` is
uniform on `A k`, and `A k` contains every place above `x`. -/
structure State (M : ℕ) (A : Fin n → Finset ℕ) (j : Fin n) (x : ℕ) : Prop where
  self : A j = {x}
  sub : ∀ k, A k ⊆ Icc 1 M
  up : ∀ k ≠ j, Ioc x M ⊆ A k
  ne : ∀ k, (A k).Nonempty

namespace State

variable {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ}

lemma mem (h : State M A j x) : x ∈ Icc 1 M := h.sub j (by rw [h.self]; simp)

lemma le (h : State M A j x) : x ≤ M := (mem_Icc.1 h.mem).2

lemma pos (h : State M A j x) : 0 < M := by have := mem_Icc.1 h.mem; omega

lemma npos (_ : State M A j x) : 0 < n := j.pos

lemma card_le (h : State M A j x) (k : Fin n) : (A k).card ≤ M := by
  simpa using card_le_card (h.sub k)

lemma le_card (h : State M A j x) {k : Fin n} (hk : k ≠ j) : M - x ≤ (A k).card := by
  simpa using card_le_card (h.up k hk)

lemma card_pos (h : State M A j x) (k : Fin n) : (0 : ℝ) < (A k).card := by
  exact_mod_cast (h.ne k).card_pos

lemma refill (h : State M A j x) {i : Fin n} (hi : i ≠ j) :
    State M (update A i (Icc 1 M)) j x where
  self := by rw [update_of_ne hi.symm, h.self]
  sub k := by
    by_cases hk : k = i
    · subst hk; simp
    · simpa [hk] using h.sub k
  up k hk := by
    by_cases hk' : k = i
    · subst hk'
      simp only [update_self]
      exact fun y hy => by simp only [mem_Ioc, mem_Icc] at hy ⊢; omega
    · simpa [hk'] using h.up k hk
  ne k := by
    by_cases hk : k = i
    · subst hk; simpa using Nat.succ_le_of_lt h.pos
    · simpa [hk] using h.ne k

lemma hop (h : State M A j x) {k : Fin n} {y : ℕ} (hxy : x < y) (hy : y ≤ M) (hk : y ∈ A k)
    (hne : ∀ l, (hopped A x y k l).Nonempty) :
    State M (update (hopped A x y k) j (Icc 1 M)) k y := by
  have hkj : k ≠ j := by
    rintro rfl
    rw [h.self, mem_singleton] at hk
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [update_of_ne hkj]; simp [hopped]
  · intro l
    by_cases hl : l = j
    · subst hl; simp
    · by_cases hlk : l = k
      · subst hlk
        rw [update_of_ne hl]
        simp only [hopped, update_self, singleton_subset_iff]
        exact h.sub _ hk
      · simp only [hopped, ne_eq, hl, not_false_eq_true, update_of_ne, hlk]
        exact sdiff_subset.trans (h.sub l)
  · intro l hlk z hz
    rw [mem_Ioc] at hz
    by_cases hl : l = j
    · subst hl
      simp only [update_self, mem_Icc]
      omega
    · simp only [hopped, ne_eq, hl, not_false_eq_true, update_of_ne, hlk, mem_sdiff, mem_Ioc]
      exact ⟨h.up l hl (by rw [mem_Ioc]; omega), by omega⟩
  · intro l
    by_cases hl : l = j
    · subst hl; simpa using Nat.succ_le_of_lt h.pos
    · simpa [hl] using hne l

/-- The chance of a gap above the walker. -/
lemma gap (h : State M A j x) {z : ℕ} (hz : x + z ≤ M) :
    gapP A x z = ∏ k ∈ univ.erase j, (1 - (z : ℝ) / (A k).card) := by
  rw [gapP, ← mul_prod_erase _ _ (mem_univ j)]
  have h1 : A j \ Ioc x (x + z) = {x} := by
    rw [h.self]
    ext a
    simp only [mem_sdiff, mem_singleton, mem_Ioc]
    omega
  rw [h1, h.self]
  simp only [card_singleton, Nat.cast_one, div_one, one_mul]
  refine prod_congr rfl fun k hk => ?_
  have hk := ne_of_mem_erase hk
  have h2 : Ioc x (x + z) ⊆ A k := fun a ha => h.up k hk (by rw [mem_Ioc] at ha ⊢; omega)
  have h3 : z ≤ (A k).card := by simpa using card_le_card h2
  rw [card_sdiff_of_subset h2, Nat.card_Ioc, Nat.add_sub_cancel_left, Nat.cast_sub h3, sub_div,
    div_self (h.card_pos k).ne']

lemma factor (h : State M A j x) {k : Fin n} (hk : k ≠ j) {z : ℕ} (hz : x + z ≤ M) :
    0 ≤ 1 - (z : ℝ) / (A k).card ∧ 1 - (z : ℝ) / (A k).card ≤ 1 - (z : ℝ) / M := by
  have h1 := h.card_pos k
  have h2 : (z : ℝ) ≤ (A k).card := by
    have := h.le_card hk
    exact_mod_cast (by omega : z ≤ (A k).card)
  have h3 : ((A k).card : ℝ) ≤ M := by exact_mod_cast h.card_le k
  constructor
  · rw [sub_nonneg, div_le_one h1]; exact h2
  · gcongr

lemma gap_le (h : State M A j x) {z : ℕ} (hz : x + z ≤ M) :
    gapP A x z ≤ (1 - (z : ℝ) / M) ^ (n - 1) := by
  rw [h.gap hz]
  calc _ ≤ ∏ _k ∈ univ.erase j, (1 - (z : ℝ) / M) :=
        prod_le_prod₀ (fun k hk => (h.factor (ne_of_mem_erase hk) hz).1)
          fun k hk => (h.factor (ne_of_mem_erase hk) hz).2
    _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

lemma le_gap (h : State M A j x) {z : ℕ} (hz : x + z ≤ M) :
    (1 - (z : ℝ) / M) ^ (n - 1) - ((z : ℝ) / M) * (1 - (z : ℝ) / M) ^ (n - 1 - 1) *
      ∑ k ∈ univ.erase j, ((M : ℝ) - (A k).card) / (A k).card ≤ gapP A x z := by
  have hM : (0 : ℝ) < M := by exact_mod_cast h.pos
  have hz0 : (0 : ℝ) ≤ 1 - (z : ℝ) / M := by
    rw [sub_nonneg, div_le_one hM]; exact_mod_cast (by omega : z ≤ M)
  have hc : (univ.erase j).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have h1 := prod_sub_ge (univ.erase j) hz0
    (fun k => ((z : ℝ) / M) * (((M : ℝ) - (A k).card) / (A k).card)) (fun k _ => by
      have : ((A k).card : ℝ) ≤ M := by exact_mod_cast h.card_le k
      have := sub_nonneg.2 this
      positivity) (fun k hk => by
      have h2 := (h.factor (ne_of_mem_erase hk) hz).1
      have h3 := (h.card_pos k).ne'
      have e : 1 - (z : ℝ) / M - ((z : ℝ) / M) * (((M : ℝ) - (A k).card) / (A k).card) =
          1 - (z : ℝ) / (A k).card := by field_simp; ring
      linarith)
  rw [hc] at h1
  rw [h.gap hz]
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · rw [← mul_sum]; ring
  · refine prod_congr rfl fun k _ => ?_
    have h3 := (h.card_pos k).ne'
    field_simp
    ring

end State

/-- One update, seen by the walker. -/
lemma step1 {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ} (h : State M A j x) {ψ : ℕ → ℝ}
    (hψ : ∀ y, 0 ≤ ψ y) {F : ℕ → ℝ} {w : ℕ}
    (hF : ∀ B k y, x < y → y ≤ M → State M B k y → y ∈ A k → k ≠ j →
      B = update (hopped A x y k) j (Icc 1 M) → cav B (fun c => val M (hop1 M) ψ w c y) ≤ F y)
    (hF0 : ∀ y, x < y → y ≤ M → 0 ≤ F y) (hE : ψ (M + 1) ≤ F (M + 1)) :
    cav A (fun c => val M (hop1 M) ψ (w + 1) c x) ≤
      (∑ i ∈ univ.erase j, cav (update A i (Icc 1 M)) (fun c => val M (hop1 M) ψ w c x) +
        cav A (fun c => F (nxt M c x))) / n := by
  classical
  have hM := h.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.npos
  set V : (Fin n → ℕ) → ℕ → ℝ := fun c y => val M (hop1 M) ψ w c y with hV
  have hV0 : ∀ c y, 0 ≤ V c y := fun c y => val_nonneg hψ w c y
  set G : ℕ → (Fin n → ℕ) → ℝ := fun y c =>
    if Injective c then (∑ u ∈ Icc 1 M, V (update c j u) y) / M else 0 with hG
  have h1 : ∀ c ∈ Fintype.piFinset A, val M (hop1 M) ψ (w + 1) c x ≤
      (1 / (n : ℝ)) * (∑ i ∈ univ.erase j, (∑ u ∈ Icc 1 M, V (update c i u) x) / M +
        G (nxt M c x) c) := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    have hcj : c j = x := by simpa [h.self] using hc j
    unfold val
    split_ifs with hinj
    · rw [div_eq_mul_one_div, mul_comm]
      gcongr
      rw [← sum_erase_add _ _ (mem_univ j)]
      refine add_le_add (sum_le_sum fun i hi => ?_) ?_
      · have : c i ≠ x := fun h2 => ne_of_mem_erase hi (hinj (h2.trans hcj.symm))
        simp only [hop1, this, ite_false, hV]
        exact le_rfl
      · simp only [hG, hinj, ite_true, hop1, hcj, hV]
        exact le_rfl
    · have h3 : 0 ≤ G (nxt M c x) c := by simp only [hG]; split_ifs; simp
      have h4 : 0 ≤ ∑ i ∈ univ.erase j, (∑ u ∈ Icc 1 M, V (update c i u) x) / M :=
        sum_nonneg fun i _ => div_nonneg (sum_nonneg fun u _ => hV0 _ _) hM'.le
      positivity
  refine (cav_mono h1).trans ?_
  rw [cav_const_mul, cav_add, cav_sum, one_div, inv_mul_eq_div]
  have hcard : (((Icc 1 M).card : ℕ) : ℝ) = M := by simp
  gcongr ?_ / _
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · have := cav_update (B := Icc 1 M) (h.ne i) (fun c => V c x)
    rw [hcard] at this
    rw [this]
  · refine cav_hop ?_ ?_ ?_ hF0 h.le
    · intro y k hxy hy hk
      by_cases hne : ∀ l, (hopped A x y k l).Nonempty
      · have hkj : k ≠ j := by
          rintro rfl
          rw [h.self, mem_singleton] at hk
          omega
        have h2 := cav_update (B := Icc 1 M) (hne j) (fun c => V c y)
        rw [hcard] at h2
        refine le_trans (cav_mono fun c _ => ?_) (h2.trans_le
          (hF _ k y hxy hy (h.hop hxy hy hk hne) hk hkj rfl))
        simp only [hG]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (sum_nonneg fun u _ => hV0 _ _) hM'.le
      · push Not at hne
        obtain ⟨l, hl⟩ := hne
        rw [cav_of_empty hl]
        exact hF0 y hxy hy
    · intro c hc _
      simp only [hG]
      split_ifs
      · refine le_trans ?_ hE
        rw [div_le_iff₀ hM']
        calc _ ≤ ∑ u ∈ Icc 1 M, ψ (M + 1) := by
              refine sum_le_sum fun u hu => ?_
              refine val_le_of_closed (hψ _) (fun y => y = M + 1) (fun s hs => by rw [hs]) ?_ w _
                ?_ _ rfl
              · rintro c i _ hc rfl
                have := mem_Icc.1 (hc i)
                simp only [hop1]
                split_ifs <;> omega
              · intro k
                rw [Fintype.mem_piFinset] at hc
                by_cases hk : k = j
                · subst hk; simpa using hu
                · simpa [hk] using h.sub k (hc k)
          _ = _ := by simp [mul_comm]
      · exact (hψ _).trans hE
    · intro y c hc
      simp [hG, hc]

end HD
