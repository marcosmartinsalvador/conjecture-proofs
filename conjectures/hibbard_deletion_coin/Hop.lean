import conjectures.hibbard_deletion_coin.Search
import Mathlib.Analysis.SpecialFunctions.Exp

/-! One hop: what is known after the search, and how much is known then. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- How far slot `i` is from fresh. -/
noncomputable def cj (A : Fin n → Finset (Fin M)) (i : Fin n) : ℝ := 1 - (A i).card / M

/-- What is known about the slots outside `S`. -/
noncomputable def D (S : Finset (Fin n)) (A : Fin n → Finset (Fin M)) : ℝ := ∑ i ∈ Sᶜ, cj A i

omit [NeZero n] in
lemma M_pos' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M

omit [NeZero n] in
lemma cj_nonneg (A : Fin n → Finset (Fin M)) (i : Fin n) : 0 ≤ cj A i := by
  have h : ((A i).card : ℝ) ≤ M := by
    exact_mod_cast (card_le_univ (A i)).trans_eq (Fintype.card_fin M)
  have := div_le_one_of_le₀ h (M_pos' (M := M)).le
  unfold cj; linarith

omit [NeZero n] [NeZero M] in
lemma cj_le_one (A : Fin n → Finset (Fin M)) (i : Fin n) : cj A i ≤ 1 := by
  have : (0 : ℝ) ≤ (A i).card / M := by positivity
  unfold cj; linarith

omit [NeZero n] in
lemma D_nonneg (S : Finset (Fin n)) (A : Fin n → Finset (Fin M)) : 0 ≤ D S A :=
  sum_nonneg fun i _ => cj_nonneg A i

omit [NeZero n] in
lemma D_anti {S S' : Finset (Fin n)} (h : S ⊆ S') (A : Fin n → Finset (Fin M)) :
    D S' A ≤ D S A :=
  sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 h) fun i _ _ => cj_nonneg A i

omit [NeZero n] in
lemma cj_univ (A : Fin n → Finset (Fin M)) (i : Fin n) : cj (update A i univ) i = 0 := by
  have := (M_pos' (M := M)).ne'
  simp [cj, this]

omit [NeZero n] [NeZero M] in
lemma cj_update_ne (A : Fin n → Finset (Fin M)) {i k : Fin n} (B : Finset (Fin M))
    (h : k ≠ i) : cj (update A i B) k = cj A k := by simp [cj, h]

omit [NeZero n] [NeZero M] in
lemma D_update_mem {S : Finset (Fin n)} (A : Fin n → Finset (Fin M)) {i : Fin n}
    (B : Finset (Fin M)) (h : i ∈ S) : D S (update A i B) = D S A :=
  sum_congr rfl fun k hk => cj_update_ne A B fun h' => (mem_compl.1 hk) (h' ▸ h)

omit [NeZero n] [NeZero M] in
lemma D_update {S : Finset (Fin n)} (A : Fin n → Finset (Fin M)) {i : Fin n}
    (B : Finset (Fin M)) (h : i ∉ S) :
    D S (update A i B) = D S A - cj A i + (1 - B.card / M) := by
  unfold D
  rw [← add_sum_erase _ _ (mem_compl.2 h), ← add_sum_erase _ _ (mem_compl.2 h)]
  have : ∑ k ∈ (Sᶜ).erase i, cj (update A i B) k = ∑ k ∈ (Sᶜ).erase i, cj A k :=
    sum_congr rfl fun k hk => cj_update_ne A B (ne_of_mem_erase hk)
  rw [this]
  simp only [cj, update_self]
  ring

omit [NeZero n] in
lemma D_univ {S : Finset (Fin n)} (A : Fin n → Finset (Fin M)) {i : Fin n} (h : i ∉ S) :
    D S (update A i univ) = D S A - cj A i := by
  have := (M_pos' (M := M)).ne'
  rw [D_update A _ h]; simp [this]

omit [NeZero n] [NeZero M] in
lemma D_insert {S : Finset (Fin n)} (A : Fin n → Finset (Fin M)) {i : Fin n} (h : i ∉ S) :
    D (insert i S) A = D S A - cj A i := by
  unfold D
  rw [compl_insert, ← add_sum_erase _ _ (mem_compl.2 h)]; ring

/-- What is known when a hop from `p` to the side `b` has ended at distance `z`. -/
structure Leaf (p : ℤ) (b : Bool) (A A' : Fin n → Finset (Fin M)) (z : ℕ) : Prop where
  one : 1 ≤ z
  lt : z < n * M
  sub : ∀ i, A' i ⊆ A i
  ne : ∀ i, (A' i).Nonempty
  own : slot n (p + sg b * z) ≠ slot n p
  land : A' (slot n (p + sg b * z)) = {lev n M (p + sg b * z)}
  mem : lev n M (p + sg b * z) ∈ A (slot n (p + sg b * z))
  swept : ∀ y : ℕ, 1 ≤ y → y < z → lev n M (p + sg b * y) ∉ A' (slot n (p + sg b * y))

/-- The average over a hop from `p` to the side `b`. -/
noncomputable def hopE (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M))
    (F : (Fin n → Finset (Fin M)) → ℕ → ℝ) : ℝ := srch p (sg b) (n * M) 1 A F

lemma dvd_step {b : Bool} {z : ℕ} (h : (n * M : ℤ) ∣ sg b * z) : n * M ∣ z := by
  have : (n * M : ℤ) ∣ z := by
    cases b
    · simpa [sg] using h
    · simpa [sg] using h
  exact_mod_cast this

lemma sub_singleton {α : Type*} {s t : Finset α} {a : α} (h : s ⊆ t) (ht : t = {a})
    (hs : s.Nonempty) : s = {a} := by
  subst ht
  rcases subset_singleton_iff.1 h with h | h
  · simp [h] at hs
  · exact h

lemma srch_mono_aux (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A0 : Fin n → Finset (Fin M)}
    (h0 : A0 (slot n p) = {lev n M p}) {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf p b A0 A' z → F A' z ≤ G A' z) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)), z + k = n * M + 1 → 1 ≤ z →
      (∀ i, A i ⊆ A0 i) → (∀ i, (A i).Nonempty) →
      (∀ y : ℕ, 1 ≤ y → y < z → lev n M (p + sg b * y) ∉ A (slot n (p + sg b * y))) →
      srch p (sg b) k z A F ≤ srch p (sg b) k z A G := by
  have hNpos : 0 < n * M := Nat.mul_pos (Nat.pos_of_neZero n) (Nat.pos_of_neZero M)
  induction k with
  | zero =>
    intro z A hz h1 hs hne hsw
    exfalso
    have h2 := hsw (n * M) hNpos (by omega)
    have h3 : p + sg b * ((n * M : ℕ) : ℤ) = p + n * M * sg b := by push_cast; ring
    rw [h3, slot_add_mul, lev_add_mul, sub_singleton (hs _) h0 (hne _)] at h2
    simp at h2
  | succ k ih =>
    intro z A hz h1 hs hne hsw
    rw [srch, srch]
    split_ifs with hq
    · have hown : slot n (p + sg b * z) ≠ slot n p := by
        intro h2
        have h3 := hs _ hq
        rw [h2, h0, mem_singleton] at h3
        have h4 := dvd_of_slot_lev h2 h3
        have h5 : p + sg b * z - p = sg b * z := by ring
        rw [h5] at h4
        have h6 := Nat.le_of_dvd (by omega) (dvd_step h4)
        have h7 : z = n * M := by omega
        obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ slot n p := by
          haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
          exact exists_ne _
        obtain ⟨a, ha⟩ := hne i
        obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b i a (fun h => hi h.1)
        have := hsw y y1 (by omega)
        rw [y3, y4] at this
        exact this ha
      have hz2 : z < n * M := by
        by_contra h2
        have h7 : z = n * M := by omega
        apply hown
        have h3 : p + sg b * (z : ℤ) = p + n * M * sg b := by rw [h7]; push_cast; ring
        rw [h3, slot_add_mul]
      have hcard : 1 ≤ (A (slot n (p + sg b * z))).card := card_pos.2 ⟨_, hq⟩
      have hcard' : (1 : ℝ) ≤ (A (slot n (p + sg b * z))).card := by exact_mod_cast hcard
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left (h _ _ ⟨h1, hz2, ?_, ?_, hown, by simp, hs _ hq, ?_⟩)
          (by positivity)
        · intro i
          by_cases hi : i = slot n (p + sg b * z)
          · subst hi; simpa using hs _ hq
          · simpa [hi] using hs i
        · intro i
          by_cases hi : i = slot n (p + sg b * z)
          · subst hi; simp
          · simpa [hi] using hne i
        · intro y y1 y2
          by_cases hi : slot n (p + sg b * y) = slot n (p + sg b * z)
          · rw [hi, update_self, mem_singleton]
            intro h3
            exact hsw y y1 y2 (by rw [h3, hi]; exact hq)
          · rw [update_of_ne hi]; exact hsw y y1 y2
      · rcases hcard.eq_or_lt with hc | hc
        · rw [← hc]; simp
        · refine mul_le_mul_of_nonneg_left (ih _ _ (by omega) (by omega) ?_ ?_ ?_) ?_
          · intro i
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi; simpa using (erase_subset _ _).trans (hs _)
            · simpa [hi] using hs i
          · intro i
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi
              rw [update_self, ← card_pos, card_erase_of_mem hq]; omega
            · simpa [hi] using hne i
          · intro y y1 y2
            by_cases hy : y = z
            · subst hy; simp
            by_cases hi : slot n (p + sg b * y) = slot n (p + sg b * z)
            · rw [hi, update_self, mem_erase]
              rintro ⟨_, h3⟩
              exact hsw y y1 (by omega) (by rw [hi]; exact h3)
            · rw [update_of_ne hi]; exact hsw y y1 (by omega)
          · rw [sub_nonneg, div_le_one (by positivity)]; exact hcard'
    · refine ih _ _ (by omega) (by omega) hs hne ?_
      intro y y1 y2
      by_cases hy : y = z
      · subst hy; exact hq
      · exact hsw y y1 (by omega)

/-- To compare two averages over a hop, compare them for every end of the hop. -/
lemma hopE_mono (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (h0 : A (slot n p) = {lev n M p})
    {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf p b A A' z → F A' z ≤ G A' z) : hopE p b A F ≤ hopE p b A G :=
  srch_mono_aux hn h0 h _ _ _ (by omega) le_rfl (fun _ => subset_rfl) hA (by omega)

lemma hopE_congr (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (h0 : A (slot n p) = {lev n M p})
    {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf p b A A' z → F A' z = G A' z) : hopE p b A F = hopE p b A G :=
  le_antisymm (hopE_mono hn hA h0 fun A' z hl => (h A' z hl).le)
    (hopE_mono hn hA h0 fun A' z hl => (h A' z hl).ge)

lemma hopE_const (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M)) (a : ℝ) :
    hopE p b A (fun _ _ => a) = a := srch_const _ _ _ _ _ _

lemma hopE_add (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M))
    (F G : (Fin n → Finset (Fin M)) → ℕ → ℝ) :
    hopE p b A (fun A z => F A z + G A z) = hopE p b A F + hopE p b A G :=
  srch_add _ _ _ _ _ _ _

lemma hopE_mul (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M)) (a : ℝ)
    (F : (Fin n → Finset (Fin M)) → ℕ → ℝ) :
    hopE p b A (fun A z => a * F A z) = a * hopE p b A F := srch_mul _ _ _ _ _ _ _

/-- How much more is known after a hop. -/
lemma hopE_D {f Ψ : ℝ → ℝ} (hf : Monotone f) (hΨ : Monotone Ψ) (hfΨ : ∀ x, 0 ≤ x → f x ≤ Ψ x)
    (hs : ∀ x, 0 ≤ x → Ψ (x + 1 / M) - Ψ x ≤ 1 / M * (Ψ (x + 1 / M) - f x))
    (p : ℤ) (b : Bool) (S : Finset (Fin n)) (A : Fin n → Finset (Fin M)) :
    hopE p b A (fun A' z => f (D (insert (slot n (p + sg b * z)) S) A')) ≤ Ψ (D S A) := by
  unfold hopE
  generalize n * M = k
  generalize 1 = z
  have hM := M_pos' (M := M)
  induction k generalizing z A with
  | zero =>
    exact (hf (D_anti (subset_insert _ _) A)).trans (hfΨ _ (D_nonneg _ _))
  | succ k ih =>
    rw [srch]
    split_ifs with hq
    · have hcard : 1 ≤ (A (slot n (p + sg b * z))).card := card_pos.2 ⟨_, hq⟩
      have hcard' : (1 : ℝ) ≤ (A (slot n (p + sg b * z))).card := by exact_mod_cast hcard
      have hle : ((A (slot n (p + sg b * z))).card : ℝ) ≤ M := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin M)
      have hr0 : (0 : ℝ) ≤ 1 - 1 / (A (slot n (p + sg b * z))).card := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact hcard'
      have hr1 : 1 / (M : ℝ) ≤ 1 / (A (slot n (p + sg b * z))).card :=
        one_div_le_one_div_of_le (by positivity) hle
      have hr2 : (0 : ℝ) ≤ 1 / (A (slot n (p + sg b * z))).card := by positivity
      have hD := D_nonneg S A
      by_cases hi : slot n (p + sg b * z) ∈ S
      · have h1 := ih (update A (slot n (p + sg b * z))
          ((A (slot n (p + sg b * z))).erase (lev n M (p + sg b * z)))) (z + 1)
        rw [D_update_mem _ _ hi] at h1
        have h2 : D (insert (slot n (p + sg b * z)) S)
            (update A (slot n (p + sg b * z)) {lev n M (p + sg b * z)}) = D S A := by
          rw [insert_eq_of_mem hi, D_update_mem _ _ hi]
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_left h1 hr0
        have h4 := mul_le_mul_of_nonneg_left (hfΨ _ hD) hr2
        push_cast at h3 ⊢
        linarith
      · have h1 := ih (update A (slot n (p + sg b * z))
          ((A (slot n (p + sg b * z))).erase (lev n M (p + sg b * z)))) (z + 1)
        have h5 : D S (update A (slot n (p + sg b * z))
            ((A (slot n (p + sg b * z))).erase (lev n M (p + sg b * z)))) = D S A + 1 / M := by
          rw [D_update _ _ hi, card_erase_of_mem hq, Nat.cast_sub hcard, cj]
          push_cast; ring
        rw [h5] at h1
        have h2 : D (insert (slot n (p + sg b * z)) S)
            (update A (slot n (p + sg b * z)) {lev n M (p + sg b * z)}) ≤ D S A := by
          rw [D_update_mem _ _ (mem_insert_self _ _)]
          exact D_anti (subset_insert _ _) A
        have h3 := mul_le_mul_of_nonneg_left h1 hr0
        have h4 := mul_le_mul_of_nonneg_left (hf h2) hr2
        have h6 := hs _ hD
        have h7 : f (D S A) ≤ Ψ (D S A + 1 / M) :=
          (hfΨ _ hD).trans (hΨ (by have : (0:ℝ) ≤ 1 / M := by positivity
                                   linarith))
        have h8 := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.2 h7)
        push_cast at h3 ⊢
        nlinarith
    · exact ih A (z + 1)

/-- On average a hop reveals at most one more unit. -/
lemma hopE_lin {α β : ℝ} (hβ : 0 ≤ β) (p : ℤ) (b : Bool) (S : Finset (Fin n))
    (A : Fin n → Finset (Fin M)) :
    hopE p b A (fun A' z => α + β * D (insert (slot n (p + sg b * z)) S) A') ≤
      α + β * (D S A + 1) := by
  refine hopE_D (f := fun x => α + β * x) (Ψ := fun x => α + β * (x + 1)) ?_ ?_ ?_ ?_ p b S A
  · intro x y h; have := mul_le_mul_of_nonneg_left h hβ; simpa using this
  · intro x y h; have := mul_le_mul_of_nonneg_left h hβ; dsimp only; linarith
  · intro x _; linarith
  · intro x _
    have hM : (0 : ℝ) < 1 / M := by have := M_pos' (M := M); positivity
    have := mul_nonneg hβ (mul_nonneg hM.le hM.le)
    nlinarith

lemma hopE_exp {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) (p : ℤ) (b : Bool) (S : Finset (Fin n))
    (A : Fin n → Finset (Fin M)) :
    hopE p b A (fun A' z => Real.exp (θ * D (insert (slot n (p + sg b * z)) S) A')) ≤
      2 * Real.exp (θ * D S A) := by
  refine hopE_D (f := fun x => Real.exp (θ * x)) (Ψ := fun x => 2 * Real.exp (θ * x))
    ?_ ?_ ?_ ?_ p b S A
  · intro x y h; have := mul_le_mul_of_nonneg_left h hθ; dsimp only; gcongr
  · intro x y h; have := mul_le_mul_of_nonneg_left h hθ; dsimp only; gcongr
  · intro x _; have := Real.exp_pos (θ * x); linarith
  · intro x _
    have hM : (0 : ℝ) < 1 / M := by have := M_pos' (M := M); positivity
    have h1 := Real.exp_pos (θ * x)
    have h2 : Real.exp (θ * (x + 1 / M)) = Real.exp (θ * x) * Real.exp (θ * (1 / M)) := by
      rw [← Real.exp_add]; ring_nf
    set t := θ * (1 / M) with ht
    have ht0 : 0 ≤ t := by positivity
    have h3 : Real.exp t - 1 ≤ t * Real.exp t := by
      have := Real.add_one_le_exp (-t)
      have h5 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t]
    have h4 : 1 ≤ Real.exp t := Real.one_le_exp ht0
    rw [h2]
    have h6 : 2 * t * Real.exp t ≤ 1 / M * Real.exp t := by
      have : 2 * t ≤ 1 / M := by rw [ht]; nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h7 : 2 * (Real.exp t - 1) ≤ 1 / M * (2 * Real.exp t - 1) := by nlinarith
    nlinarith

/-- The levels that were passed in slot `i` are out. -/
lemma cj_ge_of {p : ℤ} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ} (hz1 : 1 ≤ z)
    (hlt : z < n * M) (hsw : ∀ y : ℕ, 1 ≤ y → y < z →
      lev n M (p + sg b * y) ∉ A' (slot n (p + sg b * y))) (i : Fin n) :
    (((z - 1) / n : ℕ) : ℝ) / M ≤ cj A' i := by
  have hM := M_pos' (M := M)
  have hn : 0 < n := Nat.pos_of_neZero n
  set r := (((sg b * ((i : ℕ) - p)) % n)).toNat with hr
  have hn' : (0 : ℤ) < n := n_pos
  have r1 : 0 ≤ (sg b * ((i : ℕ) - p)) % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
  have r2 : (sg b * ((i : ℕ) - p)) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn'
  have r3 : ((r : ℕ) : ℤ) = (sg b * ((i : ℕ) - p)) % n := Int.toNat_of_nonneg r1
  set y0 := if r = 0 then n else r with hy0
  have y1 : 1 ≤ y0 := by rw [hy0]; split_ifs <;> omega
  have y2 : y0 ≤ n := by rw [hy0]; split_ifs <;> omega
  have y3 : ∃ t : ℤ, (y0 : ℤ) = sg b * ((i : ℕ) - p) + n * t := by
    have h5 := Int.emod_add_mul_ediv (sg b * ((i : ℕ) - p)) n
    by_cases h0 : r = 0
    · refine ⟨1 - sg b * ((i : ℕ) - p) / n, ?_⟩
      have : y0 = n := by simp [hy0, h0]
      rw [this]
      rw [h0] at r3
      push_cast at r3
      linarith
    · refine ⟨- (sg b * ((i : ℕ) - p) / n), ?_⟩
      have : y0 = r := by simp [hy0, h0]
      rw [this]; linarith
  obtain ⟨t0, ht0⟩ := y3
  have hslot : ∀ t : ℕ, slot n (p + sg b * ((y0 + t * n : ℕ) : ℤ)) = i := by
    intro t
    apply Fin.ext
    have : ((slot n (p + sg b * ((y0 + t * n : ℕ) : ℤ)) : ℕ) : ℤ) = (i : ℕ) := by
      rw [slot_val]
      have e : p + sg b * ((y0 + t * n : ℕ) : ℤ) = (i : ℕ) + n * (sg b * (t0 + t)) := by
        push_cast
        rw [ht0]
        linear_combination ((i : ℕ) - p) * sg_mul_self b
      rw [e, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)
    exact_mod_cast this
  set T := (z - 1) / n with hT
  have hTz : T * n ≤ z - 1 := Nat.div_mul_le_self _ _
  have hle : ∀ t < T, y0 + t * n < z := by
    intro t ht
    have : (t + 1) * n ≤ T * n := Nat.mul_le_mul_right _ ht
    have h9 : (t + 1) * n = t * n + n := by ring
    omega
  have key : T ≤ (univ \ A' i).card := by
    rw [← card_range T]
    refine card_le_card_of_injOn (fun t => lev n M (p + sg b * ((y0 + t * n : ℕ) : ℤ))) ?_ ?_
    · intro t ht
      have ht' : t < T := by simpa using ht
      have := hsw (y0 + t * n) (by omega) (hle t ht')
      rw [hslot] at this
      simpa using this
    · intro t ht t' ht' heq
      have ht1 : t < T := by simpa using ht
      have ht2 : t' < T := by simpa using ht'
      have h1 := dvd_of_slot_lev ((hslot t).trans (hslot t').symm) heq
      have h2 : p + sg b * ((y0 + t * n : ℕ) : ℤ) - (p + sg b * ((y0 + t' * n : ℕ) : ℤ)) =
          n * (sg b * (t - t')) := by push_cast; ring
      rw [h2] at h1
      have h3 := Int.dvd_of_mul_dvd_mul_left hn'.ne' h1
      have h4 : (M : ℤ) ∣ t - t' := by
        cases b
        · simp only [sg, Bool.false_eq_true, if_false, neg_mul, one_mul, dvd_neg] at h3
          exact h3
        · simpa [sg] using h3
      have hTM : T < M := by
        have h5 : T * n < M * n := by
          have := hlt
          have h6 : n * M = M * n := mul_comm _ _
          omega
        exact lt_of_mul_lt_mul_right h5 (Nat.zero_le _)
      have h7 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
      omega
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at key
  have h8 : (A' i).card ≤ M := (card_le_univ _).trans_eq (Fintype.card_fin M)
  have key' : ((T : ℕ) : ℝ) ≤ M - (A' i).card := by
    rw [← Nat.cast_sub h8]; exact_mod_cast key
  unfold cj
  rw [div_le_iff₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne']
  linarith

lemma Leaf.cj_ge {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : Leaf p b A A' z) (i : Fin n) : (((z - 1) / n : ℕ) : ℝ) / M ≤ cj A' i :=
  cj_ge_of h.one h.lt h.swept i

/-- The length of a hop is bounded by what is known after it. -/
lemma dist_le_of {p : ℤ} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ} (hz1 : 1 ≤ z)
    (hlt : z < n * M) (hsw : ∀ y : ℕ, 1 ≤ y → y < z →
      lev n M (p + sg b * y) ∉ A' (slot n (p + sg b * y))) (hnM : n ≤ M) {S : Finset (Fin n)} (hS : 2 * S.card ≤ n) :
    (z : ℝ) / M ≤ 1 + 2 * D S A' := by
  have hM := M_pos' (M := M)
  have hn : 0 < n := Nat.pos_of_neZero n
  set T := (z - 1) / n with hT
  have h1 : (Sᶜ.card : ℝ) * ((T : ℝ) / M) ≤ D S A' := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => cj_ge_of hz1 hlt hsw i
  have h2 : (n : ℝ) ≤ 2 * Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have : n ≤ 2 * (n - S.card) := by omega
    exact_mod_cast this
  have h3 : z ≤ n * (T + 1) := by
    have h4 := Nat.lt_div_mul_add (a := z - 1) hn
    have h5 := hz1
    rw [← hT] at h4
    have h6 : n * (T + 1) = T * n + n := by ring
    omega
  have h3' : (z : ℝ) ≤ n * (T + 1) := by exact_mod_cast h3
  have h4 : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have h5 : (0 : ℝ) ≤ (T : ℝ) / M := by positivity
  have h6 : (z : ℝ) / M ≤ n * (T / M) + n / M := by
    rw [div_le_iff₀ hM]
    have : (n * ((T : ℝ) / M) + n / M) * M = n * (T + 1) := by field_simp
    rw [this]; exact h3'
  have h7 : (n : ℝ) / M ≤ 1 := by rw [div_le_one hM]; exact h4
  nlinarith

/-- The length of a hop is bounded by what is known after it. -/
lemma Leaf.dist_le {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : Leaf p b A A' z) (hnM : n ≤ M) {S : Finset (Fin n)} (hS : 2 * S.card ≤ n) :
    (z : ℝ) / M ≤ 1 + 2 * D S A' :=
  dist_le_of h.one h.lt h.swept hnM hS

end Coin
