import conjectures.hibbard_deletion_coin.Begin

/-! The next key among the keys of a given set `B` of slots. The keys of the other slots are not
looked at. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The way to the next key of a slot in `B`. -/
def distB (B : Finset (Fin n)) (c : Fin n → Fin M) (p e : ℤ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => if slot n (p + e * z) ∈ B ∧ c (slot n (p + e * z)) = lev n M (p + e * z) then z
    else distB B c p e k (z + 1)

lemma distB_univ (c : Fin n → Fin M) (p e : ℤ) (k : ℕ) :
    ∀ z, distB univ c p e k z = dist c p e k z := by
  induction k with
  | zero => intro z; rfl
  | succ k ih => intro z; unfold distB dist; simp only [mem_univ, true_and, ih]

/-- The same search when each slot `i` is uniform on `A i`. -/
noncomputable def srchB (B : Finset (Fin n)) (p e : ℤ) : ℕ → ℕ → (Fin n → Finset (Fin M)) →
    ((Fin n → Finset (Fin M)) → ℕ → ℝ) → ℝ
  | 0, z, A, F => F A z
  | k + 1, z, A, F =>
    if slot n (p + e * z) ∈ B ∧ lev n M (p + e * z) ∈ A (slot n (p + e * z)) then
      1 / (A (slot n (p + e * z))).card *
        F (update A (slot n (p + e * z)) {lev n M (p + e * z)}) z +
      (1 - 1 / (A (slot n (p + e * z))).card) *
        srchB B p e k (z + 1) (update A (slot n (p + e * z))
          ((A (slot n (p + e * z))).erase (lev n M (p + e * z)))) F
    else srchB B p e k (z + 1) A F

lemma cav_distB (B : Finset (Fin n)) (p e : ℤ) (G : (Fin n → Fin M) → ℕ → ℝ) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)),
      cav A (fun c => G c (distB B c p e k z)) =
        srchB B p e k z A (fun A' z' => cav A' (fun c => G c z')) := by
  induction k with
  | zero => intro z A; rfl
  | succ k ih =>
    intro z A
    rw [srchB]
    split_ifs with h
    · rw [cav_split_one h.2]
      congr 1
      · congr 1
        refine cav_congr fun c hc => ?_
        have h1 : c (slot n (p + e * z)) = lev n M (p + e * z) := by
          simpa using hc (slot n (p + e * z))
        rw [distB, if_pos ⟨h.1, h1⟩]
      · congr 1
        rw [← ih]
        refine cav_congr fun c hc => ?_
        have h1 : c (slot n (p + e * z)) ≠ lev n M (p + e * z) := by
          have := hc (slot n (p + e * z))
          rw [update_self] at this
          exact ne_of_mem_erase this
        rw [distB, if_neg fun h2 => h1 h2.2]
    · rw [← ih]
      refine cav_congr fun c hc => ?_
      have h1 : ¬ (slot n (p + e * z) ∈ B ∧ c (slot n (p + e * z)) = lev n M (p + e * z)) :=
        fun h2 => h ⟨h2.1, h2.2 ▸ hc (slot n (p + e * z))⟩
      rw [distB, if_neg h1]

lemma srchB_mul (B : Finset (Fin n)) (p e : ℤ) (a : ℝ) (F : (Fin n → Finset (Fin M)) → ℕ → ℝ)
    (k : ℕ) : ∀ (z : ℕ) (A : Fin n → Finset (Fin M)),
      srchB B p e k z A (fun A z => a * F A z) = a * srchB B p e k z A F := by
  induction k with
  | zero => intro z A; rfl
  | succ k ih =>
    intro z A
    rw [srchB, ih, ih, srchB]
    split_ifs
    · ring
    · rfl

/-- The average over a hop from `p` to the next key of `B` on the side `b`. -/
noncomputable def hopB (B : Finset (Fin n)) (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M))
    (F : (Fin n → Finset (Fin M)) → ℕ → ℝ) : ℝ := srchB B p (sg b) (n * M) 1 A F

lemma cav_hopB (B : Finset (Fin n)) (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M))
    (G : (Fin n → Fin M) → ℕ → ℝ) :
    cav A (fun c => G c (distB B c p (sg b) (n * M) 1)) =
      hopB B p b A (fun A' z => cav A' (fun c => G c z)) := cav_distB _ _ _ _ _ _ _

lemma hopB_mul (B : Finset (Fin n)) (p : ℤ) (b : Bool) (A : Fin n → Finset (Fin M)) (a : ℝ)
    (F : (Fin n → Finset (Fin M)) → ℕ → ℝ) :
    hopB B p b A (fun A z => a * F A z) = a * hopB B p b A F := srchB_mul _ _ _ _ _ _ _ _

/-- What is known when a hop to the next key of `B` has ended at distance `z`. -/
structure LeafB (B : Finset (Fin n)) (p : ℤ) (b : Bool) (A A' : Fin n → Finset (Fin M))
    (z : ℕ) : Prop where
  one : 1 ≤ z
  le : z ≤ n * M
  sub : ∀ i, A' i ⊆ A i
  ne : ∀ i, (A' i).Nonempty
  mem : slot n (p + sg b * z) ∈ B
  land : A' (slot n (p + sg b * z)) = {lev n M (p + sg b * z)}
  same : ∀ i, i ∉ B → A' i = A i
  swept : ∀ y : ℕ, 1 ≤ y → y < z → slot n (p + sg b * y) ∈ B →
    lev n M (p + sg b * y) ∉ A' (slot n (p + sg b * y))

lemma srchB_mono_aux {B : Finset (Fin n)} (hB : B.Nonempty) {p : ℤ} {b : Bool}
    {A0 : Fin n → Finset (Fin M)} {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, LeafB B p b A0 A' z → F A' z ≤ G A' z) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)), z + k = n * M + 1 → 1 ≤ z →
      (∀ i, A i ⊆ A0 i) → (∀ i, (A i).Nonempty) → (∀ i, i ∉ B → A i = A0 i) →
      (∀ y : ℕ, 1 ≤ y → y < z → slot n (p + sg b * y) ∈ B →
        lev n M (p + sg b * y) ∉ A (slot n (p + sg b * y))) →
      srchB B p (sg b) k z A F ≤ srchB B p (sg b) k z A G := by
  have hNpos : 0 < n * M := Nat.mul_pos (Nat.pos_of_neZero n) (Nat.pos_of_neZero M)
  induction k with
  | zero =>
    intro z A hz h1 hs hne hsa hsw
    exfalso
    obtain ⟨i, hi⟩ := hB
    obtain ⟨a, ha⟩ := hne i
    by_cases hp : i = slot n p ∧ a = lev n M p
    · have h3 : p + sg b * ((n * M : ℕ) : ℤ) = p + n * M * sg b := by push_cast; ring
      have h2 := hsw (n * M) hNpos (by omega)
      rw [h3, slot_add_mul, lev_add_mul, ← hp.1, ← hp.2] at h2
      exact h2 hi ha
    · obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b i a hp
      have := hsw y y1 (by omega)
      rw [y3, y4] at this
      exact this hi ha
  | succ k ih =>
    intro z A hz h1 hs hne hsa hsw
    rw [srchB, srchB]
    split_ifs with hq
    · obtain ⟨hqB, hq⟩ := hq
      have hcard : 1 ≤ (A (slot n (p + sg b * z))).card := card_pos.2 ⟨_, hq⟩
      have hcard' : (1 : ℝ) ≤ (A (slot n (p + sg b * z))).card := by exact_mod_cast hcard
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left (h _ _ ⟨h1, by omega, ?_, ?_, hqB, by simp, ?_, ?_⟩)
          (by positivity)
        · intro i
          by_cases hi : i = slot n (p + sg b * z)
          · subst hi; simpa using hs _ hq
          · simpa [hi] using hs i
        · intro i
          by_cases hi : i = slot n (p + sg b * z)
          · subst hi; simp
          · simpa [hi] using hne i
        · intro i hi
          rw [update_of_ne (by rintro rfl; exact hi hqB)]; exact hsa i hi
        · intro y y1 y2 hyB
          by_cases hi : slot n (p + sg b * y) = slot n (p + sg b * z)
          · rw [hi, update_self, mem_singleton]
            intro h3
            exact hsw y y1 y2 hyB (by rw [h3, hi]; exact hq)
          · rw [update_of_ne hi]; exact hsw y y1 y2 hyB
      · rcases hcard.eq_or_lt with hc | hc
        · rw [← hc]; simp
        · refine mul_le_mul_of_nonneg_left (ih _ _ (by omega) (by omega) ?_ ?_ ?_ ?_) ?_
          · intro i
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi; simpa using (erase_subset _ _).trans (hs _)
            · simpa [hi] using hs i
          · intro i
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi
              rw [update_self, ← card_pos, card_erase_of_mem hq]; omega
            · simpa [hi] using hne i
          · intro i hi
            rw [update_of_ne (by rintro rfl; exact hi hqB)]; exact hsa i hi
          · intro y y1 y2 hyB
            by_cases hy : y = z
            · subst hy; simp
            by_cases hi : slot n (p + sg b * y) = slot n (p + sg b * z)
            · rw [hi, update_self, mem_erase]
              rintro ⟨_, h3⟩
              exact hsw y y1 (by omega) hyB (by rw [hi]; exact h3)
            · rw [update_of_ne hi]; exact hsw y y1 (by omega) hyB
          · rw [sub_nonneg, div_le_one (by positivity)]; exact hcard'
    · refine ih _ _ (by omega) (by omega) hs hne hsa ?_
      intro y y1 y2 hyB
      by_cases hy : y = z
      · subst hy; exact fun h' => hq ⟨hyB, h'⟩
      · exact hsw y y1 (by omega) hyB

lemma hopB_mono {B : Finset (Fin n)} (hB : B.Nonempty) {p : ℤ} {b : Bool}
    {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, LeafB B p b A A' z → F A' z ≤ G A' z) : hopB B p b A F ≤ hopB B p b A G :=
  srchB_mono_aux hB h _ _ _ (by omega) le_rfl (fun _ => subset_rfl) hA (fun _ _ => rfl) (by omega)

/-- How much more is known after a hop. -/
lemma hopB_D {f Ψ : ℝ → ℝ} (hf : Monotone f) (hΨ : Monotone Ψ) (hfΨ : ∀ x, 0 ≤ x → f x ≤ Ψ x)
    (hs : ∀ x, 0 ≤ x → Ψ (x + 1 / M) - Ψ x ≤ 1 / M * (Ψ (x + 1 / M) - f x))
    (B : Finset (Fin n)) (p : ℤ) (b : Bool) (S : Finset (Fin n)) (A : Fin n → Finset (Fin M)) :
    hopB B p b A (fun A' z => f (D (insert (slot n (p + sg b * z)) S) A')) ≤ Ψ (D S A) := by
  unfold hopB
  generalize n * M = k
  generalize 1 = z
  have hM := M_pos' (M := M)
  induction k generalizing z A with
  | zero =>
    exact (hf (D_anti (subset_insert _ _) A)).trans (hfΨ _ (D_nonneg _ _))
  | succ k ih =>
    rw [srchB]
    split_ifs with hq
    · replace hq := hq.2
      have hcard : 1 ≤ (A (slot n (p + sg b * z))).card := card_pos.2 ⟨_, hq⟩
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

lemma hopB_exp {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) (B : Finset (Fin n)) (p : ℤ) (b : Bool)
    (S : Finset (Fin n)) (A : Fin n → Finset (Fin M)) :
    hopB B p b A (fun A' z => Real.exp (θ * D (insert (slot n (p + sg b * z)) S) A')) ≤
      2 * Real.exp (θ * D S A) := by
  refine hopB_D (f := fun x => Real.exp (θ * x)) (Ψ := fun x => 2 * Real.exp (θ * x))
    ?_ ?_ ?_ ?_ B p b S A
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

/-- The length of a hop to the next key of `B`: `n / card B` is the mean way between such keys. -/
lemma distB_le_of {B : Finset (Fin n)} {p : ℤ} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ}
    (hz1 : 1 ≤ z) (hle : z ≤ n * M) (hsw : ∀ y : ℕ, 1 ≤ y → y < z → slot n (p + sg b * y) ∈ B →
      lev n M (p + sg b * y) ∉ A' (slot n (p + sg b * y))) (hB : B.Nonempty)
    (hnM : n + 1 ≤ M) {S : Finset (Fin n)} (hS : S.card ≤ 4) :
    (z : ℝ) / M ≤ 8 * ((n : ℝ) / B.card) * (1 + D S A') := by
  classical
  have hM := M_pos' (M := M)
  have hn : 0 < n := Nat.pos_of_neZero n
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hD := D_nonneg S A'
  have hzM : (z : ℝ) / M ≤ n := by rw [div_le_iff₀ hM]; exact_mod_cast hle
  by_cases hq : B.card < 8
  · have hq' : (B.card : ℝ) ≤ 8 := by exact_mod_cast hq.le
    refine hzM.trans ?_
    have h1 : (n : ℝ) ≤ 8 * (n / B.card) := by
      rw [mul_div_assoc', le_div_iff₀ hq0]; nlinarith
    have h2 : 0 ≤ 8 * ((n : ℝ) / B.card) := by positivity
    nlinarith
  push Not at hq
  -- pretend that all other slots are swept
  by_cases hz2 : z = 1
  · have h1 : (z : ℝ) / M ≤ 1 := by
      rw [hz2, div_le_one hM]; exact_mod_cast Nat.pos_of_neZero M
    have h3 : (B.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ B).trans_eq (Fintype.card_fin n)
    have h4 : 1 ≤ (n : ℝ) / B.card := by rwa [one_le_div hq0]
    nlinarith
  set z' := z - 1 with hz'
  have hz1' : 1 ≤ z' := by omega
  have hlt' : z' < n * M := by omega
  set A2 : Fin n → Finset (Fin M) := fun i => if i ∈ B then A' i else ∅ with hA2
  have hsw' : ∀ y : ℕ, 1 ≤ y → y < z' → lev n M (p + sg b * y) ∉ A2 (slot n (p + sg b * y)) := by
    intro y y1 y2
    rw [hA2]; beta_reduce
    split_ifs with h
    · exact hsw y y1 (by omega) h
    · simp
  set T := (z' - 1) / n with hT
  have h1 : ((B \ S).card : ℝ) * ((T : ℝ) / M) ≤ D S A' := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc _ ≤ ∑ i ∈ B \ S, cj A' i := by
          refine sum_le_sum fun i hi => ?_
          have h2 := cj_ge_of hz1' hlt' hsw' i
          have h3 : cj A2 i = cj A' i := by
            unfold cj; rw [hA2]; beta_reduce; rw [if_pos (mem_sdiff.1 hi).1]
          rwa [h3] at h2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => mem_compl.2 (mem_sdiff.1 hi).2)
          fun i _ _ => cj_nonneg A' i
  have h2 : (B.card : ℝ) ≤ 2 * (B \ S).card := by
    have := le_card_sdiff S B
    have : B.card ≤ 2 * (B \ S).card := by omega
    exact_mod_cast this
  have h3 : z ≤ n * (T + 1) + 1 := by
    have h4 := Nat.lt_div_mul_add (a := z' - 1) hn
    rw [← hT] at h4
    have h6 : n * (T + 1) = T * n + n := by ring
    omega
  have h3' : (z : ℝ) ≤ n * (T + 1) + 1 := by exact_mod_cast h3
  have h5 : (0 : ℝ) ≤ (T : ℝ) / M := by positivity
  have h6 : (z : ℝ) / M ≤ n * (T / M) + 1 := by
    rw [div_le_iff₀ hM]
    have : (n * ((T : ℝ) / M) + 1) * M = n * T + M := by field_simp
    rw [this]
    have : (n : ℝ) + 1 ≤ M := by exact_mod_cast hnM
    linarith
  have h7 : (T : ℝ) / M ≤ 2 * D S A' / B.card := by
    rw [le_div_iff₀ hq0]; nlinarith
  have h8 : (B.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ B).trans_eq (Fintype.card_fin n)
  have h9 : 1 ≤ (n : ℝ) / B.card := by rwa [one_le_div hq0]
  have h10 : (n : ℝ) * (T / M) ≤ 2 * (n / B.card) * D S A' := by
    calc _ ≤ (n : ℝ) * (2 * D S A' / B.card) := by gcongr
      _ = _ := by ring
  have h11 : 0 ≤ (n : ℝ) / B.card * D S A' := by positivity
  nlinarith

end Coin
