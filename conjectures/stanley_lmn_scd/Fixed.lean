import conjectures.stanley_lmn_scd.Sorted

/-!
# Members of the cube fixed by a permutation of the coordinates
-/

namespace StanleyLmn

open Finset

theorem sumQ (v e : ℕ) (c : ℤ) :
    ∑ z ∈ range (v + 1), Q v e (c - 2 * z) ≤ ((v : ℝ) + 1) ^ e := by
  rcases e with _ | e
  · rw [pow_zero]
    by_cases h : ∃ z ∈ range (v + 1), c - 2 * (z : ℤ) = 0
    · obtain ⟨z, hz, h0⟩ := h
      rw [sum_eq_single z]
      · rw [Q_zero, ite_eq_left h0]
      · intro b _ hb
        rw [Q_zero, ite_eq_right]
        omega
      · intro h; exact absurd hz h
    · push Not at h
      rw [sum_eq_zero]
      · exact zero_le_one
      · intro z hz; rw [Q_zero, ite_eq_right (h z hz)]
  · calc _ ≤ ∑ z ∈ range (v + 1), ((v : ℝ) + 1) ^ e := sum_le_sum fun _ _ => Q_le _ _ _
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- the slice of the elements with first two coordinates equal to `z` -/
def ss {f : ℕ} (S : Finset (Fin (f + 2) → ℕ)) (z : ℕ) : Finset (Fin f → ℕ) := sl (sl S z) z

theorem ss_subset {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 2) → ℕ)} (hS : S ⊆ cube v (f + 2) k)
    {z : ℕ} (hz : z ≤ v) : ss S z ⊆ cube v f (k - 2 * z) := by
  have h := sl_mono (sl_mono hS z) z
  rw [sl_cube v (f + 1) k hz, sl_cube v f _ hz] at h
  have e : k - (z : ℤ) - z = k - 2 * z := by ring
  rwa [e] at h

theorem ss_step {v f : ℕ} {k : ℤ} {S T : Finset (Fin (f + 2) → ℕ)} (hS : S ⊆ cube v (f + 2) k)
    (hT : upC v (f + 2) k S ⊆ T) {z : ℕ} (hz : z ≤ v) :
    (#(ss S z) : ℝ) - #(ss T z) ≤ max 0 (Q v f (k - 2 * z) - Q v f (k - 2 * z + 1)) := by
  have h1 := ss_subset hS hz
  have h2 : upC v f (k - 2 * z) (ss S z) ⊆ ss T z := by
    have e : k - 2 * (z : ℤ) = k - z - z := by ring
    rw [e]
    refine (up_sl_subset (k := k - z) (sl S z) hz).trans (sl_mono ?_ z)
    exact (up_sl_subset S hz).trans (sl_mono hT z)
  have h3 := nmp f v _ _ h1
  have h4 : (#(upC v f (k - 2 * z) (ss S z)) : ℝ) ≤ #(ss T z) := by exact_mod_cast card_le_card h2
  have h5 : (#(ss S z) : ℝ) ≤ Q v f (k - 2 * z) := by
    rw [← card_cube]; exact_mod_cast card_le_card h1
  have h6 : (0 : ℝ) ≤ #(ss S z) := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ #(ss T z) := Nat.cast_nonneg _
  set a : ℝ := (#(ss S z) : ℝ)
  set b : ℝ := (#(ss T z) : ℝ)
  set X := Q v f (k - 2 * z)
  set Y := Q v f (k - 2 * z + 1)
  have hY : 0 ≤ Y := Q_nonneg _ _ _
  have hX : 0 ≤ X := Q_nonneg _ _ _
  have h8 : a * Y ≤ b * X := h3.trans (mul_le_mul_of_nonneg_right h4 hX)
  rcases hX.eq_or_lt with h | h
  · exact le_max_of_le_left (by linarith)
  · rcases le_total X Y with h' | h'
    · refine le_max_of_le_left ?_
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left h' h6]
    · refine le_max_of_le_right ?_
      by_contra hc
      push Not at hc
      have : (a - b) * X ≤ a * (X - Y) := by linarith
      have : a * (X - Y) ≤ X * (X - Y) := mul_le_mul_of_nonneg_right h5 (by linarith)
      nlinarith

theorem card_fix_swap01 {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 2) → ℕ)}
    (hS : S ⊆ cube v (f + 2) k) :
    #(fixS S (Equiv.swap 0 1)) = ∑ z ∈ range (v + 1), #(ss S z) := by
  rw [card_eq_sum_card_fiberwise (f := fun w => w 0) (t := range (v + 1))]
  · refine sum_congr rfl fun z _ => ?_
    symm
    refine card_bij (fun u _ => (Fin.cons z (Fin.cons z u) : Fin (f + 2) → ℕ)) ?_ ?_ ?_
    · intro u hu
      rw [ss, mem_sl, mem_sl] at hu
      rw [mem_filter, fixS, mem_filter]
      refine ⟨⟨hu, ?_⟩, by simp⟩
      funext a
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
      · simp only [Function.comp, Equiv.swap_apply_left]; rfl
      · have : (Fin.succ 0 : Fin (f + 2)) = 1 := rfl
        rw [this]
        simp only [Function.comp, Equiv.swap_apply_right]; rfl
      · have h1 : a.succ.succ ≠ (0 : Fin (f + 2)) := Fin.succ_ne_zero _
        have h2 : a.succ.succ ≠ (1 : Fin (f + 2)) := by
          intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ h)
        simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro u _ u' _ h
      exact Fin.cons_right_injective _ (Fin.cons_right_injective _ h)
    · intro w hw
      rw [mem_filter, fixS, mem_filter] at hw
      obtain ⟨⟨hw, h1⟩, h0⟩ := hw
      have h2 : w 1 = z := by
        rw [← h0]
        have := congrFun h1 0
        simpa using this
      have e : (Fin.cons z (Fin.cons z (Fin.tail (Fin.tail w))) : Fin (f + 2) → ℕ) = w := by
        have : Fin.tail w 0 = z := h2
        rw [← this, Fin.cons_self_tail, this, ← h0, Fin.cons_self_tail]
      refine ⟨Fin.tail (Fin.tail w), ?_, e⟩
      rw [ss, mem_sl, mem_sl, e]; exact hw
  · intro w hw
    have := (mem_cube.1 (hS (mem_filter.1 hw).1)).1 0
    simpa [Nat.lt_succ_iff] using this

/-- the difference caused by a transposition -/
theorem swap01_loss {v e : ℕ} {k : ℤ} {S T : Finset (Fin (e + 3) → ℕ)}
    (hS : S ⊆ cube v (e + 3) k) (hT' : T ⊆ cube v (e + 3) (k + 1))
    (hT : upC v (e + 3) k S ⊆ T) :
    (#(fixS S (Equiv.swap 0 1)) : ℝ) - #(fixS T (Equiv.swap 0 1)) ≤ ((v : ℝ) + 1) ^ e := by
  rw [card_fix_swap01 (f := e + 1) hS, card_fix_swap01 (f := e + 1) hT']
  push_cast
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum fun z hz => ?_) (sumQ v e (k - v))
  refine (ss_step hS hT (by rw [mem_range] at hz; omega)).trans (max_le (Q_nonneg _ _ _) ?_)
  have h := Q_diff v e (k - 2 * z)
  have e1 : k - v - 2 * (z : ℤ) = k - 2 * z - v := by ring
  rw [e1]
  linarith [Q_nonneg v e (k - 2 * z + 1)]

theorem swap01_le {v e : ℕ} {k : ℤ} {S : Finset (Fin (e + 3) → ℕ)}
    (hS : S ⊆ cube v (e + 3) k) :
    (#(fixS S (Equiv.swap 0 1)) : ℝ) ≤ ((v : ℝ) + 1) ^ (e + 1) := by
  rw [card_fix_swap01 (f := e + 1) hS]
  push_cast
  refine le_trans (sum_le_sum fun z hz => ?_) (sumQ v (e + 1) k)
  rw [← card_cube]
  exact_mod_cast card_le_card (ss_subset hS (by rw [mem_range] at hz; omega))

/-- two sided version for the whole levels -/
theorem swap01_level (v e : ℕ) (k : ℤ) :
    |(#(fixS (cube v (e + 3) (k + 1)) (Equiv.swap 0 1)) : ℝ)
      - #(fixS (cube v (e + 3) k) (Equiv.swap 0 1))| ≤ 2 * ((v : ℝ) + 1) ^ e := by
  have hs : ∀ (k : ℤ) (z : ℕ), z ∈ range (v + 1) →
      (#(ss (cube v (e + 3) k) z) : ℝ) = Q v (e + 1) (k - 2 * z) := by
    intro k z hz
    have hz' : z ≤ v := by rw [mem_range] at hz; omega
    rw [ss, sl_cube v (e + 2) k hz', sl_cube v (e + 1) _ hz', card_cube]
    congr 1; ring
  rw [card_fix_swap01 (f := e + 1) (subset_refl _), card_fix_swap01 (f := e + 1) (subset_refl _)]
  push_cast
  rw [sum_congr rfl (hs (k + 1)), sum_congr rfl (hs k), ← sum_sub_distrib]
  have h1 : ∀ z ∈ range (v + 1), Q v (e + 1) (k + 1 - 2 * z) - Q v (e + 1) (k - 2 * z)
      = Q v e (k + 1 - 2 * z) - Q v e (k - v - 2 * z) := by
    intro z _
    have h := Q_diff v e (k - 2 * z)
    have e1 : k - v - 2 * (z : ℤ) = k - 2 * z - v := by ring
    have e2 : k + 1 - 2 * (z : ℤ) = k - 2 * z + 1 := by ring
    rw [e1, e2]; exact h
  rw [sum_congr rfl h1, sum_sub_distrib]
  have h2 := sumQ v e (k + 1)
  have h3 := sumQ v e (k - v)
  have h4 : 0 ≤ ∑ z ∈ range (v + 1), Q v e (k + 1 - 2 * z) := sum_nonneg fun _ _ => Q_nonneg _ _ _
  have h5 : 0 ≤ ∑ z ∈ range (v + 1), Q v e (k - v - 2 * z) := sum_nonneg fun _ _ => Q_nonneg _ _ _
  rw [abs_le]; constructor <;> linarith

/-- closed under rearrangement -/
def Inv {q : ℕ} (S : Finset (Fin q → ℕ)) : Prop :=
  ∀ (τ : Equiv.Perm (Fin q)) (w : Fin q → ℕ), w ∈ S → w ∘ τ ∈ S

theorem inv_orb (v q : ℕ) (k : ℤ) (T : Finset (Fin q → ℕ)) : Inv (orb v q k T) := by
  intro τ w hw
  rw [orb, mem_filter, mem_cube] at hw ⊢
  refine ⟨⟨fun a => hw.1.1 _, ?_⟩, by rw [so_comp]; exact hw.2⟩
  rw [← hw.1.2]; congr 1; exact Equiv.sum_comp τ w

theorem inv_cube (v q : ℕ) (k : ℤ) : Inv (cube v q k) := by
  rw [← orb_srt]; exact inv_orb _ _ _ _

theorem card_fix_conj {q : ℕ} {S : Finset (Fin q → ℕ)} (hS : Inv S) {σ σ' : Equiv.Perm (Fin q)}
    (h : IsConj σ σ') : #(fixS S σ) = #(fixS S σ') := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  subst hc
  refine card_bij (fun w _ => w ∘ (c⁻¹ : Equiv.Perm (Fin q))) ?_ ?_ ?_
  · intro w hw
    rw [fixS, mem_filter] at hw ⊢
    refine ⟨hS _ _ hw.1, ?_⟩
    funext a
    have := congrFun hw.2 (c⁻¹ a)
    simpa using this
  · intro w _ w' _ e
    funext a
    have := congrFun e (c a)
    simpa using this
  · intro w hw
    rw [fixS, mem_filter] at hw
    refine ⟨w ∘ c, ?_, by funext a; simp⟩
    rw [fixS, mem_filter]
    refine ⟨hS _ _ hw.1, ?_⟩
    funext a
    have := congrFun hw.2 (c a)
    simpa using this

theorem card_fix_swap {f : ℕ} {S : Finset (Fin (f + 2) → ℕ)} (hS : Inv S)
    {σ : Equiv.Perm (Fin (f + 2))} (h : σ.IsSwap) : #(fixS S σ) = #(fixS S (Equiv.swap 0 1)) := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact card_fix_conj hS (Equiv.Perm.isConj_swap hab (by simp))

/-- members determined by all but three coordinates -/
theorem card_det {v e : ℕ} {S : Finset (Fin (e + 3) → ℕ)} {k : ℤ} (hS : S ⊆ cube v (e + 3) k)
    {a b c : Fin (e + 3)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ w ∈ S, ∀ w' ∈ S, (∀ i, i ≠ a → i ≠ b → i ≠ c → w i = w' i) →
      w a + w b + w c = w' a + w' b + w' c → w a = w' a ∧ w b = w' b ∧ w c = w' c) :
    (#S : ℝ) ≤ ((v : ℝ) + 1) ^ e := by
  classical
  set D : Finset (Fin (e + 3)) := {a, b, c} with hD
  have hDc : #D = 3 := by rw [hD, card_eq_three]; exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hmem : ∀ i, i ∉ D ↔ i ≠ a ∧ i ≠ b ∧ i ≠ c := by intro i; simp [hD]
  have h1 : #S ≤ #(Fintype.piFinset fun _ : {i // i ∉ D} => range (v + 1)) := by
    refine card_le_card_of_injOn (fun w i => w i.1) ?_ ?_
    · intro w hw
      rw [mem_coe, Fintype.mem_piFinset]
      intro i
      have := (mem_cube.1 (hS hw)).1 i.1
      show w i.1 ∈ range (v + 1)
      rw [mem_range]; omega
    · intro w hw w' hw' he
      have h2 : ∀ i, i ∉ D → w i = w' i := fun i hi => congrFun he ⟨i, hi⟩
      have h3 : ∑ i, w i = ∑ i, w' i := by
        have := (mem_cube.1 (hS hw)).2.trans (mem_cube.1 (hS hw')).2.symm
        exact_mod_cast this
      have h4 : ∀ u : Fin (e + 3) → ℕ, ∑ i ∈ D, u i = u a + u b + u c := by
        intro u
        rw [hD, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]; ring
      have h6 : (w a + w b + w c) + ∑ i ∈ Dᶜ, w i = ∑ i, w i := by
        rw [← h4]; exact sum_add_sum_compl D w
      have h7 : (w' a + w' b + w' c) + ∑ i ∈ Dᶜ, w' i = ∑ i, w' i := by
        rw [← h4]; exact sum_add_sum_compl D w'
      have h8 : ∑ i ∈ Dᶜ, w i = ∑ i ∈ Dᶜ, w' i :=
        sum_congr rfl fun i hi => h2 i (mem_compl.1 hi)
      have h5 := h w hw w' hw' (fun i h1 h2' h3' => h2 i ((hmem i).2 ⟨h1, h2', h3'⟩)) (by omega)
      funext i
      by_cases hi : i ∈ D
      · rw [hD] at hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact h5.1
        · exact h5.2.1
        · exact h5.2.2
      · exact h2 i hi
  have h2 : #(Fintype.piFinset fun _ : {i // i ∉ D} => range (v + 1)) = (v + 1) ^ e := by
    rw [Fintype.card_piFinset]
    simp only [card_range, prod_const, card_univ]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hDc]
    rfl
  rw [h2] at h1
  exact_mod_cast h1

theorem card_fix_other {v e : ℕ} {S : Finset (Fin (e + 3) → ℕ)} {k : ℤ}
    (hS : S ⊆ cube v (e + 3) k) {σ : Equiv.Perm (Fin (e + 3))} (h1 : σ ≠ 1) (h2 : ¬ σ.IsSwap) :
    (#(fixS S σ) : ℝ) ≤ ((v : ℝ) + 1) ^ e := by
  have hsub : fixS S σ ⊆ cube v (e + 3) k := (filter_subset _ _).trans hS
  have hf : ∀ w ∈ fixS S σ, ∀ i, w (σ i) = w i := fun w hw i => congrFun (mem_filter.1 hw).2 i
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h; push Not at h; exact h1 (Equiv.ext h)
  have hb : σ (σ a) ≠ σ a := fun h => ha (σ.injective h)
  by_cases hc : σ (σ a) = a
  · obtain ⟨c, hc'⟩ : ∃ c, σ c ≠ Equiv.swap a (σ a) c := by
      by_contra h; push Not at h
      exact h2 ⟨a, σ a, ha.symm, Equiv.ext h⟩
    have hca : c ≠ a := by rintro rfl; simp at hc'
    have hcb : c ≠ σ a := by rintro rfl; rw [Equiv.swap_apply_right] at hc'; exact hc' hc
    rw [Equiv.swap_apply_of_ne_of_ne hca hcb] at hc'
    have hda : σ c ≠ a := by
      intro h; rw [← hc] at h; exact hcb (σ.injective h)
    have hdb : σ c ≠ σ a := fun h => hca (σ.injective h)
    refine card_det hsub ha.symm hca.symm hcb.symm fun w hw w' hw' h3 h4 => ?_
    have e1 := hf w hw a
    have e2 := hf w' hw' a
    have e3 := hf w hw c
    have e4 := hf w' hw' c
    have e5 := h3 (σ c) hda hdb hc'
    omega
  · refine card_det hsub ha.symm (Ne.symm hc) hb.symm fun w hw w' hw' h3 h4 => ?_
    have e1 := hf w hw a
    have e2 := hf w' hw' a
    have e3 := hf w hw (σ a)
    have e4 := hf w' hw' (σ a)
    omega

end StanleyLmn
