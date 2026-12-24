import conjectures.hibbard_deletion_coin.Meet

/-! The chance that two walkers have not met after `w` updates. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The potential. -/
noncomputable def pot (out : ℤ → Bool) (h β : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  if slot n (s 0).loc = slot n (s 1).loc then 0
  else h ^ 2 * (1 - Real.exp (-(1 / h * E out r gapF A s))) + β * DD A s

lemma pot_nonneg (hn : 2 ≤ n) (out : ℤ → Bool) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β) (r : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (hp : Pair A s) :
    0 ≤ h ^ 2 * (1 - Real.exp (-(1 / h * E out r gapF A s))) + β * DD A s := by
  have h1 := gap_nonneg hn out r hp
  have h2 : Real.exp (-(1 / h * E out r gapF A s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ 1 / h * E out r gapF A s := by positivity
    linarith
  have h3 := DD_nonneg A s
  have : 0 ≤ 1 - Real.exp (-(1 / h * E out r gapF A s)) := by linarith
  positivity

/-- The weight of what is known. -/
noncomputable def b0 : ℝ := c2 ^ 2 / 64

lemma b0_pos : 0 < b0 := by unfold b0; have := c2_pos; positivity

lemma pot_step (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {r : ℕ} {h : ℝ}
    (hh : 4 * 10 ^ 7 ≤ h) (hr : (1 - 2 / (n : ℝ)) ^ r ≤ c2) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Pair A s) :
    T out (pot out h b0 r) A s ≤ pot out h b0 (r + 1) A s +
      ((-(b0 / n)) * um A s + (b0 / n * (4 / h)) * E out (r + 1) gapF A s) := by
  have hn2 : 2 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hh0 : 0 < h := by linarith
  have hb := b0_pos
  have hm := gap_nonneg hn2 out (r + 1) hp
  set m := E out (r + 1) gapF A s with hmdef
  by_cases hs : slot n (s 0).loc = slot n (s 1).loc
  · have h1 : T out (pot out h b0 r) A s ≤ T out (fun _ _ => 0) A s :=
      T_class hn2 (met_closed out) (fun A s h => by simp [pot, h.2]) ⟨hp.ok, hs⟩
    rw [T_const] at h1
    have h2 : 0 ≤ b0 / n * (4 / h) * m := by positivity
    simp only [pot, um, hs, if_true]
    linarith
  · have h1 : T out (pot out h b0 r) A s ≤ T out (fun A s =>
        (h ^ 2 + (-h ^ 2) * Real.exp (-(1 / h * E out r gapF A s))) + b0 * DD A s) A s := by
      refine T_class hn2 (pair_closed out) (fun A s h' => ?_) hp
      have h2 := pot_nonneg hn2 out hh0 hb.le r h'
      unfold pot
      split_ifs <;> linarith
    rw [T_add out (fun A s => h ^ 2 + (-h ^ 2) * Real.exp (-(1 / h * E out r gapF A s)))
      (fun A s => b0 * DD A s), T_add out (fun _ _ => h ^ 2)
      (fun A s => (-h ^ 2) * Real.exp (-(1 / h * E out r gapF A s))), T_const, T_mul, T_mul] at h1
    have h2 := T_DD hn2 out hp.ok
    obtain ⟨g1, g2⟩ := gain hn hnM out hh hp hs (r := r)
    rw [← hmdef] at g1 g2
    set G := T out (fun A s => Real.exp (-(1 / h * E out r gapF A s))) A s
    set e := Real.exp (-(1 / h * m)) with he
    simp only [Fintype.card_fin] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hb.le
    simp only [pot, um, hs, if_false]
    rw [← he]
    have hx : 0 ≤ b0 / n * (4 / h) * m := by positivity
    by_cases hD : DD A s ≤ 4
    · have h4 := g2 hr hD
      have h5 : 1 - 1 / h * m ≤ e := by
        have := Real.add_one_le_exp (-(1 / h * m)); linarith
      have h6 : h ^ 2 * (e * (1 + c2 ^ 2 / (16 * h ^ 2) / n)) = h ^ 2 * e + 4 * b0 / n * e := by
        unfold b0; field_simp; ring
      have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg h)
      rw [h6] at h7
      have h8 : 4 * b0 / n * (1 - 1 / h * m) ≤ 4 * b0 / n * e := by gcongr
      have h9 : b0 * (DD A s + ((2 : ℕ) - DD A s) / n) ≤ b0 * DD A s + 2 * (b0 / n) := by
        have := DD_nonneg A s
        have e1 : b0 * (DD A s + ((2 : ℕ) - DD A s) / n) =
          b0 * DD A s + 2 * (b0 / n) - b0 / n * DD A s := by push_cast; ring
        rw [e1]
        have : 0 ≤ b0 / n * DD A s := by positivity
        linarith
      have e2 : 4 * b0 / n * (1 - 1 / h * m) = 4 * (b0 / n) - b0 / n * (4 / h) * m := by ring
      rw [e2] at h8
      have : 0 < b0 / n := by positivity
      linarith
    · push Not at hD
      have h7 := mul_le_mul_of_nonneg_left g1 (sq_nonneg h)
      have h9 : b0 * (DD A s + ((2 : ℕ) - DD A s) / n) ≤ b0 * DD A s - 2 * (b0 / n) := by
        have e1 : b0 * (DD A s + ((2 : ℕ) - DD A s) / n) =
          b0 * DD A s + b0 / n * (2 - DD A s) := by push_cast; ring
        rw [e1]
        have h10 : 0 < b0 / n := by positivity
        nlinarith
      have : 0 < b0 / n := by positivity
      linarith

/-- Later, not having met is less likely. -/
lemma um_anti (hn : 2 ≤ n) (out : ℤ → Bool) (i k : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Pair A s) :
    ((T out)^[i + k] um) A s ≤ ((T out)^[i] um) A s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ ih
    rw [← Nat.add_assoc, iterate_succ_apply]
    refine T_iter_class hn (pair_closed out) _ (fun A s h => ?_) A s hp
    by_cases hs : slot n (s 0).loc = slot n (s 1).loc
    · have h1 : T out um A s ≤ T out (fun _ _ => 0) A s :=
        T_class hn (met_closed out) (fun A s h => by simp [um, h.2]) ⟨h.ok, hs⟩
      rw [T_const] at h1
      simpa [um, hs] using h1
    · have h1 : T out um A s ≤ T out (fun _ _ => 1) A s :=
        T_class hn (pair_closed out) (fun A s _ => um_le A s) h
      rw [T_const] at h1
      simpa [um, hs] using h1

lemma pot_iter (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {h : ℝ}
    (hh : 4 * 10 ^ 7 ≤ h) {R : ℕ} (hR : ∀ r, R ≤ r → (1 - 2 / (n : ℝ)) ^ r ≤ c2) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (hp : Pair A s) (t : ℕ) (ht : t ≤ w) :
    ((T out)^[t] (pot out h b0 (R + (w - t)))) A s ≤ pot out h b0 (R + w) A s +
      (t : ℝ) * (-(b0 / n) * ((T out)^[w] um) A s +
        b0 / n * (4 / h) * E out (R + w) gapF A s) := by
  have hn2 : 2 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hb := b0_pos
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (by omega)
    have e1 : R + (w - t) = R + (w - (t + 1)) + 1 := by omega
    rw [e1] at h1
    rw [iterate_succ_apply]
    have h2 := T_iter_class hn2 (pair_closed out) t (fun A s h' =>
      pot_step hn hnM out hh (hR (R + (w - (t + 1))) (by omega)) h') A s hp
    refine h2.trans ?_
    have h3 := T_iter_add out t (pot out h b0 (R + (w - (t + 1)) + 1))
      (fun (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) => (-(b0 / n)) * um A s +
        (b0 / n * (4 / h)) * E out (R + (w - (t + 1)) + 1) gapF A s)
    have h4 := T_iter_add out t (fun (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) =>
      (-(b0 / n)) * um A s) (fun A s =>
        (b0 / n * (4 / h)) * E out (R + (w - (t + 1)) + 1) gapF A s)
    have h5 := T_iter_mul out t (-(b0 / n)) (um (n := n) (M := M))
    have h6 := T_iter_mul out t (b0 / n * (4 / h)) (E out (R + (w - (t + 1)) + 1)
      (gapF (n := n) (M := M)))
    rw [h3, h4, h5, h6]
    dsimp only
    rw [T_iter_E hn2 out t _ gapF A s hp.ok]
    have e2 : t + (R + (w - (t + 1)) + 1) = R + w := by omega
    rw [e2]
    have h7 := um_anti hn2 out t (w - t) hp
    rw [show t + (w - t) = w by omega] at h7
    have h8 : b0 / n * ((T out)^[w] um) A s ≤ b0 / n * ((T out)^[t] um) A s := by gcongr
    push_cast
    linarith

/-- The constant for the chance of not having met. -/
noncomputable def Cp : ℝ := (1 / b0 + 4) * 10 ^ 7 + 4 * 10 ^ 7

lemma Cp_pos : 0 < Cp := by unfold Cp; have := b0_pos; positivity

/-- **The chance that two walkers have not met.** -/
theorem meet (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {w : ℕ} (hw : 1 ≤ w)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (hp : Pair A s) :
    ((T out)^[w] um) A s ≤
      Cp * ((((s 1).loc : ℝ) - (s 0).loc) / M + 1 + DD A s) / √(w / n) := by
  have hn2 : 2 ≤ n := by omega
  have hn16 : 16 ≤ n := by unfold L0 at hn; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hwp : (0 : ℝ) < w := by exact_mod_cast hw
  have hb := b0_pos
  have hM := M_pos' (M := M)
  set h := √((w : ℝ) / n) with hhdef
  have hh0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hsq : h ^ 2 = w / n := Real.sq_sqrt (by positivity)
  set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hg
  have hg0 : 0 ≤ g := by
    have : ((s 0).loc : ℝ) ≤ (s 1).loc := by exact_mod_cast hp.le
    apply div_nonneg _ hM.le; linarith
  have hD := DD_nonneg A s
  have hP1 : ((T out)^[w] um) A s ≤ 1 := by
    have := um_anti hn2 out 0 w hp
    rw [zero_add] at this
    exact this.trans (um_le A s)
  rw [le_div_iff₀ hh0]
  by_cases hh : 4 * 10 ^ 7 ≤ h
  swap
  · push Not at hh
    have h1 : ((T out)^[w] um) A s * h ≤ 1 * h := by gcongr
    have h2 : 4 * 10 ^ 7 ≤ Cp := by
      unfold Cp
      have : 0 ≤ (1 / b0 + 4) * 10 ^ 7 := by positivity
      linarith
    have h3 : Cp * 1 ≤ Cp * (g + 1 + DD A s) := by
      have := Cp_pos
      gcongr; linarith
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ r, R ≤ r → (1 - 2 / (n : ℝ)) ^ r ≤ c2 := by
    have h2 : (2 : ℝ) / n ≤ 1 := by
      rw [div_le_one hnp]; exact_mod_cast hn2
    have h3 : (0 : ℝ) < 2 / n := by positivity
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one c2_pos (show 1 - 2 / (n : ℝ) < 1 by linarith)
    refine ⟨R, fun r hr => (pow_le_pow_of_le_one (by linarith) (by linarith) hr).trans hR.le⟩
  have h1 := pot_iter hn hnM out hh hR w hp w le_rfl
  have h2 : 0 ≤ ((T out)^[w] (pot out h b0 (R + (w - w)))) A s := by
    have h3 := T_iter_class hn2 (pair_closed out) w (B := fun _ _ => 0)
      (B' := pot out h b0 (R + (w - w))) (fun A s h' => by
        have := pot_nonneg hn2 out hh0 hb.le (R + (w - w)) h'
        unfold pot; split_ifs <;> linarith) A s hp
    rwa [T_iter_const] at h3
  set P := ((T out)^[w] um) A s
  set φ := E out (R + w) gapF A s with hφ
  have hφ0 : 0 ≤ φ := gap_nonneg hn2 out _ hp
  have hφ1 : φ ≤ 6 * 10 ^ 6 * (g + 1 + DD A s) := by
    have := (abs_le.1 (gap_drift hn16 hnM out (R + w) hp.ok)).2
    linarith
  have h4 : pot out h b0 (R + w) A s ≤ h * φ + b0 * DD A s := by
    unfold pot
    split_ifs
    · positivity
    · have h5 : 1 - 1 / h * φ ≤ Real.exp (-(1 / h * φ)) := by
        have := Real.add_one_le_exp (-(1 / h * φ)); linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg h)
      have h7 : h ^ 2 * (1 - 1 / h * φ) = h ^ 2 - h * φ := by field_simp
      rw [h7] at h6
      linarith
  have h5 : (w : ℝ) * (-(b0 / n) * P + b0 / n * (4 / h) * φ) =
      -(b0 * h ^ 2 * P) + b0 * h * (4 * φ) := by
    rw [hsq]
    have : (w : ℝ) = h ^ 2 * n := by rw [hsq]; field_simp
    rw [this]
    field_simp
  rw [h5] at h1
  have h6 : b0 * h * (P * h) ≤ b0 * h * ((1 / b0 + 4) * φ + DD A s / h) := by
    have e : b0 * h * ((1 / b0 + 4) * φ + DD A s / h) =
      h * φ + b0 * h * (4 * φ) + b0 * DD A s := by field_simp
    rw [e]; linarith
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  have h8 : DD A s / h ≤ DD A s := div_le_self hD (by linarith)
  have h9 : (1 / b0 + 4) * φ ≤ (1 / b0 + 4) * (6 * 10 ^ 6 * (g + 1 + DD A s)) := by gcongr
  have h10 : 0 ≤ (1 / b0 + 4) * (g + 1 + DD A s) := by positivity
  unfold Cp
  linarith

end Coin
