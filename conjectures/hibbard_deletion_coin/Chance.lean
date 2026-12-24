import conjectures.hibbard_deletion_coin.Meet

/-! The chance that two walkers have not met after `w` updates. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The potential. -/
noncomputable def pot (out : Way) (h β : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  if slot n (s 0).loc = slot n (s 1).loc then 0
  else h ^ 2 * (1 - Real.exp (-(1 / h * E out r gapF A s))) + β * DD A s

lemma pot_nonneg (hn : 2 ≤ n) (out : Way) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β) (r : ℕ)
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
noncomputable def b0 : ℝ := c2 ^ 2 / 2000

lemma b0_pos : 0 < b0 := by unfold b0; have := c2_pos; positivity

/-- What is known after two updates. -/
lemma TT_DD (hn : 2 ≤ n) (o : Way) {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : Ok A s) :
    T o (T o.sw fun A s => DD A s) A s ≤ DD A s + (4 - 3 / 2 * DD A s) / n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := DD_nonneg A s
  have h1 : T o (T o.sw fun A s => DD A s) A s ≤ T o (fun A s =>
      (fun A s => (1 - 1 / (n : ℝ)) * DD A s) A s + (fun _ _ => 2 / (n : ℝ)) A s) A s :=
    T_mono hn o h fun A s h => (T_DD hn o.sw h).trans (le_of_eq (by
      simp only [Fintype.card_fin]; push_cast; ring))
  rw [T_add, T_const, T_mul] at h1
  have h2 := T_DD hn o h
  simp only [Fintype.card_fin] at h2
  have h3 : (0 : ℝ) ≤ 1 - 1 / n := by
    rw [sub_nonneg, div_le_one hnp]; linarith
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  refine h1.trans ((add_le_add_left h4 _).trans ?_)
  have e : (1 - 1 / (n : ℝ)) * (DD A s + ((2 : ℕ) - DD A s) / n) + 2 / n =
      DD A s + (4 - 2 * DD A s - (2 - DD A s) / n) / n := by push_cast; field_simp; ring
  rw [e]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hnp.le)
  have h5 : DD A s / n ≤ DD A s / 2 := by gcongr
  have h6 : (0 : ℝ) ≤ 2 / n := by positivity
  have e2 : (2 - DD A s) / (n : ℝ) = 2 / n - DD A s / n := by ring
  rw [e2]
  linarith

/-- Two updates of the potential. -/
lemma pot_step (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) {r : ℕ} {h : ℝ}
    (hh : 10 ^ 8 ≤ h) (hr : (1 - 2 / (n : ℝ)) ^ r ≤ c2) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Pair A s) :
    T o (T o.sw (pot o h b0 r)) A s ≤ pot o h b0 (r + 2) A s +
      ((-(b0 / n)) * um A s + (b0 / n * (5 / h)) * E o (r + 2) gapF A s) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hh0 : 0 < h := by linarith
  have hb := b0_pos
  have hm := gap_nonneg hn2 o (r + 2) hp
  have hq : 0 < b0 / n := by positivity
  set m := E o (r + 2) gapF A s with hmdef
  by_cases hs : slot n (s 0).loc = slot n (s 1).loc
  · have h1 : T o (T o.sw (pot o h b0 r)) A s ≤ T o (fun _ _ => 0) A s :=
      T_class hn2 (met_closed o) (fun A s h1 => by
        have h2 : T o.sw (pot o h b0 r) A s ≤ T o.sw (fun _ _ => 0) A s :=
          T_class hn2 (met_closed o.sw) (fun A s h => by simp [pot, h.2]) h1
        rwa [T_const] at h2) ⟨hp.ok, hs⟩
    rw [T_const] at h1
    have h2 : 0 ≤ b0 / n * (5 / h) * m := by positivity
    simp only [pot, um, hs, if_true]
    linarith
  · have h1 : T o (T o.sw (pot o h b0 r)) A s ≤ T o (fun A s =>
        (h ^ 2 + (-h ^ 2) * T o.sw (fun A s => Real.exp (-(1 / h * E o r gapF A s))) A s) +
          b0 * T o.sw (fun A s => DD A s) A s) A s := by
      refine T_class hn2 (pair_closed o) (fun A s h1 => ?_) hp
      have h3 : T o.sw (pot o h b0 r) A s ≤ T o.sw (fun A s =>
          (h ^ 2 + (-h ^ 2) * Real.exp (-(1 / h * E o r gapF A s))) + b0 * DD A s) A s := by
        refine T_class hn2 (pair_closed o.sw) (fun A s h' => ?_) h1
        have h2 := pot_nonneg hn2 o hh0 hb.le r h'
        unfold pot
        split_ifs <;> linarith
      rwa [T_add o.sw (fun A s => h ^ 2 + (-h ^ 2) * Real.exp (-(1 / h * E o r gapF A s)))
        (fun A s => b0 * DD A s), T_add o.sw (fun _ _ => h ^ 2)
        (fun A s => (-h ^ 2) * Real.exp (-(1 / h * E o r gapF A s))), T_const, T_mul,
        T_mul] at h3
    rw [T_add o (fun A s => h ^ 2 + (-h ^ 2) *
        T o.sw (fun A s => Real.exp (-(1 / h * E o r gapF A s))) A s)
      (fun A s => b0 * T o.sw (fun A s => DD A s) A s), T_add o (fun _ _ => h ^ 2)
      (fun A s => (-h ^ 2) * T o.sw (fun A s => Real.exp (-(1 / h * E o r gapF A s))) A s),
      T_const, T_mul, T_mul] at h1
    have h2 := TT_DD hn2 o hp.ok
    set G := T o (T o.sw (fun A s => Real.exp (-(1 / h * E o r gapF A s)))) A s with hG
    set e := Real.exp (-(1 / h * m)) with he
    have h3 := mul_le_mul_of_nonneg_left h2 hb.le
    have g1 : e ≤ G := by
      have a1 := gain_mono' (k := 1 / h) (r := r + 1) hn2 o hp.ok
      refine a1.trans (T_mono hn2 o hp.ok fun A s h' => ?_)
      have a2 := gain_mono' (k := 1 / h) (r := r) hn2 o.sw h'
      rwa [o.sw_sw] at a2
    simp only [pot, um, hs, if_false]
    rw [← he]
    have hx : 0 ≤ b0 / n * (5 / h) * m := by positivity
    have hD0 := DD_nonneg A s
    by_cases hD : DD A s ≤ 4
    · have h4 := gain hn hnM o hh hp.ok hs hr hD
      rw [← hmdef, ← he, ← hG] at h4
      have h5 : 1 - 1 / h * m ≤ e := by
        have := Real.add_one_le_exp (-(1 / h * m)); linarith
      have h6 : h ^ 2 * (e * (1 + c2 ^ 2 / (400 * h ^ 2) / n)) = h ^ 2 * e + 5 * b0 / n * e := by
        unfold b0; field_simp; ring
      have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg h)
      rw [h6] at h7
      have h8 : 5 * b0 / n * (1 - 1 / h * m) ≤ 5 * b0 / n * e := by gcongr
      have h9 : b0 * (DD A s + (4 - 3 / 2 * DD A s) / n) ≤ b0 * DD A s + 4 * (b0 / n) := by
        have e1 : b0 * (DD A s + (4 - 3 / 2 * DD A s) / n) =
          b0 * DD A s + 4 * (b0 / n) - b0 / n * (3 / 2 * DD A s) := by ring
        rw [e1]
        have : 0 ≤ b0 / n * (3 / 2 * DD A s) := by positivity
        linarith
      have e2 : 5 * b0 / n * (1 - 1 / h * m) = 5 * (b0 / n) - b0 / n * (5 / h) * m := by ring
      rw [e2] at h8
      linarith
    · push Not at hD
      have h7 := mul_le_mul_of_nonneg_left g1 (sq_nonneg h)
      have h9 : b0 * (DD A s + (4 - 3 / 2 * DD A s) / n) ≤ b0 * DD A s - 2 * (b0 / n) := by
        have e1 : b0 * (DD A s + (4 - 3 / 2 * DD A s) / n) =
          b0 * DD A s + b0 / n * (4 - 3 / 2 * DD A s) := by ring
        rw [e1]
        nlinarith
      linarith

/-- Later, not having met is less likely. -/
lemma um_anti (hn : 2 ≤ n) (out : Way) (i k : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Pair A s) :
    (itr T out (i + k) um) A s ≤ (itr T out i um) A s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ ih
    rw [← Nat.add_assoc, itr_last]
    refine T_iter_class hn (pair_closed out) _ (fun A s h => ?_) A s hp
    by_cases hs : slot n (s 0).loc = slot n (s 1).loc
    · have h1 : T (out.at (i + k)) um A s ≤ T (out.at (i + k)) (fun _ _ => 0) A s :=
        T_class hn (met_closed _) (fun A s h => by simp [um, h.2]) ⟨h.ok, hs⟩
      rw [T_const] at h1
      simpa [um, hs] using h1
    · have h1 : T (out.at (i + k)) um A s ≤ T (out.at (i + k)) (fun _ _ => 1) A s :=
        T_class hn (pair_closed _) (fun A s _ => um_le A s) h
      rw [T_const] at h1
      simpa [um, hs] using h1

lemma Way.at_two (o : Way) (t : ℕ) : o.at (2 * t) = o := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Way.at_add, ih]; exact o.sw_sw

lemma pot_iter (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) {h : ℝ}
    (hh : 10 ^ 8 ≤ h) {R : ℕ} (hR : ∀ r, R ≤ r → (1 - 2 / (n : ℝ)) ^ r ≤ c2) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (hp : Pair A s) (t : ℕ) (ht : t ≤ w) :
    (itr T out (2 * t) (pot out h b0 (R + 2 * (w - t)))) A s ≤ pot out h b0 (R + 2 * w) A s +
      (t : ℝ) * (-(b0 / n) * (itr T out (2 * w) um) A s +
        b0 / n * (5 / h) * E out (R + 2 * w) gapF A s) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hb := b0_pos
  induction t with
  | zero => simp [itr_zero]
  | succ t ih =>
    have h1 := ih (by omega)
    have e1 : R + 2 * (w - t) = R + 2 * (w - (t + 1)) + 2 := by omega
    rw [e1] at h1
    have e0 : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [e0, itr_add, Way.at_two]
    have h2 := T_iter_class hn2 (pair_closed out) (2 * t) (fun A s h' =>
      pot_step hn hnM out hh (hR (R + 2 * (w - (t + 1))) (by omega)) h') A s hp
    refine h2.trans ?_
    have h3 := T_iter_add out (2 * t) (pot out h b0 (R + 2 * (w - (t + 1)) + 2))
      (fun (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) => (-(b0 / n)) * um A s +
        (b0 / n * (5 / h)) * E out (R + 2 * (w - (t + 1)) + 2) gapF A s)
    have h4 := T_iter_add out (2 * t) (fun (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) =>
      (-(b0 / n)) * um A s) (fun A s =>
        (b0 / n * (5 / h)) * E out (R + 2 * (w - (t + 1)) + 2) gapF A s)
    have h5 := T_iter_mul out (2 * t) (-(b0 / n)) (um (n := n) (M := M))
    have h6 := T_iter_mul out (2 * t) (b0 / n * (5 / h)) (E out (R + 2 * (w - (t + 1)) + 2)
      (gapF (n := n) (M := M)))
    rw [h3, h4, h5, h6]
    dsimp only
    have h9 := T_iter_E hn2 out (2 * t) (R + 2 * (w - (t + 1)) + 2) gapF A s hp.ok
    rw [Way.at_two] at h9
    rw [h9]
    have e2 : 2 * t + (R + 2 * (w - (t + 1)) + 2) = R + 2 * w := by omega
    rw [e2]
    have h7 := um_anti hn2 out (2 * t) (2 * (w - t)) hp
    rw [show 2 * t + 2 * (w - t) = 2 * w by omega] at h7
    have h8 : b0 / n * (itr T out (2 * w) um) A s ≤ b0 / n * (itr T out (2 * t) um) A s := by
      gcongr
    push_cast
    linarith

/-- The constant for the chance of not having met. -/
noncomputable def Cp : ℝ := (3 / b0 + 8) * 10 ^ 7 + 10 ^ 8

lemma Cp_pos : 0 < Cp := by unfold Cp; have := b0_pos; positivity

/-- **The chance that two walkers have not met.** -/
theorem meet (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) {w : ℕ} (hw : 1 ≤ w)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (hp : Pair A s) :
    (itr T out w um) A s ≤
      Cp * ((((s 1).loc : ℝ) - (s 0).loc) / M + 1 + DD A s) / √(w / n) := by
  have hN := N0_ge'.trans hn
  have hn2 : 2 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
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
  have hP1 : (itr T out w um) A s ≤ 1 := by
    have := um_anti hn2 out 0 w hp
    rw [zero_add] at this
    exact this.trans (um_le A s)
  rw [le_div_iff₀ hh0]
  by_cases hh : 10 ^ 8 ≤ h
  swap
  · push Not at hh
    have h1 : (itr T out w um) A s * h ≤ 1 * h := by gcongr
    have h2 : 10 ^ 8 ≤ Cp := by
      unfold Cp
      have : 0 ≤ (3 / b0 + 8) * 10 ^ 7 := by positivity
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
  have hw2 : 2 ≤ w := by
    by_contra hc
    have : w = 1 := by omega
    have h3 : h ^ 2 ≤ 1 := by
      rw [hsq, this, div_le_one hnp]; exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  set v := w / 2 with hv
  have hv1 : (w : ℝ) ≤ 3 * v := by exact_mod_cast (by omega : w ≤ 3 * v)
  have hv2 : (2 : ℝ) * v ≤ w := by exact_mod_cast (by omega : 2 * v ≤ w)
  have h1 := pot_iter hn hnM out hh hR v hp v le_rfl
  have h2 : 0 ≤ (itr T out (2 * v) (pot out h b0 (R + 2 * (v - v)))) A s := by
    have h3 := T_iter_class hn2 (pair_closed out) (2 * v) (B := fun _ _ => 0)
      (B' := pot out h b0 (R + 2 * (v - v))) (fun A s h' => by
        have := pot_nonneg hn2 out hh0 hb.le (R + 2 * (v - v)) h'
        unfold pot; split_ifs <;> linarith) A s hp
    rwa [T_iter_const] at h3
  have hPv : (itr T out w um) A s ≤ (itr T out (2 * v) um) A s := by
    have := um_anti hn2 out (2 * v) (w - 2 * v) hp
    rwa [show 2 * v + (w - 2 * v) = w by omega] at this
  have hP0 : 0 ≤ (itr T out w um) A s := by
    have h3 := T_iter_class hn2 (pair_closed out) w (B := fun _ _ => 0)
      (B' := um) (fun A s _ => um_nonneg A s) A s hp
    rwa [T_iter_const] at h3
  set P := (itr T out w um) A s
  set P' := (itr T out (2 * v) um) A s
  set φ := E out (R + 2 * v) gapF A s with hφ
  have hφ0 : 0 ≤ φ := gap_nonneg hn2 out _ hp
  have hφ1 : φ ≤ 6 * 10 ^ 6 * (g + 1 + DD A s) := by
    have := (abs_le.1 (gap_drift hn16 hnM out (R + 2 * v) hp.ok)).2
    linarith
  have h4 : pot out h b0 (R + 2 * v) A s ≤ h * φ + b0 * DD A s := by
    unfold pot
    split_ifs
    · positivity
    · have h5 : 1 - 1 / h * φ ≤ Real.exp (-(1 / h * φ)) := by
        have := Real.add_one_le_exp (-(1 / h * φ)); linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg h)
      have h7 : h ^ 2 * (1 - 1 / h * φ) = h ^ 2 - h * φ := by field_simp
      rw [h7] at h6
      linarith
  have hwn : (w : ℝ) = h ^ 2 * n := by rw [hsq]; field_simp
  have h5 : (v : ℝ) * (-(b0 / n) * P' + b0 / n * (5 / h) * φ) ≤
      -(b0 * h ^ 2 * P) / 3 + b0 * h * (5 * φ) / 2 := by
    have a1 : (w : ℝ) / 3 * (b0 / n * P) ≤ v * (b0 / n * P') := by gcongr; linarith
    have a2 : (v : ℝ) * (b0 / n * (5 / h) * φ) ≤ w / 2 * (b0 / n * (5 / h) * φ) := by
      gcongr; linarith
    have a3 : (w : ℝ) / 3 * (b0 / n * P) = b0 * h ^ 2 * P / 3 := by rw [hwn]; field_simp
    have a4 : (w : ℝ) / 2 * (b0 / n * (5 / h) * φ) = b0 * h * (5 * φ) / 2 := by
      rw [hwn]; field_simp
    rw [a3] at a1
    rw [a4] at a2
    linarith
  have h6 : b0 * h * (P * h) ≤ b0 * h * ((3 / b0 + 8) * φ + 3 * (DD A s / h)) := by
    have e : b0 * h * ((3 / b0 + 8) * φ + 3 * (DD A s / h)) =
      3 * (h * φ) + b0 * h * (8 * φ) + 3 * (b0 * DD A s) := by field_simp
    have : 0 ≤ b0 * h * φ := by positivity
    rw [e]; linarith
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  have h8 : DD A s / h ≤ DD A s := div_le_self hD (by linarith)
  have h9 : (3 / b0 + 8) * φ ≤ (3 / b0 + 8) * (6 * 10 ^ 6 * (g + 1 + DD A s)) := by gcongr
  have h10 : 0 ≤ (3 / b0 + 8) * (g + 1 + DD A s) := by positivity
  unfold Cp
  linarith

end Coin
