import Mathlib

/-!
A rounding lemma of Beck-Fiala type: fractional choices can be made integral, with all group sums kept
and every coordinate of a matrix product changed by at most twice the largest column sum.
-/

namespace MeirMoser

open Finset

/-- One step: if some variable is fractional, make at least one more integral. -/
theorem round_step {X G ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq G] (γ : X → G) (C : ι → X → ℝ) (D : ℝ)
    (hC : ∀ x, ∀ s : Finset ι, ∑ i ∈ s, |C i x| ≤ D) (x : X → ℝ) (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1)
    (hg : ∀ g, ∃ z : ℤ, ∑ a with γ a = g, x a = z) (F : Finset X) (hF : F = univ.filter fun a => x a ≠ 0 ∧ x a ≠ 1)
    (hne : F.Nonempty) :
    ∃ x' : X → ℝ, (∀ a, 0 ≤ x' a) ∧ (∀ a, x' a ≤ 1) ∧ (∀ a, a ∉ F → x' a = x a) ∧ (∃ a ∈ F, x' a = 0 ∨ x' a = 1) ∧
      (∀ g, ∑ a with γ a = g, x' a = ∑ a with γ a = g, x a) ∧
      ∀ i, 2 * D < ∑ a ∈ F, |C i a| → ∑ a, C i a * x' a = ∑ a, C i a * x a := by
  classical
  have hmem : ∀ a, a ∈ F ↔ x a ≠ 0 ∧ x a ≠ 1 := fun a => by rw [hF]; simp
  have hpos : 0 < F.card := hne.card_pos
  obtain ⟨a0, ha0⟩ := hne
  have hD : 0 ≤ D := by simpa using hC a0 ∅
  -- few heavy rows
  have key : ∀ s : Finset ι, (∀ i ∈ s, 2 * D < ∑ a ∈ F, |C i a|) → 2 * s.card < F.card ∨ s = ∅ := by
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨hcard, hsne⟩ := hcon
    have e1 : (s.card : ℝ) * (2 * D) < ∑ i ∈ s, ∑ a ∈ F, |C i a| := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty hsne hs
    have e2 : ∑ i ∈ s, ∑ a ∈ F, |C i a| ≤ F.card * D := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun a _ => hC a s
    have e3 : (F.card : ℝ) ≤ 2 * s.card := by exact_mod_cast hcard
    nlinarith
  have hfin : {i | 2 * D < ∑ a ∈ F, |C i a|}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hsc⟩ := Set.Infinite.exists_subset_card_eq hinf (F.card + 1)
    rcases key s fun i hi => hs hi with h | h
    · omega
    · rw [h] at hsc; simp at hsc
  let Bad := hfin.toFinset
  have hBad : ∀ i, i ∈ Bad ↔ 2 * D < ∑ a ∈ F, |C i a| := fun i => by simp [Bad]
  let Gr := F.image γ
  have hGr : 2 * Gr.card ≤ F.card := by
    have : ∀ g ∈ Gr, 2 ≤ (F.filter fun a => γ a = g).card := by
      intro g hg'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hg'
      by_contra hlt
      have h1' : (F.filter fun b => γ b = γ a) = {a} := by
        have hm : a ∈ F.filter fun b => γ b = γ a := by simp [ha]
        exact (card_eq_one.1 (le_antisymm (by omega) (card_pos.2 ⟨a, hm⟩))).elim fun b hb => by
          rw [hb] at hm ⊢; rw [mem_singleton.1 hm]
      obtain ⟨z, hz⟩ := hg (γ a)
      have h2 : ∑ b ∈ (univ.filter fun b => γ b = γ a).erase a, x b = ((((univ.filter fun b => γ b = γ a).erase a).filter fun b => x b = 1).card : ℝ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        refine sum_congr rfl fun b hb => ?_
        have hb' : b ∉ F := fun h => by
          have hbg := mem_erase.1 hb
          have : b ∈ F.filter fun b => γ b = γ a := mem_filter.2 ⟨h, (mem_filter.1 hbg.2).2⟩
          rw [h1'] at this; exact hbg.1 (mem_singleton.1 this)
        rw [hmem] at hb'
        by_cases hb1 : x b = 1
        · simp [hb1]
        · simp only [hb1, ite_false]; by_contra hb0; exact hb' ⟨hb0, hb1⟩
      rw [← add_sum_erase _ _ (show a ∈ univ.filter fun b => γ b = γ a by simp), h2] at hz
      have h3 : x a = ((z - (((univ.filter fun b => γ b = γ a).erase a).filter fun b => x b = 1).card : ℤ) : ℝ) := by
        push_cast; linarith
      have ha' := (hmem a).1 ha
      set w : ℤ := z - (((univ.filter fun b => γ b = γ a).erase a).filter fun b => x b = 1).card with hw
      have hw0 : (0 : ℝ) ≤ w := h3 ▸ h0 a
      have hw1 : (w : ℝ) ≤ 1 := h3 ▸ h1 a
      have hw0' : 0 ≤ w := by exact_mod_cast hw0
      have hw1' : w ≤ 1 := by exact_mod_cast hw1
      rcases (by omega : w = 0 ∨ w = 1) with h | h
      · exact ha'.1 (by rw [h3, h]; simp)
      · exact ha'.2 (by rw [h3, h]; simp)
    calc 2 * Gr.card = ∑ _g ∈ Gr, 2 := by simp [mul_comm]
      _ ≤ ∑ g ∈ Gr, (F.filter fun a => γ a = g).card := sum_le_sum this
      _ = F.card := (card_eq_sum_card_image γ F).symm
  have hlt : Bad.card + Gr.card < F.card := by
    rcases key Bad fun i hi => (hBad i).1 hi with h | h
    · omega
    · rw [h]; simp; omega
  -- a direction in the kernel
  let Φ : (F → ℝ) →ₗ[ℝ] ((Bad → ℝ) × (Gr → ℝ)) :=
    { toFun := fun d => (fun i => ∑ a : F, C i a * d a, fun g => ∑ a : F, if γ a = g then d a else 0)
      map_add' := fun d e => by
        ext i <;> simp [mul_add, sum_add_distrib, ite_add_zero]
      map_smul' := fun c d => by
        ext i <;> simp [mul_sum, mul_left_comm] }
  obtain ⟨d, hdk, hd0⟩ : ∃ d, Φ d = 0 ∧ d ≠ 0 := by
    have : Module.finrank ℝ ((Bad → ℝ) × (Gr → ℝ)) < Module.finrank ℝ (F → ℝ) := by
      simp [hlt]
    obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) this)
    exact ⟨d, by simpa using hd, hd0⟩
  let e : X → ℝ := fun a => if h : a ∈ F then d ⟨a, h⟩ else 0
  have heF : ∀ a ∉ F, e a = 0 := fun a ha => by simp [e, ha]
  have hsumF : ∀ f : X → ℝ, ∑ a, f a * e a = ∑ a : F, f a * d a := fun f => by
    rw [← sum_subset (subset_univ F) fun a _ ha => by rw [heF a ha, mul_zero], ← sum_coe_sort F]
    exact sum_congr rfl fun a _ => by simp [e]
  have he1 : ∀ i ∈ Bad, ∑ a, C i a * e a = 0 := fun i hi => by
    rw [hsumF]; exact congrFun (congrArg Prod.fst hdk) ⟨i, hi⟩
  have he2 : ∀ g, ∑ a with γ a = g, e a = 0 := fun g => by
    have h : ∑ a with γ a = g, e a = ∑ a : F, (if γ a = g then (1 : ℝ) else 0) * d a := by
      rw [← hsumF fun a => if γ a = g then 1 else 0, sum_filter]; exact sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [h]
    by_cases hg' : g ∈ Gr
    · have h2 : (∑ a : F, if γ a = g then d a else 0) = 0 := congrFun (congrArg Prod.snd hdk) ⟨g, hg'⟩
      refine Eq.trans (sum_congr rfl fun a _ => ?_) h2
      split_ifs <;> simp
    · refine sum_eq_zero fun a _ => ?_
      have h2 : γ a ≠ g := fun h => hg' (by rw [← h]; exact mem_image_of_mem γ a.2)
      simp [h2]
  obtain ⟨a1, ha1⟩ : ∃ a, e a ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hd0 (funext fun a => by simpa [e] using hcon a)
  -- how far one can go
  let τ : X → ℝ := fun a => if 0 < e a then (1 - x a) / e a else x a / (-e a)
  obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun a => e a ≠ 0) τ ⟨a1, by simp [ha1]⟩
  simp only [mem_filter, mem_univ, true_and] at hm hmin
  have hmF : m ∈ F := by by_contra h; exact hm (heF m h)
  have hτ : 0 ≤ τ m := by
    simp only [τ]; split_ifs with h
    · exact div_nonneg (by linarith [h1 m]) h.le
    · exact div_nonneg (h0 m) (by linarith [lt_of_le_of_ne (not_lt.1 h) hm])
  have hb : ∀ a, 0 ≤ x a + τ m * e a ∧ x a + τ m * e a ≤ 1 := by
    intro a
    rcases lt_trichotomy (e a) 0 with h | h | h
    · have := hmin a h.ne
      simp only [show τ a = x a / (-e a) from ite_eq_right (not_lt.2 h.le)] at this
      rw [le_div_iff₀ (by linarith)] at this
      exact ⟨by linarith, by nlinarith [h1 a]⟩
    · rw [h]; exact ⟨by linarith [h0 a], by linarith [h1 a]⟩
    · have := hmin a h.ne'
      simp only [show τ a = (1 - x a) / e a from ite_eq_left h] at this
      rw [le_div_iff₀ h] at this
      exact ⟨by nlinarith [h0 a], by linarith⟩
  refine ⟨fun a => x a + τ m * e a, fun a => (hb a).1, fun a => (hb a).2, fun a ha => by simp [heF a ha], ⟨m, hmF, ?_⟩, ?_, ?_⟩
  · simp only [τ]; split_ifs with h
    · right; field_simp; ring
    · left; have : e m ≠ 0 := hm; field_simp; ring
  · intro g; rw [sum_add_distrib, ← mul_sum, he2]; ring
  · intro i hi
    simp only [mul_add, sum_add_distrib]
    have : ∑ a, C i a * (τ m * e a) = τ m * ∑ a, C i a * e a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [this, he1 i ((hBad i).2 hi)]; ring

/-- **Rounding lemma.** -/
theorem rounding {X G ι : Type*} [Fintype X] [DecidableEq G] (γ : X → G) (C : ι → X → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hC : ∀ x, ∀ s : Finset ι, ∑ i ∈ s, |C i x| ≤ D) (x : X → ℝ) (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1)
    (hg : ∀ g, ∃ z : ℤ, ∑ a with γ a = g, x a = z) :
    ∃ y : X → ℝ, (∀ a, y a = 0 ∨ y a = 1) ∧ (∀ a, x a = 0 ∨ x a = 1 → y a = x a) ∧ (∀ g, ∑ a with γ a = g, y a = ∑ a with γ a = g, x a) ∧
      ∀ i, |∑ a, C i a * y a - ∑ a, C i a * x a| ≤ 2 * D := by
  classical
  induction hn : (univ.filter fun a => x a ≠ 0 ∧ x a ≠ 1).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hne : (univ.filter fun a => x a ≠ 0 ∧ x a ≠ 1).Nonempty
    · obtain ⟨x', a0, a1, hoff, ⟨a, haF, ha⟩, hgs, hbad⟩ := round_step γ C D hC x h0 h1 hg _ rfl hne
      set F := univ.filter fun a => x a ≠ 0 ∧ x a ≠ 1 with hF
      have hsub : (univ.filter fun a => x' a ≠ 0 ∧ x' a ≠ 1) ⊂ F := by
        refine (ssubset_iff_of_subset fun b hb => ?_).2 ⟨a, haF, fun h => ?_⟩
        · by_contra hbF
          simp only [mem_filter, mem_univ, true_and, hoff b hbF] at hb
          exact hbF (by simp [hF, hb])
        · simp only [mem_filter, mem_univ, true_and] at h; tauto
      obtain ⟨y, hy, hyo, hyg, hyC⟩ := ih _ (hn ▸ card_lt_card hsub) x' a0 a1 (fun g => by rw [hgs]; exact hg g) rfl
      have hyoff : ∀ b ∉ F, y b = x b := fun b hb => by
        have h : x b = 0 ∨ x b = 1 := by
          by_contra h; push Not at h; exact hb (by simp [hF, h])
        rw [← hoff b hb] at h ⊢; exact hyo b h
      refine ⟨y, hy, fun b hb => hyoff b fun h => ?_, fun g => (hyg g).trans (hgs g), fun i => ?_⟩
      · simp only [hF, mem_filter, mem_univ, true_and] at h; tauto
      by_cases hi : 2 * D < ∑ a ∈ F, |C i a|
      · rw [← hbad i hi]; exact hyC i
      · rw [← sum_sub_distrib]
        calc |∑ b, (C i b * y b - C i b * x b)| ≤ ∑ b, |C i b * y b - C i b * x b| := abs_sum_le_sum_abs _ _
          _ = ∑ b ∈ F, |C i b * y b - C i b * x b| :=
              (sum_subset (subset_univ F) fun b _ hb => by rw [hyoff b hb, sub_self, abs_zero]).symm
          _ ≤ ∑ b ∈ F, |C i b| := sum_le_sum fun b _ => by
              rw [← mul_sub, abs_mul]
              refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
              rcases hy b with h | h <;> rw [h] <;> constructor <;> linarith [h0 b, h1 b]
          _ ≤ 2 * D := not_lt.1 hi
    · refine ⟨x, fun a => ?_, fun _ _ => rfl, fun _ => rfl, fun i => ?_⟩
      · by_contra h; push Not at h; exact hne ⟨a, by simp [h]⟩
      · rw [sub_self, abs_zero]
        linarith

end MeirMoser
