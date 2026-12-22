import conjectures.stanley_lmn_scd.SortedGain

/-!
# Covers of increasing tuples: adding or removing one box in a row
-/

namespace StanleyLmn

open Finset

variable {q : ℕ}

/-- add a box to row `a` -/
def ad (y : Fin q → ℕ) (a : Fin q) : Fin q → ℕ := Function.update y a (y a + 1)

/-- remove a box from row `a` -/
def dn (x : Fin q → ℕ) (a : Fin q) : Fin q → ℕ := Function.update x a (x a - 1)

/-- a box can be added to row `a` (no ceiling) -/
def can (y : Fin q → ℕ) (a : Fin q) : Prop := ∀ b, a < b → y a < y b

/-- a box can be removed from row `a` -/
def rem (x : Fin q → ℕ) (a : Fin q) : Prop := 0 < x a ∧ ∀ b, b < a → x b < x a

instance (y : Fin q → ℕ) : DecidablePred (can y) := fun _ => by unfold can; infer_instance
instance (y : Fin q → ℕ) : DecidablePred (rem y) := fun _ => by unfold rem; infer_instance

theorem ad_self (y : Fin q → ℕ) (a : Fin q) : ad y a a = y a + 1 := by simp [ad]
theorem ad_ne (y : Fin q → ℕ) {a b : Fin q} (h : b ≠ a) : ad y a b = y b := by simp [ad, h]
theorem dn_self (x : Fin q → ℕ) (a : Fin q) : dn x a a = x a - 1 := by simp [dn]
theorem dn_ne (x : Fin q → ℕ) {a b : Fin q} (h : b ≠ a) : dn x a b = x b := by simp [dn, h]

theorem dn_ad (y : Fin q → ℕ) (a : Fin q) : dn (ad y a) a = y := by
  funext b
  by_cases h : b = a
  · subst h; rw [dn_self, ad_self]; rfl
  · rw [dn_ne _ h, ad_ne _ h]

theorem ad_dn {x : Fin q → ℕ} {a : Fin q} (h : 0 < x a) : ad (dn x a) a = x := by
  funext b
  by_cases h' : b = a
  · subst h'; rw [ad_self, dn_self]; omega
  · rw [ad_ne _ h', dn_ne _ h']

theorem le_ad (y : Fin q → ℕ) (a : Fin q) : y ≤ ad y a := by
  intro b
  by_cases h : b = a
  · subst h; rw [ad_self]; exact Nat.le_succ _
  · rw [ad_ne _ h]

theorem sum_ad (y : Fin q → ℕ) (a : Fin q) : ∑ b, ad y a b = (∑ b, y b) + 1 := by
  have h1 : ad y a a + ∑ b ∈ univ.erase a, ad y a b = ∑ b, ad y a b :=
    add_sum_erase univ _ (mem_univ a)
  have h2 : y a + ∑ b ∈ univ.erase a, y b = ∑ b, y b := add_sum_erase univ _ (mem_univ a)
  have h3 : ∑ b ∈ univ.erase a, ad y a b = ∑ b ∈ univ.erase a, y b :=
    sum_congr rfl fun b hb => ad_ne y (ne_of_mem_erase hb)
  rw [← h1, ← h2, h3, ad_self]
  omega

theorem ad_injective (y : Fin q → ℕ) {a b : Fin q} (h : ad y a = ad y b) : a = b := by
  by_contra hne
  have := congrFun h a
  rw [ad_self, ad_ne _ hne] at this
  omega

theorem ad_mono {y : Fin q → ℕ} (hy : Monotone y) (a : Fin q) : Monotone (ad y a) ↔ can y a := by
  constructor
  · intro h b hab
    have := h hab.le
    rw [ad_self, ad_ne _ hab.ne'] at this
    omega
  · intro h b c hbc
    have h1 := hy hbc
    by_cases hb : b = a
    · subst hb
      rcases hbc.eq_or_lt with h2 | h2
      · subst h2; rfl
      · rw [ad_self, ad_ne _ h2.ne']; exact h c h2
    · rw [ad_ne _ hb]
      exact h1.trans (le_ad y a c)

theorem dn_mono {x : Fin q → ℕ} (hx : Monotone x) {a : Fin q} (h0 : 0 < x a) :
    Monotone (dn x a) ↔ rem x a := by
  constructor
  · intro h
    refine ⟨h0, fun b hb => ?_⟩
    have := h hb.le
    rw [dn_self, dn_ne _ hb.ne] at this
    omega
  · intro h b c hbc
    have h1 := hx hbc
    by_cases hc : c = a
    · subst hc
      rcases hbc.eq_or_lt with h2 | h2
      · subst h2; rfl
      · rw [dn_self, dn_ne _ h2.ne]; have := h.2 b h2; omega
    · rw [dn_ne _ hc]
      refine le_trans ?_ h1
      by_cases hb : b = a
      · subst hb; rw [dn_self]; omega
      · rw [dn_ne _ hb]

theorem rem_ad {y : Fin q → ℕ} (hy : Monotone y) (a : Fin q) : rem (ad y a) a := by
  refine ⟨by rw [ad_self]; omega, fun b hb => ?_⟩
  rw [ad_self, ad_ne _ hb.ne]
  have := hy hb.le; omega

theorem al_dn {x : Fin q → ℕ} (hx : Monotone x) {a : Fin q} (h : rem x a) : can (dn x a) a := by
  intro b hb
  rw [dn_self, dn_ne _ hb.ne']
  have := hx hb.le; have := h.1; omega

/-- a cover adds one box -/
theorem exists_ad {y x : Fin q → ℕ} (h : y ≤ x) (hs : ∑ a, x a = ∑ a, y a + 1) :
    ∃ a, x = ad y a := by
  obtain ⟨a, ha⟩ : ∃ a, y a < x a := by
    by_contra hc; push Not at hc
    have : ∑ a, x a ≤ ∑ a, y a := sum_le_sum fun a _ => hc a
    omega
  refine ⟨a, ?_⟩
  have h1 : ad y a ≤ x := by
    intro b
    by_cases hb : b = a
    · subst hb; rw [ad_self]; exact ha
    · rw [ad_ne _ hb]; exact h b
  have h2 : ∑ b, ad y a b = ∑ b, x b := by rw [sum_ad, hs]
  funext b
  by_contra hne
  have h3 : ad y a b < x b := lt_of_le_of_ne (h1 b) (Ne.symm hne)
  have : ∑ b, ad y a b < ∑ b, x b := sum_lt_sum (fun b _ => h1 b) ⟨b, mem_univ _, h3⟩
  omega

theorem mem_upS {v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    {x : Fin q → ℕ} : x ∈ upS v q k A ↔ (∀ a, x a ≤ v) ∧ Monotone x ∧ ∃ a, rem x a ∧ dn x a ∈ A := by
  rw [upS, mem_filter, mem_srt]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, y, hy, hyx⟩
    refine ⟨h1, h3, ?_⟩
    have hy' := mem_srt.1 (hA hy)
    obtain ⟨a, rfl⟩ := exists_ad hyx (by
      have : ((∑ a, x a : ℕ) : ℤ) = (∑ a, y a : ℕ) + 1 := by rw [h2, hy'.2.1]
      exact_mod_cast this)
    exact ⟨a, rem_ad hy'.2.2 a, by rw [dn_ad]; exact hy⟩
  · rintro ⟨h1, h3, a, ha, hy⟩
    have hy' := mem_srt.1 (hA hy)
    have e : ad (dn x a) a = x := ad_dn ha.1
    refine ⟨⟨h1, ?_, h3⟩, dn x a, hy, by conv_rhs => rw [← e]
                                         exact le_ad _ _⟩
    rw [← e, sum_ad]
    push_cast
    have := hy'.2.1
    push_cast at this
    rw [this]

theorem ad_mem_upS {v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    {y : Fin q → ℕ} (hy : y ∈ A) {a : Fin q} (ha : can y a) (hv : y a < v) : ad y a ∈ upS v q k A := by
  have hy' := mem_srt.1 (hA hy)
  rw [mem_upS hA]
  refine ⟨fun b => ?_, (ad_mono hy'.2.2 a).2 ha, a, rem_ad hy'.2.2 a, by rw [dn_ad]; exact hy⟩
  by_cases hb : b = a
  · subst hb; rw [ad_self]; exact hv
  · rw [ad_ne _ hb]; exact hy'.1 b

/-- Double counting: what flows out of `A` flows into the upper neighbours. -/
theorem flow_count {v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    (φ : (Fin q → ℕ) → Fin q → ℝ) :
    ∑ y ∈ A, ∑ a ∈ univ.filter (fun a => can y a ∧ y a < v), φ y a
      = ∑ x ∈ upS v q k A, ∑ a ∈ univ.filter (fun a => rem x a ∧ dn x a ∈ A), φ (dn x a) a := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨ad p.1 p.2, p.2⟩) (fun p _ => ⟨dn p.1 p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨ad_mem_upS hA h.1 h.2.1 h.2.2, rem_ad (mem_srt.1 (hA h.1)).2.2 a, ?_⟩
    rw [dn_ad]; exact h.1
  · rintro ⟨x, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
    have hx := (mem_upS hA).1 h.1
    refine ⟨h.2.2, al_dn hx.2.1 h.2.1, ?_⟩
    rw [dn_self]; have := hx.1 a; have := h.2.1.1; omega
  · rintro ⟨y, a⟩ h
    simp only [dn_ad]
  · rintro ⟨x, a⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
    simp only [ad_dn h.2.1.1]
  · rintro ⟨y, a⟩ h
    simp only [dn_ad]

/-- number of pairs `y' < x` with `x` an upper neighbour of `A` and `y'` outside `A` -/
noncomputable def Per (v : ℕ) (k : ℤ) (A : Finset (Fin q → ℕ)) : ℕ :=
  ∑ x ∈ upS v q k A, #(univ.filter fun a => rem x a ∧ dn x a ∉ A)

end StanleyLmn
