import conjectures.stanley_lmn_scd.Cover
import conjectures.stanley_lmn_scd.Fixed

/-!
# Up to the middle, no set has a smaller upper shadow (linear algebra, after Sylvester and Proctor)
-/

namespace StanleyLmn

open Finset

variable {q : ℕ}

/-- the box `{0, ..., n}^q` -/
def bx (n q : ℕ) : Finset (Fin q → ℕ) := Fintype.piFinset fun _ => range (n + 1)

theorem mem_bx {n : ℕ} {w : Fin q → ℕ} : w ∈ bx n q ↔ ∀ a, w a ≤ n := by
  simp [bx, Fintype.mem_piFinset]

/-- raising operator -/
noncomputable def EE (n : ℕ) (v : (Fin q → ℕ) → ℝ) (x : Fin q → ℕ) : ℝ :=
  ∑ a, ((n : ℝ) + 1 - x a) * (if 1 ≤ x a then v (dn x a) else 0)

/-- lowering operator -/
noncomputable def FF (v : (Fin q → ℕ) → ℝ) (y : Fin q → ℕ) : ℝ :=
  ∑ a, ((y a : ℝ) + 1) * v (ad y a)

/-- weight of the inner product -/
noncomputable def mu (n : ℕ) (w : Fin q → ℕ) : ℝ := ∏ a, ((n.choose (w a) : ℝ))⁻¹

theorem mu_pos {n : ℕ} {w : Fin q → ℕ} (h : w ∈ bx n q) : 0 < mu n w := by
  refine prod_pos fun a _ => ?_
  have := Nat.choose_pos (mem_bx.1 h a)
  positivity

theorem mu_ad {n : ℕ} {y : Fin q → ℕ} {a : Fin q} (h : y a < n) :
    mu n (ad y a) * ((n : ℝ) - y a) = mu n y * (y a + 1) := by
  unfold mu
  rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ (fun b => ((n.choose (y b) : ℝ))⁻¹) (mem_univ a),
    ad_self]
  have e : ∏ b ∈ univ.erase a, ((n.choose (ad y a b) : ℝ))⁻¹
      = ∏ b ∈ univ.erase a, ((n.choose (y b) : ℝ))⁻¹ :=
    prod_congr rfl fun b hb => by rw [ad_ne _ (ne_of_mem_erase hb)]
  rw [e]
  have h1 : (0 : ℝ) < n.choose (y a) := by exact_mod_cast Nat.choose_pos h.le
  have h2 : (0 : ℝ) < n.choose (y a + 1) := by exact_mod_cast Nat.choose_pos h
  have h3 : (n.choose (y a + 1) : ℝ) * (y a + 1) = n.choose (y a) * (n - y a) := by
    have := Nat.choose_succ_right_eq n (y a)
    have h4 : ((n - y a : ℕ) : ℝ) = n - y a := Nat.cast_sub h.le
    rw [← h4]; exact_mod_cast this
  have h5 : ((n.choose (y a + 1) : ℝ))⁻¹ * (n - y a) = ((n.choose (y a) : ℝ))⁻¹ * (y a + 1) := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h2.ne' h1.ne']; linarith
  calc _ = ((n.choose (y a + 1) : ℝ))⁻¹ * (n - y a) * ∏ b ∈ univ.erase a, ((n.choose (y b) : ℝ))⁻¹ := by ring
    _ = _ := by rw [h5]; ring

theorem adj (n : ℕ) (v u : (Fin q → ℕ) → ℝ) (hu : ∀ w, w ∉ bx n q → u w = 0) :
    ∑ x ∈ bx n q, mu n x * (EE n v x * u x) = ∑ y ∈ bx n q, mu n y * (v y * FF u y) := by
  unfold EE FF
  simp only [sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := bx n q)]
  refine sum_congr rfl fun a _ => ?_
  have h1 : ∑ x ∈ bx n q, mu n x * (((n : ℝ) + 1 - x a) * (if 1 ≤ x a then v (dn x a) else 0) * u x)
      = ∑ x ∈ (bx n q).filter (fun x => 1 ≤ x a), mu n x * (((n : ℝ) + 1 - x a) * v (dn x a) * u x) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have h2 : ∑ y ∈ bx n q, mu n y * (v y * (((y a : ℝ) + 1) * u (ad y a)))
      = ∑ y ∈ (bx n q).filter (fun y => y a < n), mu n y * (v y * (((y a : ℝ) + 1) * u (ad y a))) := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rfl
    · rw [hu (ad y a) (fun h' => h (by have := mem_bx.1 h' a; rw [ad_self] at this; omega))]; simp
  rw [h1, h2]
  refine sum_bij' (fun x _ => dn x a) (fun y _ => ad y a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_bx.2 fun b => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb; rw [dn_self]; have := mem_bx.1 h3 b; omega
      · rw [dn_ne _ hb]; exact mem_bx.1 h3 b
    · rw [dn_self]; have := mem_bx.1 h3 a; omega
  · intro y hy
    obtain ⟨h3, h4⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_bx.2 fun b => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb; rw [ad_self]; omega
      · rw [ad_ne _ hb]; exact mem_bx.1 h3 b
    · rw [ad_self]; omega
  · intro x hx; exact ad_dn (mem_filter.1 hx).2
  · intro y hy; exact dn_ad y a
  · intro x hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    have h5 : dn x a a < n := by rw [dn_self]; have := mem_bx.1 h3 a; omega
    have h6 := mu_ad h5
    rw [ad_dn h4] at h6
    have h7 : ((dn x a a : ℕ) : ℝ) = x a - 1 := by rw [dn_self]; push_cast [h4]; ring
    rw [ad_dn h4]
    have h8 : ((n : ℝ) + 1 - x a) = n - (dn x a a : ℕ) := by rw [h7]; ring
    rw [h8]
    calc _ = mu n x * ((n : ℝ) - (dn x a a : ℕ)) * (v (dn x a) * u x) := by ring
      _ = _ := by rw [h6]; ring

theorem ad_dn_comm (y : Fin q → ℕ) {a b : Fin q} (h : a ≠ b) : ad (dn y b) a = dn (ad y a) b := by
  funext c
  by_cases h1 : c = a
  · subst h1; rw [ad_self, dn_ne _ h, dn_ne _ h, ad_self]
  · rw [ad_ne _ h1]
    by_cases h2 : c = b
    · subst h2; rw [dn_self, dn_self, ad_ne _ h1]
    · rw [dn_ne _ h2, dn_ne _ h2, ad_ne _ h1]

theorem comm (n : ℕ) (v : (Fin q → ℕ) → ℝ) (y : Fin q → ℕ) :
    FF (EE n v) y = EE n (FF v) y + (q * n - 2 * ∑ a, (y a : ℝ)) * v y := by
  have h2 : (q * n - 2 * ∑ a, (y a : ℝ)) * v y
      = ∑ b, ∑ a, if a = b then ((n : ℝ) - 2 * y b) * v y else 0 := by
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [← sum_mul, sum_sub_distrib, ← mul_sum]; simp
  rw [h2]
  unfold FF EE
  simp only [mul_sum]
  have h1 : ∀ b, ((n : ℝ) + 1 - y b) * (if 1 ≤ y b then
      ∑ a, ((dn y b a : ℝ) + 1) * v (ad (dn y b) a) else 0)
      = ∑ a, ((n : ℝ) + 1 - y b) * (if 1 ≤ y b then ((dn y b a : ℝ) + 1) * v (ad (dn y b) a) else 0) := by
    intro b
    rw [← mul_sum]; congr 1
    split_ifs <;> simp
  simp only [h1]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ite_eq_left (by rw [ad_self]; omega), ad_self, dn_ad]
    by_cases h : 1 ≤ y a
    · rw [ite_eq_left h, ad_dn h, dn_self]; push_cast [h]; ring
    · rw [ite_eq_right h]
      have : y a = 0 := by omega
      rw [this]; push_cast; ring
  · rw [ite_eq_right hab, ad_ne _ (Ne.symm hab), ad_dn_comm _ hab, dn_ne _ hab]
    split_ifs <;> ring

/-- the raising operator is injective below the middle -/
theorem EE_inj {n : ℕ} {k : ℕ} (hk : 2 * k < q * n) (v : (Fin q → ℕ) → ℝ)
    (hv : ∀ w, v w ≠ 0 → w ∈ bx n q ∧ ∑ a, w a = k)
    (h : ∀ x ∈ bx n q, EE n v x = 0) : ∀ w, v w = 0 := by
  have hv' : ∀ w, w ∉ bx n q → v w = 0 := fun w hw => by
    by_contra h'; exact hw (hv w h').1
  have hE : ∀ x, x ∉ bx n q → EE n v x = 0 := by
    intro x hx
    rw [mem_bx] at hx; push Not at hx
    obtain ⟨c, hc⟩ := hx
    refine sum_eq_zero fun a _ => ?_
    by_cases hac : a = c
    · subst hac
      by_cases h1 : x a = n + 1
      · rw [h1]; push_cast; ring
      · have : v (dn x a) = 0 := hv' _ fun h' => by
          have := mem_bx.1 h' a; rw [dn_self] at this; omega
        rw [this]; simp
    · have : v (dn x a) = 0 := hv' _ fun h' => by
        have := mem_bx.1 h' c; rw [dn_ne _ (Ne.symm hac)] at this; omega
      rw [this]; simp
  have hF : ∀ w, w ∉ bx n q → FF v w = 0 := by
    intro w hw
    rw [mem_bx] at hw; push Not at hw
    obtain ⟨c, hc⟩ := hw
    refine sum_eq_zero fun a _ => ?_
    have : v (ad w a) = 0 := hv' _ fun h' => by
      have h1 := mem_bx.1 h' c
      have h2 : w c ≤ ad w a c := le_ad w a c
      omega
    rw [this]; simp
  have h1 := adj n v (EE n v) hE
  have h2 := adj n (FF v) v hv'
  have h3 : ∑ x ∈ bx n q, mu n x * (EE n v x * EE n v x) = 0 :=
    sum_eq_zero fun x hx => by rw [h x hx]; simp
  rw [h3] at h1
  have h4 : ∀ y ∈ bx n q, mu n y * (v y * FF (EE n v) y)
      = mu n y * (EE n (FF v) y * v y) + ((q : ℝ) * n - 2 * k) * (mu n y * v y ^ 2) := by
    intro y _
    rw [comm]
    by_cases hy : v y = 0
    · rw [hy]; ring
    · have h5 : ∑ a, (y a : ℝ) = k := by exact_mod_cast (hv y hy).2
      rw [h5]; ring
  rw [sum_congr rfl h4, sum_add_distrib, h2, ← mul_sum] at h1
  have h5 : 0 ≤ ∑ y ∈ bx n q, mu n y * (FF v y * FF v y) :=
    sum_nonneg fun y hy => mul_nonneg (mu_pos hy).le (mul_self_nonneg _)
  have h6 : ∀ y ∈ bx n q, 0 ≤ mu n y * v y ^ 2 := fun y hy => mul_nonneg (mu_pos hy).le (sq_nonneg _)
  have h7 : (0 : ℝ) < q * n - 2 * k := by
    have : ((2 * k : ℕ) : ℝ) < (q * n : ℕ) := by exact_mod_cast hk
    push_cast at this; linarith
  have h8 : ∑ y ∈ bx n q, mu n y * v y ^ 2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg h6)
    by_contra h'; push Not at h'
    have := mul_pos h7 h'
    linarith
  intro w
  by_cases hw : w ∈ bx n q
  · have := (sum_eq_zero_iff_of_nonneg h6).1 h8 w hw
    rcases mul_eq_zero.1 this with h9 | h9
    · exact absurd h9 (mu_pos hw).ne'
    · exact pow_eq_zero_iff (by norm_num) |>.1 h9
  · exact hv' w hw

theorem dn_eq_comp (w : Fin q → ℕ) (σ : Equiv.Perm (Fin q)) (a : Fin q) :
    dn (w ∘ σ) a = dn w (σ a) ∘ σ := by
  funext b
  by_cases h : b = a
  · subst h; simp [dn_self]
  · rw [dn_ne _ h, Function.comp, Function.comp, dn_ne _ (fun h' => h (σ.injective h'))]

theorem EE_symm (n : ℕ) (v : (Fin q → ℕ) → ℝ) (hv : ∀ w (σ : Equiv.Perm (Fin q)), v (w ∘ σ) = v w)
    (x : Fin q → ℕ) (σ : Equiv.Perm (Fin q)) : EE n v (x ∘ σ) = EE n v x := by
  unfold EE
  rw [← Equiv.sum_comp σ (fun a => ((n : ℝ) + 1 - x a) * (if 1 ≤ x a then v (dn x a) else 0))]
  refine sum_congr rfl fun a _ => ?_
  rw [dn_eq_comp, hv]; rfl

/-- Below the middle no set has a smaller upper shadow. -/
theorem peck {n k : ℕ} (hk : 2 * k < q * n) {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt n q k) :
    #A ≤ #(upS n q k A) := by
  classical
  let ext : (A → ℝ) → (Fin q → ℕ) → ℝ := fun c w => if h : so w ∈ A then c ⟨so w, h⟩ else 0
  have hsym : ∀ c w (σ : Equiv.Perm (Fin q)), ext c (w ∘ σ) = ext c w := by
    intro c w σ; simp only [ext, so_comp]
  have hadd : ∀ c c' w, ext (c + c') w = ext c w + ext c' w := by
    intro c c' w; simp only [ext]; split_ifs <;> simp
  have hsm : ∀ (r : ℝ) c w, ext (r • c) w = r * ext c w := by
    intro r c w; simp only [ext]; split_ifs <;> simp
  let T : (A → ℝ) →ₗ[ℝ] (upS n q k A → ℝ) :=
    { toFun := fun c x => EE n (ext c) x.1
      map_add' := by
        intro c c'; funext x
        simp only [EE, Pi.add_apply, ← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · rw [hadd]; ring
        · ring
      map_smul' := by
        intro r c; funext x
        simp only [EE, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · rw [hsm]; ring
        · ring }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have key : ∀ w, ext c w = 0 := by
      refine EE_inj hk (ext c) ?_ ?_
      · intro w hw
        have h1 : so w ∈ A := by
          by_contra h'; exact hw (by simp only [ext, h', dite_false])
        obtain ⟨h2, h3, -⟩ := mem_srt.1 (hA h1)
        refine ⟨mem_bx.2 fun a => ?_, ?_⟩
        · have := h2 ((Tuple.sort w).symm a)
          simpa [so] using this
        · rw [sum_so] at h3; exact_mod_cast h3
      · intro x hx
        rw [show EE n (ext c) x = EE n (ext c) (so x) from
          (EE_symm n _ (hsym c) x (Tuple.sort x)).symm]
        by_cases h : so x ∈ upS n q k A
        · exact congrFun hc ⟨so x, h⟩
        · unfold EE
          refine sum_eq_zero fun a _ => ?_
          by_cases h1 : 1 ≤ so x a
          · rw [ite_eq_left h1]
            by_cases h2 : so (dn (so x) a) ∈ A
            · exfalso; apply h
              have h3 : so (dn (so x) a) ≤ so x := by
                have h4 : dn (so x) a ≤ so x := by
                  intro b
                  by_cases hb : b = a
                  · subst hb; rw [dn_self]; exact Nat.sub_le _ _
                  · rw [dn_ne _ hb]
                have := so_mono h4
                rwa [so_eq (so_monotone x)] at this
              refine mem_filter.2 ⟨mem_srt.2 ⟨fun b => ?_, ?_, so_monotone x⟩, _, h2, h3⟩
              · exact mem_bx.1 hx _
              · have h5 := (mem_srt.1 (hA h2)).2.1
                rw [sum_so] at h5
                have h6 := sum_ad (dn (so x) a) a
                rw [ad_dn h1] at h6
                rw [h6]; push_cast; push_cast at h5; rw [h5]
            · simp only [ext, h2, dite_false, mul_zero]
          · rw [ite_eq_right h1, mul_zero]
    funext y
    have h1 := key y.1
    have h2 : so y.1 = y.1 := so_eq (mem_srt.1 (hA y.2)).2.2
    have h3 : so y.1 ∈ A := by rw [h2]; exact y.2
    simp only [ext, h3, dite_true] at h1
    rw [show y = ⟨so y.1, h3⟩ from Subtype.ext h2.symm]; exact h1
  have := LinearMap.finrank_le_finrank_of_injective hT
  simpa using this

end StanleyLmn
