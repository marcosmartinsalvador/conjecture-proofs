import conjectures.hibbard_deletion_coin.Grow

/-! All errors together count little in a sum over ages. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- What the start of the three walkers costs. -/
noncomputable def In (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  zz M s ^ 3 * Real.exp (1 / 2 * DD A s)

lemma In_ge {θ : ℝ} (h1 : θ ≤ 1 / 2) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) :
    zz M s * Real.exp (θ * DD A s) ≤ In A s := by
  have hz := h.zz_ge
  have hD := DD_nonneg A s
  have h2 : zz M s ≤ zz M s ^ 3 := le_self_pow₀ hz (by norm_num)
  unfold In
  gcongr

lemma In_exp {θ : ℝ} (h1 : θ ≤ 1 / 2) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) :
    Real.exp (θ * DD A s) ≤ In A s := by
  refine le_trans ?_ (In_ge h1 h)
  have := h.zz_ge
  have := Real.exp_pos (θ * DD A s)
  nlinarith

lemma In_one {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : 1 ≤ In A s := by
  have := In_exp (θ := 0) (by norm_num) h
  simpa using this

lemma In_D {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : DD A s ≤ 2 * In A s := by
  have h1 := In_exp (θ := 1 / 2) le_rfl h
  have h2 := Real.add_one_le_exp (1 / 2 * DD A s)
  linarith

lemma In_zD {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) :
    zz M s * DD A s ≤ 2 * In A s := by
  have h1 := In_ge (θ := 1 / 2) le_rfl h
  have h2 := Real.add_one_le_exp (1 / 2 * DD A s)
  have hz := h.zz_ge
  have : zz M s * (1 / 2 * DD A s) ≤ zz M s * Real.exp (1 / 2 * DD A s) := by gcongr; linarith
  linarith

lemma In_z {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : zz M s ≤ In A s := by
  have := In_ge (θ := 0) (by norm_num) h
  simpa using this

/-- Sums over ages, for a constant start. -/
lemma SS_le_comb (hn : 2 ≤ n) (o : Way) (W : ℕ)
    {f g1 g2 g3 : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ} {c1 c2 c3 : ℝ}
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s)
    (h : ∀ t < W, ∀ A s, Tr A s → Al n s → f t A s ≤ c1 * g1 t A s + (c2 * g2 t A s + c3 * g3 t A s)) :
    SS o W f A s ≤ c1 * SS o W g1 A s + (c2 * SS o W g2 A s + c3 * SS o W g3 A s) := by
  refine (SS_mono hn o W h hs).trans (le_of_eq ?_)
  rw [SS_add o W (fun t A s => c1 * g1 t A s) (fun t A s => c2 * g2 t A s + c3 * g3 t A s),
    SS_add o W (fun t A s => c2 * g2 t A s), SS_mul, SS_mul, SS_mul]

end

/-- **Ages count little** against the distances. -/
theorem SS_one {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], N0 ≤ n →
    n ≤ M → ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ _ _ => 1) A s ≤ η * SS o W (fun _ _ s => zz M s) A s + C * (n * In A s) := by
  set R := 2 / η with hR
  have hR0 : 0 < R := by positivity
  have hKr := Kr_ge 3
  obtain ⟨d, hd⟩ := exists_nat_ge (8 * (2 * Kr 3))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C1, hC1, H1⟩ := near_sum (R := R) (d := d) hR0.le hd0
  refine ⟨2 * (3 * C1 + 1), by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  set q := Real.exp (-(1 / 8 * d)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqK : q * Kr 3 ≤ 1 / 2 := by
    have h2 := Real.add_one_le_exp (1 / 8 * (d : ℝ))
    have h3 : 2 * Kr 3 ≤ Real.exp (1 / 8 * d) := by linarith
    have h4 : q * Real.exp (1 / 8 * d) = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 := mul_le_mul_of_nonneg_left h3 hq0.le
    linarith
  have h1 := SS_le_comb hn2 o W (f := fun _ _ _ => 1) (g1 := fun _ A s => zz M s * Ne R d A s)
    (g2 := fun _ _ s => zz M s) (g3 := fun _ A s => Real.exp (1 / 8 * DD A s)) (c1 := 1) (c2 := 1 / R)
    (c3 := q) hs (fun t _ A s h _ => by
      have hz := h.zz_ge
      have hD := DD_nonneg A s
      have e0 := Real.exp_pos (1 / 8 * DD A s)
      by_cases h2 : DD A s ≤ d
      · by_cases h3 : ((s 1).loc : ℝ) - (s 0).loc ≤ R * M ∨ ((s 2).loc : ℝ) - (s 1).loc ≤ R * M
        · have : Ne R d A s = 1 := by unfold Ne; rw [ite_eq_left ⟨h2, h3⟩]
          rw [this]
          have : 0 ≤ 1 / R * zz M s := by positivity
          have : 0 ≤ q * Real.exp (1 / 8 * DD A s) := by positivity
          linarith
        · push Not at h3
          have h4 : R ≤ zz M s := by
            unfold zz
            have : R ≤ (((s 2).loc : ℝ) - (s 0).loc) / M := by
              rw [le_div_iff₀ hM]
              have : 0 ≤ R * M := by positivity
              linarith [h3.1, h3.2]
            linarith
          have h5 : 1 ≤ 1 / R * zz M s := by rw [one_div_mul_eq_div, le_div_iff₀ hR0]; linarith
          have := Ne_nonneg R d A s
          have : 0 ≤ zz M s * Ne R d A s := by positivity
          have : 0 ≤ q * Real.exp (1 / 8 * DD A s) := by positivity
          linarith
      · push Not at h2
        have h5 : 1 ≤ q * Real.exp (1 / 8 * DD A s) := by
          rw [hq, ← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        have := Ne_nonneg R d A s
        have : 0 ≤ zz M s * Ne R d A s := by positivity
        have : 0 ≤ 1 / R * zz M s := by positivity
        linarith)
  have h2 := H1 n M hn hnM o W A s hs
  have h3 := SS_exp hn2 W o (θ := 1 / 8) (by norm_num) (by norm_num) hs
  have h4 := mul_le_mul_of_nonneg_left h3 hq0.le
  have h5 : 0 ≤ SS o W (fun _ _ _ => 1) A s := SS_nonneg hn2 o W (fun _ _ _ _ _ _ => zero_le_one) hs
  have h6 := mul_le_mul_of_nonneg_right hqK h5
  have h7 := In_exp (θ := 1 / 8) (by norm_num) hs
  have h8 := In_z hs
  have h9 := In_D hs
  have hq1 : q ≤ 1 := by rw [hq, Real.exp_le_one_iff]; linarith
  have a1 : C1 * n * (zz M s + DD A s) ≤ C1 * n * (3 * In A s) := by gcongr; linarith
  have a2 : q * (n * Real.exp (1 / 8 * DD A s)) ≤ 1 * (n * In A s) := by gcongr
  have a3 : 1 / R = η / 2 := by rw [hR]; field_simp
  rw [a3] at h1
  linarith

/-- The constants of this file. -/
theorem SS_zz_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 4) : ∃ C : ℝ, 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], 8 ≤ n →
    n ≤ M → ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ A s => zz M s * Real.exp (θ * DD A s)) A s ≤
        C * (SS o W (fun _ _ s => zz M s) A s + n * In A s) := by
  have hKr := Kr_ge 3
  have hK3 : 1 ≤ K3 3 1 := K3_ge (by norm_num)
  set c := 24 * (1 + 1 / θ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 + K3 3 1 + c * (1 + Kr 3), by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  have hn2 : 2 ≤ n := by omega
  have h2 := SS_zz_exp h0 h1 hn hnM W o hs
  have h3 := SS_exp hn2 W o (θ := 2 * θ) (by linarith) (by linarith) hs
  have h4 : SS o W (fun _ _ _ => 1) A s ≤ SS o W (fun _ _ s => zz M s) A s :=
    SS_mono hn2 o W (fun _ _ _ _ h _ => h.zz_ge) hs
  have h5 := In_ge (θ := θ) (by linarith) hs
  have h6 := In_exp (θ := 2 * θ) (by linarith) hs
  have h7 : 0 ≤ SS o W (fun _ _ _ => 1) A s := SS_nonneg hn2 o W (fun _ _ _ _ _ _ => zero_le_one) hs
  have hI := In_one hs
  set Z := SS o W (fun _ _ s => zz M s) A s
  have b1 : (n : ℝ) * (zz M s * Real.exp (θ * DD A s)) ≤ n * In A s := by gcongr
  have b2 : (n : ℝ) * Real.exp (2 * θ * DD A s) ≤ n * In A s := by gcongr
  have b3 : c * SS o W (fun _ A s => Real.exp (2 * θ * DD A s)) A s ≤ c * (n * In A s + Kr 3 * Z) := by
    gcongr
    refine h3.trans ?_
    gcongr
  have b4 : 0 ≤ (n : ℝ) * In A s := by positivity
  have b5 : 0 ≤ Z := h7.trans h4
  have e : (1 + K3 3 1 + c * (1 + Kr 3)) * (Z + n * In A s) = (n * In A s + K3 3 1 * Z + c * (n * In A s + Kr 3 * Z)) +
    (Z + K3 3 1 * (n * In A s) + c * Z + c * Kr 3 * (n * In A s)) := by ring
  rw [e]
  have : 0 ≤ Z + K3 3 1 * (n * In A s) + c * Z + c * Kr 3 * (n * In A s) := by positivity
  linarith

end Coin
