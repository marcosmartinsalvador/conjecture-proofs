import conjectures.hibbard_deletion_coin.Keep

/-! What is learned far from a walker changes its mean later place only a little. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

open Classical in
/-- The levels of `Y` with a place near `x`. -/
noncomputable def nearS (L : ℝ) (x : ℤ) (u : Fin n) (Y : Finset (Fin M)) : Finset (Fin M) :=
  Y.filter fun l => ∃ q : ℤ, slot n q = u ∧ lev n M q = l ∧ |(q : ℝ) - x| < L * M

open Classical in
lemma nearS_sub (L : ℝ) (x : ℤ) (u : Fin n) (Y : Finset (Fin M)) : nearS L x u Y ⊆ Y :=
  filter_subset _ _

lemma card_nearS {L : ℝ} (hL : 0 ≤ L) (x : ℤ) (u : Fin n) (Y : Finset (Fin M)) :
    ((nearS L x u Y).card : ℝ) ≤ 2 * (L * M / n) + 1 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn' : (0 : ℤ) < n := n_pos
  have hM := M_pos' (M := M)
  set a : ℝ := (x - L * M - (u : ℕ)) / n with ha
  set b : ℝ := (x + L * M - (u : ℕ)) / n with hb
  have hba : b - a = 2 * (L * M / n) := by rw [ha, hb]; ring
  have h1 : nearS L x u Y ⊆ (Icc ⌈a⌉ ⌊b⌋).image fun k : ℤ => lev n M (n * k + (u : ℕ)) := by
    intro l hl
    obtain ⟨-, q, q1, q2, q3⟩ := mem_filter.1 hl
    have h2 : ((u : ℕ) : ℤ) = q % n := by rw [← q1, slot_val]
    have h3 : (n : ℤ) * (q / n) + (u : ℕ) = q := by rw [h2]; exact Int.mul_ediv_add_emod q n
    have h4 : (n : ℝ) * ((q / n : ℤ) : ℝ) + (u : ℕ) = q := by exact_mod_cast h3
    refine mem_image.2 ⟨q / n, ?_, by rw [h3, q2]⟩
    rw [abs_lt] at q3
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    constructor
    · rw [ha, div_le_iff₀ hn0]; linarith
    · rw [hb, le_div_iff₀ hn0]; linarith
  have h2 : ((nearS L x u Y).card : ℝ) ≤ ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_image_le
  refine h2.trans ?_
  rw [Int.card_Icc]
  have h3 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((max (⌊b⌋ + 1 - ⌈a⌉) 0 : ℤ) : ℝ) := by
    rw [← Int.toNat_eq_max]; norm_cast
  rw [h3]
  push_cast
  refine max_le ?_ (by positivity)
  have h4 := Int.floor_le b
  have h5 := Int.le_ceil a
  linarith

lemma farS_sdiff (L : ℝ) (x : ℤ) (u : Fin n) (Y : Finset (Fin M)) :
    FarS L x u (Y \ nearS L x u Y) := by
  classical
  intro q q1 q2
  rw [mem_sdiff] at q2
  by_contra hc
  push Not at hc
  exact q2.2 (mem_filter.2 ⟨q2.1, q, q1, rfl, hc⟩)

lemma Nx_cav (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) :
    Nx o r A x = cav A fun c => (itr Q o r fun (_ : Fin n → Fin M) (s : Unit → Walker) =>
      ((s ()).loc : ℝ) / M) c (wk x) := rfl

end

/-- **What is learned far away changes the mean later place only a little.** -/
theorem osc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
      ∀ (L : ℝ), 1 ≤ L → ∀ (u : Fin n) (R Y : Finset (Fin M)) (x : ℤ), R.Nonempty →
      FarS L x u R → (M : ℝ) ≤ 2 * Y.card →
      ∀ (r : ℕ) (o : Way) (A : Fin n → Finset (Fin M)), (∀ i, i ≠ u → (A i).Nonempty) →
        A (slot n x) = {lev n M x} → slot n x ≠ u →
        |Nx o r (update A u R) x - Nx o r (update A u Y) x| ≤
          C * (1 / L + L / n) * Real.exp (θ * D {slot n x, u} A) := by
  obtain ⟨C1, hC1, H⟩ := infl h0 h1
  set C2 : ℝ := 8 * 10 ^ 6 * (1 + 1 / θ) with hC2
  have hC20 : 0 < C2 := by positivity
  refine ⟨C1 + 6 * C2, by positivity, ?_⟩
  intro n M _ _ hn hnM L hL u R Y x hR hfR hYc r o A hA hx hu
  have hM := M_pos' (M := M)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hnM' : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have hL0 : 0 < L := by linarith
  have hY0 : (0 : ℝ) < Y.card := by linarith
  have hY : Y.Nonempty := card_pos.1 (by exact_mod_cast hY0)
  set d := D {slot n x, u} A with hd
  have hd0 : 0 ≤ d := D_nonneg _ _
  set e := Real.exp (θ * d) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hnear : ∀ Y' : Finset (Fin M), Y'.Nonempty →
      |Nx o r (update A u R) x - Nx o r (update A u Y') x| ≤ C2 * e := by
    intro Y' hY'
    have b1 := abs_le.1 (Nx_near_u hn hnM o r hA hR hx hu)
    have b2 := abs_le.1 (Nx_near_u hn hnM o r hA hY' hx hu)
    have b3 := one_add_le_fx h0 hd0
    have b4 : 4000000 * (2 + d) ≤ C2 * e := by
      calc 4000000 * (2 + d) ≤ 8 * 10 ^ 6 * (1 + d) := by linarith
        _ ≤ 8 * 10 ^ 6 * ((1 + 1 / θ) * e) := by gcongr
        _ = _ := by rw [hC2]; ring
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hfar : ∀ Y' : Finset (Fin M), Y'.Nonempty → FarS L x u Y' →
      |Nx o r (update A u R) x - Nx o r (update A u Y') x| ≤ C1 / L * e := by
    intro Y' hY' hf
    have b1 := H n M hn hnM L hL0 u R Y' hR hY' x hfR hf r o x A hA hx hu
    have b2 := H n M hn hnM L hL0 u Y' R hY' hR x hf hfR r o x A hA hx hu
    rw [sub_self, zero_div, zero_pow two_ne_zero, zero_add] at b1 b2
    rw [abs_le]
    constructor <;> linarith
  set B := nearS L x u Y with hB
  have hBY : B ⊆ Y := nearS_sub _ _ _ _
  have hs := cav_split (A := update A u Y) (i := u) (by simpa using hY) (B := B)
    (by simpa using hBY) fun c => (itr Q o r fun (_ : Fin n → Fin M) (s : Unit → Walker) =>
      ((s ()).loc : ℝ) / M) c (wk x)
  simp only [update_self, update_idem, ← Nx_cav] at hs
  have hcard : ((Y \ B).card : ℝ) = Y.card - B.card := by
    rw [card_sdiff_of_subset hBY, Nat.cast_sub (card_le_card hBY)]
  have c1 : (B.card : ℝ) * |Nx o r (update A u R) x - Nx o r (update A u B) x| ≤
      B.card * (C2 * e) := by
    by_cases hB0 : B.Nonempty
    · exact mul_le_mul_of_nonneg_left (hnear B hB0) (by positivity)
    · rw [not_nonempty_iff_eq_empty.1 hB0]; simp
  have c2 : ((Y \ B).card : ℝ) * |Nx o r (update A u R) x - Nx o r (update A u (Y \ B)) x| ≤
      (Y \ B).card * (C1 / L * e) := by
    by_cases hB0 : (Y \ B).Nonempty
    · exact mul_le_mul_of_nonneg_left (hfar _ hB0 (farS_sdiff L x u Y)) (by positivity)
    · rw [not_nonempty_iff_eq_empty.1 hB0]; simp
  have c3 : (Y.card : ℝ) * (Nx o r (update A u R) x - Nx o r (update A u Y) x) =
      B.card * (Nx o r (update A u R) x - Nx o r (update A u B) x) +
        (Y \ B).card * (Nx o r (update A u R) x - Nx o r (update A u (Y \ B)) x) := by
    rw [mul_sub, hs, hcard]; ring
  have c4 : (Y.card : ℝ) * |Nx o r (update A u R) x - Nx o r (update A u Y) x| ≤
      B.card * (C2 * e) + (Y \ B).card * (C1 / L * e) := by
    have : (Y.card : ℝ) * |Nx o r (update A u R) x - Nx o r (update A u Y) x| =
        |(Y.card : ℝ) * (Nx o r (update A u R) x - Nx o r (update A u Y) x)| := by
      rw [abs_mul, abs_of_nonneg hY0.le]
    rw [this, c3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ B.card),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Y \ B).card)]
    exact add_le_add c1 c2
  have c5 := card_nearS (n := n) hL0.le x u Y
  have c6 : 2 * (L * M / n) + 1 ≤ 3 * (L * M / n) := by
    have : 1 ≤ L * M / n := by
      rw [le_div_iff₀ hn0]; nlinarith
    linarith
  have c7 : (B.card : ℝ) ≤ 6 * L / n * Y.card := by
    calc (B.card : ℝ) ≤ 3 * (L * M / n) := c5.trans c6
      _ = 3 * L / n * M := by ring
      _ ≤ 3 * L / n * (2 * Y.card) := by gcongr
      _ = _ := by ring
  have c8 : ((Y \ B).card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card sdiff_subset
  have c9 : (B.card : ℝ) * (C2 * e) + (Y \ B).card * (C1 / L * e) ≤
      Y.card * ((C1 + 6 * C2) * (1 / L + L / n) * e) := by
    calc (B.card : ℝ) * (C2 * e) + (Y \ B).card * (C1 / L * e) ≤
        6 * L / n * Y.card * (C2 * e) + Y.card * (C1 / L * e) := by gcongr
      _ = Y.card * ((C1 * (1 / L) + 6 * C2 * (L / n)) * e) := by ring
      _ ≤ _ := by
          have : 0 ≤ C1 * (L / n) + 6 * C2 * (1 / L) := by positivity
          gcongr
          linarith
  exact le_of_mul_le_mul_left (c4.trans c9) hY0

end Coin
