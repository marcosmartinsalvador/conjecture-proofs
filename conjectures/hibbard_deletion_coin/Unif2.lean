import conjectures.hibbard_deletion_coin.Unif

/-! The variance of the later place of a walker hardly depends on the start: the proof. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

lemma ok_full (x : ℤ) : Ok (full (n := n) (M := M) x) (wk x) :=
  ok_wk.2 ⟨full_ne x, by simp [full]⟩

lemma DD_full (x : ℤ) : DD (full (n := n) (M := M) x) (wk x) = 0 := by
  have hM := M_pos' (M := M)
  rw [DD_wk]
  unfold D
  refine sum_eq_zero fun i hi => ?_
  rw [mem_compl, mem_singleton] at hi
  unfold cj full
  rw [update_of_ne hi]; simp [hM.ne']

lemma T_nonneg (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (o : Way)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (hB : ∀ A s, Ok A s → 0 ≤ B A s) : 0 ≤ T o B A s := by
  have := T_mono (B := fun _ _ => (0 : ℝ)) hn o h hB
  rwa [T_const] at this

lemma Sx_cav (q : ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) :
    Sx q o r A x = cav A fun c => (itr Q o r fun (_ : Fin n → Fin M) (s : Unit → Walker) =>
      (((s ()).loc : ℝ) / M - q) ^ 2) c (wk x) := rfl

lemma Nx_wk (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {x : ℤ}
    (h : Ok A (wk x)) : |Nx o r A x - x / M| ≤ 2000000 * (1 + DD A (wk x)) := by
  have h1 := Nx_near hn hnM o r h ()
  have : Kn Unit = 2000000 := by unfold Kn; simp; norm_num
  rw [this] at h1
  exact h1

end

set_option maxHeartbeats 1000000 in
/-- The variance after `r` updates is the same from all states, up to what is known. -/
theorem Vx_pair {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ K l : ℝ, 0 < K ∧ 0 < l ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
      ∀ (r : ℕ) (o : Way) (A A' : Fin n → Finset (Fin M)) (x x' : ℤ), Ok A (wk x) → Ok A' (wk x') →
      Vx o r A x - Vx o r A' x' ≤ K * gm (DD A (wk x) + DD A' (wk x')) +
        l * (Real.exp (θ * DD A (wk x)) + Real.exp (θ * DD A' (wk x'))) := by
  obtain ⟨c, hc, hdN⟩ := dN_sm Unit (θ := θ / 4) (by linarith) (by linarith)
  set l := c * (2 * c) * Ks (θ / 2) Unit with hl
  have hl0 : 0 < l := by have := Ks_pos (ι := Unit) (θ := θ / 2) (by linarith); positivity
  set κ := Kr (Fintype.card Unit) with hκ
  have hκ1 : 1 ≤ κ := Kr_ge _
  set K := 10 * l * κ + 10 * l + 10 ^ 18 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, l, hK0, hl0, ?_⟩
  intro n M _ _ hn hnM r
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : 2 ≤ n := by omega
  induction r with
  | zero =>
    intro o A A' x x' h h'
    have e : ∀ (A : Fin n → Finset (Fin M)) (x : ℤ), Ok A (wk x) → Vx o 0 A x = 0 := by
      intro A x h
      unfold Vx Sx Nx
      rw [Fx_zero _ _ h.ne, Fx_zero _ _ h.ne, sub_self]; norm_num
    rw [e A x h, e A' x' h']
    have := gm_low (add_nonneg (DD_nonneg A (wk x)) (DD_nonneg A' (wk x')))
    have h2 : 0 < gm (DD A (wk x) + DD A' (wk x')) := by linarith
    have := Real.exp_pos (θ * DD A (wk x))
    have := Real.exp_pos (θ * DD A' (wk x'))
    have : 0 < K * gm (DD A (wk x) + DD A' (wk x')) := by positivity
    simp only [sub_self]
    positivity
  | succ r ih =>
    intro o
    -- one update
    set V : (Fin n → Finset (Fin M)) → (Unit → Walker) → ℝ := fun A s => Vx o.sw r A (s ()).loc
      with hV
    have hq : ∀ (A : Fin n → Finset (Fin M)) (x : ℤ), Ok A (wk x) →
        T o V A (wk x) ≤ Vx o (r + 1) A x ∧
          Vx o (r + 1) A x ≤ T o V A (wk x) + l * Real.exp (θ * DD A (wk x)) / n := by
      intro A x h
      have h2 := T_step_sq hn2 o r h ()
      have h3 : 0 ≤ T o (fun A' s' => (Nx o.sw r A' (s' ()).loc - Nx o (r + 1) A (wk x ()).loc) ^ 2)
          A (wk x) := T_nonneg hn2 o h fun _ _ _ => sq_nonneg _
      have h4 := hdN n M hn (by simp; omega) hnM o r A (wk x) h ()
      have h5 := (h4.mul hc.le (h4.bd hc.le)).T_le hn2 h (by linarith) (by linarith) (by positivity)
      have e1 : (2 * (θ / 4 + θ / 4)) = θ := by ring
      have e2 : θ / 4 + θ / 4 = θ / 2 := by ring
      rw [e1, e2, ← hl] at h5
      simp only [← pow_two] at h5
      have h6 := (abs_le.1 h5).2
      change _ = Vx o (r + 1) A x - T o V A (wk x) at h2
      rw [h2] at h3 h6
      constructor <;> linarith
    -- the step for any slope
    have hstep : ∀ (A A' : Fin n → Finset (Fin M)) (x x' : ℤ), Ok A (wk x) → Ok A' (wk x') →
        ∀ γ : ℝ, (∀ c, 0 ≤ c → c ≤ DD A (wk x) + DD A' (wk x') →
          K * gm (DD A (wk x) + DD A' (wk x') - c) ≤ K * gm (DD A (wk x) + DD A' (wk x')) - c * γ) →
        Vx o (r + 1) A x - Vx o (r + 1) A' x' ≤ K * gm (DD A (wk x) + DD A' (wk x')) +
          l * (Real.exp (θ * DD A (wk x)) + Real.exp (θ * DD A' (wk x'))) +
          (K * gm (DD A (wk x) + DD A' (wk x') + 2) - K * gm (DD A (wk x) + DD A' (wk x')) -
            (DD A (wk x) + DD A' (wk x')) * γ + 2 * l * κ) / n := by
      intro A A' x x' h h' γ hγ
      have hD := DD_nonneg A (wk x)
      have hD' := DD_nonneg A' (wk x')
      obtain ⟨-, a1⟩ := hq A x h
      obtain ⟨a2, -⟩ := hq A' x' h'
      set t := DD A (wk x) + DD A' (wk x') with ht
      set m := t + 2 + 1 / 100000 with hm
      have hm0 : 0 < m := by linarith
      have h2 := pair_step (H := fun t => K * gm t)
        (F1 := fun A s => V A s + (-l) * Real.exp (θ * DD A s))
        (F2 := fun A s => V A s + l * Real.exp (θ * DD A s)) hn2 o
        (fun A s A' s' h h' => by
          have h3 := ih o.sw A A' (s ()).loc (s' ()).loc (ok_wk.2 ⟨h.ne, h.occ ()⟩)
            (ok_wk.2 ⟨h'.ne, h'.occ ()⟩)
          have e : ∀ (A : Fin n → Finset (Fin M)) (s : Unit → Walker),
              DD A (wk (s ()).loc) = DD A s := by
            intro A s; unfold DD; rw [slots_unit, slots_unit]; rfl
          rw [e, e] at h3
          simp only [hV]
          linarith)
        (α := K * (200000 - 2 / m + 1 / 100000 / m ^ 2)) (β := K * (1 / 16 + 1 / m ^ 2))
        (by positivity) (fun t ht => by
          have := mul_le_mul_of_nonneg_left (gm_tangent ht hm0) hK0.le
          linarith) h h' (γ := γ) hγ
      rw [T_add, T_add, T_mul, T_mul] at h2
      have h3 := T_exp hn2 o h0.le h1 h
      have h4 := T_exp hn2 o h0.le h1 h'
      rw [← hκ] at h3 h4
      have h5 := mul_le_mul_of_nonneg_left h3 hl0.le
      have h6 := mul_le_mul_of_nonneg_left h4 hl0.le
      have e3 : K * (200000 - 2 / m + 1 / 100000 / m ^ 2) + K * (1 / 16 + 1 / m ^ 2) * (t + 2) =
          K * gm (t + 2) := by rw [← gm_at (t + 2) (by linarith)]; ring
      rw [← ht, e3] at h2
      have e4 : ((n - 1) * (K * gm t) - t * γ + K * gm (t + 2)) / n =
          K * gm t + (K * gm (t + 2) - K * gm t - t * γ) / n := by field_simp; ring
      rw [e4] at h2
      have h7 := Real.exp_pos (θ * DD A' (wk x'))
      have h8 : 0 ≤ l * Real.exp (θ * DD A' (wk x')) / n := by positivity
      have e5 : (K * gm (t + 2) - K * gm t - t * γ + 2 * l * κ) / n =
          (K * gm (t + 2) - K * gm t - t * γ) / n + 2 * (l * κ / n) := by ring
      have e6 : ∀ y : ℝ, l * (y + (κ - y) / n) = l * y + l * κ / n - l * y / n := by
        intro y; ring
      rw [e6] at h5 h6
      rw [e5]
      linarith
    -- a crude bound
    have hcrude : ∀ (A A' : Fin n → Finset (Fin M)) (x x' : ℤ), Ok A (wk x) → Ok A' (wk x') →
        DD A (wk x) + DD A' (wk x') ≤ 2 → Vx o (r + 1) A x - Vx o (r + 1) A' x' ≤ 200010 * K := by
      intro A A' x x' h h' h2
      have hD := DD_nonneg A (wk x)
      have hD' := DD_nonneg A' (wk x')
      have h3 := hstep A A' x x' h h' 0 (fun c hc hct => by
        have := mul_le_mul_of_nonneg_left (gm_mono (t := DD A (wk x) + DD A' (wk x') - c)
          (u := DD A (wk x) + DD A' (wk x')) (by linarith) (by linarith)) hK0.le
        linarith)
      set t := DD A (wk x) + DD A' (wk x') with ht
      have h4 := gm_le (t := t + 2) (by linarith)
      have h5 := gm_mono (t := t) (u := t + 2) (by linarith) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h4 hK0.le
      have h7 := mul_le_mul_of_nonneg_left h5 hK0.le
      have h8 : 0 ≤ K * gm (t + 2) - K * gm t - t * 0 + 2 * l * κ := by
        have : 0 ≤ 2 * l * κ := by positivity
        linarith
      have h9 : (K * gm (t + 2) - K * gm t - t * 0 + 2 * l * κ) / n ≤
          K * gm (t + 2) - K * gm t - t * 0 + 2 * l * κ := div_le_self h8 hn1
      have h10 : ∀ d, d ≤ 2 → Real.exp (θ * d) ≤ 3 := by
        intro d hd
        refine (Real.exp_le_exp.2 (?_ : θ * d ≤ 1)).trans ?_
        · by_cases hd0 : 0 ≤ d
          · nlinarith
          · push Not at hd0; nlinarith
        · have := Real.exp_one_lt_d9; linarith
      have h11 := h10 _ (by linarith : DD A (wk x) ≤ 2)
      have h12 := h10 _ (by linarith : DD A' (wk x') ≤ 2)
      have h13 := mul_le_mul_of_nonneg_left (add_le_add h11 h12) hl0.le
      have h14 : 2 * l * κ + l * (3 + 3) ≤ K := by rw [hK]; nlinarith
      have h15 : K * (200000 + (t + 2) / 16) ≤ K * 200001 :=
        mul_le_mul_of_nonneg_left (by linarith) hK0.le
      linarith
    -- little is known
    have hsmall : ∀ (A : Fin n → Finset (Fin M)) (x : ℤ), Ok A (wk x) → DD A (wk x) ≤ 1 / 32 →
        |Vx o (r + 1) A x - Vx o (r + 1) (full (n := n) (M := M) x) x| ≤ 13000 * K := by
      intro A x h hD1
      set q := Nx o (r + 1) (full (n := n) (M := M) x) x with hqd
      set P := Vx o (r + 1) (full (n := n) (M := M) x) x with hP
      have hN : ∀ A : Fin n → Finset (Fin M), Ok A (wk x) → DD A (wk x) ≤ 2 →
          0 ≤ (Nx o (r + 1) A x - q) ^ 2 ∧ (Nx o (r + 1) A x - q) ^ 2 ≤ K := by
        intro A h hD
        have a1 := Nx_wk hn hnM o (r + 1) h
        have a2 := Nx_wk hn hnM o (r + 1) (ok_full (n := n) (M := M) x)
        rw [DD_full, ← hqd] at a2
        refine ⟨sq_nonneg _, ?_⟩
        rw [abs_le] at a1 a2
        have a3 : |Nx o (r + 1) A x - q| ≤ 10 ^ 9 := by
          rw [abs_le]; constructor <;> linarith
        have a4 : (Nx o (r + 1) A x - q) ^ 2 ≤ (10 ^ 9) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
        have a5 : (10 : ℝ) ^ 18 ≤ K := by rw [hK]; have : 0 ≤ 10 * l * κ + 10 * l := by positivity
                                          linarith
        linarith
      set G : (Fin n → Fin M) → ℝ := fun c =>
        (itr Q o (r + 1) fun (_ : Fin n → Fin M) (s : Unit → Walker) =>
          (((s ()).loc : ℝ) / M - q) ^ 2) c (wk x) - P with hG
      have hcav : ∀ A : Fin n → Finset (Fin M), (∀ i, (A i).Nonempty) →
          cav A G = Vx o (r + 1) A x + (Nx o (r + 1) A x - q) ^ 2 - P := by
        intro A hA
        rw [hG, cav_sub, cav_const hA, ← Sx_cav, Sx_eq q o (r + 1) hA]
      have h2 := fill (G := G) (x := x) (δ := 0) (by
          rw [hcav _ (full_ne x), ← hqd, ← hP]; simp) (β := 200011 * K) (fun A hA hx hD => by
        have hA' := ok_wk.2 ⟨hA, hx⟩
        rw [← DD_wk] at hD
        rw [hcav A hA]
        obtain ⟨b1, b2⟩ := hN A hA' hD
        have b3 := hcrude A _ x x hA' (ok_full x) (by rw [DD_full]; linarith)
        have b4 := hcrude _ A x x (ok_full x) hA' (by rw [DD_full]; linarith)
        rw [abs_le]; constructor <;> linarith) _ A h.ne (h.occ ())
          (by change D {slot n x} A ≤ 1; rw [← DD_wk]; linarith) le_rfl
      rw [hcav A h.ne] at h2
      change |_| ≤ 0 + 2 * (200011 * K) * D {slot n x} A at h2
      rw [← DD_wk] at h2
      obtain ⟨b1, b2⟩ := hN A h (by linarith)
      have h3 : 2 * (200011 * K) * DD A (wk x) ≤ 2 * (200011 * K) * (1 / 32) :=
        mul_le_mul_of_nonneg_left hD1 (by positivity)
      rw [abs_le] at h2 ⊢
      constructor <;> linarith
    intro A A' x x' h h'
    have hD := DD_nonneg A (wk x)
    have hD' := DD_nonneg A' (wk x')
    by_cases ht : 1 / 32 ≤ DD A (wk x) + DD A' (wk x')
    · set t := DD A (wk x) + DD A' (wk x') with htd
      refine (hstep A A' x x' h h' (K * (1 / 16 + 1 / (t + 1 / 100000) ^ 2)) (fun c hc hct => by
        have := mul_le_mul_of_nonneg_left (gm_sub hct (by linarith)) hK0.le
        rw [← htd]
        linarith)).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (gm_key ht) hK0.le
      have h3 : 2 * l * κ ≤ K / 5 := by
        rw [hK]; have : 0 ≤ 10 * l + (10 : ℝ) ^ 18 := by positivity
        linarith
      have h4 : (K * gm (t + 2) - K * gm t - t * (K * (1 / 16 + 1 / (t + 1 / 100000) ^ 2)) +
          2 * l * κ) / n ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ hn0.le
        linarith
      linarith
    · push Not at ht
      have h2 := (abs_le.1 (hsmall A x h (by linarith))).2
      have h3 := (abs_le.1 (hsmall A' x' h' (by linarith))).1
      rw [Vx_full] at h2 h3
      have h4 := mul_le_mul_of_nonneg_left (gm_low (add_nonneg hD hD')) hK0.le
      have h5 : 0 ≤ l * (Real.exp (θ * DD A (wk x)) + Real.exp (θ * DD A' (wk x'))) := by positivity
      clear ih hstep hcrude hsmall hq hdN
      generalize gm (DD A (wk x) + DD A' (wk x')) = g at *
      generalize l * (Real.exp (θ * DD A (wk x)) + Real.exp (θ * DD A' (wk x'))) = g' at *
      generalize Vx o (r + 1) A x = v at *
      generalize Vx o (r + 1) A' x' = v' at *
      generalize Pv n M o (r + 1) = p at *
      clear_value K
      have h6 : v - v' ≤ 26000 * K := by linarith
      have h7 : 26000 * K ≤ K * g := by linarith
      linarith

/-- **The variance of the later place hardly depends on the state.** -/
theorem Vx_univ (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
      ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → ∀ i,
      |Vx o r A (s i).loc - Pv n M o r| ≤ C * Real.exp (θ * DD A s) := by
  obtain ⟨K, l, hK, hl, H⟩ := Vx_pair h0 h1
  set e0 := Real.exp (θ * Fintype.card ι) with he0
  refine ⟨(K * (200000 + 1 / θ) + 2 * l) * e0, by positivity, ?_⟩
  intro n M _ _ hn hnM o r A s h i
  have h2 : Ok A (wk (s i).loc) := ok_wk.2 ⟨h.ne, h.occ i⟩
  have h3 := H n M hn hnM r o A _ _ (s i).loc h2 (ok_full (s i).loc)
  have h4 := H n M hn hnM r o _ A (s i).loc _ (ok_full (s i).loc) h2
  rw [DD_full, Vx_full] at h3 h4
  set d := DD A (wk (s i).loc) with hd
  have hd0 : 0 ≤ d := DD_nonneg _ _
  have h5 : d ≤ DD A s + Fintype.card ι := by
    rw [hd]
    unfold DD
    refine (D_le_add (slots n s) _ A).trans ?_
    have := card_slots_le (n := n) s
    have h3 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have h6 : Real.exp (θ * d) ≤ e0 * Real.exp (θ * DD A s) := by
    rw [he0, ← Real.exp_add]
    have := mul_le_mul_of_nonneg_left h5 h0.le
    gcongr; linarith
  have h7 : 1 ≤ Real.exp (θ * d) := Real.one_le_exp (by positivity)
  have h8 : d ≤ 1 / θ * Real.exp (θ * d) := by
    have := Real.add_one_le_exp (θ * d)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h0]; linarith
  have h9 := gm_le hd0
  have h10 : K * gm d ≤ K * (200000 + 1 / θ) * Real.exp (θ * d) := by
    have : gm d ≤ (200000 + 1 / θ) * Real.exp (θ * d) := by
      have h11 : 0 < 1 / θ * Real.exp (θ * d) := by positivity
      linarith
    calc K * gm d ≤ K * ((200000 + 1 / θ) * Real.exp (θ * d)) := by gcongr
      _ = _ := by ring
  have h12 : (K * (200000 + 1 / θ) + 2 * l) * Real.exp (θ * d) ≤
      (K * (200000 + 1 / θ) + 2 * l) * (e0 * Real.exp (θ * DD A s)) := by gcongr
  simp only [mul_zero, Real.exp_zero, add_zero, zero_add] at h3 h4
  have h13 : l * 1 ≤ l * Real.exp (θ * d) := by gcongr
  rw [abs_le]
  constructor <;> linarith

end Coin
