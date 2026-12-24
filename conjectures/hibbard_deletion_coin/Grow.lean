import conjectures.hibbard_deletion_coin.Main1

/-! The variance of the later place of a walker grows without bound, and almost additively. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

lemma T_iter_place (hn : 2 ≤ n) (f : ℤ → ℝ) (o : Way) (t : ℕ) {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (i : ι) :
    (itr T o t fun _ s => f (s i).loc) A s = Fx f o t A (s i).loc := by
  rw [T_iter_eq_E hn o t (fun s => f (s i).loc) A s h]
  exact E_place' f o t A s i

lemma T_iter_Fx (hn : 2 ≤ n) (f : ℤ → ℝ) (t : ℕ) : ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker), Ok A s → ∀ i,
    (itr T o t fun A s => Fx f (o.at t) r A (s i).loc) A s = Fx f o (r + t) A (s i).loc := by
  induction t with
  | zero => intro o r A s _ i; rfl
  | succ t ih =>
    intro o r A s h i
    rw [itr_succ, ← add_assoc, ← T_Fx hn f o (r + t) h i]
    exact le_antisymm (T_mono hn o h fun A s h => (ih o.sw r A s h i).le)
      (T_mono hn o h fun A s h => (ih o.sw r A s h i).ge)

lemma Pv_at (o : Way) (t r : ℕ) : Pv n M (o.at t) r = Pv n M o r := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Way.at_succ', Pv_sw, ih]

omit [NeZero n] [NeZero M] in
lemma wf_wk (x : ℤ) : Wf (wk x) := fun _ _ => rfl

end

set_option maxHeartbeats 1000000 in
/-- **The variance is almost additive.** -/
theorem Pv_add {τ : ℝ} (hτ : 0 < τ) : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n →
    n ≤ M → ∀ (o : Way) (r J : ℕ),
      |Pv n M o (r + J) - Pv n M o r - Pv n M o J| ≤ τ * Pv n M o J + C := by
  obtain ⟨C2, hC2, H2⟩ := Vx_univ Unit (θ := 1 / 4) (by norm_num) (by norm_num)
  have hKr := Kr_ge (Fintype.card Unit)
  set K := Kr (Fintype.card Unit) with hK
  have hKn := Kn_ge (ι := Unit)
  set k := Kn Unit with hk
  -- the square of the error of the mean
  set C3 := (3 * k) ^ 2 * (1 + 2 / (1 / 4)) ^ 2 with hC3
  have hC30 : 0 < C3 := by positivity
  refine ⟨(C2 + (1 + 1 / τ) * C3) * (1 + K), by positivity, ?_⟩
  intro n M _ _ hn hnM o r J
  have hn2 : 2 ≤ n := by omega
  have hok := ok_full (n := n) (M := M) 0
  have hD : DD (full (n := n) (M := M) 0) (wk 0) = 0 := DD_full 0
  set A := full (n := n) (M := M) 0
  set q := Nx o (r + J) A (wk 0 ()).loc with hq
  set p := Nx o J A (wk 0 ()).loc with hp
  have hq1 : |q| ≤ k := by
    have := Nx_near hn hnM o (r + J) hok ()
    rw [hD] at this
    simpa [wk, hq] using this
  have hp1 : |p| ≤ k := by
    have := Nx_near hn hnM o J hok ()
    rw [hD] at this
    simpa [wk, hp] using this
  have h1 : Pv n M o (r + J) = Fx (fun y : ℤ => ((y : ℝ) / M - q) ^ 2) o (r + J) A (wk 0 ()).loc := by
    rw [← Vx_full o (r + J) 0]; rfl
  have h2 : Pv n M o J = (itr T o J fun _ s => (((s ()).loc : ℝ) / M - p) ^ 2) A (wk 0) := by
    rw [T_iter_place hn2 (fun y : ℤ => ((y : ℝ) / M - p) ^ 2) o J hok (), ← Vx_full o J 0]; rfl
  rw [← T_iter_Fx hn2 _ J o r A (wk 0) hok ()] at h1
  -- after `J` updates
  have key : ∀ (A' : Fin n → Finset (Fin M)) (s' : Unit → Walker), Ok A' s' → Wf s' →
      |Fx (fun y : ℤ => ((y : ℝ) / M - q) ^ 2) (o.at J) r A' (s' ()).loc - Pv n M o r -
        (((s' ()).loc : ℝ) / M - p) ^ 2| ≤ τ * (((s' ()).loc : ℝ) / M - p) ^ 2 +
        (C2 + (1 + 1 / τ) * C3) * Real.exp (1 / 2 * DD A' s') := by
    intro A' s' h' _
    have hD' := DD_nonneg A' s'
    have e1 : Fx (fun y : ℤ => ((y : ℝ) / M - q) ^ 2) (o.at J) r A' (s' ()).loc =
      Vx (o.at J) r A' (s' ()).loc + (Nx (o.at J) r A' (s' ()).loc - q) ^ 2 := Sx_eq q (o.at J) r h'.ne _
    have a1 := H2 n M hn hnM (o.at J) r A' s' h' ()
    rw [Pv_at] at a1
    have a2 := Nx_near hn hnM (o.at J) r h' ()
    rw [e1]
    set u := ((s' ()).loc : ℝ) / M - p with hu
    set b := Nx (o.at J) r A' (s' ()).loc - q - u with hb
    have hb1 : |b| ≤ 3 * k * (1 + DD A' s') := by
      have e : b = (Nx (o.at J) r A' (s' ()).loc - (s' ()).loc / M) + p - q := by rw [hb, hu]; ring
      rw [e]
      have b1 := abs_sub ((Nx (o.at J) r A' (s' ()).loc - (s' ()).loc / M) + p) q
      have b2 := abs_add_le (Nx (o.at J) r A' (s' ()).loc - (s' ()).loc / M) p
      have b3 : 0 ≤ k * DD A' s' := by positivity
      linarith
    have hb2 : b ^ 2 ≤ C3 * Real.exp (1 / 4 * DD A' s') := by
      rw [← sq_abs]
      have c1 : |b| ^ 2 ≤ (3 * k * (1 + DD A' s')) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have c2 := pow_le_fx (θ := 1 / 4) (by norm_num) hD' 1
      norm_num at c2
      calc _ ≤ _ := c1
        _ = (3 * k) ^ 2 * (1 + DD A' s') ^ 2 := by ring
        _ ≤ (3 * k) ^ 2 * (81 * Real.exp (1 / 4 * DD A' s')) := by gcongr
        _ = _ := by rw [hC3]; norm_num; ring
    have e2 : Nx (o.at J) r A' (s' ()).loc - q = u + b := by rw [hb]; ring
    rw [e2]
    have hE : Real.exp (1 / 4 * DD A' s') ≤ Real.exp (1 / 2 * DD A' s') := by gcongr; norm_num
    set v := Vx (o.at J) r A' (s' ()).loc
    have hmul : |2 * (u * b)| ≤ τ * u ^ 2 + 1 / τ * b ^ 2 := by
      have hs := Real.sq_sqrt hτ.le
      have hs0 := Real.sqrt_pos.2 hτ
      have e3 : ∀ x : ℝ, 0 ≤ (√τ * u + x * (b / √τ)) ^ 2 := fun x => sq_nonneg _
      have e4 : ∀ x : ℝ, x ^ 2 = 1 → (√τ * u + x * (b / √τ)) ^ 2 =
          τ * u ^ 2 + 1 / τ * b ^ 2 + x * (2 * (u * b)) := by
        intro x hx
        have : (√τ * u + x * (b / √τ)) ^ 2 = √τ ^ 2 * u ^ 2 + x ^ 2 * (b ^ 2 / √τ ^ 2) + x * (2 * (u * b)) := by
          field_simp
          ring
        rw [this, hs, hx]; ring
      rw [abs_le]
      constructor
      · have := e3 1; rw [e4 1 (by norm_num)] at this; linarith
      · have := e3 (-1); rw [e4 (-1) (by norm_num)] at this; linarith
    have e5 : v + (u + b) ^ 2 - Pv n M o r - u ^ 2 = (v - Pv n M o r) + 2 * (u * b) + b ^ 2 := by ring
    rw [e5]
    have d1 := abs_add_le (v - Pv n M o r + 2 * (u * b)) (b ^ 2)
    have d2 := abs_add_le (v - Pv n M o r) (2 * (u * b))
    rw [abs_of_nonneg (sq_nonneg b)] at d1
    have d3 : (1 + 1 / τ) * b ^ 2 ≤ (1 + 1 / τ) * (C3 * Real.exp (1 / 4 * DD A' s')) := by gcongr
    have d4 : (C2 + (1 + 1 / τ) * C3) * Real.exp (1 / 4 * DD A' s') ≤
        (C2 + (1 + 1 / τ) * C3) * Real.exp (1 / 2 * DD A' s') := by gcongr
    linarith
  -- the average
  have h3 : ∀ (c d : ℝ), (itr T o J fun A' s' => Pv n M o r + (c * (((s' ()).loc : ℝ) / M - p) ^ 2 +
      d * Real.exp (1 / 2 * DD A' s'))) A (wk 0) = Pv n M o r + (c * Pv n M o J +
      d * (itr T o J fun A' s' => Real.exp (1 / 2 * DD A' s')) A (wk 0)) := by
    intro c d
    rw [T_iter_add o J (fun _ _ => Pv n M o r) (fun A' (s' : Unit → Walker) =>
      c * (((s' ()).loc : ℝ) / M - p) ^ 2 + d * Real.exp (1 / 2 * DD A' s')), T_iter_const,
      T_iter_add o J (fun _ (s' : Unit → Walker) => c * (((s' ()).loc : ℝ) / M - p) ^ 2)
      (fun A' s' => d * Real.exp (1 / 2 * DD A' s')), T_iter_mul, T_iter_mul, h2]
  have h4 := T_iter_exp hn2 o (θ := 1 / 2) (by norm_num) le_rfl J hok (wf_wk 0)
  rw [hD, mul_zero, Real.exp_zero] at h4
  set c := C2 + (1 + 1 / τ) * C3 with hc
  have hc0 : 0 < c := by positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hc0.le
  have up := T_iter_mono hn2 o J
    (B := fun A s => Fx (fun y : ℤ => ((y : ℝ) / M - q) ^ 2) (o.at J) r A (s ()).loc) (B' := fun A' s' => Pv n M o r + ((1 + τ) * (((s' ()).loc : ℝ) / M - p) ^ 2 +
      c * Real.exp (1 / 2 * DD A' s'))) (fun A' s' h' w' => by
        have := (abs_le.1 (key A' s' h' w')).2; linarith) A (wk 0) hok (wf_wk 0)
  have lo := T_iter_mono hn2 o J (B := fun A' s' => Pv n M o r + ((1 - τ) * (((s' ()).loc : ℝ) / M - p) ^ 2 +
      (-c) * Real.exp (1 / 2 * DD A' s')))
    (B' := fun A s => Fx (fun y : ℤ => ((y : ℝ) / M - q) ^ 2) (o.at J) r A (s ()).loc) (fun A' s' h' w' => by
        have := (abs_le.1 (key A' s' h' w')).1; linarith) A (wk 0) hok (wf_wk 0)
  rw [h3, ← h1] at up lo
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **The variance grows without bound.** -/
theorem Pv_large (B : ℝ) : ∃ k n1 : ℕ, 0 < k ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M →
    ∀ o : Way, B ≤ Pv n M o (k * n) := by
  obtain ⟨C2, hC2, H2⟩ := Vx_univ (Fin 3) (θ := 1 / 4) (by norm_num) (by norm_num)
  have hKn := Kn_ge (ι := Fin 3)
  set k0 := Kn (Fin 3) with hk0
  set d := 2 * k0 + 1 with hd
  set g1 := d + 2 + 2 * k0 with hg1
  have hg10 : 0 < g1 := by positivity
  set B' := |B| + 1 with hB'
  have hB0 : 0 < B' := by positivity
  set E := 4 * B' + 4 * C2 + g1 ^ 2 with hE
  have hE0 : 0 < E := by positivity
  set l := 1 / (4 * E) with hl
  have hl0 : 0 < l := by positivity
  have hCm := Cm_pos
  obtain ⟨μ, hμ⟩ := exists_nat_ge (Cm * (d + 2 + 4) / l + 1)
  have hμ0 : (0 : ℝ) < μ := by have : 0 < Cm * (d + 2 + 4) / l := by positivity
                               linarith
  obtain ⟨n1, hn1⟩ := exists_nat_ge (1 / l)
  refine ⟨μ ^ 2, max (max N0 16) n1, by have : 0 < μ := by exact_mod_cast hμ0
                                        positivity, ?_⟩
  intro n M _ _ hn hnM o
  have hN : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := by omega
  have hnl : 1 / l ≤ n := hn1.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have hnMr : (n : ℝ) ≤ M := by exact_mod_cast hnM
  -- two walkers at the distance `d`
  set e := ⌈d * M / n⌉₊ with he
  set x1 : ℤ := n * e + 1 with hx1
  have hx1l : d * M ≤ x1 := by
    have h1 : d * M / n ≤ e := Nat.le_ceil _
    rw [div_le_iff₀ hn0] at h1
    rw [hx1]; push_cast; linarith
  have hx1u : (x1 : ℝ) ≤ (d + 2) * M := by
    have h1 : (e : ℝ) < d * M / n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (n : ℝ) * e ≤ n * (d * M / n + 1) := by gcongr
    have h3 : (n : ℝ) * (d * M / n + 1) = d * M + n := by field_simp
    rw [hx1]; push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
    linarith
  have hs01 : slot n x1 ≠ slot n 0 := by
    intro hh
    rw [slot_eq_iff] at hh
    have h2 : (n : ℤ) ∣ 1 := by
      have : x1 - 0 = n * e + 1 := by rw [hx1]; ring
      rw [this] at hh
      exact (Int.dvd_add_right (dvd_mul_right _ _)).1 hh
    have := Int.le_of_dvd one_pos h2
    omega
  set s : Fin 3 → Walker := ![⟨0, 0, true⟩, ⟨x1, x1, true⟩, ⟨x1, x1, true⟩] with hs
  set A : Fin n → Finset (Fin M) := update (full 0) (slot n x1) {lev n M x1} with hA
  have hok : Ok A s := by
    refine ⟨fun i => ?_, fun a => ?_⟩
    · by_cases hi : i = slot n x1
      · subst hi; rw [hA, update_self]; exact singleton_nonempty _
      · rw [hA, update_of_ne hi]; exact full_ne 0 i
    · have a0 : A (slot n 0) = {lev n M 0} := by rw [hA, update_of_ne hs01.symm]; simp [full]
      have a1 : A (slot n x1) = {lev n M x1} := by rw [hA, update_self]
      fin_cases a
      · exact a0
      · exact a1
      · exact a1
  have hx10 : (0 : ℤ) ≤ x1 := by rw [hx1]; positivity
  have htr : Tr A s := ⟨hok, by intro a _; fin_cases a <;> rfl, hx10, le_rfl⟩
  have hD : DD A s = 0 := by
    unfold DD D
    refine sum_eq_zero fun j hj => ?_
    rw [mem_compl, mem_slots] at hj
    have j1 : j ≠ slot n x1 := fun hh => hj ⟨1, hh.symm⟩
    have j0 : j ≠ slot n 0 := fun hh => hj ⟨0, hh.symm⟩
    have : A j = univ := by rw [hA, update_of_ne j1]; simp [full, j0]
    unfold cj
    rw [this, card_univ, Fintype.card_fin, div_self hM.ne', sub_self]
  set m := μ ^ 2 * n with hm
  -- they meet
  have h1 := meet_pair hN hnM o m hok 0 1 hx10
  rw [hD, add_zero] at h1
  have h2 : (itr T o m fun _ s => if slot n (s 0).loc = slot n (s 1).loc then (0 : ℝ) else 1) A s ≤ l := by
    refine h1.trans ?_
    have h3 : (((s 1).loc : ℝ) - (s 0).loc) / M ≤ d + 2 := by
      rw [div_le_iff₀ hM]
      have : ((s 1).loc : ℝ) - (s 0).loc = x1 := by simp [hs]
      rw [this]; exact hx1u
    have h4 : (μ : ℝ) ≤ tt n m := tt_large μ
    rw [div_le_iff₀ (tt_pos n m)]
    have h5 : Cm * (d + 2 + 4) ≤ l * μ := by
      have : Cm * (d + 2 + 4) / l ≤ μ := by linarith
      rw [div_le_iff₀ hl0] at this; linarith
    calc _ ≤ Cm * (d + 2 + 4) := by gcongr
      _ ≤ l * μ := h5
      _ ≤ _ := by gcongr
  -- the mean distance
  set q0 := Nx o m A (s 0).loc with hq0
  set q1 := Nx o m A (s 1).loc with hq1
  have h3 := abs_le.1 (Nx_near hn16 hnM o m hok 0)
  have h4 := abs_le.1 (Nx_near hn16 hnM o m hok 1)
  rw [hD, add_zero, mul_one] at h3 h4
  have e0 : (((s 0).loc : ℤ) : ℝ) / M = 0 := by simp [hs]
  have e1 : (((s 1).loc : ℤ) : ℝ) / M = x1 / M := by simp [hs]
  rw [e0] at h3
  rw [e1] at h4
  have b1 : d ≤ x1 / M := by rwa [le_div_iff₀ hM]
  have b2 : (x1 : ℝ) / M ≤ d + 2 := by rwa [div_le_iff₀ hM]
  have hg : 1 ≤ q1 - q0 := by linarith [h3.1, h3.2, h4.1, h4.2]
  have hg' : q1 - q0 ≤ g1 := by linarith [h3.1, h3.2, h4.1, h4.2]
  by_contra hc
  push Not at hc
  have hP : Pv n M o m ≤ B' := by have := le_abs_self B; linarith
  -- the squares
  have v : ∀ i, (itr T o m fun _ s' => (((s' i).loc : ℝ) / M - Nx o m A (s i).loc) ^ 2) A s ≤ B' + C2 := by
    intro i
    rw [T_iter_place hn2 (fun y : ℤ => ((y : ℝ) / M - Nx o m A (s i).loc) ^ 2) o m hok i]
    have := (abs_le.1 (H2 n M hn16 hnM o m A s hok i)).2
    rw [hD, mul_zero, Real.exp_zero, mul_one] at this
    change Vx o m A (s i).loc ≤ _
    linarith
  have key : (itr T o m fun A' s' => (fun _ (s' : Fin 3 → Walker) => ((s' 1).loc : ℝ) / M) A' s' +
      (-1) * (fun _ (s' : Fin 3 → Walker) => ((s' 0).loc : ℝ) / M) A' s') A s ≤
      (itr T o m fun A' s' => l * g1 ^ 2 * 2 + ((4 * l) * (fun _ (s' : Fin 3 → Walker) =>
        (((s' 1).loc : ℝ) / M - q1) ^ 2) A' s' + ((4 * l) * (fun _ (s' : Fin 3 → Walker) =>
        (((s' 0).loc : ℝ) / M - q0) ^ 2) A' s' + (1 / (4 * l)) * (fun _ (s' : Fin 3 → Walker) =>
        if slot n (s' 0).loc = slot n (s' 1).loc then (0 : ℝ) else 1) A' s'))) A s := by
    refine T_iter_class hn2 (tr_closed o) m (fun A' s' h' => ?_) A s htr
    beta_reduce
    set y1 := ((s' 1).loc : ℝ) / M - q1
    set y0 := ((s' 0).loc : ℝ) / M - q0
    have eu : ((s' 1).loc : ℝ) / M + -1 * (((s' 0).loc : ℝ) / M) = (q1 - q0) + (y1 - y0) := by
      simp only [y1, y0]; ring
    set u := ((s' 1).loc : ℝ) / M + -1 * (((s' 0).loc : ℝ) / M) with hu
    have hu0 : 0 ≤ u := by
      have := h'.xd_nonneg
      unfold xd at this; rw [sub_div] at this; linarith
    have hsq : u ^ 2 ≤ 2 * g1 ^ 2 + 4 * y1 ^ 2 + 4 * y0 ^ 2 := by
      rw [eu]
      have a1 : (q1 - q0) ^ 2 ≤ g1 ^ 2 := pow_le_pow_left₀ (by linarith) hg' 2
      linarith [sq_nonneg (q1 - q0 - (y1 - y0)), sq_nonneg (y1 + y0)]
    have hsq2 := mul_le_mul_of_nonneg_left hsq hl0.le
    split_ifs with hmt
    · obtain ⟨t, ht⟩ := loc_eq h'.ok hmt.symm
      have hut : u = n * t := by
        rw [hu, ht]; push_cast; field_simp; ring
      have : u ≤ l * u ^ 2 := by
        rcases le_or_gt t 0 with h0 | h0
        · have : u ≤ 0 := by
            rw [hut]; exact mul_nonpos_of_nonneg_of_nonpos hn0.le (by exact_mod_cast h0)
          have : u = 0 := le_antisymm this hu0
          rw [this]; simp
        · have h1t : (1 : ℝ) ≤ t := by exact_mod_cast h0
          have : 1 / l ≤ u := by rw [hut]; nlinarith
          rw [div_le_iff₀ hl0] at this
          nlinarith
      linarith
    · have : u ≤ l * u ^ 2 + 1 / (4 * l) := by
        have e5 : l * u ^ 2 + 1 / (4 * l) - u = (2 * l * u - 1) ^ 2 / (4 * l) := by
          field_simp; ring
        have : 0 ≤ (2 * l * u - 1) ^ 2 / (4 * l) := by positivity
        linarith
      linarith
  rw [T_iter_add o m (fun _ (s' : Fin 3 → Walker) => ((s' 1).loc : ℝ) / M)
      (fun A' s' => (-1) * (fun _ (s' : Fin 3 → Walker) => ((s' 0).loc : ℝ) / M) A' s'), T_iter_mul,
    T_iter_add o m (fun _ _ => l * g1 ^ 2 * 2), T_iter_const, T_iter_add, T_iter_mul, T_iter_add,
    T_iter_mul, T_iter_mul] at key
  have k1 := T_iter_loc hn2 o m hok 1
  have k0' := T_iter_loc hn2 o m hok 0
  have v1 := mul_le_mul_of_nonneg_left (v 1) (by positivity : 0 ≤ 4 * l)
  have v0 := mul_le_mul_of_nonneg_left (v 0) (by positivity : 0 ≤ 4 * l)
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * l))
  have e6 : 1 / (4 * l) * l = 1 / 4 := by field_simp
  have e7 : l * E = 1 / 4 := by rw [hl]; field_simp
  have e8 : l * E = l * (4 * B') + l * (4 * C2) + l * g1 ^ 2 := by rw [hE]; ring
  rw [e6] at h5
  beta_reduce at key
  rw [k1, k0'] at key
  linarith

end Coin
