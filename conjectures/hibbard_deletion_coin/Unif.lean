import conjectures.hibbard_deletion_coin.Small

/-! The variance of the later place of a walker hardly depends on the start. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The bound for two states. -/
noncomputable def gm (t : ℝ) : ℝ := 200000 + t / 16 - 1 / (t + 1 / 100000)

lemma gm_mono {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : gm t ≤ gm u := by
  unfold gm
  have : 1 / (u + 1 / 100000) ≤ 1 / (t + 1 / 100000) := by gcongr
  linarith

lemma gm_low {t : ℝ} (ht : 0 ≤ t) : 100000 ≤ gm t := by
  have := gm_mono le_rfl ht
  have h : gm 0 = 100000 := by unfold gm; norm_num
  linarith

lemma gm_le {t : ℝ} (ht : 0 ≤ t) : gm t ≤ 200000 + t / 16 := by
  unfold gm
  have : 0 ≤ 1 / (t + 1 / 100000) := by positivity
  linarith

/-- A tangent from above. -/
lemma gm_tangent {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) :
    gm t ≤ (200000 - 2 / m + 1 / 100000 / m ^ 2) + (1 / 16 + 1 / m ^ 2) * t := by
  unfold gm
  have h1 : 0 < t + 1 / 100000 := by positivity
  have h2 : 1 / (t + 1 / 100000) - 2 / m + (t + 1 / 100000) / m ^ 2 =
      (m - (t + 1 / 100000)) ^ 2 / ((t + 1 / 100000) * m ^ 2) := by
    field_simp; ring
  have h3 : 0 ≤ (m - (t + 1 / 100000)) ^ 2 / ((t + 1 / 100000) * m ^ 2) := by positivity
  have h4 : (t + 1 / 100000) / m ^ 2 = 1 / 100000 / m ^ 2 + 1 / m ^ 2 * t := by ring
  linarith

lemma gm_at (t : ℝ) (ht : 0 ≤ t) : (200000 - 2 / (t + 1 / 100000) + 1 / 100000 / (t + 1 / 100000) ^ 2) +
    (1 / 16 + 1 / (t + 1 / 100000) ^ 2) * t = gm t := by
  unfold gm
  have h1 : 0 < t + 1 / 100000 := by positivity
  field_simp; ring

lemma gm_sub {t c : ℝ} (hct : c ≤ t) (ht : 0 ≤ t) :
    gm (t - c) ≤ gm t - c * (1 / 16 + 1 / (t + 1 / 100000) ^ 2) := by
  have h := gm_tangent (t := t - c) (m := t + 1 / 100000) (by linarith) (by linarith)
  rw [← gm_at t ht]
  linarith

lemma gm_key {t : ℝ} (ht : 1 / 32 ≤ t) :
    gm (t + 2) + 1 / 5 - t * (1 / 16 + 1 / (t + 1 / 100000) ^ 2) ≤ gm t := by
  unfold gm
  have h1 : 0 < t + 1 / 100000 := by linarith
  set p := 1 / (t + 1 / 100000) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 32 := by rw [hp, div_le_iff₀ h1]; linarith
  have e2 : t * (1 / 16 + 1 / (t + 1 / 100000) ^ 2) = t / 16 + p - p ^ 2 / 100000 := by
    rw [hp]; field_simp; ring
  have h2 : 0 < t + 2 + 1 / 100000 := by linarith
  have h3 : 0.36 - t / 16 ≤ 1 / (t + 2 + 1 / 100000) := by
    rw [le_div_iff₀ h2]; nlinarith [sq_nonneg (t - 2)]
  rw [e2]
  nlinarith

lemma ok_wk {A : Fin n → Finset (Fin M)} {x : ℤ} :
    Ok A (wk x) ↔ (∀ i, (A i).Nonempty) ∧ A (slot n x) = {lev n M x} :=
  ⟨fun h => ⟨h.ne, h.occ ()⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

lemma DD_wk (A : Fin n → Finset (Fin M)) (x : ℤ) : DD A (wk x) = D {slot n x} A := by
  unfold DD; rw [slots_unit]; rfl

/-- Two states make an update together. -/
lemma pair_step (hn : 2 ≤ n) (o : Way) {F1 F2 : (Fin n → Finset (Fin M)) → (Unit → Walker) → ℝ}
    {H : ℝ → ℝ} (hH : ∀ A s A' s', Ok A s → Ok A' s' → F1 A s - F2 A' s' ≤ H (DD A s + DD A' s'))
    {α β : ℝ} (hβ : 0 ≤ β) (ht : ∀ t, 0 ≤ t → H t ≤ α + β * t)
    {A A' : Fin n → Finset (Fin M)} {s s' : Unit → Walker} (h : Ok A s) (h' : Ok A' s') {γ : ℝ}
    (hr : ∀ c, 0 ≤ c → c ≤ DD A s + DD A' s' → H (DD A s + DD A' s' - c) ≤
      H (DD A s + DD A' s') - c * γ) :
    T o F1 A s - T o F2 A' s' ≤ ((n - 1) * H (DD A s + DD A' s') - (DD A s + DD A' s') * γ +
      (α + β * (DD A s + DD A' s' + 2))) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hD := DD_nonneg A s
  have hD' := DD_nonneg A' s'
  rw [T_eq o F1 A (unit_inj s), T_eq o F2 A' (unit_inj s'), ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hn0.le
  rw [Fintype.sum_unique, Fintype.sum_unique]
  set x := (s ()).loc with hx
  set x' := (s' ()).loc with hx'
  set σ := Equiv.swap (slot n x) (slot n x') with hσ
  have hmem : ∀ j, j ∈ (slots n s)ᶜ ↔ σ j ∈ (slots n s')ᶜ := by
    intro j
    rw [mem_compl, mem_compl, slots_unit, slots_unit, mem_singleton, mem_singleton, not_iff_not]
    constructor
    · intro hj; rw [hj]; exact Equiv.swap_apply_left _ _
    · intro hj
      have := congrArg σ hj
      rw [hσ, Equiv.swap_apply_self] at this
      rw [this]; exact Equiv.swap_apply_right _ _
  have e1 : ∀ f : Fin n → ℝ, ∑ j ∈ (slots n s')ᶜ, f j = ∑ j ∈ (slots n s)ᶜ, f (σ j) :=
    fun f => (sum_equiv σ hmem fun _ _ => rfl).symm
  have hhop : hop2 o F1 A s default - hop2 o F2 A' s' default ≤
      α + β * (DD A s + DD A' s' + 2) := by
    have hb : ∀ b b', hopE x b A (fun A1 z => F1 (update A1 (slot n x) univ)
        (mv o (slot n x) (sg b * z) s)) ≤ hopE x' b' A' (fun A1 z => F2 (update A1 (slot n x') univ)
        (mv o (slot n x') (sg b' * z) s')) + (α + β * (DD A s + DD A' s' + 2)) := by
      intro b b'
      set h2 := hopE x' b' A' (fun A1 z => F2 (update A1 (slot n x') univ)
        (mv o (slot n x') (sg b' * z) s')) with hh2
      have step : ∀ A1 z, Leaf x b A A1 z → F1 (update A1 (slot n x) univ)
          (mv o (slot n x) (sg b * z) s) ≤ (h2 + (α + β * (DD A' s' + 1))) +
            β * D (insert (slot n (x + sg b * z)) (slots n s)) A1 := by
        intro A1 z hl
        have h3 : hopE x' b' A' (fun _ _ => F1 (update A1 (slot n x) univ)
            (mv o (slot n x) (sg b * z) s) -
              β * D (insert (slot n (x + sg b * z)) (slots n s)) A1) ≤
            hopE x' b' A' (fun A2 z' => F2 (update A2 (slot n x') univ)
              (mv o (slot n x') (sg b' * z') s') +
              (α + β * D (insert (slot n (x' + sg b' * z')) (slots n s')) A2)) := by
          refine hopE_mono hn h'.ne (h'.occ ()) fun A2 z' hl' => ?_
          have h4 := hH _ _ _ _ (h.hop o (a := ()) hl) (h'.hop o (a := ()) hl')
          have h5 := DD_hop h o (a := ()) hl
          have h6 := DD_hop h' o (a := ()) hl'
          have h7 := ht _ (add_nonneg (DD_nonneg (update A1 (slot n (s ()).loc) univ)
            (mv o (slot n (s ()).loc) (sg b * z) s)) (DD_nonneg (update A2 (slot n (s' ()).loc) univ)
            (mv o (slot n (s' ()).loc) (sg b' * z') s')))
          have h8 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) hβ
          rw [← hx, ← hx'] at h4 h7 h8
          linarith
        rw [hopE_const, hopE_add] at h3
        have h9 := hopE_lin (α := α) hβ x' b' (slots n s') A'
        unfold DD
        linarith
      refine (hopE_mono hn h.ne (h.occ ()) step).trans ?_
      refine (hopE_lin hβ x b (slots n s) A).trans (le_of_eq ?_)
      unfold DD; ring
    unfold hop2
    have h1 : ∀ b', ∑ b, o.wt b * hopE (s default).loc b A (fun A1 z =>
        F1 (update A1 (slot n (s default).loc) univ) (mv o (slot n (s default).loc) (sg b * z) s)) -
        (α + β * (DD A s + DD A' s' + 2)) ≤ hopE x' b' A' (fun A1 z =>
          F2 (update A1 (slot n x') univ) (mv o (slot n x') (sg b' * z) s')) := by
      intro b'
      have := o.sum_le fun b => hb b b'
      change ∑ b, o.wt b * hopE x b A _ - _ ≤ _
      linarith
    have := o.le_sum h1
    change _ - ∑ b, o.wt b * hopE x' b A' _ ≤ _
    linarith
  have hfr : ∑ j ∈ (slots n s)ᶜ, F1 (update A j univ) s - ∑ j ∈ (slots n s')ᶜ, F2 (update A' j univ) s'
      ≤ (n - 1) * H (DD A s + DD A' s') - (DD A s + DD A' s') * γ := by
    rw [e1 fun j => F2 (update A' j univ) s', ← sum_sub_distrib]
    have h1 : ∑ j ∈ (slots n s)ᶜ, (F1 (update A j univ) s - F2 (update A' (σ j) univ) s') ≤
        ∑ j ∈ (slots n s)ᶜ, (H (DD A s + DD A' s') - (cj A j + cj A' (σ j)) * γ) := by
      refine sum_le_sum fun j hj => ?_
      have hj1 := mem_compl.1 hj
      have hj2 := mem_compl.1 ((hmem j).1 hj)
      refine (hH _ _ _ _ (h.fresh fun hh => hj1 (mem_slots.2 hh))
        (h'.fresh fun hh => hj2 (mem_slots.2 hh))).trans ?_
      rw [DD_fresh hj1, DD_fresh hj2]
      have h3 := hr (cj A j + cj A' (σ j)) (add_nonneg (cj_nonneg _ _) (cj_nonneg _ _)) (by
        have e3 : cj A j ≤ DD A s := single_le_sum (fun i _ => cj_nonneg A i) hj
        have e4 : cj A' (σ j) ≤ DD A' s' := single_le_sum (fun i _ => cj_nonneg A' i) ((hmem j).1 hj)
        linarith)
      refine le_trans (le_of_eq ?_) h3
      congr 1; ring
    refine h1.trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_add_distrib,
      ← e1 fun j => cj A' j]
    have hcard : ((slots n s)ᶜ.card : ℝ) = n - 1 := by
      rw [card_compl, slots_unit, card_singleton, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
    rw [hcard]
    rfl
  linarith

end

end Coin
