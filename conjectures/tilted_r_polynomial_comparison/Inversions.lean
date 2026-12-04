import conjectures.tilted_r_polynomial_comparison.Basic

/-!
# Inversions under a transposition; edges of the quantum Bruhat graph

For `β = e_i - e_j` (positions `i < j`) let `c` be the number of positions `i < m < j` whose
value lies strictly between `w_i` and `w_j`. Then `ℓ(w t_β) = ℓ(w) + 1 + 2c` if `w_i < w_j`
and `ℓ(w t_β) = ℓ(w) - 1 - 2c` if `w_i > w_j`, and `c ≤ j - i - 1`. In terms of
`eLen w β = ℓ(w t_β) - ℓ(w) + 2 Σ edgeWt w β` this says `eLen ≥ 1`, with equality exactly for
the edges of the quantum Bruhat graph (`qbgEdge`, GGG §2.3.5). This is the classical fact
behind "a path of weight `d` from `u` to `v` has `ℓ(v) - ℓ(u) + ⟨2ρ, d⟩` edges" in C1 of
PROOF.md.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### Counting inversions of `w t_β` -/

theorem invCount_eq_sumZ (w : Perm n) :
    (invCount w : ℤ) =
      ∑ x : Fin n × Fin n, if x.1 < x.2 ∧ w x.2 < w x.1 then (1 : ℤ) else 0 := by
  unfold invCount
  rw [natCast_card_filter]

def invDiff (w : Perm n) (i j : Fin n) (x : Fin n × Fin n) : ℤ :=
  (if Equiv.swap i j x.1 < Equiv.swap i j x.2 ∧ w x.2 < w x.1 then 1 else 0) -
    (if x.1 < x.2 ∧ w x.2 < w x.1 then 1 else 0)

theorem invCount_mulRefl_sub (w : Perm n) (β : PosRoot n) :
    (invCount (mulRefl w β) : ℤ) - invCount w = ∑ x, invDiff w β.1.1 β.1.2 x := by
  rw [invCount_eq_sumZ, invCount_eq_sumZ]
  unfold invDiff
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.swap β.1.1 β.1.2) (Equiv.swap β.1.1 β.1.2))]
  apply Finset.sum_congr rfl
  intro x _
  simp [mulRefl, Equiv.swap_apply_self]

theorem invDiff_le (w : Perm n) (i j : Fin n) (hij : i < j) (x : Fin n × Fin n) :
    invDiff w i j x ≤ (if x.2 = i ∧ i < x.1 ∧ x.1 ≤ j then 1 else 0) +
      (if x.1 = j ∧ i < x.2 ∧ x.2 < j then 1 else 0) := by
  obtain ⟨p, q⟩ := x
  unfold invDiff
  have hne : i ≠ j := ne_of_lt hij
  simp only [Equiv.swap_apply_def]
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at *
  split_ifs <;> omega

theorem invDiff_add_ge (w : Perm n) (i j : Fin n) (hij : i < j) (hw : w i < w j)
    (x : Fin n × Fin n) :
    (if x = (i, j) then (1 : ℤ) else 0) + (if x = (j, i) then 1 else 0) ≤
      invDiff w i j x + invDiff w i j (Equiv.prodCongr (Equiv.swap i j) (Equiv.swap i j) x) := by
  obtain ⟨p, q⟩ := x
  unfold invDiff
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.swap_apply_self, Prod.mk.injEq]
  have hp : p = i ∨ p = j ∨ (p ≠ i ∧ p ≠ j) := by tauto
  have hq : q = i ∨ q = j ∨ (q ≠ i ∧ q ≠ j) := by tauto
  rcases hp with rfl | rfl | ⟨hpi, hpj⟩ <;> rcases hq with rfl | rfl | ⟨hqi, hqj⟩ <;>
    (try rw [Equiv.swap_apply_of_ne_of_ne hpi hpj]) <;>
    (try rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]) <;>
    (try simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]) <;>
    (simp only [Fin.lt_def, Fin.ext_iff] at *) <;> split_ifs <;> omega

theorem sum_invDiff_ge (w : Perm n) (i j : Fin n) (hij : i < j) (hw : w i < w j) :
    1 ≤ ∑ x, invDiff w i j x := by
  have h := Finset.sum_le_sum
    (fun x (_ : x ∈ (univ : Finset (Fin n × Fin n))) => invDiff_add_ge w i j hij hw x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp] at h
  have hne : (j, i) ≠ (i, j) := by
    intro e
    simp only [Prod.mk.injEq] at e
    exact (ne_of_lt hij) e.2
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  linarith

theorem sum_invDiff_le (w : Perm n) (i j : Fin n) (hij : i < j) :
    ∑ x, invDiff w i j x ≤ 2 * ((j.val : ℤ) - i.val) - 1 := by
  have h := Finset.sum_le_sum
    (fun x (_ : x ∈ (univ : Finset (Fin n × Fin n))) => invDiff_le w i j hij x)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← ite_and]
  rw [Finset.sum_boole, Finset.sum_boole]
  have e1 : (univ.filter fun p : Fin n => i < p ∧ p ≤ j) = Finset.Ioc i j := by
    ext m; simp [Finset.mem_Ioc]
  have e2 : (univ.filter fun p : Fin n => i < p ∧ p < j) = Finset.Ioo i j := by
    ext m; simp [Finset.mem_Ioo]
  rw [e1, e2, Fin.card_Ioc, Fin.card_Ioo]
  have := hij
  rw [Fin.lt_def] at this
  omega

/-- If `w_i < w_j` then `ℓ(w t_β) ≥ ℓ(w) + 1`. -/
theorem invCount_mulRefl_lt (w : Perm n) (β : PosRoot n) (hw : w β.1.1 < w β.1.2) :
    (invCount w : ℤ) + 1 ≤ invCount (mulRefl w β) := by
  have h1 := invCount_mulRefl_sub w β
  have h2 := sum_invDiff_ge w β.1.1 β.1.2 β.2 hw
  linarith

/-- `ℓ(w t_β) + 1 ≤ ℓ(w) + 2 (j - i)`. -/
theorem invCount_mulRefl_upper (w : Perm n) (β : PosRoot n) :
    (invCount (mulRefl w β) : ℤ) + 1 ≤ invCount w + 2 * ((β.1.2.val : ℤ) - β.1.1.val) := by
  have h1 := invCount_mulRefl_sub w β
  have h2 := sum_invDiff_le w β.1.1 β.1.2 β.2
  linarith

/-- If `w_j < w_i` then `ℓ(w t_β) + 1 ≤ ℓ(w)`. -/
theorem invCount_mulRefl_gt (w : Perm n) (β : PosRoot n) (hw : w β.1.2 < w β.1.1) :
    (invCount (mulRefl w β) : ℤ) + 1 ≤ invCount w := by
  have h := invCount_mulRefl_lt (mulRefl w β) β
    (by rw [mulRefl_apply_fst, mulRefl_apply_snd]; exact hw)
  rw [mulRefl_mulRefl] at h
  exact h

theorem val_lt_or_gt (w : Perm n) (β : PosRoot n) : w β.1.1 < w β.1.2 ∨ w β.1.2 < w β.1.1 := by
  have hne : w β.1.1 ≠ w β.1.2 := fun e => (ne_of_lt β.2) (w.injective e)
  exact lt_or_gt_of_ne hne

/-- `ℓ(w s_k) = ℓ(w) ± 1`: `+1` iff `w_k < w_{k+1}`. -/
theorem invCount_mulRefl_simple (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    (invCount (mulRefl w (simple k h)) : ℤ) =
      invCount w + if w k < w ⟨k.val + 1, h⟩ then 1 else -1 := by
  have hd : ((simple k h).1.2.val : ℤ) - (simple k h).1.1.val = 1 := by simp [simple]
  have hu := invCount_mulRefl_upper w (simple k h)
  split_ifs with hc
  · have := invCount_mulRefl_lt w (simple k h) hc
    linarith
  · have hc' : w (simple k h).1.2 < w (simple k h).1.1 := by
      rcases val_lt_or_gt w (simple k h) with h' | h'
      · exact absurd h' hc
      · exact h'
    have := invCount_mulRefl_gt w (simple k h) hc'
    have hu' := invCount_mulRefl_upper (mulRefl w (simple k h)) (simple k h)
    rw [mulRefl_mulRefl] at hu'
    linarith

/-- The "length" of the tilted Bruhat graph edge `w → w t_β`:
`ℓ(w t_β) - ℓ(w) + ⟨2ρ, edgeWt w β⟩` (with `⟨2ρ, λ⟩ = 2 Σ λ`). -/
def eLen (w : Perm n) (β : PosRoot n) : ℤ :=
  (invCount (mulRefl w β) : ℤ) - invCount w + 2 * ∑ m, edgeWt w β m

/-- Every edge of the tilted Bruhat graph has `eLen ≥ 1` (it is `1 + 2c` if `w_i < w_j`, and
`2(j - i - 1 - c) + 1` if `w_i > w_j`, with `c` as in the module doc). -/
theorem one_le_eLen (w : Perm n) (β : PosRoot n) : 1 ≤ eLen w β := by
  unfold eLen edgeWt
  rcases val_lt_or_gt w β with h | h
  · simp only [h, ↓reduceIte]
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
    have := invCount_mulRefl_lt w β h
    linarith
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    rw [sum_coroot]
    have h1 := invCount_mulRefl_upper (mulRefl w β) β
    rw [mulRefl_mulRefl] at h1
    linarith

/-- An edge with `eLen = 1` is an edge of the quantum Bruhat graph, with the same weight. -/
theorem qbgEdge_of_eLen {w : Perm n} {β : PosRoot n} (h1 : eLen w β = 1) :
    qbgEdge w β = some (edgeWt w β) := by
  have hb := β.2
  rw [Fin.lt_def] at hb
  unfold eLen edgeWt at h1
  unfold qbgEdge edgeWt
  rcases val_lt_or_gt w β with h | h
  · simp only [h, ↓reduceIte] at h1 ⊢
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at h1
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [not_lt.mpr h.le, ↓reduceIte] at h1 ⊢
    rw [sum_coroot] at h1
    have h2 := invCount_mulRefl_gt w β h
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Conversely, an edge of the quantum Bruhat graph has the tilted Bruhat graph weight and
`eLen = 1`. -/
theorem eLen_of_qbgEdge {w : Perm n} {β : PosRoot n} {d : Fin n → ℤ}
    (hq : qbgEdge w β = some d) : d = edgeWt w β ∧ eLen w β = 1 := by
  have hb := β.2
  rw [Fin.lt_def] at hb
  unfold qbgEdge at hq
  unfold eLen edgeWt
  rcases val_lt_or_gt w β with h | h
  · have h2 := invCount_mulRefl_lt w β h
    simp only [h, ↓reduceIte]
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
    split_ifs at hq <;>
      first
        | (simp only [Option.some.injEq] at hq; exact ⟨hq.symm, by omega⟩)
        | (exfalso; omega)
  · have h2 := invCount_mulRefl_gt w β h
    simp only [not_lt.mpr h.le, ↓reduceIte]
    rw [sum_coroot]
    split_ifs at hq <;>
      first
        | (simp only [Option.some.injEq] at hq; exact ⟨hq.symm, by omega⟩)
        | (exfalso; omega)

end TiltedCore
