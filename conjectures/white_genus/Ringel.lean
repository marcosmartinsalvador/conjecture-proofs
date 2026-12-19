import conjectures.white_genus.DSum
import conjectures.white_genus.Swap
import conjectures.white_genus.RingelSeeds
import conjectures.white_genus.Tight

/-!
# Ringel's formula for complete bipartite graphs, and more rows for any rotation system

For a rotation system of `K_{l,m,n}` write `s = m + n`; the *defect* is
`l s + 2 m n - 2 F ≥ 0` (for `K_{p,s}`: `p s - 2 F`). White's value is reached exactly when
the defect is `dmin l s = (-(l - 2)(s - 2)) mod 4` (`isMin_of_defect`).

* `quad6`: `K_{s,6}` has a rotation system with `2 F ≥ 6 s` for every `s ≥ 3`. Start from
  `bip_3_6` (`s = 3`, nine faces); `dsum` of a system of `K_{s,6}` with the one of `K_{3,6}`
  is a system of `K_{s+1,6}` with at least `F + 9 - 6` faces.
* `ringel`: for `p, s ≥ 3` there is a rotation system of `K_{p,s}` with
  `p s ≤ 2 F + dmin p s` (Ringel 1965; here by diamond sums from seven small maps).
  `dmin` has period 4 in both arguments.
  - `p = 6`: `quad6` and `Rot.swap`.
  - `p ∈ {3, 4, 5}`, by induction on `s` in steps of four: `s ∈ {3, 4, 5}` are the maps of
    `RingelSeeds.lean` (with `Rot.swap` when `p > s`); `s = 6` is `quad6 p`; for the step,
    swap to `K_{s,p}`, take the `dsum` with a system of `K_{6,p}` with `2 F ≥ 6 p` (`quad6 p`
    swapped): a system of `K_{s+4,p}` with at least `F + 3 p - p` faces; swap back.
  - `p ≥ 7`, by induction in steps of four: `dsum` of `K_{p-4,s}` with a system of `K_{6,s}`
    with `2 F ≥ 6 s`.
* `dsum_rows`: `j ≥ 1` more rows for any rotation system, at the cost `dmin (j + 2) s`
  (`dsum` with `ringel (j + 2) s`).
* `isMin_of_defect`, `isMin_dsum`, `isMin_from_tight`: the consequences for White's value.
  `4 W = (l - 2)(s - 2) + dmin l s`, so with `lower_bound` the defect is at least `dmin l s`,
  and a system with defect at most `dmin l s` has genus `W`. If `(l₀ - 2)(s - 2)` is
  divisible by `4`, then `dmin (j + 2) s = dmin (l₀ + j) s`.
-/

namespace WhiteGenus

/-- The defect that the genus formula allows: `(-(p - 2)(s - 2)) mod 4`. -/
def dmin (p s : ℕ) : ℕ := (4 - ((p - 2) * (s - 2)) % 4) % 4

/-! ### Arithmetic of `dmin` -/

private theorem rg_dmin_lt (p s : ℕ) : dmin p s < 4 := by
  unfold dmin; omega

private theorem rg_dmin_s4 (p s : ℕ) (hs : 2 ≤ s) : dmin p (s + 4) = dmin p s := by
  unfold dmin
  have : (p - 2) * (s + 4 - 2) = (p - 2) * (s - 2) + 4 * (p - 2) := by
    rw [show s + 4 - 2 = (s - 2) + 4 by omega]; ring
  rw [this, Nat.add_mul_mod_self_left]

private theorem rg_dmin_p4 (p s : ℕ) (hp : 2 ≤ p) : dmin (p + 4) s = dmin p s := by
  unfold dmin
  have : (p + 4 - 2) * (s - 2) = (p - 2) * (s - 2) + 4 * (s - 2) := by
    rw [show p + 4 - 2 = (p - 2) + 4 by omega]; ring
  rw [this, Nat.add_mul_mod_self_left]

/-- Transport along an equality of the number of rows. -/
private theorem rg_cast {a b m n : ℕ} (h : a = b) {P : ∀ k, Rot k m n → Prop}
    (hR : ∃ R : Rot a m n, P a R) : ∃ R : Rot b m n, P b R := by
  subst h; exact hR

/-- Quadrangular embeddings of `K_{s,6}`. -/
theorem quad6 (s : ℕ) (hs : 3 ≤ s) : ∃ Q : Rot s 6 0, 6 * s ≤ 2 * Q.faces := by
  induction s, hs using Nat.le_induction with
  | base =>
    obtain ⟨Q, hQ⟩ := bip_3_6
    exact ⟨Q, by rw [hQ]⟩
  | succ s hs ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨Q3, hQ3⟩ := bip_3_6
    have h := dsum (l := s) (p := 3) (m := 6) (n := 0) (by omega) (by norm_num) (by norm_num)
      Q Q3
    have h' := rg_cast (P := fun k (R' : Rot k 6 0) => Q.faces + Q3.faces ≤ R'.faces + (6 + 0))
      (show s + 3 - 2 = s + 1 by omega) h
    obtain ⟨R', hR'⟩ := h'
    refine ⟨R', ?_⟩
    rw [hQ3] at hR'
    omega

/-- The step `s ↦ s + 4` for `p ≥ 3` rows. -/
private theorem rg_step_s (p s : ℕ) (hp : 3 ≤ p) (hs : 3 ≤ s) (Q : Rot p s 0)
    (hQ : p * s ≤ 2 * Q.faces + dmin p s) :
    ∃ Q' : Rot p (s + 4) 0, p * (s + 4) ≤ 2 * Q'.faces + dmin p (s + 4) := by
  obtain ⟨Qs, hQs⟩ := Rot.swap Q
  obtain ⟨Q6, hQ6⟩ := quad6 p hp
  obtain ⟨Q6s, hQ6s⟩ := Rot.swap Q6
  have h := dsum (l := s) (p := 6) (m := p) (n := 0) (by omega) (by norm_num) (by omega) Qs Q6s
  have h' := rg_cast (P := fun k (R' : Rot k p 0) => Qs.faces + Q6s.faces ≤ R'.faces + (p + 0))
    (show s + 6 - 2 = s + 4 by omega) h
  obtain ⟨R', hR'⟩ := h'
  obtain ⟨R'', hR''⟩ := Rot.swap R'
  refine ⟨R'', ?_⟩
  rw [rg_dmin_s4 p s (by omega), hR'']
  rw [hQs, hQ6s] at hR'
  have : p * (s + 4) = p * s + 4 * p := by ring
  omega

/-- The step `p ↦ p + 4` for `s ≥ 3` symbols. -/
private theorem rg_step_p (p s : ℕ) (hp : 3 ≤ p) (hs : 3 ≤ s) (Q : Rot p s 0)
    (hQ : p * s ≤ 2 * Q.faces + dmin p s) :
    ∃ Q' : Rot (p + 4) s 0, (p + 4) * s ≤ 2 * Q'.faces + dmin (p + 4) s := by
  obtain ⟨Q6, hQ6⟩ := quad6 s hs
  obtain ⟨Q6s, hQ6s⟩ := Rot.swap Q6
  have h := dsum (l := p) (p := 6) (m := s) (n := 0) (by omega) (by norm_num) (by omega) Q Q6s
  have h' := rg_cast (P := fun k (R' : Rot k s 0) => Q.faces + Q6s.faces ≤ R'.faces + (s + 0))
    (show p + 6 - 2 = p + 4 by omega) h
  obtain ⟨R', hR'⟩ := h'
  refine ⟨R', ?_⟩
  rw [rg_dmin_p4 p s (by omega)]
  rw [hQ6s] at hR'
  have : (p + 4) * s = p * s + 4 * s := by ring
  omega

/-- From `K_{s,p}` to `K_{p,s}`. -/
private theorem rg_swap (p s : ℕ) (Q : Rot s p 0) (h : p * s ≤ 2 * Q.faces + dmin p s) :
    ∃ Q' : Rot p s 0, p * s ≤ 2 * Q'.faces + dmin p s := by
  obtain ⟨Q', hQ'⟩ := Rot.swap Q
  exact ⟨Q', by rw [hQ']; exact h⟩

/-- `p = 3, 4, 5` and `s = 3, 4, 5, 6`. -/
private theorem rg_base (p s : ℕ) (hp : 3 ≤ p) (hp5 : p ≤ 5) (hs : 3 ≤ s) (hs6 : s ≤ 6) :
    ∃ Q : Rot p s 0, p * s ≤ 2 * Q.faces + dmin p s := by
  by_cases h6 : s = 6
  · subst h6
    obtain ⟨Q, hQ⟩ := quad6 p hp
    exact ⟨Q, by omega⟩
  interval_cases p <;> interval_cases s
  all_goals first
    | omega
    | (obtain ⟨Q, hQ⟩ := bip_3_3; exact ⟨Q, by rw [hQ]; decide⟩)
    | (obtain ⟨Q, hQ⟩ := bip_3_4; exact ⟨Q, by rw [hQ]; decide⟩)
    | (obtain ⟨Q, hQ⟩ := bip_3_5; exact ⟨Q, by rw [hQ]; decide⟩)
    | (obtain ⟨Q, hQ⟩ := bip_4_4; exact ⟨Q, by rw [hQ]; decide⟩)
    | (obtain ⟨Q, hQ⟩ := bip_4_5; exact ⟨Q, by rw [hQ]; decide⟩)
    | (obtain ⟨Q, hQ⟩ := bip_5_5; exact ⟨Q, by rw [hQ]; decide⟩)
    | (obtain ⟨Q, hQ⟩ := bip_3_4; exact rg_swap _ _ Q (by rw [hQ]; decide))
    | (obtain ⟨Q, hQ⟩ := bip_3_5; exact rg_swap _ _ Q (by rw [hQ]; decide))
    | (obtain ⟨Q, hQ⟩ := bip_4_5; exact rg_swap _ _ Q (by rw [hQ]; decide))

private theorem rg_small (p : ℕ) (hp : 3 ≤ p) (hp6 : p ≤ 6) :
    ∀ s, 3 ≤ s → ∃ Q : Rot p s 0, p * s ≤ 2 * Q.faces + dmin p s := by
  by_cases h6 : p = 6
  · subst h6
    intro s hs
    obtain ⟨Q, hQ⟩ := quad6 s hs
    exact rg_swap 6 s Q (by omega)
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    by_cases hs6 : s ≤ 6
    · exact rg_base p s hp (by omega) hs hs6
    · obtain ⟨Q, hQ⟩ := ih (s - 4) (by omega) (by omega)
      have := rg_step_s p (s - 4) hp (by omega) Q hQ
      rwa [show s - 4 + 4 = s by omega] at this

/-- Ringel's formula (upper bound) for `K_{p,s}`, `p, s ≥ 3`. -/
theorem ringel (p s : ℕ) (hp : 3 ≤ p) (hs : 3 ≤ s) :
    ∃ Q : Rot p s 0, p * s ≤ 2 * Q.faces + dmin p s := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases hp6 : p ≤ 6
    · exact rg_small p hp hp6 s hs
    · obtain ⟨Q, hQ⟩ := ih (p - 4) (by omega) (by omega)
      have := rg_step_p (p - 4) s (by omega) hs Q hQ
      rwa [show p - 4 + 4 = p by omega] at this

/-- `j` more rows for any rotation system. -/
theorem dsum_rows {l m n : ℕ} (hl : 2 ≤ l) (hs : 3 ≤ m + n) (R : Rot l m n) (j : ℕ)
    (hj : 1 ≤ j) :
    ∃ R' : Rot (l + j) m n,
      (l + j) * (m + n) + 2 * R.faces ≤ l * (m + n) + 2 * R'.faces + dmin (j + 2) (m + n) := by
  obtain ⟨Q, hQ⟩ := ringel (j + 2) (m + n) (by omega) hs
  have h := dsum hl (by omega) (by omega) R Q
  have h' := rg_cast (P := fun k (R' : Rot k m n) => R.faces + Q.faces ≤ R'.faces + (m + n))
    (show l + (j + 2) - 2 = l + j by omega) h
  obtain ⟨R', hR'⟩ := h'
  refine ⟨R', ?_⟩
  have e1 : (l + j) * (m + n) = l * (m + n) + j * (m + n) := by ring
  have e2 : (j + 2) * (m + n) = j * (m + n) + 2 * (m + n) := by ring
  rw [e1]
  rw [e2] at hQ
  generalize j * (m + n) = A at *
  generalize l * (m + n) = B at *
  omega

/-- `4 W = (l - 2)(s - 2) + dmin l s`. -/
private theorem rg_W (l m n : ℕ) : 4 * W l m n = (l - 2) * (m + n - 2) + dmin l (m + n) := by
  unfold W dmin
  generalize (l - 2) * (m + n - 2) = A
  omega

/-- A rotation system whose defect is at most `dmin` has White's genus. -/
theorem isMin_of_defect {l m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (R : Rot l m n)
    (h : l * (m + n) + 2 * (m * n) ≤ 2 * R.faces + dmin l (m + n)) : IsMin R := by
  have hlb := lower_bound hn hnm hml R
  have hW := rg_W l m n
  have key : (l - 2) * (m + n - 2) + 2 * l + 2 * (m + n) = l * (m + n) + 4 := by
    rcases Nat.lt_or_ge l 2 with h | h
    · have hl1 : l = 1 := by omega
      subst hl1
      have : m = 1 := by omega
      subst this
      have : n = 1 := by omega
      subst this
      rfl
    · obtain ⟨a, rfl⟩ : ∃ a, l = a + 2 := ⟨l - 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, m + n = b + 2 := ⟨m + n - 2, by omega⟩
      rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
  have hmul : l * (m + n) = l * m + l * n := mul_add _ _ _
  unfold IsMin
  generalize (l - 2) * (m + n - 2) = A at *
  generalize l * (m + n) = B at *
  generalize l * m = C at *
  generalize l * n = D at *
  generalize m * n = E at *
  generalize dmin l (m + n) = F at *
  omega

/-- More rows from a system with defect at most `d`, when the defects add up exactly. -/
theorem isMin_dsum {l₀ m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l₀) (hl₀ : 2 ≤ l₀)
    (hs : 3 ≤ m + n) (R : Rot l₀ m n) (d : ℕ)
    (hR : l₀ * (m + n) + 2 * (m * n) ≤ 2 * R.faces + d) (j : ℕ) (hj : 1 ≤ j)
    (hd : d + dmin (j + 2) (m + n) ≤ dmin (l₀ + j) (m + n)) :
    ∃ R' : Rot (l₀ + j) m n, IsMin R' := by
  obtain ⟨R', hR'⟩ := dsum_rows hl₀ hs R j hj
  refine ⟨R', isMin_of_defect hn hnm (by omega) R' ?_⟩
  generalize (l₀ + j) * (m + n) = A at *
  generalize l₀ * (m + n) = B at *
  omega

/-- From a rotation system with `2 F = l₀ s + 2 m n` (all faces triangles and quadrangles),
where `4 ∣ (l₀ - 2)(s - 2)`, White's value follows for every `l ≥ l₀`. -/
theorem isMin_from_tight {l₀ m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l₀) (hl₀ : 2 ≤ l₀)
    (hs : 3 ≤ m + n) (R : Rot l₀ m n) (hR : 2 * R.faces = l₀ * (m + n) + 2 * (m * n))
    (h4 : ((l₀ - 2) * (m + n - 2)) % 4 = 0) (l : ℕ) (hl : l₀ ≤ l) :
    ∃ R' : Rot l m n, IsMin R' := by
  rcases Nat.eq_or_lt_of_le hl with rfl | hlt
  · exact ⟨R, isMin_of_defect hn hnm hml R (by omega)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, l = l₀ + j := ⟨l - l₀, by omega⟩
    apply isMin_dsum hn hnm hml hl₀ hs R 0 (by omega) j (by omega)
    have : dmin (j + 2) (m + n) = dmin (l₀ + j) (m + n) := by
      unfold dmin
      have e : (l₀ + j - 2) * (m + n - 2) = (l₀ - 2) * (m + n - 2) + (j + 2 - 2) * (m + n - 2) := by
        rw [show l₀ + j - 2 = (l₀ - 2) + (j + 2 - 2) by omega]; ring
      rw [e, Nat.add_mod, h4, Nat.zero_add, Nat.mod_mod]
    omega

/-- The defect of a rotation system of White's genus is exactly `dmin`. -/
theorem defect_of_isMin {l m n : ℕ} (hl : 2 ≤ l) (hs : 2 ≤ m + n) (R : Rot l m n) (h : IsMin R) :
    l * (m + n) + 2 * (m * n) = 2 * R.faces + dmin l (m + n) := by
  have hW := rg_W l m n
  have key : (l - 2) * (m + n - 2) + 2 * l + 2 * (m + n) = l * (m + n) + 4 := by
    obtain ⟨a, rfl⟩ : ∃ a, l = a + 2 := ⟨l - 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, m + n = b + 2 := ⟨m + n - 2, by omega⟩
    rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  have hmul : l * (m + n) = l * m + l * n := mul_add _ _ _
  unfold IsMin at h
  generalize (l - 2) * (m + n - 2) = A at *
  generalize l * (m + n) = B at *
  generalize l * m = C at *
  generalize l * n = D at *
  generalize m * n = E at *
  generalize dmin l (m + n) = F at *
  omega

/-- `dmin` only depends on the residues modulo four. -/
theorem dmin_mod (p s : ℕ) : dmin p s = (4 - (((p - 2) % 4) * ((s - 2) % 4)) % 4) % 4 := by
  unfold dmin; rw [Nat.mul_mod]

end WhiteGenus
