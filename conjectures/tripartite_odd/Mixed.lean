import conjectures.tripartite_odd.Tables
import conjectures.tripartite_odd.LiftP

/-!
# The mixed words Y and Z (PROOF.md, sections 2, 3 and 6)
-/

open Finset

namespace TripartiteOdd

/-- The total of the row of `x` towards part `i`. -/
def rowS {m : ℕ} [NeZero m] (i : Fin 3) (E : Lab m → Lab m → ℤ) (x : Lab m) : ℤ :=
  ∑ y, if lp y = i then E x y else 0

/-- The total over the ordered pairs (label of part `i`, label of part `j`). -/
def totS {m : ℕ} [NeZero m] (i j : Fin 3) (E : Lab m → Lab m → ℤ) : ℤ :=
  ∑ x, ∑ y, if lp x = i ∧ lp y = j then E x y else 0

/-- A mixed word marked at the label `v` of part 0: at `v` the totals towards parts 2 and 1
differ by `ε`, at every other label of part 0 they agree. -/
structure Mixed (k : ℕ) (v : Lab (k + 1)) (ε tAB tAC : ℤ) (w : ℕ → Lab (k + 1)) : Prop where
  per : Per (2 * k + 1) w
  inj : ∀ i j, i < 2 * k + 1 → j < 2 * k + 1 → w i = w j → i = j
  turn : Turning lp (lsig sig1) w
  row : ∀ x, lp x = 0 →
    rowS 2 (cntZ (2 * k + 1) w) x - rowS 1 (cntZ (2 * k + 1) w) x = if x = v then ε else 0
  tab : totS 0 1 (cntZ (2 * k + 1) w) = tAB
  tac : totS 0 2 (cntZ (2 * k + 1) w) = tAC
  tbc : totS 1 2 (cntZ (2 * k + 1) w) = 2 * (k : ℤ) - 3

private lemma mix_edge_split {α : Type} [DecidableEq α] (u v x y : α) (h : u ≠ v) :
    (edge u v x y : ℤ) = (if u = x ∧ v = y then 1 else 0) + (if u = y ∧ v = x then 1 else 0) := by
  unfold edge
  by_cases h1 : u = x ∧ v = y <;> by_cases h2 : u = y ∧ v = x
  · exact absurd (h1.1.trans (h2.2.symm)) h
  · obtain ⟨rfl, rfl⟩ := h1; simp [h]
  · obtain ⟨rfl, rfl⟩ := h2; simp [h]
  · simp [h1, h2]

private lemma mix_inner {m : ℕ} [NeZero m] (u v x : Lab m) (h : u ≠ v) (i : Fin 3) :
    (∑ y : Lab m, if lp y = i then (edge u v x y : ℤ) else 0) =
      (if u = x ∧ lp v = i then 1 else 0) + (if v = x ∧ lp u = i then 1 else 0) := by
  have : ∀ y : Lab m, (if lp y = i then (edge u v x y : ℤ) else 0) =
      (if v = y then (if u = x ∧ lp v = i then 1 else 0) else 0) +
      (if u = y then (if v = x ∧ lp u = i then 1 else 0) else 0) := by
    intro y
    rw [mix_edge_split _ _ _ _ h]
    by_cases hv : v = y <;> by_cases hu : u = y
    · exact absurd (hu.trans hv.symm) h
    all_goals (subst_vars; by_cases hl : lp y = i <;> simp_all)
  rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib]
  simp


private lemma mix_row {m L : ℕ} [NeZero m] (w : ℕ → Lab m) (hne : ∀ p, w p ≠ w (p + 1))
    (i : Fin 3) (x : Lab m) :
    rowS i (cntZ L w) x = ∑ p ∈ range L, ((if w p = x ∧ lp (w (p + 1)) = i then (1 : ℤ) else 0) +
      (if w (p + 1) = x ∧ lp (w p) = i then 1 else 0)) := by
  unfold rowS cntZ ecnt
  have : ∀ y : Lab m, (if lp y = i then ((∑ p ∈ range L, edge (w p) (w (p + 1)) x y : ℕ) : ℤ)
      else 0) = ∑ p ∈ range L, (if lp y = i then (edge (w p) (w (p + 1)) x y : ℤ) else 0) := by
    intro y
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ => mix_inner _ _ _ (hne p) i)

private lemma mix_tot {m L : ℕ} [NeZero m] (w : ℕ → Lab m) (hne : ∀ p, w p ≠ w (p + 1))
    (i j : Fin 3) :
    totS i j (cntZ L w) = ∑ p ∈ range L,
      ((if lp (w p) = i ∧ lp (w (p + 1)) = j then (1 : ℤ) else 0) +
      (if lp (w (p + 1)) = i ∧ lp (w p) = j then 1 else 0)) := by
  have e1 : totS i j (cntZ L w) = ∑ x, if lp x = i then rowS j (cntZ L w) x else 0 := by
    unfold totS rowS
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : lp x = i <;> simp [hx]
  rw [e1]
  simp_rw [mix_row w hne j]
  have : ∀ x : Lab m, (if lp x = i then ∑ p ∈ range L, ((if w p = x ∧ lp (w (p + 1)) = j then (1 : ℤ) else 0) +
      (if w (p + 1) = x ∧ lp (w p) = j then 1 else 0)) else 0) =
      ∑ p ∈ range L, ((if w p = x then (if lp (w p) = i ∧ lp (w (p + 1)) = j then (1 : ℤ) else 0) else 0) +
      (if w (p + 1) = x then (if lp (w (p + 1)) = i ∧ lp (w p) = j then 1 else 0) else 0)) := by
    intro x
    by_cases hx : lp x = i
    · rw [if_pos hx]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : w p = x <;> by_cases h2 : w (p + 1) = x <;> simp_all
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro p _
      by_cases h1 : w p = x <;> by_cases h2 : w (p + 1) = x <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_add_distrib]
  simp


private def mixG (i j a b : Fin 3) : ℤ :=
  (if a = i ∧ b = j then 1 else 0) + (if b = i ∧ a = j then 1 else 0)

private lemma mix_split (F : ℕ → ℤ) (n : ℕ) :
    ∑ p ∈ range (2 * n + 5), F p = F 0 + ∑ j ∈ range n, (F (2 * j + 1) + F (2 * j + 2)) +
      F (2 * n + 1) + F (2 * n + 2) + F (2 * n + 3) + F (2 * n + 4) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [show 2 * (n + 1) + 5 = 2 * n + 5 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show 2 * (n + 1) + 2 = 2 * n + 4 by ring,
      show 2 * (n + 1) + 3 = 2 * n + 5 by ring, show 2 * (n + 1) + 4 = 2 * n + 6 by ring,
      show 2 * n + 5 + 1 = 2 * n + 6 by ring]
    ring

section pattern

variable {k n : ℕ} (hkn : k = n + 2) (q1 q2 : Fin 3) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0)
  (w : ℕ → Lab (k + 1)) (hper : Per (2 * k + 1) w) (hne : ∀ p, w p ≠ w (p + 1))
  (h0 : lp (w 0) = 0)
  (hmid : ∀ p, 1 ≤ p → p ≤ 2 * n + 1 → lp (w p) = if p % 2 = 1 then q1 else q2)
  (hA : lp (w (2 * n + 2)) = 0) (hB : lp (w (2 * n + 3)) = q1) (hC : lp (w (2 * n + 4)) = q2)
include hkn hper hne h0 hmid hA hB hC

private lemma mix_tot_pat (i j : Fin 3) :
    totS i j (cntZ (2 * k + 1) w) = mixG i j 0 q1 + n * (mixG i j q1 q2 + mixG i j q2 q1) +
      mixG i j q1 0 + mixG i j 0 q1 + mixG i j q1 q2 + mixG i j q2 0 := by
  rw [mix_tot w hne i j, show 2 * k + 1 = 2 * n + 5 by omega]
  rw [mix_split (fun p => (if lp (w p) = i ∧ lp (w (p + 1)) = j then (1 : ℤ) else 0) +
      (if lp (w (p + 1)) = i ∧ lp (w p) = j then 1 else 0)) n]
  have e5 : w (2 * n + 4 + 1) = w 0 := by
    have := hper 0; rw [Nat.zero_add] at this; rw [← this]; congr 1; omega
  have m1 : lp (w 1) = q1 := by
    have := hmid 1 le_rfl (by omega); split_ifs at this <;> first | exact this | omega
  have m2 : lp (w (2 * n + 1)) = q1 := by
    have := hmid (2 * n + 1) (by omega) le_rfl; split_ifs at this <;> first | exact this | omega
  have hmidsum : ∑ j' ∈ range n, ((fun p => (if lp (w p) = i ∧ lp (w (p + 1)) = j then (1 : ℤ) else 0) +
      (if lp (w (p + 1)) = i ∧ lp (w p) = j then 1 else 0)) (2 * j' + 1) +
      (fun p => (if lp (w p) = i ∧ lp (w (p + 1)) = j then (1 : ℤ) else 0) +
      (if lp (w (p + 1)) = i ∧ lp (w p) = j then 1 else 0)) (2 * j' + 2)) =
      n * (mixG i j q1 q2 + mixG i j q2 q1) := by
    trans ∑ _j' ∈ range n, (mixG i j q1 q2 + mixG i j q2 q1)
    swap
    · simp
    apply Finset.sum_congr rfl
    intro j' hj'
    have hj := Finset.mem_range.1 hj'
    have a1 : lp (w (2 * j' + 1)) = q1 := by
      have := hmid (2 * j' + 1) (by omega) (by omega); split_ifs at this <;> first | exact this | omega
    have a2 : lp (w (2 * j' + 1 + 1)) = q2 := by
      have := hmid (2 * j' + 1 + 1) (by omega) (by omega); split_ifs at this <;> first | exact this | omega
    have a3 : lp (w (2 * j' + 2 + 1)) = q1 := by
      have := hmid (2 * j' + 2 + 1) (by omega) (by omega); split_ifs at this <;> first | exact this | omega
    simp only [show 2 * j' + 2 = 2 * j' + 1 + 1 by ring] at a3 ⊢
    rw [a1, a2, a3]
    simp only [mixG]
  rw [hmidsum]
  simp only [show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring,
    show 2 * n + 3 + 1 = 2 * n + 4 by ring, e5, h0, m1, m2, hA, hB, hC, Nat.zero_add]
  simp only [mixG]

omit h0 hA in
include hq1 hq2 in
private lemma mix_row_pat (i : Fin 3) (x : Lab (k + 1)) (hx : lp x = 0) :
    rowS i (cntZ (2 * k + 1) w) x =
      (if w 0 = x then ((if q1 = i then (1 : ℤ) else 0) + (if q2 = i then 1 else 0)) else 0) +
      (if w (2 * n + 2) = x then 2 * (if q1 = i then (1 : ℤ) else 0) else 0) := by
  have hnx : ∀ p, 1 ≤ p → p ≤ 2 * n + 1 → w p ≠ x := by
    intro p hp1 hp2 he
    have := hmid p hp1 hp2
    rw [he, hx] at this
    split_ifs at this
    · exact hq1 this.symm
    · exact hq2 this.symm
  have hn3 : w (2 * n + 3) ≠ x := fun he => hq1 (by rw [← hB, he, hx])
  have hn4 : w (2 * n + 4) ≠ x := fun he => hq2 (by rw [← hC, he, hx])
  rw [mix_row w hne i x, show 2 * k + 1 = 2 * n + 5 by omega]
  rw [mix_split (fun p => (if w p = x ∧ lp (w (p + 1)) = i then (1 : ℤ) else 0) +
      (if w (p + 1) = x ∧ lp (w p) = i then 1 else 0)) n]
  have e5 : w (2 * n + 4 + 1) = w 0 := by
    have := hper 0; rw [Nat.zero_add] at this; rw [← this]; congr 1; omega
  have m1 : lp (w 1) = q1 := by
    have := hmid 1 le_rfl (by omega); split_ifs at this <;> first | exact this | omega
  have m2 : lp (w (2 * n + 1)) = q1 := by
    have := hmid (2 * n + 1) (by omega) le_rfl; split_ifs at this <;> first | exact this | omega
  have hmidsum : ∑ j' ∈ range n, ((fun p => (if w p = x ∧ lp (w (p + 1)) = i then (1 : ℤ) else 0) +
      (if w (p + 1) = x ∧ lp (w p) = i then 1 else 0)) (2 * j' + 1) +
      (fun p => (if w p = x ∧ lp (w (p + 1)) = i then (1 : ℤ) else 0) +
      (if w (p + 1) = x ∧ lp (w p) = i then 1 else 0)) (2 * j' + 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro j' hj'
    have hj := Finset.mem_range.1 hj'
    have b1 := hnx (2 * j' + 1) (by omega) (by omega)
    have b2 := hnx (2 * j' + 2) (by omega) (by omega)
    have b3 := hnx (2 * j' + 3) (by omega) (by omega)
    simp only [show 2 * j' + 1 + 1 = 2 * j' + 2 by ring, show 2 * j' + 2 + 1 = 2 * j' + 3 by ring,
      b1, b2, b3, false_and, if_false]
    simp
  rw [hmidsum]
  have b1 := hnx 1 le_rfl (by omega)
  have b2 := hnx (2 * n + 1) (by omega) le_rfl
  simp only [show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * n + 2 + 1 = 2 * n + 3 by ring,
    show 2 * n + 3 + 1 = 2 * n + 4 by ring, e5, Nat.zero_add, m1, m2, hB, hC, b1, b2, hn3, hn4,
    false_and, if_false]
  by_cases c1 : w 0 = x <;> by_cases c2 : w (2 * n + 2) = x <;> by_cases c3 : q1 = i <;>
    by_cases c4 : q2 = i <;> simp [c1, c2, c3, c4]

end pattern

private def mix_okW (q1 q2 : Fin 3) (k0 : ℕ) (a : Fin 4) (l : List Ty) : Bool :=
  let ℓ := 2 * k0 + 1
  let β := seqOf l
  l.length == ℓ && turnB sig1 β ℓ && tp (β 0) == 0 &&
    ((List.range ℓ).all fun j => j == 0 || decide (2 * k0 - 3 < j) ||
      tp (β j) == (if j % 2 = 1 then q1 else q2)) &&
    tp (β (2 * k0 - 2)) == 0 && (β (2 * k0 - 2)).val == a.val &&
    tp (β (2 * k0 - 1)) == q1 && tp (β (2 * k0)) == q2 &&
    ((List.finRange 12).all fun x => decide (visL β ℓ x ≤ k0)) &&
    ((List.range 4).all fun j => tp (lapAt 0 (β 1) (β 0) j) == (if j % 2 = 0 then q1 else q2))

private lemma mix_pat (k : ℕ) (hk : 4 ≤ k) (q1 q2 : Fin 3) (hq1 : q1 ≠ 0) (a : Fin 4)
    (l : List Ty) (hl : mix_okW q1 q2 (k0of k) a l = true) :
    Per (2 * k + 1) (extW 0 k (seqOf l)) ∧ Turning tp sig1 (extW 0 k (seqOf l)) ∧
    (∀ x, vis (2 * k + 1) (extW 0 k (seqOf l)) x ≤ k + 1) ∧
    tp (extW 0 k (seqOf l) 0) = 0 ∧
    (∀ p, 1 ≤ p → p ≤ 2 * k - 3 → tp (extW 0 k (seqOf l) p) = if p % 2 = 1 then q1 else q2) ∧
    (extW 0 k (seqOf l) (2 * k - 2)).val = a.val ∧
    tp (extW 0 k (seqOf l) (2 * k - 2)) = 0 ∧
    tp (extW 0 k (seqOf l) (2 * k - 1)) = q1 ∧ tp (extW 0 k (seqOf l) (2 * k)) = q2 := by
  have hkk : k0of k + 2 * hof k = k := by have := len_eq k hk; omega
  have hk04 : 4 ≤ k0of k := by unfold k0of; split_ifs <;> omega
  simp only [mix_okW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, ht⟩, h0⟩, hmid⟩, hA⟩, hAv⟩, hB⟩, hC⟩, hvis⟩, hlap⟩ := hl
  set β := seqOf l with hβdef
  have hβ : Per (2 * k0of k + 1) β := by
    have := bc_seqOf_per l; rw [hlen] at this; exact this
  have hm : ∀ j, 1 ≤ j → j ≤ 2 * k0of k - 3 → tp (β j) = if j % 2 = 1 then q1 else q2 := by
    intro j hj1 hj2
    rcases hmid j (by omega) with (h | h) | h
    · omega
    · omega
    · exact h
  have h1 : tp (β 1) ≠ 0 := by rw [hm 1 le_rfl (by omega)]; simpa using hq1
  have hsh : ∀ j, 1 ≤ j → j ≤ 2 * k0of k + 2 → extW 0 k β (j + 4 * hof k) = β j :=
    fun j hj hj' => extW_shift 0 k hk β hβ h0 h1 j hj hj'
  refine ⟨extW_per 0 k hk β, extW_turning 0 k hk β hβ h0 h1 (bc_turn ht hβ (by omega)), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [vis_extW 0 k hk β hβ h0 h1]
    have hv1 := lapAt_vis 0 _ _ h0 h1 x
    have hv0 := hvis x
    rw [bc_visL] at hv0
    have : hof k * vis 4 (lapAt 0 (β 1) (β 0)) x ≤ hof k * 1 := Nat.mul_le_mul_left _ hv1
    omega
  · rw [extW_zero 0 k hk β]; exact h0
  · intro p hp1 hp2
    rcases Nat.lt_or_ge p (2 + 4 * hof k) with hp | hp
    · obtain ⟨j, rfl⟩ : ∃ j, p = 1 + j := ⟨p - 1, by omega⟩
      rw [extW_lap 0 k hk β hβ h0 h1 j (by omega), ← (lapAt_per 0 _ _ h0 h1).mod j]
      have := hlap (j % 4) (Nat.mod_lt _ (by norm_num))
      rw [this]
      have : (j % 4) % 2 = j % 2 := Nat.mod_mod_of_dvd j (by norm_num)
      split_ifs <;> first | rfl | omega
    · obtain ⟨j, rfl⟩ : ∃ j, p = j + 4 * hof k := ⟨p - 4 * hof k, by omega⟩
      rw [hsh j (by omega) (by omega), hm j (by omega) (by omega)]
      split_ifs <;> first | rfl | omega
  · rw [show 2 * k - 2 = (2 * k0of k - 2) + 4 * hof k by omega, hsh _ (by omega) (by omega)]
    exact hAv
  · rw [show 2 * k - 2 = (2 * k0of k - 2) + 4 * hof k by omega, hsh _ (by omega) (by omega)]
    exact hA
  · rw [show 2 * k - 1 = (2 * k0of k - 1) + 4 * hof k by omega, hsh _ (by omega) (by omega)]
    exact hB
  · rw [show 2 * k = (2 * k0of k) + 4 * hof k by omega, hsh _ (by omega) (by omega)]
    exact hC


private theorem mix_okY4 : ∀ a : Fin 4, mix_okW 2 1 4 a (mixYL4.getD a.val []) = true := by
  decide +kernel
private theorem mix_okY5 : ∀ a : Fin 4, mix_okW 2 1 5 a (mixYL5.getD a.val []) = true := by
  decide +kernel
private theorem mix_okZ4 : ∀ a : Fin 4, mix_okW 1 2 4 a (mixZL4.getD a.val []) = true := by
  decide +kernel
private theorem mix_okZ5 : ∀ a : Fin 4, mix_okW 1 2 5 a (mixZL5.getD a.val []) = true := by
  decide +kernel

private theorem mix_gen (k : ℕ) (hk : 4 ≤ k) (q1 q2 : Fin 3)
    (hq : (q1 = 2 ∧ q2 = 1) ∨ (q1 = 1 ∧ q2 = 2)) (v : Lab (k + 1)) (a : Fin 4)
    (ha : a.val = v.1.val) (l : List Ty) (hl : mix_okW q1 q2 (k0of k) a l = true)
    (ε tAB tAC : ℤ)
    (hε : 2 * ((if q1 = 2 then (1 : ℤ) else 0) - (if q1 = 1 then 1 else 0)) = ε)
    (hAB : ∀ n : ℕ, mixG 0 1 0 q1 + n * (mixG 0 1 q1 q2 + mixG 0 1 q2 q1) +
      mixG 0 1 q1 0 + mixG 0 1 0 q1 + mixG 0 1 q1 q2 + mixG 0 1 q2 0 = tAB)
    (hAC : ∀ n : ℕ, mixG 0 2 0 q1 + n * (mixG 0 2 q1 q2 + mixG 0 2 q2 q1) +
      mixG 0 2 q1 0 + mixG 0 2 0 q1 + mixG 0 2 q1 q2 + mixG 0 2 q2 0 = tAC)
    (hBC : ∀ n : ℕ, mixG 1 2 0 q1 + n * (mixG 1 2 q1 q2 + mixG 1 2 q2 q1) +
      mixG 1 2 q1 0 + mixG 1 2 0 q1 + mixG 1 2 q1 q2 + mixG 1 2 q2 0 = 2 * (n : ℤ) + 1) :
    ∃ w : ℕ → Lab (k + 1), Mixed k v ε tAB tAC w := by
  have hq1 : q1 ≠ 0 := by rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hq2 : q2 ≠ 0 := by rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨hper, hturn, hvis, h0, hmid, hAv, hA, hB, hC⟩ := mix_pat k hk q1 q2 hq1 a l hl
  obtain ⟨w, hw, hwp⟩ := lift_one (m := k + 1) (extW 0 k (seqOf l)) hper (by omega) hvis
    (2 * k - 2) v.2
  have hwv : w (2 * k - 2) = v := by
    rw [hwp]
    ext
    · exact hAv.trans ha
    · rfl
  have hlp : ∀ p, lp (w p) = tp (extW 0 k (seqOf l) p) := by
    intro p; show tp (w p).1 = _; rw [hw.2.1 p]
  have turn := lift_turning hw hturn
  have hne : ∀ p, w p ≠ w (p + 1) := fun p he => (turn p).1 (by rw [he])
  obtain ⟨n, hkn⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have h0' : lp (w 0) = 0 := by rw [hlp]; exact h0
  have hmid' : ∀ p, 1 ≤ p → p ≤ 2 * n + 1 → lp (w p) = if p % 2 = 1 then q1 else q2 := by
    intro p hp1 hp2; rw [hlp]; exact hmid p hp1 (by omega)
  have hA' : lp (w (2 * n + 2)) = 0 := by
    rw [hlp, show 2 * n + 2 = 2 * k - 2 by omega]; exact hA
  have hB' : lp (w (2 * n + 3)) = q1 := by
    rw [hlp, show 2 * n + 3 = 2 * k - 1 by omega]; exact hB
  have hC' : lp (w (2 * n + 4)) = q2 := by
    rw [hlp, show 2 * n + 4 = 2 * k by omega]; exact hC
  have hwv' : w (2 * n + 2) = v := by rw [show 2 * n + 2 = 2 * k - 2 by omega]; exact hwv
  have hw0 : w 0 ≠ v := by
    intro he
    have := hw.2.2 0 (2 * k - 2) (by omega) (by omega) (he.trans hwv.symm)
    omega
  refine ⟨w, ⟨hw.1, hw.2.2, turn, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    rw [mix_row_pat (hkn := hkn) (q1 := q1) (q2 := q2) (hq1 := hq1) (hq2 := hq2) (w := w)
        (hper := hw.1) (hne := hne) (hmid := hmid') (hB := hB') (hC := hC') 2 x hx,
      mix_row_pat (hkn := hkn) (q1 := q1) (q2 := q2) (hq1 := hq1) (hq2 := hq2) (w := w)
        (hper := hw.1) (hne := hne) (hmid := hmid') (hB := hB') (hC := hC') 1 x hx, hwv', ← hε]
    by_cases hxv : x = v
    · subst hxv
      simp only [hw0, ↓reduceIte]
      ring
    · rw [if_neg (Ne.symm hxv), if_neg hxv, if_neg (Ne.symm hxv)]
      by_cases hx0 : w 0 = x
      · rw [if_pos hx0, if_pos hx0]
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · rw [if_neg hx0, if_neg hx0]; ring
  · rw [mix_tot_pat (hkn := hkn) (q1 := q1) (q2 := q2) (w := w) (hper := hw.1) (hne := hne)
      (h0 := h0') (hmid := hmid') (hA := hA') (hB := hB') (hC := hC') 0 1]
    exact hAB n
  · rw [mix_tot_pat (hkn := hkn) (q1 := q1) (q2 := q2) (w := w) (hper := hw.1) (hne := hne)
      (h0 := h0') (hmid := hmid') (hA := hA') (hB := hB') (hC := hC') 0 2]
    exact hAC n
  · rw [mix_tot_pat (hkn := hkn) (q1 := q1) (q2 := q2) (w := w) (hper := hw.1) (hne := hne)
      (h0 := h0') (hmid := hmid') (hA := hA') (hB := hB') (hC := hC') 1 2, hBC n, hkn]
    push_cast; ring

private theorem mix_lt (k : ℕ) (v : Lab (k + 1)) (hv : lp v = 0) : v.1.val < 4 := by
  have h := congrArg Fin.val hv
  simp only [lp, tp] at h
  omega

private theorem mix_k0 (k : ℕ) : k0of k = 4 ∨ k0of k = 5 := by
  unfold k0of; split_ifs <;> simp

/-- A lift of a Y walk marked at `v`. -/
theorem mixed_Y (k : ℕ) (hk : 4 ≤ k) (v : Lab (k + 1)) (hv : lp v = 0) :
    ∃ w : ℕ → Lab (k + 1), Mixed k v 2 1 3 w := by
  let a : Fin 4 := ⟨v.1.val, mix_lt k v hv⟩
  have hl : mix_okW 2 1 (k0of k) a ((if k0of k = 4 then mixYL4 else mixYL5).getD a.val []) =
      true := by
    rcases mix_k0 k with h | h
    · rw [h, if_pos rfl]; exact mix_okY4 a
    · rw [h, if_neg (by norm_num)]; exact mix_okY5 a
  exact mix_gen k hk 2 1 (Or.inl ⟨rfl, rfl⟩) v a rfl _ hl 2 1 3 (by decide)
    (fun n => by simp [mixG]) (fun n => by simp [mixG]) (fun n => by simp [mixG]; ring)

/-- A lift of a Z walk marked at `v`. -/
theorem mixed_Z (k : ℕ) (hk : 4 ≤ k) (v : Lab (k + 1)) (hv : lp v = 0) :
    ∃ w : ℕ → Lab (k + 1), Mixed k v (-2) 3 1 w := by
  let a : Fin 4 := ⟨v.1.val, mix_lt k v hv⟩
  have hl : mix_okW 1 2 (k0of k) a ((if k0of k = 4 then mixZL4 else mixZL5).getD a.val []) =
      true := by
    rcases mix_k0 k with h | h
    · rw [h, if_pos rfl]; exact mix_okZ4 a
    · rw [h, if_neg (by norm_num)]; exact mix_okZ5 a
  exact mix_gen k hk 1 2 (Or.inr ⟨rfl, rfl⟩) v a rfl _ hl (-2) 3 1 (by decide)
    (fun n => by simp [mixG]) (fun n => by simp [mixG]) (fun n => by simp [mixG]; ring)

end TripartiteOdd
