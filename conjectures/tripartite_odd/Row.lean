import conjectures.tripartite_odd.Forest

/-!
# One row is a combination of moves (PROOF.md, section 4)
-/

open Finset

namespace TripartiteOdd

private def row_r (K : ℕ) (u y : Ty) : Ty := par0 K u (par0 K u y)
private def row_s (K : ℕ) (u y : Ty) : ℤ :=
  if par0 K u y = y then 1 else if par0 K u (par0 K u y) = par0 K u y then -1 else 1
private def row_g (u y : Ty) : Bool := xor (decide (tp y = 1)) (sig1 u y)

private theorem row_f1 (K : ℕ) (hK : K = 4 ∨ K = 5) :
    ∀ u y : Ty, tp y ≠ tp u → tp (par0 K u y) ≠ tp u := by
  rcases hK with rfl | rfl <;> decide +kernel
private theorem row_f2 (K : ℕ) (hK : K = 4 ∨ K = 5) :
    ∀ u y : Ty, tp y ≠ tp u → par0 K u y = y →
      par0 K u (kid0 K u y) = y ∧ kid0 K u y ≠ y ∧ tp (kid0 K u y) ≠ tp u := by
  rcases hK with rfl | rfl <;> decide +kernel
private theorem row_f3 (K : ℕ) (hK : K = 4 ∨ K = 5) :
    ∀ u y : Ty, tp y ≠ tp u → row_s K u y = sgnZ sig1 u y * sgnZ sig1 u (row_r K u y) := by
  rcases hK with rfl | rfl <;> decide +kernel
private theorem row_f4 (K : ℕ) (hK : K = 4 ∨ K = 5) :
    ∀ u y y' : Ty, tp u ≠ 0 → tp y ≠ tp u → tp y' ≠ tp u → row_r K u y = row_r K u y' := by
  rcases hK with rfl | rfl <;> decide +kernel
private theorem row_f5 (K : ℕ) (hK : K = 4 ∨ K = 5) :
    ∀ u y y' : Ty, tp u = 0 → tp y ≠ tp u → tp y' ≠ tp u →
      (row_r K u y = row_r K u y' ↔ row_g u y = row_g u y') := by
  rcases hK with rfl | rfl <;> decide +kernel


private theorem row_k0 (k : ℕ) : k0of k = 4 ∨ k0of k = 5 := by
  unfold k0of; split_ifs <;> simp

/-- One label outside the part of `u`: moving it to clone `0`, minus the signed correction
at its root, costs four words. -/
private theorem row_one (k : ℕ) (hk : 4 ≤ k) (u : Ty) (j : ZMod (k + 1)) (hj : j ≠ 0)
    (y : Ty) (hy : tp y ≠ tp u) (c : ZMod (k + 1)) :
    Gen (2 * k + 1) (WA k) 4 (fun a b =>
      (eU (u, j) (y, c) a b - eU (u, (0 : ZMod (k + 1))) (y, c) a b) -
        row_s (k0of k) u y * (eU (u, j) (row_r (k0of k) u y, 0) a b -
          eU (u, (0 : ZMod (k + 1))) (row_r (k0of k) u y, 0) a b)) := by
  have hK := row_k0 k
  by_cases h0 : par0 (k0of k) u y = y
  · obtain ⟨hp, hne, ht⟩ := row_f2 _ hK u y hy h0
    have hne' : par0 (k0of k) u (kid0 (k0of k) u y) ≠ kid0 (k0of k) u y := by
      rw [hp]; exact fun h => hne h.symm
    have m1 := move_gen k hk u _ ht hne' j 0 c hj
    have m2 := move_gen k hk u _ ht hne' j 0 0 hj
    refine Gen.congr (Gen.sub m1 m2) ?_
    intro a b
    simp only [row_s, row_r, h0, hp, ↓reduceIte]
    ring
  · by_cases h1 : par0 (k0of k) u (par0 (k0of k) u y) = par0 (k0of k) u y
    · have m1 := move_gen k hk u y hy h0 j c 0 hj
      refine Gen.mono (Gen.congr m1 ?_) (by norm_num)
      intro a b
      simp only [row_s, row_r, h0, h1, ↓reduceIte]
      ring
    · have m1 := move_gen k hk u y hy h0 j c 0 hj
      have m2 := move_gen k hk u _ (row_f1 _ hK u y hy) h1 j 0 0 hj
      refine Gen.congr (Gen.sub m1 m2) ?_
      intro a b
      simp only [row_s, row_r, h0, h1, ite_false]
      ring

/-- The two trees of a link at a type of part 0 carry signed sum zero. -/
private theorem row_half (k : ℕ) (u : Ty) (hu : tp u = 0) (d : Lab (k + 1) → ℤ)
    (hs : ∀ y, lp y = tp u → d y = 0)
    (hb : ∑ y : Lab (k + 1), sgnZ sig1 u y.1 * d y = 0)
    (ha : ∑ y : Lab (k + 1), (if lp y = 1 then d y else 0) =
      ∑ y : Lab (k + 1), (if lp y = 2 then d y else 0)) (b : Bool) :
    ∑ y : Lab (k + 1), (if row_g u y.1 = b then sgnZ sig1 u y.1 * d y else 0) = 0 := by
  have key : ∀ y : Lab (k + 1),
      2 * (if row_g u y.1 = b then sgnZ sig1 u y.1 * d y else 0) =
        sgnZ sig1 u y.1 * d y + (if b then 1 else -1) *
          ((if lp y = 1 then d y else 0) - (if lp y = 2 then d y else 0)) := by
    intro y
    have h3 : tp y.1 = 0 ∨ tp y.1 = 1 ∨ tp y.1 = 2 := by
      generalize tp y.1 = t; fin_cases t <;> simp
    rcases h3 with h | h | h
    · have : d y = 0 := hs y (by rw [hu]; exact h)
      simp [this]
    · simp only [row_g, lp, sgnZ, h]
      cases sig1 u y.1 <;> cases b <;> simp <;> ring
    · simp only [row_g, lp, sgnZ, h]
      cases sig1 u y.1 <;> cases b <;> simp <;> ring
  have hsum := Finset.sum_congr (s₁ := (univ : Finset (Lab (k + 1)))) rfl (fun y _ => key y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hb, ha] at hsum
  linarith

/-- The correction terms cancel. -/
private theorem row_cancel (k : ℕ) (u : Ty) (d : Lab (k + 1) → ℤ)
    (hs : ∀ y, lp y = tp u → d y = 0)
    (hb : ∑ y : Lab (k + 1), sgnZ sig1 u y.1 * d y = 0)
    (ha : tp u = 0 → ∑ y : Lab (k + 1), (if lp y = 1 then d y else 0) =
      ∑ y : Lab (k + 1), (if lp y = 2 then d y else 0)) (f : Ty → ℤ) :
    ∑ y : Lab (k + 1), d y * (row_s (k0of k) u y.1 * f (row_r (k0of k) u y.1)) = 0 := by
  have hK := row_k0 k
  set r := row_r (k0of k) u
  have e1 : ∀ y : Lab (k + 1), d y * (row_s (k0of k) u y.1 * f (r y.1)) =
      ∑ ρ : Ty, f ρ * (if r y.1 = ρ then d y * row_s (k0of k) u y.1 else 0) := by
    intro y
    rw [Finset.sum_eq_single (r y.1)]
    · simp; ring
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · simp
  rw [Finset.sum_congr rfl (fun y _ => e1 y), Finset.sum_comm]
  refine Finset.sum_eq_zero (fun ρ _ => ?_)
  rw [← Finset.mul_sum]
  -- the coefficient at the root `ρ`
  have e2 : ∀ y : Lab (k + 1), (if r y.1 = ρ then d y * row_s (k0of k) u y.1 else 0) =
      sgnZ sig1 u ρ * (if r y.1 = ρ then sgnZ sig1 u y.1 * d y else 0) := by
    intro y
    by_cases hy : tp y.1 = tp u
    · simp [hs y hy]
    · split_ifs with hr
      · rw [row_f3 _ hK u y.1 hy, show row_r (k0of k) u y.1 = ρ from hr]
        ring
      · ring
  rw [Finset.sum_congr rfl (fun y _ => e2 y), ← Finset.mul_sum]
  suffices hQ : ∑ y : Lab (k + 1), (if r y.1 = ρ then sgnZ sig1 u y.1 * d y else 0) = 0 by
    rw [hQ]; ring
  by_cases hex : ∃ y0 : Ty, tp y0 ≠ tp u ∧ r y0 = ρ
  · obtain ⟨y0, h0, hr0⟩ := hex
    by_cases hu : tp u = 0
    · refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_))
        (row_half k u hu d hs hb (ha hu) (row_g u y0))
      by_cases hy : tp y.1 = tp u
      · simp [hs y hy]
      · have hiff := row_f5 _ hK u y.1 y0 hu hy h0
        rw [← hr0]
        exact if_congr hiff rfl rfl
    · refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_)) hb
      by_cases hy : tp y.1 = tp u
      · simp [hs y hy]
      · have hr : r y.1 = ρ := by rw [← hr0]; exact row_f4 _ hK u y.1 y0 hu hy h0
        simp only [hr, ↓reduceIte]
  · refine Finset.sum_eq_zero (fun y _ => ?_)
    by_cases hy : tp y.1 = tp u
    · simp [hs y hy]
    · have : r y.1 ≠ ρ := fun h => hex ⟨y.1, hy, h⟩
      simp [this]

/-- A row `d` at the label `(u, j)`, `j ≠ 0`: it vanishes on the part of `u`, it is
balanced, and at a type of part 0 its totals towards parts 1 and 2 agree. Moving it to
clone `0` costs at most four words for every unit. -/
theorem row_gen (k : ℕ) (hk : 4 ≤ k) (u : Ty) (j : ZMod (k + 1)) (hj : j ≠ 0)
    (d : Lab (k + 1) → ℤ) (hs : ∀ y, lp y = tp u → d y = 0)
    (hb : ∑ y : Lab (k + 1), sgnZ sig1 u y.1 * d y = 0)
    (ha : tp u = 0 → ∑ y : Lab (k + 1), (if lp y = 1 then d y else 0) =
      ∑ y : Lab (k + 1), (if lp y = 2 then d y else 0)) :
    Gen (2 * k + 1) (WA k) (4 * ∑ y, (d y).natAbs)
      (fun a b => ∑ y, d y * (eU (u, j) y a b - eU (u, (0 : ZMod (k + 1))) y a b)) := by
  have hG : Gen (2 * k + 1) (WA k) (∑ y : Lab (k + 1), 4 * (d y).natAbs) (fun a b =>
      ∑ y : Lab (k + 1), d y * ((eU (u, j) y a b - eU (u, (0 : ZMod (k + 1))) y a b) -
        row_s (k0of k) u y.1 * (eU (u, j) (row_r (k0of k) u y.1, 0) a b -
          eU (u, (0 : ZMod (k + 1))) (row_r (k0of k) u y.1, 0) a b))) := by
    refine Gen.sum univ _ _ (fun y _ => ?_)
    by_cases hy : tp y.1 = tp u
    · have hd := hs y hy
      refine Gen.mono (Gen.congr (Gen.zero (L := 2 * k + 1) (W := WA k)) ?_) (Nat.zero_le _)
      intro a b
      simp [hd]
    · have h := Gen.smul (row_one k hk u j hj y.1 hy y.2) (d y)
      refine Gen.mono h (le_of_eq (mul_comm _ _))
  rw [Finset.mul_sum]
  refine Gen.congr hG ?_
  intro a b
  have hc := row_cancel k u d hs hb ha
    (fun ρ => eU (u, j) (ρ, (0 : ZMod (k + 1))) a b - eU (u, (0 : ZMod (k + 1))) (ρ, 0) a b)
  simp only [mul_sub, Finset.sum_sub_distrib] at hc ⊢
  rw [hc, sub_zero]

end TripartiteOdd
