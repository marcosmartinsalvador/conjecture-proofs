import conjectures.tripartite_odd.SplitCore
import conjectures.tripartite_odd.Walks

/-!
# The splitting lemma for periodic words (PROOF.md, section 1)

Groups are the elements of a finite type `G`; `gp g` is the part of the group `g` and `n g`
its size. A family of closed walks of length `L` on the groups, each with `L` different
groups, turning everywhere, and using every pair of groups in different parts as often as
the product of their sizes, gives a decomposition of the complete tripartite graph whose
parts have the total sizes of their groups.
-/

namespace TripartiteOdd

open Finset

private lemma split_fin3 (p : Fin 3) (h0 : ¬ p = 0) (h1 : ¬ p = 1) : p = 2 := by
  revert p; decide

private lemma split_succ {G : Type} {L : ℕ} [NeZero L] {f : ℕ → G} (hf : Per L f) (i : Fin L) :
    f (i + 1 : Fin L).val = f (i.val + 1) := by
  rw [Fin.val_add, ← hf.mod (i.val + 1)]
  congr 1
  rw [Fin.val_one', Nat.add_mod_mod]

private lemma split_modadd {G : Type} {L : ℕ} {f : ℕ → G} (hf : Per L f) (a : ℕ) :
    f (a % L + 1) = f (a + 1) := by
  rw [← hf.mod (a % L + 1), ← hf.mod (a + 1), Nat.mod_add_mod]

private lemma split_succ2 {G : Type} {L : ℕ} [NeZero L] {f : ℕ → G} (hf : Per L f) (i : Fin L) :
    f ((i + 1 : Fin L) + 1 : Fin L).val = f (i.val + 2) := by
  rw [split_succ hf, Fin.val_add, Fin.val_one', Nat.add_mod_mod, split_modadd hf]

section Lbl

variable {G : Type} [Fintype G] (gp : G → Fin 3) (n : G → ℕ)

/-- The labels of the groups in part `p`. -/
private def split_Lbl (p : Fin 3) : Finset (G × ℕ) :=
  ((Finset.univ.filter fun g => gp g = p).sigma fun g => Finset.range (n g)).map
    (Equiv.sigmaEquivProd G ℕ).toEmbedding

private lemma split_mem_Lbl (p : Fin 3) (x : G × ℕ) :
    x ∈ split_Lbl gp n p ↔ gp x.1 = p ∧ x.2 < n x.1 := by
  unfold split_Lbl
  rw [Finset.mem_map_equiv]
  simp

private lemma split_card_Lbl (p : Fin 3) :
    (split_Lbl gp n p).card = ∑ g, (if gp g = p then n g else 0) := by
  unfold split_Lbl
  rw [Finset.card_map, Finset.card_sigma, ← Finset.sum_filter]
  simp

variable {r s t : ℕ} (e0 : {x // x ∈ split_Lbl gp n 0} ≃ Fin r)
  (e1 : {x // x ∈ split_Lbl gp n 1} ≃ Fin s) (e2 : {x // x ∈ split_Lbl gp n 2} ≃ Fin t)

private def split_toV (x : G × ℕ) (hx : x.2 < n x.1) : V r s t :=
  if h0 : gp x.1 = 0 then Sum.inl (e0 ⟨x, (split_mem_Lbl gp n 0 x).2 ⟨h0, hx⟩⟩)
  else if h1 : gp x.1 = 1 then Sum.inr (Sum.inl (e1 ⟨x, (split_mem_Lbl gp n 1 x).2 ⟨h1, hx⟩⟩))
  else Sum.inr (Sum.inr (e2 ⟨x, (split_mem_Lbl gp n 2 x).2 ⟨split_fin3 _ h0 h1, hx⟩⟩))

private lemma split_part_toV (x : G × ℕ) (hx : x.2 < n x.1) :
    part (split_toV gp n e0 e1 e2 x hx) = gp x.1 := by
  unfold split_toV
  split_ifs with h0 h1
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [split_fin3 _ h0 h1]; rfl

set_option linter.unnecessarySimpa false in
private lemma split_toV_inj (x y : G × ℕ) (hx : x.2 < n x.1) (hy : y.2 < n y.1)
    (h : split_toV gp n e0 e1 e2 x hx = split_toV gp n e0 e1 e2 y hy) : x = y := by
  unfold split_toV at h
  split_ifs at h <;> simpa using h

private lemma split_toV_surj (u : V r s t) :
    ∃ x : G × ℕ, ∃ hx : x.2 < n x.1, split_toV gp n e0 e1 e2 x hx = u := by
  rcases u with v | v | v
  · obtain ⟨⟨x, hm⟩, he⟩ := e0.surjective v
    have hm' := (split_mem_Lbl gp n 0 x).1 hm
    exact ⟨x, hm'.2, by simp [split_toV, hm'.1, he]⟩
  · obtain ⟨⟨x, hm⟩, he⟩ := e1.surjective v
    have hm' := (split_mem_Lbl gp n 1 x).1 hm
    exact ⟨x, hm'.2, by simp [split_toV, hm'.1, he]⟩
  · obtain ⟨⟨x, hm⟩, he⟩ := e2.surjective v
    have hm' := (split_mem_Lbl gp n 2 x).1 hm
    exact ⟨x, hm'.2, by simp [split_toV, hm'.1, he]⟩

end Lbl

private lemma split_idx_lt {G ι : Type} [Fintype G] [DecidableEq G] [Fintype ι] {L : ℕ}
    [NeZero L] (gp : G → Fin 3) (n : G → ℕ) (c : ι → Fin L → G) (idx : ι × Fin L → ℕ)
    (hpart : ∀ k i, gp (c k i) ≠ gp (c k (i + 1)))
    (hE : ∀ x y : G × ℕ, gp x.1 ≠ gp y.1 →
      Ecount c idx x y = (if x.2 < n x.1 then 1 else 0) * (if y.2 < n y.1 then 1 else 0))
    (o : ι × Fin L) : idx o < n (c o.1 o.2) := by
  have h := hE (lab c idx o) (lab c idx (nx o)) (hpart o.1 o.2)
  have hpos : 0 < Ecount c idx (lab c idx o) (lab c idx (nx o)) := by
    unfold Ecount
    exact Finset.card_pos.mpr ⟨o, by simp⟩
  by_contra hc
  have : ¬ (lab c idx o).2 < n (lab c idx o).1 := hc
  rw [h] at hpos
  simp only [this, ↓reduceIte, zero_mul] at hpos
  exact lt_irrefl 0 hpos

theorem splitting_seq {G ι : Type} [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (gp : G → Fin 3) (n : G → ℕ) (σ : G → G → Bool) (w : ι → ℕ → G)
    (hper : ∀ k, Per L (w k))
    (hinj : ∀ k i j, i < L → j < L → w k i = w k j → i = j)
    (hturn : ∀ k, Turning gp σ (w k))
    (hcount : ∀ g h, gp g ≠ gp h → ∑ k, ecnt L (w k) g h = n g * n h)
    {r s t : ℕ} (hr : ∑ g, (if gp g = 0 then n g else 0) = r)
    (hs : ∑ g, (if gp g = 1 then n g else 0) = s)
    (ht : ∑ g, (if gp g = 2 then n g else 0) = t) :
    HasCycleDecomposition L r s t := by
  -- Step 1: words on `Fin L`.
  let c : ι → Fin L → G := fun k i => w k i.val
  have hc1 : ∀ k (i : Fin L), c k (i + 1) = w k (i.val + 1) := fun k i => split_succ (hper k) i
  have hcinj : ∀ k, Function.Injective (c k) := fun k i j h =>
    Fin.ext (hinj k i.val j.val i.isLt j.isLt h)
  have hpart : ∀ k i, gp (c k i) ≠ gp (c k (i + 1)) := by
    intro k i
    rw [hc1]
    exact (hturn k i.val).1
  have hσ : ∀ k i, σ (c k i) (c k (i - 1)) ≠ σ (c k i) (c k (i + 1)) := by
    intro k i
    obtain ⟨j, rfl⟩ : ∃ j : Fin L, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
    rw [add_sub_cancel_right]
    have h2 : c k (j + 1 + 1) = w k (j.val + 2) := split_succ2 (hper k) j
    rw [h2, hc1]
    exact (hturn k j.val).2
  have hcnt : ∀ g h, gp g ≠ gp h →
      (Finset.univ.filter fun o : ι × Fin L =>
        (c o.1 o.2 = g ∧ c o.1 (o.2 + 1) = h) ∨ (c o.1 o.2 = h ∧ c o.1 (o.2 + 1) = g)).card
        = n g * n h := by
    intro g h hgh
    rw [← hcount g h hgh, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hc1]
    unfold ecnt edge
    exact Fin.sum_univ_eq_sum_range
      (fun i => if (w k i = g ∧ w k (i + 1) = h) ∨ (w k i = h ∧ w k (i + 1) = g) then 1 else 0) L
  -- Step 2.
  obtain ⟨idx, hE⟩ := split_core hL gp n c σ hcinj hpart hσ hcnt
  have hl : ∀ o, (lab c idx o).2 < n (lab c idx o).1 := split_idx_lt gp n c idx hpart hE
  -- Step 3.
  let e0 : {x // x ∈ split_Lbl gp n 0} ≃ Fin r :=
    (split_Lbl gp n 0).equivFin.trans (finCongr ((split_card_Lbl gp n 0).trans hr))
  let e1 : {x // x ∈ split_Lbl gp n 1} ≃ Fin s :=
    (split_Lbl gp n 1).equivFin.trans (finCongr ((split_card_Lbl gp n 1).trans hs))
  let e2 : {x // x ∈ split_Lbl gp n 2} ≃ Fin t :=
    (split_Lbl gp n 2).equivFin.trans (finCongr ((split_card_Lbl gp n 2).trans ht))
  let toV := split_toV gp n e0 e1 e2
  have sym2_iff : ∀ (x y x' y' : G × ℕ) (hx : x.2 < n x.1) (hy : y.2 < n y.1)
      (hx' : x'.2 < n x'.1) (hy' : y'.2 < n y'.1),
      s(toV x hx, toV y hy) = s(toV x' hx', toV y' hy') ↔
        (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
    intro x y x' y' hx hy hx' hy'
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨split_toV_inj gp n e0 e1 e2 _ _ _ _ h1,
          split_toV_inj gp n e0 e1 e2 _ _ _ _ h2⟩
      · exact Or.inr ⟨split_toV_inj gp n e0 e1 e2 _ _ _ _ h1,
          split_toV_inj gp n e0 e1 e2 _ _ _ _ h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  -- Step 4.
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C : Fin (Fintype.card ι) → Fin L → V r s t :=
    fun k i => toV (lab c idx (e k, i)) (hl (e k, i))
  refine ⟨Fintype.card ι, C, ?_, ?_, ?_⟩
  · intro k i j hij
    have := split_toV_inj gp n e0 e1 e2 _ _ _ _ hij
    exact hcinj (e k) (congrArg Prod.fst this)
  · intro k i
    simp only [C, toV]
    rw [split_part_toV, split_part_toV]
    exact hpart (e k) i
  · intro u v huv
    obtain ⟨x, hx, rfl⟩ := split_toV_surj gp n e0 e1 e2 u
    obtain ⟨y, hy, rfl⟩ := split_toV_surj gp n e0 e1 e2 v
    rw [split_part_toV, split_part_toV] at huv
    have h1 := hE x y huv
    simp only [hx, hy, ↓reduceIte, mul_one] at h1
    unfold Ecount at h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have key : ∀ q : Fin (Fintype.card ι) × Fin L,
        s(C q.1 q.2, C q.1 (q.2 + 1)) = s(toV x hx, toV y hy) ↔ (e q.1, q.2) = a := by
      intro q
      refine (sym2_iff _ _ _ _ _ _ _ _).trans ?_
      have hm := Finset.ext_iff.mp ha (e q.1, q.2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hm
      rw [← hm]
      rfl
    refine ⟨(e.symm a.1, a.2), ?_, ?_⟩
    · exact (key _).mpr (by simp)
    · intro q hq
      replace hq := (key q).mp hq
      rw [← hq]
      simp

end TripartiteOdd
