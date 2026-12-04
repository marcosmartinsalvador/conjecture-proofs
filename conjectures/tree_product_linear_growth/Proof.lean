import Mathlib
import conjectures.tree_product_linear_growth.Statement
import conjectures.tree_product_linear_growth.Core
import conjectures.tree_product_linear_growth.Family
import conjectures.tree_product_linear_growth.FamilySum
import conjectures.tree_product_linear_growth.FamilyEnds
import conjectures.tree_product_linear_growth.Ladder
import conjectures.tree_product_linear_growth.LadderBall
import conjectures.tree_product_linear_growth.LadderGrowth
import conjectures.tree_product_linear_growth.TreeMetric
import conjectures.tree_product_linear_growth.Partition
import conjectures.tree_product_linear_growth.PartitionCount
import conjectures.tree_product_linear_growth.PartitionChain
import conjectures.tree_product_linear_growth.Induction

/-!
# Proof of `Claim`: Conjecture 14 of arXiv:2210.13720 is false

The whole disproof of `PROOF.md`, machine-checked. The graph is
`ladder (S M n) (atomsAt M n 0)`: a base path with a second path (a rung) over every atom of
the family of `PROOF.md`, section 1, with `n = g + 2` generations and `M` large.

Where each part of `PROOF.md` is proved (see also `LEAN.md`):
* `Ladder.lean`, `LadderBall.lean`, `LadderGrowth.lean`: the graph, and its growth `45 r`
  from two counting facts about the family (section 2, (G1) to (G4));
* `Family.lean`, `FamilySum.lean`, `FamilyEnds.lean`: the family and the two counting facts
  ((G2) and (G3));
* `TreeMetric.lean`: paths in a tree, by distances;
* `Partition.lean`, `PartitionCount.lean`, `PartitionChain.lean`: what a tree-partition gives
  along the base path (section 3, (T1) to (T3), and Step 1 of Lemma L);
* `Core.lean`: the one-dimensional core of Lemma L (the part that was checked first);
* `Induction.lean`: Lemma L for an atom, Lemmas 2 and 3, and the final count (sections 4
  to 6);
* this file: the assembly.
-/

namespace TPLG

/-- In a connected graph the ball of `Statement.lean` is the metric ball. -/
theorem closedBall_eq_dist {W : Type} (T : SimpleGraph W) (hT : T.Connected) (t : W) (r : ℕ) :
    closedBall T t r = {w | T.dist t w ≤ r} := by
  ext w
  simp only [closedBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.dist_le p).trans hp
  · intro hw
    obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist t w
    exact ⟨p, hp ▸ hw⟩

/-- A representation in `T ⊠ K_g` gives a tree-partition of width `g + 1` and growth
`⌈h⌉₊ + 1`. -/
theorem treePartition_of_hasTreeProduct {V : Type} (G : SimpleGraph V) (g : ℕ) (h : ℝ)
    (H : HasTreeProduct G g h) : Nonempty (TreePartition G (g + 1) (⌈h⌉₊ + 1)) := by
  obtain ⟨W, T, hT, hgr, f, hinj, hadj⟩ := H
  refine ⟨TreePartition.mk W T hT ?_ (fun v => ((f v).1, Fin.castSucc (f v).2)) ?_ ?_⟩
  · intro t r hr
    obtain ⟨hfin, hcard⟩ := hgr t r hr
    rw [closedBall_eq_dist T hT.connected] at hfin hcard
    refine ⟨hfin, ?_⟩
    have h1 : h ≤ ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil h]
    have h2 : ({w | T.dist t w ≤ r}.ncard : ℝ) ≤ ((⌈h⌉₊ + 1 : ℕ) : ℝ) * r :=
      hcard.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg r))
    exact_mod_cast h2
  · intro u v huv
    simp only [Prod.mk.injEq] at huv
    exact hinj (Prod.ext huv.1 (Fin.castSucc_injective _ huv.2))
  · intro u v huv
    exact (hadj u v huv).2.1

/-- The contradiction, for width `g` and tree growth `h` (both at least 1). -/
theorem no_treePartition (g h : ℕ) (hg : 1 ≤ g) (hh : 1 ≤ h) :
    let K := g * h
    let k := 528 * K
    let M := 64 * g * k * K
    ∀ _tp : TreePartition (ladder (S M (g + 1)) (atomsAt M (g + 1) 0)) g h, False := by
  intro K k M tp
  have hM : 1 ≤ M := by
    have : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 1 ≤ k := by omega
    have : 1 ≤ 64 * g := by omega
    exact Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  have hA : ∀ A ∈ atomsAt M (g + 1) 0, A.1 + A.2 ≤ S M (g + 1) := by
    intro A hA
    have := atomsAt_range M hM (g + 1) 0 A hA
    omega
  refine induction_main g h k M hg hh (Nat.le_of_lt (Nat.lt_two_pow_self)) le_rfl
    (fun p d => ∃ y z, p = pseq tp y z ∧ d = dseq tp y z)
    (fun x1 x2 => tp.T.dist (beta tp x1) (beta tp x2)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro p d ⟨y, z, rfl, rfl⟩ x hx
    exact tp_loc tp y z x hx
  · rintro p d ⟨y, z, rfl, rfl⟩ u v lam R huv hv hlam hR
    exact tp_count tp y z u v lam R huv hv hlam hR
  · rintro p d ⟨y, z, rfl, rfl⟩ x1 x2 h12
    obtain ⟨y', z', hyz⟩ := tp_clamp tp y z x1 x2 h12
    exact ⟨dseq tp y' z', y', z', funext fun x => (hyz x).symm, rfl⟩
  · rintro p d ⟨y, z, rfl, rfl⟩ q 𝒞 hsub hch hcov
    exact tp_chain tp hA y z q 𝒞 hsub hch hcov
  · intro x1 x2
    obtain ⟨h1, h2⟩ := tp_dist tp x1 x2
    refine ⟨_, _, ⟨beta tp x1, beta tp x2, rfl, rfl⟩, ?_⟩
    rw [h1, h2, Nat.add_zero]
  · intro x0 r hr
    exact tp_ball tp (beta tp x0) r hr

/-- Growth `45 r` of the ladder of the family. -/
theorem ladder_growthAtMost (M n : ℕ) (hM : 1 ≤ M) :
    GrowthAtMost (ladder (S M n) (atomsAt M n 0)) 45 := by
  intro v r hr
  refine ⟨Set.toFinite _, ?_⟩
  have := ladder_growth (S M n) (atomsAt M n 0)
    (fun u w huw => sum_len_window M hM n 0 u w huw)
    (fun r u hr => count_ends_window M hM n 0 r u hr) v r hr
  exact_mod_cast this

theorem first_part (g : ℕ) (h : ℝ) : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧ GrowthAtMost G 45 ∧ ¬ HasTreeProduct G g h := by
  set g' := g + 1
  set h' := ⌈h⌉₊ + 1
  set K := g' * h'
  set k := 528 * K
  set M := 64 * g' * k * K
  have hM : 1 ≤ M := by
    have : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 1 ≤ k := by omega
    exact Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  refine ⟨LVert (S M (g' + 1)) (atomsAt M (g' + 1) 0), inferInstance,
    ladder (S M (g' + 1)) (atomsAt M (g' + 1) 0), ?_, ladder_growthAtMost M (g' + 1) hM, ?_⟩
  · apply ladder_connected
    intro A hA
    have := atomsAt_range M hM (g' + 1) 0 A hA
    omega
  · intro H
    obtain ⟨tp⟩ := treePartition_of_hasTreeProduct _ g h H
    exact no_treePartition g' h' (by omega) (by omega) tp

end TPLG

open TPLG in
theorem result : Claim := by
  refine ⟨first_part, ?_⟩
  rintro ⟨gf, hf, H⟩
  obtain ⟨V, hV, G, _, hG, hno⟩ := first_part (gf 45) (hf 45)
  exact hno (H 45 (by norm_num) V G hG)
