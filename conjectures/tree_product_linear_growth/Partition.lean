import Mathlib
import conjectures.tree_product_linear_growth.Ladder
import conjectures.tree_product_linear_growth.TreeMetric
import conjectures.tree_product_linear_growth.Family

/-!
Tree-partitions of the graph `ladder L 𝒜` (`PROOF.md`, section 3 and the start of section 4):
the two sequences `pseq`, `dseq` along the base path that a tree-partition and a tree path
`y .. z` give, and their elementary properties ((T1), (T2), (P0), (P1)).
-/

namespace TPLG

/-- A tree-partition of `G` of width at most `g` on a tree in which every ball of radius
`r ≥ 1` has at most `h * r` nodes. (`f` is the injective map into `T ⊠ K_g`.) -/
structure TreePartition {V : Type} (G : SimpleGraph V) (g h : ℕ) where
  W : Type
  T : SimpleGraph W
  isTree : T.IsTree
  growth : ∀ (t : W) (r : ℕ), 1 ≤ r →
    {w : W | T.dist t w ≤ r}.Finite ∧ {w : W | T.dist t w ≤ r}.ncard ≤ h * r
  f : V → W × Fin g
  inj : Function.Injective f
  adj : ∀ u v, G.Adj u v → (f u).1 = (f v).1 ∨ T.Adj (f u).1 (f v).1

variable {L : ℕ} {𝒜 : Finset (ℕ × ℕ)} {g h : ℕ}

/-- The node of the base vertex `x` (of `min x L`, so that it is defined for every `x`). -/
def beta (tp : TreePartition (ladder L 𝒜) g h) (x : ℕ) : tp.W :=
  (tp.f (baseV L 𝒜 (min x L) (Nat.min_le_right x L))).1

/-- `p(x)` of `PROOF.md`, section 4, for the tree path from `y` to `z`. -/
noncomputable def pseq (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (x : ℕ) : ℕ :=
  proj tp.T y z (beta tp x)

/-- `d(x)` of `PROOF.md`, section 4, for the tree path from `y` to `z`. -/
noncomputable def dseq (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (x : ℕ) : ℕ :=
  off tp.T y z (beta tp x)

/-- `beta` at a base vertex `x ≤ L`. -/
theorem beta_eq (tp : TreePartition (ladder L 𝒜) g h) (x : ℕ) (hx : x ≤ L) :
    beta tp x = (tp.f (baseV L 𝒜 x hx)).1 := by
  have key : ∀ a (ha : a = x) (p : a ≤ L),
      (tp.f (baseV L 𝒜 a p)).1 = (tp.f (baseV L 𝒜 x hx)).1 := by
    rintro a rfl p; rfl
  exact key _ (min_eq_left hx) _

/-- (P1) along the base path. -/
theorem tp_loc (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (x : ℕ) (hx : x < L) :
    (pseq tp y z (x + 1) ≤ pseq tp y z x + 1 ∧ pseq tp y z x ≤ pseq tp y z (x + 1) + 1) ∧
    (pseq tp y z (x + 1) ≠ pseq tp y z x → dseq tp y z x = 0 ∧ dseq tp y z (x + 1) = 0) ∧
    (dseq tp y z (x + 1) ≤ dseq tp y z x + 1 ∧ dseq tp y z x ≤ dseq tp y z (x + 1) + 1) := by
  have hadj : (ladder L 𝒜).Adj (baseV L 𝒜 x hx.le) (baseV L 𝒜 (x + 1) hx) := by
    show LV.adj (LV.base x) (LV.base (x + 1))
    exact Or.inl rfl
  have hst := proj_off_step tp.isTree y z (tp.adj _ _ hadj)
  unfold pseq dseq
  rw [beta_eq tp x hx.le, beta_eq tp (x + 1) hx]
  exact ⟨hst.1, hst.2.2, hst.2.1⟩

/-- Restricting the tree path to the part between the projections of two base vertices clamps
and shifts `pseq`. -/
theorem tp_clamp (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (x1 x2 : ℕ)
    (h12 : pseq tp y z x1 ≤ pseq tp y z x2) :
    ∃ y' z' : tp.W, ∀ x, pseq tp y' z' x =
      min (max (pseq tp y z x) (pseq tp y z x1)) (pseq tp y z x2) - pseq tp y z x1 := by
  have h2 : pseq tp y z x2 ≤ tp.T.dist y z := proj_le tp.isTree y z _
  obtain ⟨w1, hp1, ho1⟩ := exists_node tp.isTree y z (pseq tp y z x1) (h12.trans h2)
  obtain ⟨w2, hp2, ho2⟩ := exists_node tp.isTree y z (pseq tp y z x2) h2
  refine ⟨w1, w2, fun x => ?_⟩
  have := proj_sub tp.isTree y z w1 w2 ho1 ho2 (by rw [hp1, hp2]; exact h12) (beta tp x)
  rw [hp1, hp2] at this
  exact this

/-- (P0) for the path between the nodes of two base vertices. -/
theorem tp_dist (tp : TreePartition (ladder L 𝒜) g h) (x1 x2 : ℕ) :
    pseq tp (beta tp x1) (beta tp x2) x1 = 0 ∧
    pseq tp (beta tp x1) (beta tp x2) x2 = tp.T.dist (beta tp x1) (beta tp x2) := by
  exact ⟨proj_left tp.isTree _ _, proj_right tp.isTree _ _⟩

/-- (T2) for base vertices: at most `g * h * r` base vertices lie in bags at distance at most
`r` from a node `w`. -/
theorem tp_ball (tp : TreePartition (ladder L 𝒜) g h) (w : tp.W) (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.Icc 0 L).filter (fun x => tp.T.dist w (beta tp x) ≤ r)).card ≤ g * h * r := by
  obtain ⟨hfin, hcard⟩ := tp.growth w r hr
  let F : ℕ → tp.W × Fin g := fun x => tp.f (baseV L 𝒜 (min x L) (Nat.min_le_right x L))
  have hF : ∀ x, (F x).1 = beta tp x := fun x => rfl
  calc ((Finset.Icc 0 L).filter (fun x => tp.T.dist w (beta tp x) ≤ r)).card
      ≤ (hfin.toFinset ×ˢ (Finset.univ : Finset (Fin g))).card := by
        apply Finset.card_le_card_of_injOn F
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.Finite.coe_toFinset,
            Set.mem_ofPred_eq, Set.mem_univ, and_true]
          rw [hF]; exact hx.2
        · intro x hx x' hx' hxx
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hx'
          have h1 := tp.inj hxx
          have h2 := congrArg Subtype.val h1
          simp only [baseV, LV.base.injEq] at h2
          rw [min_eq_left hx.1.2, min_eq_left hx'.1.2] at h2
          exact h2
    _ = hfin.toFinset.card * g := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ (h * r) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
    _ = g * h * r := by ring

end TPLG
