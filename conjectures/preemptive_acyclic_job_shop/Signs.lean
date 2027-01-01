import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# From nearly shift-invariant weights to balanced signs

Lemma 1.4 of S. Karingula and S. Lovett, "An elementary proof of the Komlos conjecture"
(arXiv:2609.20979), written here from their paper in a form without convex hulls: weights live on
`G × L`, with `G` an abelian group and `L` a set of labels. The labels do the work of the extra
coordinates of the paper.
-/

namespace JobShop

open Function

variable {G L : Type}

/-- Summation of a function with finite support. -/
theorem summable_of_fin {X : Type} {f : X → ℝ} (h : (support f).Finite) : Summable f :=
  summable_of_hasFiniteSupport h

section shift

variable [AddCommGroup G]

/-- The weights `g`, moved by `u`. -/
def sh (u : G) (g : G × L → ℝ) : G × L → ℝ := fun p => g (p.1 - u, p.2)

def shEquiv (u : G) : G × L ≃ G × L where
  toFun p := (p.1 + u, p.2)
  invFun p := (p.1 - u, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem tsum_sh (u : G) (g : G × L → ℝ) : ∑' p, sh u g p = ∑' p, g p := by
  rw [← (shEquiv (L := L) u).tsum_eq]
  simp [sh, shEquiv]

theorem tsum_sh_mul (u : G) (g θ : G × L → ℝ) :
    ∑' p, sh u g p * θ p = ∑' p, g p * θ (p.1 + u, p.2) := by
  rw [← (shEquiv (L := L) u).tsum_eq]
  simp [sh, shEquiv]

theorem fin_sh (u : G) {g : G × L → ℝ} (h : (support g).Finite) : (support (sh u g)).Finite := by
  refine (h.image (shEquiv u)).subset ?_
  intro p hp
  exact ⟨(p.1 - u, p.2), hp, by simp [shEquiv]⟩

end shift

theorem fin_mul {X : Type} {f : X → ℝ} (h : (support f).Finite) (θ : X → ℝ) :
    (support fun x => f x * θ x).Finite :=
  h.subset fun x hx => by
    simp only [mem_support] at hx ⊢
    exact left_ne_zero_of_mul hx

theorem fin_mul' {X : Type} {f : X → ℝ} (h : (support f).Finite) (θ : X → ℝ) :
    (support fun x => θ x * f x).Finite :=
  h.subset fun x hx => by
    simp only [mem_support] at hx ⊢
    exact right_ne_zero_of_mul hx

theorem fin_add {X : Type} {f g : X → ℝ} (hf : (support f).Finite) (hg : (support g).Finite) :
    (support fun x => f x + g x).Finite :=
  (hf.union hg).subset fun x hx => by
    simp only [mem_support, Set.mem_union] at hx ⊢
    by_contra h
    push Not at h
    exact hx (by rw [h.1, h.2, add_zero])

theorem fin_of_le {X : Type} {f : X → ℝ} (hf : (support f).Finite) {g : X → ℝ}
    (h : ∀ x, f x = 0 → g x = 0) : (support g).Finite :=
  hf.subset fun x hx => fun h' => hx (h x h')

/-- A sum over `G × (L × Bool)`, the two halves first. -/
theorem tsum_split {f : G × (L × Bool) → ℝ} (h : (support f).Finite) :
    ∑' p, f p = ∑' p : G × L, (f (p.1, p.2, false) + f (p.1, p.2, true)) := by
  let e : (G × L) × Bool ≃ G × (L × Bool) := Equiv.prodAssoc G L Bool
  have h1 : (support fun q => f (e q)).Finite := by
    refine (h.preimage e.injective.injOn).subset ?_
    intro q hq; exact hq
  rw [← e.tsum_eq, Summable.tsum_prod (summable_of_fin h1)]
  congr 1
  funext p
  rw [tsum_bool]
  rfl

theorem fin_half {f : G × (L × Bool) → ℝ} (h : (support f).Finite) (b : Bool) :
    (support fun p : G × L => f (p.1, p.2, b)).Finite := by
  refine (h.preimage (f := fun p : G × L => ((p.1, p.2, b) : G × (L × Bool))) ?_).subset ?_
  · rintro ⟨x, i⟩ - ⟨y, j⟩ - hxy
    simpa using hxy
  · intro q hq; exact hq

/-! ### One split -/

section split

variable [AddCommGroup G]

/-- The split of the weights `P` in direction `w`: half of the larger of the two shifted weights
gets the label `false`, half of the smaller one the label `true`. -/
noncomputable def half (P : G × L → ℝ) (w : G) : G × (L × Bool) → ℝ := fun p =>
  if p.2.2 then min (P (p.1 + w, p.2.1)) (P (p.1 - w, p.2.1)) / 2
  else max (P (p.1 + w, p.2.1)) (P (p.1 - w, p.2.1)) / 2

variable {P : G × L → ℝ} (h0 : ∀ p, 0 ≤ P p) (hP : (support P).Finite) (w : G)

include h0 in
theorem half_nonneg (p) : 0 ≤ half P w p := by
  unfold half
  have h1 := h0 (p.1 + w, p.2.1)
  have h2 := h0 (p.1 - w, p.2.1)
  split_ifs
  · have := le_min h1 h2; linarith
  · have := h1.trans (le_max_left _ (P (p.1 - w, p.2.1))); linarith

include hP in
theorem half_fin : (support (half P w)).Finite := by
  have h1 : (support fun p : G × L => P (p.1 + w, p.2)).Finite := by
    have := fin_sh (-w) hP
    simpa [sh, sub_neg_eq_add, Function.support] using this
  have h2 : (support fun p : G × L => P (p.1 - w, p.2)).Finite := fin_sh w hP
  have h3 := (h1.union h2).prod (Set.finite_univ (α := Bool))
  refine (h3.image fun q => ((q.1.1, q.1.2, q.2) : G × (L × Bool))).subset ?_
  rintro ⟨x, i, b⟩ hx
  refine ⟨((x, i), b), ⟨?_, trivial⟩, rfl⟩
  by_contra h
  simp only [Set.mem_union, mem_support, not_or, not_not] at h
  apply hx
  simp [half, h.1, h.2]

include hP in
/-- The split keeps the sum of every additive function. -/
theorem half_mean (φ : G →+ ℝ) (ψ : L → ℝ) :
    ∑' p, half P w p * (φ p.1 + ψ p.2.1) = ∑' p, P p * (φ p.1 + ψ p.2) := by
  rw [tsum_split (fin_mul (half_fin hP w) _)]
  have e : ∀ p : G × L, half P w (p.1, p.2, false) * (φ p.1 + ψ p.2) +
      half P w (p.1, p.2, true) * (φ p.1 + ψ p.2) =
      sh (-w) (fun p => P p / 2) p * (φ p.1 + ψ p.2) + sh w (fun p => P p / 2) p * (φ p.1 + ψ p.2) := by
    intro p
    simp only [half, sh, sub_neg_eq_add, ite_true, Bool.false_eq_true, ite_false]
    have := max_add_min (P (p.1 + w, p.2)) (P (p.1 - w, p.2))
    rw [← add_mul, ← add_mul, ← add_div, this]; ring
  simp only [e]
  have hP2 : (support fun p => P p / 2).Finite := fin_of_le hP fun x hx => by simp [hx]
  rw [Summable.tsum_add (summable_of_fin (fin_mul (fin_sh _ hP2) _))
    (summable_of_fin (fin_mul (fin_sh _ hP2) _)), tsum_sh_mul, tsum_sh_mul,
    ← Summable.tsum_add (summable_of_fin (fin_mul hP2 _)) (summable_of_fin (fin_mul hP2 _))]
  congr 1; funext p
  simp only [map_add, map_neg]; ring

/-- The label `true` has half of the overlap. -/
theorem half_true : ∑' p : G × L, half P w (p.1, p.2, true) =
    (∑' p : G × L, min (P p) (P (p.1 - (w + w), p.2))) / 2 := by
  rw [← tsum_sh (-w) fun p : G × L => min (P p) (P (p.1 - (w + w), p.2)), ← tsum_div_const]
  congr 1; funext p
  simp only [half, sh, ite_true, sub_neg_eq_add]
  rw [show p.1 + w - (w + w) = p.1 - w by abel]

include h0 hP in
/-- Splitting does not lose overlap in any other direction. -/
theorem half_near (u : G) : ∑' p : G × L, min (P p) (P (p.1 - u, p.2)) ≤
    ∑' p : G × (L × Bool), min (half P w p) (half P w (p.1 - u, p.2)) := by
  have hQ := half_fin hP w
  have hm : (support fun p : G × (L × Bool) => min (half P w p) (half P w (p.1 - u, p.2))).Finite := by
    refine (hQ).subset ?_
    intro p hp h
    apply hp
    have := half_nonneg h0 w (p.1 - u, p.2)
    simp only [h]; exact min_eq_left this
  have hH : (support fun p : G × L => min (P p) (P (p.1 - u, p.2))).Finite := by
    refine hP.subset ?_
    intro p hp h
    apply hp
    simp only [h]; exact min_eq_left (h0 _)
  have hH2 := fin_of_le hH (g := fun p : G × L => min (P p) (P (p.1 - u, p.2)) / 2)
    fun x hx => by simp only [hx]; simp
  rw [tsum_split hm]
  have e : ∑' p : G × L, min (P p) (P (p.1 - u, p.2)) =
      ∑' p : G × L, (sh (-w) (fun p : G × L => min (P p) (P (p.1 - u, p.2)) / 2) p +
        sh w (fun p : G × L => min (P p) (P (p.1 - u, p.2)) / 2) p) := by
    rw [Summable.tsum_add (summable_of_fin (fin_sh _ hH2)) (summable_of_fin (fin_sh _ hH2)),
      tsum_sh, tsum_sh, ← Summable.tsum_add (summable_of_fin hH2) (summable_of_fin hH2)]
    congr 1; funext p; ring
  rw [e]
  refine Summable.tsum_le_tsum ?_ (summable_of_fin (fin_add (fin_sh _ hH2) (fin_sh _ hH2)))
    (summable_of_fin (fin_add (fin_half hm false) (fin_half hm true)))
  intro p
  simp only [half, sh, sub_neg_eq_add, ite_true, Bool.false_eq_true, ite_false]
  rw [show p.1 + w - u = p.1 - u + w by abel, show p.1 - w - u = p.1 - u - w by abel]
  generalize P (p.1 + w, p.2) = a
  generalize P (p.1 - w, p.2) = b
  generalize P (p.1 - u + w, p.2) = a'
  generalize P (p.1 - u - w, p.2) = b'
  simp only [min_def, max_def]
  split_ifs <;> linarith

end split

end JobShop
