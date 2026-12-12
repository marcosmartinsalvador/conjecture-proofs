import conjectures.bipartite_thickness.Regions
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

namespace BT
open Set

/-- An open square cover on a finite grid. The radius is one grid step,
so the squares covering any given point form a connected block of at most
two rows and two columns. -/
structure Mesh where
  n : ℕ
  a : ℝ
  d : ℝ
  pos : 0 < d

namespace Mesh
variable (M : Mesh)

def span (i : ℕ) := Ioo (i*M.d - M.a - M.d) (i*M.d - M.a + M.d)

def tile (p : Pixel) := M.span p.1 ×ˢ M.span p.2

def Hit (S : Set Point) (p : Pixel) :=
  p ∈ box M.n ∧ ∃ x ∈ S, x ∈ M.tile p

theorem close {p : Pixel} {x y : Point} (hx : x ∈ M.tile p) (hy : y ∈ M.tile p) :
    dist x y < 2*M.d := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hx
  obtain ⟨⟨e,f⟩,⟨g,h⟩⟩ := hy
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

theorem near {i j : ℕ} {u : ℝ} (hi : u ∈ M.span i) (hj : u ∈ M.span j) :
    i ≤ j+1 := by
  by_contra h
  have h' : (j:ℝ)+2 ≤ (i:ℝ) := by exact_mod_cast (show j+2 ≤ i by omega)
  have := mul_le_mul_of_nonneg_right h' M.pos.le
  linarith [hi.1,hj.2]

private theorem at_point {x : Point} {U : Pixel → Prop}
    (h : ∀ e ∈ links M.n, x ∈ M.tile (start e) → x ∈ M.tile (finish e) →
      (U (start e) ↔ U (finish e)))
    {p q : Pixel} (hp : p ∈ box M.n) (hq : q ∈ box M.n)
    (xp : x ∈ M.tile p) (xq : x ∈ M.tile q) : U p ↔ U q := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [box,Finset.mem_product,Finset.mem_range] at hp hq
  have ik : i ≤ k+1 := M.near xp.1 xq.1
  have ki : k ≤ i+1 := M.near xq.1 xp.1
  have jl : j ≤ l+1 := M.near xp.2 xq.2
  have lj : l ≤ j+1 := M.near xq.2 xp.2
  have mix : x ∈ M.tile (k,j) := ⟨xq.1,xp.2⟩
  apply Iff.trans (b := U (k,j))
  · rcases show i = k ∨ i+1 = k ∨ k+1 = i by omega with rfl|rfl|rfl
    · rfl
    · exact h (true,i,j) (by simp [links]; omega) xp mix
    · exact (h (true,k,j) (by simp [links]; omega) mix xp).symm
  · rcases show j = l ∨ j+1 = l ∨ l+1 = j by omega with rfl|rfl|rfl
    · rfl
    · exact h (false,j,k) (by simp [links]; omega) mix xq
    · exact (h (false,l,k) (by simp [links]; omega) xq mix).symm

theorem connected {S : Set Point} (hc : IsPreconnected S)
    (cover : ∀ x ∈ S, ∃ p ∈ box M.n, x ∈ M.tile p)
    {p q} (hp : M.Hit S p) (hq : M.Hit S q) : Linked M.n (M.Hit S) p q := by
  intro U hu h
  let V (P : Pixel → Prop) := ⋃ i : {i // i ∈ box M.n ∧ P i}, M.tile i.val
  have op (P) : IsOpen (V P) := isOpen_iUnion (fun _ => isOpen_Ioo.prod isOpen_Ioo)
  have inc (P) {x i} (hi : i ∈ box M.n) (hx : x ∈ M.tile i) (hv : P i) : x ∈ V P :=
    mem_iUnion.mpr ⟨⟨i,hi,hv⟩,hx⟩
  by_contra hn
  let W := fun i => ¬ U i
  have sub : S ⊆ V U ∪ V W := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := cover x hx
    by_cases h' : U i
    · exact Or.inl (inc _ hi xi h')
    · exact Or.inr (inc _ hi xi h')
  obtain ⟨ap,z,hz,pz⟩ := hp
  obtain ⟨aq,w,hw,qw⟩ := hq
  obtain ⟨x,hx,h₁,h₂⟩ := hc _ _ (op U) (op W) sub
    ⟨z,hz,inc _ ap pz hu⟩ ⟨w,hw,inc _ aq qw hn⟩
  obtain ⟨⟨i,hi,ui⟩,xi⟩ := mem_iUnion.mp h₁
  obtain ⟨⟨j,hj,uj⟩,xj⟩ := mem_iUnion.mp h₂
  apply uj
  exact (M.at_point (U := U) (fun e he xs xt =>
    h e he ⟨(in_box he).1,x,hx,xs⟩ ⟨(in_box he).2,x,hx,xt⟩) hi hj xi xj).mp ui

private theorem index {a d u : ℝ} {n : ℕ} (pos : 0 < d) (big : 2*a/d < n)
    (hu : |u| < a) : ∃ i : ℕ, i < n+1 ∧ u ∈ Ioo (i*d - a - d) (i*d - a + d) := by
  obtain ⟨l,r⟩ := abs_lt.mp hu
  let i := ⌊(u+a)/d⌋₊
  have lo : (i:ℝ) ≤ (u+a)/d := Nat.floor_le (div_nonneg (by linarith) pos.le)
  have hi : (u+a)/d < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have lt : (i:ℝ) < (n:ℝ) :=
    lt_trans (lo.trans_lt (div_lt_div_of_pos_right (by linarith : u+a < 2*a) pos)) big
  have lt' : i < n := by exact_mod_cast lt
  rw [le_div_iff₀ pos] at lo
  rw [div_lt_iff₀ pos] at hi
  exact ⟨i,by omega,by constructor <;> linarith⟩

/-- One mesh for a finite collection of compact sets, including singletons.
Two disjoint sets never hit the same pixel. -/
theorem exists_mesh {I : Type} [Finite I] (K : I → Set Point)
    (hk : ∀ i, IsCompact (K i)) :
    ∃ M : Mesh, (∀ i, ∀ x ∈ K i, ∃ p ∈ box M.n, x ∈ M.tile p) ∧
      ∀ i j, Disjoint (K i) (K j) → ∀ p, M.Hit (K i) p → ¬ M.Hit (K j) p := by
  let J := {a : I × I // Disjoint (K a.1) (K a.2)}
  let D := ⋃ z : J, K z.val.1 ×ˢ K z.val.2
  have compact : IsCompact D := isCompact_iUnion (fun z => (hk _).prod (hk _))
  have gap : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ D, 2*d ≤ dist x.1 x.2 := by
    by_cases h : D.Nonempty
    · obtain ⟨x,hx,low⟩ := compact.exists_isMinOn h continuous_dist.continuousOn
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      have pos : 0 < dist x.1 x.2 :=
        dist_pos.mpr (Set.disjoint_iff_forall_ne.mp z.property hz.1 hz.2)
      exact ⟨dist x.1 x.2/2,by linarith,fun y hy => by
        have le : dist x.1 x.2 ≤ dist y.1 y.2 := low hy
        linarith⟩
    · exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨d,pos,hd⟩ := gap
  obtain ⟨a,ha⟩ := (isCompact_iUnion hk).isBounded.subset_ball (0,0)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*a/d)
  let M := Mesh.mk n a d pos
  refine ⟨M,?_,?_⟩
  · intro i x hx
    have H := ha (mem_iUnion.mpr ⟨i,hx⟩)
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at H
    obtain ⟨u,hu,xu⟩ := index pos hn H.1
    obtain ⟨v,hv,xv⟩ := index pos hn H.2
    exact ⟨(u,v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu,Finset.mem_range.mpr hv⟩,
      xu,xv⟩
  · rintro i j h p ⟨_,x,hx,px⟩ ⟨_,y,hy,py⟩
    exact (M.close px py).not_ge (hd (x,y) (mem_iUnion.mpr ⟨⟨(i,j),h⟩,hx,hy⟩))

end Mesh
end BT
