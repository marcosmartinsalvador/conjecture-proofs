import Mathlib

/-!
The graphs of `PROOF.md`, section 1, for an arbitrary finite family `𝒜` of intervals
`(start, length)` of a base path `0, 1, ..., L`: the base path together with, for every
`(a, l) ∈ 𝒜`, a new path with `l` edges from `a` to `a + l` (the rung of `(a, l)`).
-/

namespace TPLG

/-- Raw vertices: base vertex `x`, or the internal vertex number `i` (`0 < i < l`) of the rung
of the interval `(a, l)`. -/
inductive LV where
  | base (x : ℕ)
  | rung (a l i : ℕ)
deriving DecidableEq

/-- The vertices that exist in the graph for base length `L` and family `𝒜`. -/
def LV.Valid (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) : LV → Prop
  | .base x => x ≤ L
  | .rung a l i => (a, l) ∈ 𝒜 ∧ 0 < i ∧ i < l

/-- Adjacency on raw vertices. -/
def LV.adj : LV → LV → Prop
  | .base x, .base y => x + 1 = y ∨ y + 1 = x
  | .rung a l i, .rung a' l' i' => a = a' ∧ l = l' ∧ (i + 1 = i' ∨ i' + 1 = i)
  | .base x, .rung a l i => (x = a ∧ i = 1) ∨ (x = a + l ∧ i + 1 = l)
  | .rung a l i, .base x => (x = a ∧ i = 1) ∨ (x = a + l ∧ i + 1 = l)

theorem LV.adj_symm : ∀ u v : LV, LV.adj u v → LV.adj v u := by
  intro u v h
  rcases u with x | ⟨a, l, i⟩ <;> rcases v with y | ⟨a', l', i'⟩ <;> simp only [LV.adj] at h ⊢ <;>
    omega

theorem LV.adj_irrefl : ∀ u : LV, ¬ LV.adj u u := by
  intro u h
  rcases u with x | ⟨a, l, i⟩ <;> simp only [LV.adj] at h <;> omega

/-- The vertex type of the graph. -/
abbrev LVert (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) : Type := {v : LV // v.Valid L 𝒜}

/-- The graph: base path `0..L` plus a rung for each interval of `𝒜`. -/
def ladder (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) : SimpleGraph (LVert L 𝒜) where
  Adj u v := LV.adj u.1 v.1
  symm := ⟨fun u v h => LV.adj_symm u.1 v.1 h⟩
  loopless := ⟨fun u h => LV.adj_irrefl u.1 h⟩

/-- Base vertex `x` (for `x ≤ L`). -/
def baseV (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (x : ℕ) (hx : x ≤ L) : LVert L 𝒜 := ⟨.base x, hx⟩

/-- The `i`-th vertex (`0 ≤ i ≤ l`) of the rung of `(a, l)`, from `a` to `a + l`. -/
def rungRaw (a l i : ℕ) : LV :=
  if i = 0 then .base a else if i = l then .base (a + l) else .rung a l i

/-- `|a - b|` for natural numbers. -/
def absd (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- The distance from the base vertex `x0` (`PROOF.md` (G1)); here it is only used as a
function that changes by at most 1 along every edge. -/
def hb (x0 : ℕ) : LV → ℕ
  | .base y => absd y x0
  | .rung a l i => min (i + absd a x0) ((l - i) + absd (a + l) x0)

/-- The distance from the internal vertex `i0` of the rung of `(a0, l0)`. -/
def hr (a0 l0 i0 : ℕ) : LV → ℕ
  | .base y => min (i0 + absd a0 y) ((l0 - i0) + absd (a0 + l0) y)
  | .rung a l i =>
      if a = a0 ∧ l = l0 then absd i i0
      else min (i0 + hb a0 (.rung a l i)) ((l0 - i0) + hb (a0 + l0) (.rung a l i))

/-! ### Basic facts (API used by the other files) -/

theorem rungRaw_valid (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (a l i : ℕ) (hA : (a, l) ∈ 𝒜)
    (hL : a + l ≤ L) (hi : i ≤ l) : (rungRaw a l i).Valid L 𝒜 := by
  unfold rungRaw
  split_ifs with h0 h1
  · show a ≤ L; omega
  · show a + l ≤ L; omega
  · exact ⟨hA, by omega, by omega⟩

/-- Consecutive vertices of a rung are adjacent. -/
theorem rungRaw_adj (a l i : ℕ) (hi : i < l) : LV.adj (rungRaw a l i) (rungRaw a l (i + 1)) := by
  unfold rungRaw
  split_ifs <;> simp_all [LV.adj]

theorem rungRaw_zero (a l : ℕ) : rungRaw a l 0 = .base a := by
  simp [rungRaw]

theorem rungRaw_last (a l : ℕ) : rungRaw a l l = .base (a + l) := by
  unfold rungRaw
  split_ifs with h h' <;> simp_all

/-- Rungs of strictly nested intervals have no common vertex (ends included). -/
theorem rungRaw_ne (a l i a' l' i' : ℕ) (hi : i ≤ l) (hi' : i' ≤ l')
    (h : a' < a ∧ a + l < a' + l') : rungRaw a l i ≠ rungRaw a' l' i' := by
  unfold rungRaw
  split_ifs <;> simp_all <;> omega

/-- A finite set of raw vertices containing every valid one. -/
def validFinset (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) : Finset LV :=
  (Finset.range (L + 1)).image LV.base ∪
    𝒜.biUnion (fun p => (Finset.range p.2).image (LV.rung p.1 p.2))

theorem mem_validFinset (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (v : LV) (hv : v.Valid L 𝒜) :
    v ∈ validFinset L 𝒜 := by
  rcases v with x | ⟨a, l, i⟩
  · simp only [LV.Valid] at hv
    simp only [validFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    left; exact ⟨x, by omega, rfl⟩
  · simp only [LV.Valid] at hv
    simp only [validFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range]
    right; exact ⟨(a, l), hv.1, i, hv.2.2, rfl⟩

instance ladder_finite (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) : Finite (LVert L 𝒜) := by
  have hfin : {v : LV | v.Valid L 𝒜}.Finite :=
    (validFinset L 𝒜).finite_toSet.subset (fun v hv => mem_validFinset L 𝒜 v hv)
  exact hfin.to_subtype

theorem ladder_connected (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (hA : ∀ A ∈ 𝒜, A.1 + A.2 ≤ L) :
    (ladder L 𝒜).Connected := by
  have hbase : ∀ x (hx : x ≤ L), (ladder L 𝒜).Reachable (baseV L 𝒜 0 (Nat.zero_le L))
      (baseV L 𝒜 x hx) := by
    intro x
    induction x with
    | zero => intro hx; exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro hx
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact Or.inl rfl
  have hall : ∀ v : LVert L 𝒜, (ladder L 𝒜).Reachable (baseV L 𝒜 0 (Nat.zero_le L)) v := by
    rintro ⟨v, hv⟩
    rcases v with x | ⟨a, l, i⟩
    · exact hbase x hv
    · obtain ⟨hmem, hi0, hil⟩ := hv
      have haL : a ≤ L := by have := hA _ hmem; simp at this; omega
      have key : ∀ j (hj : 0 < j ∧ j < l), (ladder L 𝒜).Reachable
          (baseV L 𝒜 0 (Nat.zero_le L)) ⟨.rung a l j, hmem, hj.1, hj.2⟩ := by
        intro j
        induction j with
        | zero => intro hj; omega
        | succ n ih =>
          intro hj
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn
            refine (hbase a haL).trans (SimpleGraph.Adj.reachable ?_)
            exact Or.inl ⟨rfl, rfl⟩
          · refine (ih ⟨hn, by omega⟩).trans (SimpleGraph.Adj.reachable ?_)
            exact ⟨rfl, rfl, Or.inl rfl⟩
      exact key i ⟨hi0, hil⟩
  have : Nonempty (LVert L 𝒜) := ⟨baseV L 𝒜 0 (Nat.zero_le L)⟩
  exact { preconnected := fun u v => (hall u).symm.trans (hall v) }

end TPLG
