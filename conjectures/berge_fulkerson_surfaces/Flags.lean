import conjectures.berge_fulkerson_surfaces.Embed
import conjectures.berge_fulkerson_surfaces.Walk

/-!
# Walking around the faces

A flag is a dart with one of its two sides. The step crosses the edge and turns into the next edge along the
same corner label. Each face with few corners gives a short closed walk through each of its corners.
-/

namespace BFS

open Finset Classical

variable {V : Type}

abbrev Flag (V : Type) := Dart V × Bool

/-- The corner next to a flag. -/
def corner (z : Flag V) : V × Fin 3 := (z.1.1, z.1.2 + (if z.2 then 2 else 1))

/-- To the other dart at the same corner. -/
def turn (z : Flag V) : Flag V := if z.2 then ((z.1.1, z.1.2 + 1), false) else ((z.1.1, z.1.2 + 2), true)

/-- The first sides at the two ends of the edge belong together. -/
def Str {F : Type} (G : Cubic V) (face : V × Fin 3 → F) (d : Dart V) : Prop :=
  face (d.1, d.2 + 1) = face ((G.mate d).1, (G.mate d).2 + 1) ∧
  face (d.1, d.2 + 2) = face ((G.mate d).1, (G.mate d).2 + 2)

/-- Across the edge, on the same side. -/
noncomputable def cross {F : Type} (G : Cubic V) (face : V × Fin 3 → F) (z : Flag V) : Flag V :=
  (G.mate z.1, if Str G face z.1 then z.2 else !z.2)

theorem three_a (i : Fin 3) : i + 2 + 1 = i := by revert i; decide
theorem three_b (i : Fin 3) : i + 1 + 2 = i := by revert i; decide
theorem three_c (i : Fin 3) : i + 2 + 2 = i + 1 := by revert i; decide
theorem three_d (i : Fin 3) : i + 1 + 1 = i + 2 := by revert i; decide

theorem turn_turn (z : Flag V) : turn (turn z) = z := by
  obtain ⟨⟨x, i⟩, s⟩ := z
  cases s <;> simp [turn, three_a, three_b]

theorem turn_corner (z : Flag V) : corner (turn z) = corner z := by
  obtain ⟨⟨x, i⟩, s⟩ := z
  cases s <;> simp [turn, corner, three_c, three_d]

theorem turn_ne (z : Flag V) : (turn z).1 ≠ z.1 := by
  obtain ⟨⟨x, i⟩, s⟩ := z
  cases s <;> fin_cases i <;> simp [turn]

theorem turn_fst (z : Flag V) : (turn z).1.1 = z.1.1 := by
  obtain ⟨⟨x, i⟩, s⟩ := z
  cases s <;> rfl

theorem corner_eq {z y : Flag V} (h : corner z = corner y) : z = y ∨ z = turn y := by
  obtain ⟨⟨x, i⟩, s⟩ := z
  obtain ⟨⟨x', i'⟩, s'⟩ := y
  simp only [corner, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  revert h
  cases s <;> cases s' <;> fin_cases i <;> fin_cases i' <;> simp [turn]

theorem turn_side (d : Dart V) (s : Bool) : (turn (d, s)).1 ≠ (turn (d, !s)).1 := by
  obtain ⟨x, i⟩ := d
  cases s <;> fin_cases i <;> simp [turn]

section
variable {F : Type} {G : Cubic V} {face : V × Fin 3 → F}

theorem str_mate (d : Dart V) : Str G face (G.mate d) ↔ Str G face d := by
  unfold Str
  rw [G.invol]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem cross_cross (z : Flag V) : cross G face (cross G face z) = z := by
  obtain ⟨d, s⟩ := z
  simp only [cross, G.invol, str_mate]
  by_cases h : Str G face d <;> simp [h]

theorem cross_face (hf : ∀ d, sides face d = sides face (G.mate d)) (z : Flag V) :
    face (corner (cross G face z)) = face (corner z) := by
  obtain ⟨d, s⟩ := z
  have h := hf d
  simp only [sides] at h
  by_cases hs : Str G face d
  · simp only [cross, corner, hs, if_true]
    cases s
    · simpa using hs.1.symm
    · simpa using hs.2.symm
  · have h2 := (Sym2.eq_iff.mp h).resolve_left hs
    simp only [cross, corner, hs, if_false]
    cases s
    · simpa using h2.1.symm
    · simpa using h2.2.symm

/-- One step along the face. -/
noncomputable def step (G : Cubic V) (face : V × Fin 3 → F) : Equiv.Perm (Flag V) where
  toFun := fun z => turn (cross G face z)
  invFun := fun z => cross G face (turn z)
  left_inv := fun z => by simp [turn_turn, cross_cross]
  right_inv := fun z => by simp [turn_turn, cross_cross]

theorem step_apply (z : Flag V) : step G face z = turn (cross G face z) := rfl
theorem step_symm (z : Flag V) : (step G face)⁻¹ z = cross G face (turn z) := rfl

theorem step_face (hf : ∀ d, sides face d = sides face (G.mate d)) (z : Flag V) :
    face (corner (step G face z)) = face (corner z) := by
  rw [step_apply, turn_corner, cross_face hf]

/-- The other direction around the face never turns up. -/
theorem no_mirror : ∀ (k : ℕ) (z : Flag V), ((step G face) ^ k) z ≠ cross G face z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro z h
    match k, ih, h with
    | 0, _, h =>
      have : z.1 = G.mate z.1 := congrArg Prod.fst h
      exact G.ne _ this.symm
    | 1, _, h =>
      rw [pow_one, step_apply] at h
      exact turn_ne _ (congrArg Prod.fst h)
    | k + 2, ih, h =>
      refine ih k (by omega) (step G face z) ?_
      have e : ((step G face) ^ (k + 2)) z = step G face (((step G face) ^ k) (step G face z)) := by
        rw [pow_succ', pow_succ]
        rfl
      rw [e] at h
      apply (step G face).injective
      rw [h, step_apply (cross G face (step G face z)), cross_cross, step_apply, turn_turn]

/-- The vertices along the face. -/
noncomputable def wk (G : Cubic V) (face : V × Fin 3 → F) (z : Flag V) (t : ℤ) : V :=
  (((step G face) ^ t) z).1.1

theorem wk_zero (z : Flag V) : wk G face z 0 = z.1.1 := rfl

theorem step_fst (z : Flag V) : (step G face z).1.1 = (G.mate z.1).1 := by
  rw [step_apply, turn_fst]
  rfl

theorem wk_one (z : Flag V) : wk G face z 1 = (G.mate z.1).1 := by
  unfold wk
  rw [zpow_one, step_fst]

theorem wk_neg (z : Flag V) : wk G face z (-1) = (G.mate (turn z).1).1 := by
  unfold wk
  rw [zpow_neg_one, step_symm]
  rfl

theorem wk_step (z : Flag V) (t : ℤ) : wk G face (step G face z) t = wk G face z (t + 1) := by
  unfold wk
  rw [zpow_add_one]
  rfl

theorem wk_two (z : Flag V) : wk G face z 2 = (G.mate (step G face z).1).1 := by
  rw [show (2 : ℤ) = 1 + 1 by norm_num, ← wk_step, wk_one]

/-- Around the face from the other dart of the corner is the way back. -/
theorem wk_turn (z : Flag V) (t : ℤ) : wk G face (turn z) t = wk G face z (-t) := by
  have conj : ∀ (t : ℤ) (z : Flag V), ((step G face) ^ t) (turn z) = turn (((step G face) ^ (-t)) z) := by
    have one : ∀ z : Flag V, step G face (turn z) = turn ((step G face)⁻¹ z) := by
      intro z
      rw [step_apply, step_symm]
    have neg : ∀ z : Flag V, (step G face)⁻¹ (turn z) = turn (step G face z) := by
      intro z
      rw [step_apply, step_symm, turn_turn, turn_turn]
    intro t
    induction t using Int.induction_on with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      have e1 : ((step G face) ^ ((n : ℤ) + 1)) (turn z) = ((step G face) ^ (n : ℤ)) (step G face (turn z)) := by
        rw [zpow_add_one]; rfl
      have e2 : ((step G face) ^ (-((n : ℤ) + 1))) z = ((step G face) ^ (-(n : ℤ))) ((step G face)⁻¹ z) := by
        rw [neg_add, ← sub_eq_add_neg, zpow_sub_one]; rfl
      rw [e1, e2, one, ih]
    | pred n ih =>
      intro z
      have e1 : ((step G face) ^ (-(n : ℤ) - 1)) (turn z) =
          ((step G face) ^ (-(n : ℤ))) ((step G face)⁻¹ (turn z)) := by
        rw [zpow_sub_one]; rfl
      have e2 : ((step G face) ^ (-(-(n : ℤ) - 1))) z = ((step G face) ^ (-(-(n : ℤ)))) (step G face z) := by
        rw [show -(-(n : ℤ) - 1) = -(-(n : ℤ)) + 1 by ring, zpow_add_one]; rfl
      rw [e1, e2, neg, ih]
  unfold wk
  rw [conj, turn_fst]

end

section
variable [Fintype V] {F : Type} {G : Cubic V} {face : V × Fin 3 → F}

/-- The length of the way around the face. -/
noncomputable def len (G : Cubic V) (face : V × Fin 3 → F) (z : Flag V) : ℕ :=
  Function.minimalPeriod (step G face) z

theorem len_pos (z : Flag V) : 0 < len G face z :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ((step G face).injective.mem_periodicPts z)

/-- The way is not longer than the number of corners with this label. -/
theorem len_le (hf : ∀ d, sides face d = sides face (G.mate d)) (z : Flag V) :
    len G face z ≤ (univ.filter fun k : V × Fin 3 => face k = face (corner z)).card := by
  have hlab : ∀ i : ℕ, face (corner (((step G face) ^ i) z)) = face (corner z) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ']
      exact (step_face hf _).trans ih
  have hinj : Set.InjOn (fun i : ℕ => corner (((step G face) ^ i) z)) (range (len G face z)) := by
    have main : ∀ i j : ℕ, i ≤ j → j < len G face z → corner (((step G face) ^ i) z) =
        corner (((step G face) ^ j) z) → i = j := by
      intro i j hij hj h
      have e : ((step G face) ^ j) z = ((step G face) ^ (j - i)) (((step G face) ^ i) z) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        congr 2
        omega
      rcases corner_eq h.symm with h' | h'
      · rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h'
        have := Function.iterate_injOn_Iio_minimalPeriod (f := step G face) (x := z)
          (Set.mem_Iio.mpr hj) (Set.mem_Iio.mpr (lt_of_le_of_lt hij hj)) h'
        exact this.symm
      · exfalso
        rw [e] at h'
        generalize ((step G face) ^ i) z = y at h'
        refine no_mirror (G := G) (face := face) (j - i + 1) (cross G face (turn y)) ?_
        rw [pow_succ, Equiv.Perm.mul_apply, step_apply (cross G face (turn y)), cross_cross, turn_turn, h']
    intro i hi j hj h
    rw [coe_range, Set.mem_Iio] at hi hj
    rcases le_total i j with hij | hij
    · exact main i j hij hj h
    · exact (main j i hij hi h.symm).symm
  have := card_le_card_of_injOn (s := range (len G face z))
    (t := univ.filter fun k : V × Fin 3 => face k = face (corner z))
    (fun i : ℕ => corner (((step G face) ^ i) z)) (by
      intro i _
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact hlab i) hinj
  rwa [card_range] at this

variable {c : ℕ}

/-- The way around the face is a closed walk. -/
theorem wk_cyc (M : Min G c) (z : Flag V) : Cyc (Adj G) (len G face z) (wk G face z) := by
  have hz : ∀ t, wk G face z t = (((step G face) ^ t) z).1.1 := fun _ => rfl
  have h1 : ∀ t, wk G face z (t + 1) = (G.mate (((step G face) ^ t) z).1).1 := by
    intro t
    rw [hz, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, step_fst]
  refine ⟨⟨fun t => ⟨(((step G face) ^ t) z).1, rfl, (h1 t).symm⟩, ?_⟩, ?_⟩
  · intro t h
    rw [show t + 2 = (t + 1) + 1 by ring, h1] at h
    have e : ((step G face) ^ (t + 1)) z = step G face (((step G face) ^ t) z) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [e, hz] at h
    generalize ((step G face) ^ t) z = y at h
    have h2 : (step G face y).1 = G.mate y.1 := by
      apply no_digon M
      · exact step_fst y
      · rw [G.invol]
        exact h
    rw [step_apply] at h2
    exact turn_ne _ h2
  · intro t
    have h2 : ((step G face) ^ (len G face z)) z = z := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    unfold wk
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, h2]

/-- The two faces along an edge. -/
theorem wk_two2 (M : Min G c) (d : Dart V) (s : Bool) :
    Two2 (Adj G) (len G face (d, s)) (len G face (d, !s)) (wk G face (d, s)) (wk G face (d, !s)) := by
  refine ⟨wk_cyc M _, wk_cyc M _, rfl, by rw [wk_one, wk_one], ?_, ?_⟩
  · rw [wk_two, wk_two]
    intro h
    have := no_digon M (by rw [step_fst, step_fst]) h
    rw [step_apply, step_apply] at this
    by_cases hs : Str G face d
    · simp only [cross, hs, if_true] at this
      exact turn_side _ _ this
    · simp only [cross, hs, if_false] at this
      exact turn_side _ _ this
  · rw [wk_neg, wk_neg]
    intro h
    exact turn_side d s (no_digon M (by rw [turn_fst, turn_fst]) h)

theorem len_turn (z : Flag V) : len G face (turn z) = len G face z := by
  have key : ∀ (k : ℕ) (z : Flag V), ((step G face) ^ k) z = z → ((step G face) ^ k) (turn z) = turn z := by
    intro k
    have conj : ∀ (k : ℕ) (z : Flag V), ((step G face) ^ k) (turn (((step G face) ^ k) z)) = turn z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        have e1 : ((step G face) ^ (k + 1)) z = step G face (((step G face) ^ k) z) := by rw [pow_succ']; rfl
        have e2 : ∀ y, ((step G face) ^ (k + 1)) y = ((step G face) ^ k) (step G face y) := by
          intro y; rw [pow_succ]; rfl
        rw [e2, e1]
        have : step G face (turn (step G face (((step G face) ^ k) z))) = turn (((step G face) ^ k) z) := by
          rw [step_apply, step_apply, turn_turn, cross_cross]
        rw [this, ih]
    intro z hz
    have := conj k z
    rwa [hz] at this
  have le : ∀ z : Flag V, len G face (turn z) ≤ len G face z := by
    intro z
    refine Function.IsPeriodicPt.minimalPeriod_le (len_pos z) ?_
    have h2 : ((step G face) ^ (len G face z)) z = z := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    have := key _ z h2
    rw [Equiv.Perm.coe_pow] at this
    exact this
  refine le_antisymm (le z) ?_
  have := le (turn z)
  rwa [turn_turn] at this

end

end BFS
