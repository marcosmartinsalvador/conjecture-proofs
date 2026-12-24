import conjectures.polyhedral_surface_genus.Pattern
import conjectures.polyhedral_surface_genus.Cross
import conjectures.polyhedral_surface_genus.Transfer

/-! # The points in space -/

namespace PolyhedralSurface

open Vtx

/-! Homogeneous coordinates `(w, s, x, z)` of the vertices. -/

/-- The coordinate `w`. -/
def cw : Vtx → ℝ
  | A _ => 0
  | B _ _ => 1
  | C _ _ => 1

/-- The coordinate `s`. -/
def cs : Vtx → ℝ
  | A _ => 0
  | B j e => -(((4 * j + 2 + e.toNat : ℕ) : ℝ) + 1)
  | C k e => ((4 * k + e.toNat : ℕ) : ℝ) + 1

/-- The coordinate `x`. -/
def cx (q : ℝ) : Vtx → ℝ
  | A _ => 1
  | B _ _ => 0
  | C k e => q ^ (4 * k + e.toNat)

/-- The coordinate `z`. -/
def cz (q : ℝ) : Vtx → ℝ
  | A i => q ^ (4 * i)
  | B j e => q ^ (4 * j + 2 + e.toNat)
  | C _ _ => 0

/-- Where the vertices are, for a large number `q`: the points `(s, x, z) / (w + x)`. -/
noncomputable def pos (q : ℝ) (v : Vtx) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cs v / (cw v + cx q v), cx q v / (cw v + cx q v), cz q v / (cw v + cx q v)]

theorem denom_pos {q : ℝ} (hq : 0 < q) (v : Vtx) : 0 < cw v + cx q v := by
  rcases v with i | ⟨j, e⟩ | ⟨k, e⟩ <;> simp only [cw, cx] <;> positivity

/-- Two weights agree, and if they are not zero they sit at the same vertex. -/
def Agree (f g : Vtx → ℝ) (u v : Vtx) : Prop := f u = g v ∧ (f u = 0 ∨ u = v)

theorem agree3 {f g : Vtx → ℝ} {x y z x' y' z' : Vtx}
    (hf : ∀ v, v ≠ x → v ≠ y → v ≠ z → f v = 0) (hg : ∀ v, v ≠ x' → v ≠ y' → v ≠ z' → g v = 0)
    (h1 : Agree f g x x') (h2 : Agree f g y y') (h3 : Agree f g z z') : f = g := by
  have a : ∀ v, f v ≠ 0 → f v = g v := by
    intro v hv
    have : v = x ∨ v = y ∨ v = z := by
      by_contra hc
      push Not at hc
      exact hv (hf v hc.1 hc.2.1 hc.2.2)
    rcases this with rfl | rfl | rfl
    · rcases h1.2 with h | h
      · exact absurd h hv
      · rw [h1.1, h]
    · rcases h2.2 with h | h
      · exact absurd h hv
      · rw [h2.1, h]
    · rcases h3.2 with h | h
      · exact absurd h hv
      · rw [h3.1, h]
  have b : ∀ v, g v ≠ 0 → f v = g v := by
    intro v hv
    have : v = x' ∨ v = y' ∨ v = z' := by
      by_contra hc
      push Not at hc
      exact hv (hg v hc.1 hc.2.1 hc.2.2)
    rcases this with rfl | rfl | rfl
    · rcases h1.2 with h | h
      · exact absurd (h1.1 ▸ h) hv
      · rw [← h1.1, h]
    · rcases h2.2 with h | h
      · exact absurd (h2.1 ▸ h) hv
      · rw [← h2.1, h]
    · rcases h3.2 with h | h
      · exact absurd (h3.1 ▸ h) hv
      · rw [← h3.1, h]
  funext v
  by_cases h : f v = 0
  · by_cases h' : g v = 0
    · rw [h, h']
    · exact b v h'
  · exact a v h

theorem agree_A {f g : Vtx → ℝ} {i i' : ℕ} (h : Same (f (A i)) (g (A i')) (4 * i) (4 * i')) :
    Agree f g (A i) (A i') :=
  ⟨h.1, h.2.imp id fun h => by rw [show i = i' by omega]⟩

theorem agree_B {f g : Vtx → ℝ} {j j' n n' : ℕ} {e e' : Bool}
    (h : Same (f (B j e)) (g (B j' e')) n n') (hn : n = 4 * j + 2 + e.toNat)
    (hn' : n' = 4 * j' + 2 + e'.toNat) : Agree f g (B j e) (B j' e') := by
  refine ⟨h.1, h.2.imp id fun h => ?_⟩
  rcases e with _ | _ <;> rcases e' with _ | _ <;> simp at hn hn' ⊢ <;> omega

theorem agree_C {f g : Vtx → ℝ} {k k' n n' : ℕ} {e e' : Bool}
    (h : Same (f (C k e)) (g (C k' e')) n n') (hn : n = 4 * k + e.toNat)
    (hn' : n' = 4 * k' + e'.toNat) : Agree f g (C k e) (C k' e') := by
  refine ⟨h.1, h.2.imp id fun h => ?_⟩
  rcases e with _ | _ <;> rcases e' with _ | _ <;> simp at hn hn' ⊢ <;> omega

/-- Two closing triangles on the same side. -/
theorem sidePair {q a b₀ b₁ a' b₀' b₁' : ℝ} {i z i' z' : ℕ} (hq : 1 < q)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₀' : 0 ≤ b₀') (hb₁' : 0 ≤ b₁')
    (hz : z = z' ∨ z + 2 ≤ z' ∨ z' + 2 ≤ z)
    (e1 : b₀ + b₁ = b₀' + b₁')
    (e2 : b₀ * (z + 1) + b₁ * (z + 2) = b₀' * (z' + 1) + b₁' * (z' + 2)) :
    Same b₀ b₀' z z' ∧ Same b₁ b₁' (z + 1) (z' + 1) ∧
    (a = a' → a * q ^ i = a' * q ^ i' → Same a a' i i') := by
  have key : b₀ = b₀' ∧ b₁ = b₁' ∧ (z = z' ∨ b₀ = 0 ∧ b₁ = 0) := by
    rcases hz with rfl | hz | hz
    · have h1 : b₁ = b₁' := by linear_combination e2 - (z + 1 : ℝ) * e1
      exact ⟨by linarith, h1, Or.inl rfl⟩
    · have hR : (z : ℝ) + 2 ≤ z' := by exact_mod_cast hz
      have h1 := mul_nonneg hb₀' (show (0 : ℝ) ≤ z' - z - 2 by linarith)
      have h2 := mul_nonneg hb₁' (show (0 : ℝ) ≤ z' - z - 2 by linarith)
      have h3 : b₀' * (z' - z - 2) + b₁' * (z' - z - 2) + 2 * b₀' + 2 * b₁' = b₁ - b₁' := by
        linear_combination (z + 1 : ℝ) * e1 - e2
      have h4 : b₀' = 0 := by linarith
      have h5 : b₁' = 0 := by linarith
      have h6 : b₀ = 0 := by linarith
      have h7 : b₁ = 0 := by linarith
      exact ⟨by linarith, by linarith, Or.inr ⟨h6, h7⟩⟩
    · have hR : (z' : ℝ) + 2 ≤ z := by exact_mod_cast hz
      have h1 := mul_nonneg hb₀ (show (0 : ℝ) ≤ z - z' - 2 by linarith)
      have h2 := mul_nonneg hb₁ (show (0 : ℝ) ≤ z - z' - 2 by linarith)
      have h3 : b₀ * (z - z' - 2) + b₁ * (z - z' - 2) + 2 * b₀ + 2 * b₁ = b₁' - b₁ := by
        linear_combination e2 - (z' + 1 : ℝ) * e1
      have h4 : b₀ = 0 := by linarith
      have h5 : b₁ = 0 := by linarith
      exact ⟨by linarith, by linarith, Or.inr ⟨h4, h5⟩⟩
  obtain ⟨h1, h2, h3⟩ := key
  exact ⟨⟨h1, h3.elim Or.inr fun h => Or.inl h.1⟩,
    ⟨h2, h3.elim (fun h => Or.inr (by rw [h])) fun h => Or.inl h.2⟩, same_top hq⟩

/-- The size of the number `q`. -/
def big (m : ℕ) : ℝ := 64 * m

theorem big_pos {m : ℕ} (hm : 1 ≤ m) :
    1 < big m ∧ 4 * (8 * m : ℝ) < big m ∧ (0 : ℝ) < 8 * m := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold big
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The two weight functions balance: equal totals in each of the four coordinates. -/
def Bal (q : ℝ) (f g : Vtx → ℝ) (x y z x' y' z' : Vtx) : Prop :=
  (f x * cw x + f y * cw y + f z * cw z = g x' * cw x' + g y' * cw y' + g z' * cw z') ∧
  (f x * cs x + f y * cs y + f z * cs z = g x' * cs x' + g y' * cs y' + g z' * cs z') ∧
  (f x * cx q x + f y * cx q y + f z * cx q z
    = g x' * cx q x' + g y' * cx q y' + g z' * cx q z') ∧
  (f x * cz q x + f y * cz q y + f z * cz q z
    = g x' * cz q x' + g y' * cz q y' + g z' * cz q z')

theorem Bal.symm {q : ℝ} {f g : Vtx → ℝ} {x y z x' y' z' : Vtx} (h : Bal q f g x y z x' y' z') :
    Bal q g f x' y' z' x y z :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem Agree.symm {f g : Vtx → ℝ} {u v : Vtx} (h : Agree f g u v) : Agree g f v u :=
  ⟨h.1.symm, h.2.elim (fun h0 => Or.inl (h.1 ▸ h0)) fun h => Or.inr h.symm⟩

section
variable {m : ℕ} (hm : 1 ≤ m) {f g : Vtx → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v)
include hm hf hg

/-- Main triangle against main triangle. -/
theorem cross_main {i j k i' j' k' : ℕ} {e e' : Bool}
    (h : Tri m (A i) (B j e) (C k e)) (h' : Tri m (A i') (B j' e') (C k' e'))
    (hb : Bal (big m) f g (A i) (B j e) (C k e) (A i') (B j' e') (C k' e')) :
    Agree f g (A i) (A i') ∧ Agree f g (B j e) (B j' e') ∧ Agree f g (C k e) (C k' e') := by
  obtain ⟨hq1, hq2, hN⟩ := big_pos hm
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only [cw, cs, cx, cz, mul_zero, zero_add, add_zero, mul_one] at h1 h2 h3 h4
  simp only [Tri, true_and] at h h'
  have t := Bool.toNat_le e
  have t' := Bool.toNat_le e'
  obtain ⟨r1, r2, r3⟩ := mainPair hN hq1 hq2 (hf (A i)) (hf (B j e)) (hf (C k e))
    (hg (A i')) (hg (B j' e')) (hg (C k' e'))
    (i := 4 * i) (i' := 4 * i') (z := 4 * j + 2 + e.toNat) (z' := 4 * j' + 2 + e'.toNat)
    (x := 4 * k + e.toNat) (x' := 4 * k' + e'.toNat)
    (by exact_mod_cast (show 4 * j + 2 + e.toNat + 1 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * k + e.toNat + 1 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * j' + 2 + e'.toNat + 1 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * k' + e'.toNat + 1 ≤ 8 * m by omega))
    (by omega) (by omega) (by omega) (by omega) h1 (by linear_combination h2)
    (by linear_combination h3) (by linear_combination h4)
  exact ⟨agree_A r1, agree_B r2 rfl rfl, agree_C r3 rfl rfl⟩

/-- Closing triangle at `B j` against main triangle. -/
theorem cross_left {i j i' j' k' : ℕ} {e' : Bool}
    (h : Tri m (A i) (B j false) (B j true)) (h' : Tri m (A i') (B j' e') (C k' e'))
    (hb : Bal (big m) f g (A i) (B j false) (B j true) (A i') (B j' e') (C k' e')) :
    Agree f g (A i) (A i') ∧ Agree f g (B j false) (B j' e') ∧ Agree f g (B j true) (C k' e') ∨
    Agree f g (A i) (A i') ∧ Agree f g (B j true) (B j' e') ∧ Agree f g (B j false) (C k' e') := by
  obtain ⟨hq1, hq2, hN⟩ := big_pos hm
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only [cw, cs, cx, cz, mul_zero, zero_add, add_zero, mul_one, Bool.toNat_false,
    Bool.toNat_true] at h1 h2 h3 h4
  simp only [Tri, true_and] at h h'
  have t' := Bool.toNat_le e'
  have c : ((4 * j + 2 + 1 : ℕ) : ℝ) = ((4 * j + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [c] at h2
  rcases leftPair hN hq1 hq2 (hf (A i)) (hf (B j false)) (hf (B j true))
    (hg (A i')) (hg (B j' e')) (hg (C k' e'))
    (i := 4 * i) (i' := 4 * i') (z := 4 * j + 2) (z' := 4 * j' + 2 + e'.toNat)
    (x' := 4 * k' + e'.toNat)
    (by exact_mod_cast (show 4 * j + 2 + 2 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * j' + 2 + e'.toNat + 1 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * k' + e'.toNat + 1 ≤ 8 * m by omega))
    (by omega) (by omega) (by omega) (by omega) h1 (by linear_combination h2)
    (by linear_combination h3) (by linear_combination h4) with ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩
  · exact Or.inl ⟨agree_A r1, agree_B r2 rfl rfl, r3.trans r4.symm, Or.inl r3⟩
  · exact Or.inr ⟨agree_A r1, agree_B r2 rfl rfl, r3.trans r4.symm, Or.inl r3⟩

/-- Closing triangle at `C k` against main triangle. -/
theorem cross_right {i k i' j' k' : ℕ} {e' : Bool}
    (h : Tri m (A i) (C k false) (C k true)) (h' : Tri m (A i') (B j' e') (C k' e'))
    (hb : Bal (big m) f g (A i) (C k false) (C k true) (A i') (B j' e') (C k' e')) :
    Agree f g (A i) (A i') ∧ Agree f g (C k false) (C k' e') ∧ Agree f g (C k true) (B j' e') ∨
    Agree f g (A i) (A i') ∧ Agree f g (C k true) (C k' e') ∧ Agree f g (C k false) (B j' e') := by
  obtain ⟨hq1, hq2, hN⟩ := big_pos hm
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only [cw, cs, cx, cz, mul_zero, zero_add, add_zero, mul_one, Bool.toNat_false,
    Bool.toNat_true] at h1 h2 h3 h4
  simp only [Tri, true_and] at h h'
  have t' := Bool.toNat_le e'
  have c : ((4 * k + 1 : ℕ) : ℝ) = ((4 * k : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [c] at h2
  rcases rightPair hN hq1 hq2 (hf (A i)) (hf (C k false)) (hf (C k true))
    (hg (A i')) (hg (B j' e')) (hg (C k' e'))
    (i := 4 * i) (i' := 4 * i') (x := 4 * k) (z' := 4 * j' + 2 + e'.toNat)
    (x' := 4 * k' + e'.toNat)
    (by exact_mod_cast (show 4 * k + 2 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * j' + 2 + e'.toNat + 1 ≤ 8 * m by omega))
    (by exact_mod_cast (show 4 * k' + e'.toNat + 1 ≤ 8 * m by omega))
    (by omega) (by omega) (by omega) (by omega) h1 (by linear_combination h2)
    (by linear_combination h3) (by linear_combination h4) with ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩
  · exact Or.inl ⟨agree_A r1, agree_C r2 rfl rfl, r3.trans r4.symm, Or.inl r3⟩
  · exact Or.inr ⟨agree_A r1, agree_C r2 rfl rfl, r3.trans r4.symm, Or.inl r3⟩

theorem cross_BB {i j i' j' : ℕ}
    (hb : Bal (big m) f g (A i) (B j false) (B j true) (A i') (B j' false) (B j' true)) :
    Agree f g (A i) (A i') ∧ Agree f g (B j false) (B j' false) ∧
      Agree f g (B j true) (B j' true) := by
  obtain ⟨hq1, hq2, hN⟩ := big_pos hm
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only [cw, cs, cx, cz, mul_zero, zero_add, add_zero, mul_one, Bool.toNat_false,
    Bool.toNat_true] at h1 h2 h3 h4
  have c : ∀ j : ℕ, ((4 * j + 2 + 1 : ℕ) : ℝ) = ((4 * j + 2 : ℕ) : ℝ) + 1 := by
    intro j; push_cast; ring
  rw [c, c] at h2
  obtain ⟨r1, r2, r3⟩ := sidePair (a := f (A i)) (a' := g (A i')) (i := 4 * i) (i' := 4 * i')
    (z := 4 * j + 2) (z' := 4 * j' + 2) hq1 (hf (B j false)) (hf (B j true)) (hg (B j' false))
    (hg (B j' true)) (by omega) h1 (by linear_combination -h2)
  refine ⟨agree_A (r3 h3 ?_), agree_B r1 rfl rfl, agree_B r2 rfl rfl⟩
  have a1 : f (B j false) * big m ^ (4 * j + 2) = g (B j' false) * big m ^ (4 * j' + 2) := by
    rcases r1.2 with h | h
    · rw [← r1.1, h]; ring
    · rw [r1.1, h]
  have a2 : f (B j true) * big m ^ (4 * j + 2 + 1) = g (B j' true) * big m ^ (4 * j' + 2 + 1) := by
    rcases r2.2 with h | h
    · rw [← r2.1, h]; ring
    · rw [r2.1, h]
  linear_combination h4 - a1 - a2

theorem cross_CC {i k i' k' : ℕ}
    (hb : Bal (big m) f g (A i) (C k false) (C k true) (A i') (C k' false) (C k' true)) :
    Agree f g (A i) (A i') ∧ Agree f g (C k false) (C k' false) ∧
      Agree f g (C k true) (C k' true) := by
  obtain ⟨hq1, hq2, hN⟩ := big_pos hm
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only [cw, cs, cx, cz, mul_zero, zero_add, add_zero, mul_one, Bool.toNat_false,
    Bool.toNat_true] at h1 h2 h3 h4
  have c : ∀ j : ℕ, ((4 * j + 1 : ℕ) : ℝ) = ((4 * j : ℕ) : ℝ) + 1 := by
    intro j; push_cast; ring
  rw [c, c] at h2
  obtain ⟨r1, r2, r3⟩ := sidePair (a := f (A i)) (a' := g (A i')) (i := 4 * i) (i' := 4 * i')
    (z := 4 * k) (z' := 4 * k') hq1 (hf (C k false)) (hf (C k true)) (hg (C k' false))
    (hg (C k' true)) (by omega) h1 (by linear_combination h2)
  refine ⟨agree_A (r3 ?_ h4), agree_C r1 rfl rfl, agree_C r2 rfl rfl⟩
  have a1 : f (C k false) * big m ^ (4 * k) = g (C k' false) * big m ^ (4 * k') := by
    rcases r1.2 with h | h
    · rw [← r1.1, h]; ring
    · rw [r1.1, h]
  have a2 : f (C k true) * big m ^ (4 * k + 1) = g (C k' true) * big m ^ (4 * k' + 1) := by
    rcases r2.2 with h | h
    · rw [← r2.1, h]; ring
    · rw [r2.1, h]
  linear_combination h3 - a1 - a2

theorem cross_BC {i j i' k' : ℕ}
    (hb : Bal (big m) f g (A i) (B j false) (B j true) (A i') (C k' false) (C k' true)) :
    Agree f g (A i) (A i') ∧ Agree f g (B j false) (C k' false) ∧
      Agree f g (B j true) (C k' true) := by
  obtain ⟨hq1, hq2, hN⟩ := big_pos hm
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only [cw, cs, cx, cz, mul_zero, zero_add, add_zero, mul_one, Bool.toNat_false,
    Bool.toNat_true] at h1 h2 h3 h4
  push_cast at h2
  have p1 := hf (B j false)
  have p2 := hf (B j true)
  have p3 := hg (C k' false)
  have p4 := hg (C k' true)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have q1 := mul_nonneg p1 (show (0 : ℝ) ≤ 4 * j + 2 by linarith)
  have q2 := mul_nonneg p2 (show (0 : ℝ) ≤ 4 * j + 2 + 1 by linarith)
  have q3 := mul_nonneg p3 (show (0 : ℝ) ≤ 4 * k' by linarith)
  have q4 := mul_nonneg p4 (show (0 : ℝ) ≤ 4 * k' + 1 by linarith)
  have z1 : f (B j false) = 0 := by linarith
  have z2 : f (B j true) = 0 := by linarith
  have z3 : g (C k' false) = 0 := by linarith
  have z4 : g (C k' true) = 0 := by linarith
  rw [z3, z4] at h3
  rw [z1, z2] at h4
  exact ⟨agree_A (same_top hq1 (by linarith) (by linarith)), ⟨z1.trans z3.symm, Or.inl z1⟩,
    ⟨z2.trans z4.symm, Or.inl z2⟩⟩

/-- Weights on two triangles balance only when they are the same. -/
theorem weights_unique {x y z x' y' z' : Vtx} (h : Tri m x y z) (h' : Tri m x' y' z')
    (hfs : ∀ v, v ≠ x → v ≠ y → v ≠ z → f v = 0)
    (hgs : ∀ v, v ≠ x' → v ≠ y' → v ≠ z' → g v = 0)
    (hb : Bal (big m) f g x y z x' y' z') : f = g := by
  have form : ∀ {x y z : Vtx}, Tri m x y z →
      (∃ i j k e, x = A i ∧ y = B j e ∧ z = C k e) ∨
      (∃ i j, x = A i ∧ y = B j false ∧ z = B j true) ∨
      ∃ i k, x = A i ∧ y = C k false ∧ z = C k true := by
    intro x y z h
    rcases x with i | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;> rcases y with i' | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;>
      rcases z with i'' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [Tri] at h ⊢ <;> tauto
  have sw : ∀ {φ : Vtx → ℝ} {x y z : Vtx}, (∀ v, v ≠ x → v ≠ y → v ≠ z → φ v = 0) →
      ∀ v, v ≠ x → v ≠ z → v ≠ y → φ v = 0 := fun H v a b c => H v a c b
  rcases form h with ⟨i, j, k, e, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, k, rfl, rfl, rfl⟩ <;>
    rcases form h' with ⟨i', j', k', e', rfl, rfl, rfl⟩ | ⟨i', j', rfl, rfl, rfl⟩ |
      ⟨i', k', rfl, rfl, rfl⟩
  · obtain ⟨r1, r2, r3⟩ := cross_main hm hf hg h h' hb
    exact agree3 hfs hgs r1 r2 r3
  · rcases cross_left hm hg hf h' h hb.symm with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · exact agree3 hfs hgs r1.symm r2.symm r3.symm
    · exact agree3 hfs (sw hgs) r1.symm r2.symm r3.symm
  · rcases cross_right hm hg hf h' h hb.symm with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · exact agree3 (sw hfs) hgs r1.symm r2.symm r3.symm
    · exact agree3 (sw hfs) (sw hgs) r1.symm r2.symm r3.symm
  · rcases cross_left hm hf hg h h' hb with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · exact agree3 hfs hgs r1 r2 r3
    · exact agree3 (sw hfs) hgs r1 r2 r3
  · obtain ⟨r1, r2, r3⟩ := cross_BB hm hf hg hb
    exact agree3 hfs hgs r1 r2 r3
  · obtain ⟨r1, r2, r3⟩ := cross_BC hm hf hg hb
    exact agree3 hfs hgs r1 r2 r3
  · rcases cross_right hm hf hg h h' hb with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · exact agree3 hfs (sw hgs) r1 r2 r3
    · exact agree3 (sw hfs) (sw hgs) r1 r2 r3
  · obtain ⟨r1, r2, r3⟩ := cross_BC hm hg hf hb.symm
    exact agree3 hfs hgs r1.symm r2.symm r3.symm
  · obtain ⟨r1, r2, r3⟩ := cross_CC hm hf hg hb
    exact agree3 hfs hgs r1 r2 r3

end

/-- The same for weights on the points of space. -/
theorem points_unique {m : ℕ} (hm : 1 ≤ m) {f g : Vtx → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hg : ∀ v, 0 ≤ g v) {x y z x' y' z' : Vtx} (h : Tri m x y z) (h' : Tri m x' y' z')
    (hfs : ∀ v, v ≠ x → v ≠ y → v ≠ z → f v = 0)
    (hgs : ∀ v, v ≠ x' → v ≠ y' → v ≠ z' → g v = 0)
    (h1 : f x + f y + f z = g x' + g y' + g z')
    (h2 : f x • pos (big m) x + f y • pos (big m) y + f z • pos (big m) z
      = g x' • pos (big m) x' + g y' • pos (big m) y' + g z' • pos (big m) z') : f = g := by
  have hq0 : 0 < big m := by linarith [(big_pos hm).1]
  have hL := fun v => denom_pos hq0 v
  have c : ∀ n : Fin 3, f x * pos (big m) x n + f y * pos (big m) y n + f z * pos (big m) z n
      = g x' * pos (big m) x' n + g y' * pos (big m) y' n + g z' * pos (big m) z' n := by
    intro n
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v n) h2
    simpa using this
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  simp only [pos, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at c0 c1 c2
  have key := weights_unique hm (f := fun v => f v / (cw v + cx (big m) v))
    (g := fun v => g v / (cw v + cx (big m) v)) (fun v => div_nonneg (hf v) (hL v).le)
    (fun v => div_nonneg (hg v) (hL v).le) h h'
    (fun v a b c => by simp only [hfs v a b c, zero_div])
    (fun v a b c => by simp only [hgs v a b c, zero_div]) (by
      have d : ∀ φ : Vtx → ℝ, ∀ v, φ v / (cw v + cx (big m) v) * cw v
          = φ v - φ v * (cx (big m) v / (cw v + cx (big m) v)) := by
        intro φ v
        have := (hL v).ne'
        field_simp
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [d]
        linear_combination h1 - c1
      · simp only [div_mul_eq_mul_div, ← mul_div_assoc] at c0 ⊢
        exact c0
      · simp only [div_mul_eq_mul_div, ← mul_div_assoc] at c1 ⊢
        exact c1
      · simp only [div_mul_eq_mul_div, ← mul_div_assoc] at c2 ⊢
        exact c2)
  funext v
  have := congrFun key v
  exact (div_left_inj₀ (hL v).ne').1 this

end PolyhedralSurface
