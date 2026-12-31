import conjectures.robot_wall_lower_bound.Line
import conjectures.robot_wall_lower_bound.Statement

/-! The scene: columns of width 1. In the columns `[2 z, 2 z + 1]` the strips have height `V`, in the
columns `[2 z + 1, 2 z + 2]` they are wider by `V` on both sides. All gaps are filled with one box per
column. Where the pattern `B` says so, the strip in the column `[2 z + 1, 2 z + 2]` is filled as well. -/

namespace WallLower

open RobotWall

noncomputable section

namespace Geo

variable (g : Geo)

/-- the strips are wider in the odd columns -/
def ex (m : ℤ) : ℝ := if Odd m then g.V else 0

lemma ex_nonneg (m : ℤ) : 0 ≤ g.ex m := by have := g.hV; unfold ex; split_ifs <;> linarith
lemma ex_le (m : ℤ) : g.ex m ≤ g.V := by have := g.hV; unfold ex; split_ifs <;> linarith
lemma ex_odd (z : ℤ) : g.ex (2 * z + 1) = g.V := if_pos ⟨z, rfl⟩
lemma ex_even (z : ℤ) : g.ex (2 * z) = 0 := if_neg (by rw [Int.not_odd_iff_even]; exact ⟨z, by ring⟩)

/-- names of the boxes -/
inductive Ix
  | slot (z : ℤ) (a : Str)
  | gap (m : ℤ) (j : ℕ) (a : Str)
  | below (m : ℤ)
  | above (m : ℤ)

/-- the boxes -/
def box : Ix → Obstacle
  | .slot z a => ⟨2 * z + 1, 2 * z + 1 + 1, g.bot a - g.V, g.bot a + 2 * g.V, le_rfl, by
      have := g.hV; linarith⟩
  | .gap m j a => ⟨m, m + 1, g.base (j + 1) a + g.H j + g.ex m, g.base (j + 1) a + g.S j - g.ex m,
      le_rfl, by have := g.hV; have := g.hE j; have := g.ex_le m; unfold S; linarith⟩
  | .below m => ⟨m, m + 1, - g.ex m - g.G, - g.ex m, le_rfl, by have := g.hG; linarith⟩
  | .above m => ⟨m, m + 1, g.H g.L + g.ex m, g.H g.L + g.ex m + g.G, le_rfl, by
      have := g.hG; linarith⟩

/-- which of them are there -/
def valid (B : ℤ → Str → Bool) : Ix → Prop
  | .slot z a => B z a = true ∧ g.W a ∧ -(g.Z : ℤ) ≤ z ∧ z < g.Z
  | .gap m j a => j < g.L ∧ g.W a ∧ -(2 * g.Z : ℤ) ≤ m ∧ m < 2 * g.Z
  | .below m => -(2 * g.Z : ℤ) ≤ m ∧ m < 2 * g.Z
  | .above m => -(2 * g.Z : ℤ) ≤ m ∧ m < 2 * g.Z

/-- column of a box -/
def col : Ix → ℤ
  | .slot z _ => 2 * z + 1
  | .gap m _ _ => m
  | .below m => m
  | .above m => m

/-- the heights in the interior of a box -/
def hts : Ix → ℝ → Prop
  | .slot _ a, y => g.bot a - g.V < y ∧ y < g.bot a + 2 * g.V
  | .gap m j a, y => g.inG (g.ex m) j a y
  | .below m, y => - g.ex m - g.G < y ∧ y < - g.ex m
  | .above m, y => g.H g.L + g.ex m < y ∧ y < g.H g.L + g.ex m + g.G

lemma mem_box (i : Ix) (p : ℂ) : p ∈ (g.box i).interior ↔
    ((col i : ℤ) : ℝ) < p.re ∧ p.re < (col i : ℤ) + 1 ∧ g.hts i p.im := by
  cases i <;> simp only [box, Obstacle.interior, Set.mem_setOf_eq, col, hts, inG] <;> push_cast <;>
    exact Iff.rfl

lemma inR_zero {e : ℝ} (a : Str) (y : ℝ) :
    g.inR e 0 a y ↔ g.bot a - e ≤ y ∧ y ≤ g.bot a + g.V + e := by
  unfold inR base; simp only [lo, H, sub_zero]

/-- in a copy, also in the whole one -/
lemma inR_top {e : ℝ} (h0 : 0 ≤ e) {l : ℕ} (hl : l ≤ g.L) {a : Str} {y : ℝ}
    (h : g.inR e l a y) : -e ≤ y ∧ y ≤ g.H g.L + e := by
  have h1 := h.mono h0 hl
  unfold inR at h1
  rw [base_top] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- the boxes of the same column are equal or have no common height -/
lemma box_uniq {B : ℤ → Str → Bool} {i i' : Ix} (hi : g.valid B i) (hi' : g.valid B i')
    (hc : col i = col i') {y : ℝ} (h : g.hts i y) (h' : g.hts i' y) : g.box i = g.box i' := by
  have hV := g.hV
  have key : ∀ (z : ℤ) (a : Str) (m : ℤ), g.hts (.slot z a) y → 2 * z + 1 = m →
      g.inR (g.ex m) 0 a y := by
    rintro z a m ⟨h1, h2⟩ rfl
    rw [inR_zero, ex_odd]; constructor <;> linarith
  have low : ∀ (m : ℤ) (a : Str) (l : ℕ), l ≤ g.L → g.inR (g.ex m) l a y → ¬ g.hts (.below m) y := by
    rintro m a l hl h1 ⟨_, h3⟩
    have := g.inR_top (g.ex_nonneg m) hl h1
    linarith [this.1]
  have upp : ∀ (m : ℤ) (a : Str) (l : ℕ), l ≤ g.L → g.inR (g.ex m) l a y → ¬ g.hts (.above m) y := by
    rintro m a l hl h1 ⟨h3, _⟩
    have := g.inR_top (g.ex_nonneg m) hl h1
    linarith [this.2]
  have ba : ∀ m, g.hts (.below m) y → ¬ g.hts (.above m) y := by
    rintro m ⟨_, h1⟩ ⟨h2, _⟩
    have := g.ex_nonneg m
    have := g.H_pos g.L
    linarith
  cases i with
  | slot z a =>
    cases i' with
    | slot z' a' =>
      have h1 : z = z' := by simp only [col] at hc; omega
      subst h1
      have h2 := uniq (g.ex_nonneg _) (g.ex_le _) hi.2.1 hi'.2.1 0 (key z a _ h rfl) (key z a' _ h' rfl)
      have : a = a' := funext fun j => h2 j (Nat.zero_le _)
      rw [this]
    | gap m j a' =>
      exact (not_inG (g.ex_nonneg m) (g.ex_le m) hi.2.1 hi'.2.1
        ((key z a m h hc).mono (g.ex_nonneg m) (Nat.zero_le j)) h').elim
    | below m => exact absurd h' (low m a 0 (Nat.zero_le _) (key z a m h hc))
    | above m => exact absurd h' (upp m a 0 (Nat.zero_le _) (key z a m h hc))
  | gap m j a =>
    cases i' with
    | slot z' a' =>
      exact (not_inG (g.ex_nonneg m) (g.ex_le m) hi'.2.1 hi.2.1
        ((key z' a' m h' hc.symm).mono (g.ex_nonneg m) (Nat.zero_le j)) h).elim
    | gap m' j' a' =>
      have h1 : m = m' := hc
      subst h1
      obtain ⟨h2, h3⟩ := inG_uniq (g.ex_nonneg m) (g.ex_le m) hi.2.1 hi'.2.1 h h'
      subst h2
      simp only [box, h3]
    | below m' =>
      have h1 : m = m' := hc
      subst h1
      exact absurd h' (low m a (j + 1) hi.1 (h.inR (g.ex_nonneg m)))
    | above m' =>
      have h1 : m = m' := hc
      subst h1
      exact absurd h' (upp m a (j + 1) hi.1 (h.inR (g.ex_nonneg m)))
  | below m =>
    cases i' with
    | slot z' a' => exact absurd h (low m a' 0 (Nat.zero_le _) (key z' a' m h' hc.symm))
    | gap m' j' a' =>
      have h1 : m = m' := hc
      subst h1
      exact absurd h (low m a' (j' + 1) hi'.1 (h'.inR (g.ex_nonneg m)))
    | below m' =>
      have h1 : m = m' := hc
      rw [h1]
    | above m' =>
      have h1 : m = m' := hc
      subst h1
      exact absurd h' (ba m h)
  | above m =>
    cases i' with
    | slot z' a' => exact absurd h (upp m a' 0 (Nat.zero_le _) (key z' a' m h' hc.symm))
    | gap m' j' a' =>
      have h1 : m = m' := hc
      subst h1
      exact absurd h (upp m a' (j' + 1) hi'.1 (h'.inR (g.ex_nonneg m)))
    | below m' =>
      have h1 : m = m' := hc
      subst h1
      exact absurd h (ba m h')
    | above m' =>
      have h1 : m = m' := hc
      rw [h1]

lemma W_finite : {a : Str | g.W a}.Finite := by
  refine Set.Finite.of_injOn (f := fun a (j : Fin g.L) => a j) (t := Set.univ) (fun _ _ => trivial) ?_
    Set.finite_univ
  intro a ha b hb h
  funext j
  by_cases hj : j < g.L
  · exact congrFun h ⟨j, hj⟩
  · rw [ha j (by omega), hb j (by omega)]

lemma valid_finite (B : ℤ → Str → Bool) : {i | g.valid B i}.Finite := by
  have h1 := (((Set.finite_Ico (-(g.Z : ℤ)) g.Z).prod g.W_finite).image fun x => Ix.slot x.1 x.2)
  have h2 := (((Set.finite_Ico (-(2 * g.Z : ℤ)) (2 * g.Z)).prod
    ((Set.finite_Iio g.L).prod g.W_finite)).image fun x => Ix.gap x.1 x.2.1 x.2.2)
  have h3 := (Set.finite_Ico (-(2 * g.Z : ℤ)) (2 * g.Z)).image Ix.below
  have h4 := (Set.finite_Ico (-(2 * g.Z : ℤ)) (2 * g.Z)).image Ix.above
  refine ((h1.union h2).union (h3.union h4)).subset ?_
  intro i hi
  cases i with
  | slot z a => exact Or.inl (Or.inl ⟨(z, a), ⟨⟨hi.2.2.1, hi.2.2.2⟩, hi.2.1⟩, rfl⟩)
  | gap m j a => exact Or.inl (Or.inr ⟨(m, j, a), ⟨⟨hi.2.2.1, hi.2.2.2⟩, hi.1, hi.2.1⟩, rfl⟩)
  | below m => exact Or.inr (Or.inl ⟨m, ⟨hi.1, hi.2⟩, rfl⟩)
  | above m => exact Or.inr (Or.inr ⟨m, ⟨hi.1, hi.2⟩, rfl⟩)

lemma col_eq {m k : ℤ} {x : ℝ} (h1 : (m : ℝ) < x) (h2 : x < m + 1) (h3 : (k : ℝ) < x)
    (h4 : x < k + 1) : m = k := by
  have h5 : m < k + 1 := by exact_mod_cast h1.trans h4
  have h6 : k < m + 1 := by exact_mod_cast h3.trans h2
  omega

/-- the scene -/
def scn (B : ℤ → Str → Bool) : Scene where
  obstacles := g.box '' {i | g.valid B i}
  finite := (g.valid_finite B).image _
  disjoint := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hne
    refine Set.disjoint_left.2 fun p hp hp' => hne ?_
    rw [mem_box] at hp hp'
    exact g.box_uniq hi hi' (col_eq hp.1 hp.2.1 hp'.1 hp'.2.1) hp.2.2 hp'.2.2
  start_free := by
    rintro _ ⟨i, _, rfl⟩ h
    rw [mem_box] at h
    have h1 : (col i : ℝ) < 0 := by simpa using h.1
    have h2 : (0 : ℝ) < col i + 1 := by simpa using h.2.1
    have h3 : col i < 0 := by exact_mod_cast h1
    have h4 : 0 < col i + 1 := by exact_mod_cast h2
    omega

lemma mem_free {B : ℤ → Str → Bool} {p : ℂ} : p ∈ (g.scn B).free ↔
    ∀ i, g.valid B i → ((col i : ℤ) : ℝ) < p.re → p.re < (col i : ℤ) + 1 → ¬ g.hts i p.im := by
  unfold Scene.free scn
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, mem_box, not_and]

/-- lines between columns are free -/
lemma free_int {B : ℤ → Str → Bool} {p : ℂ} (m : ℤ) (h : p.re = m) : p ∈ (g.scn B).free := by
  rw [mem_free]
  intro i _ h1 h2 _
  rw [h] at h1 h2
  have h3 : col i < m := by exact_mod_cast h1
  have h4 : m < col i + 1 := by exact_mod_cast h2
  omega

/-- a strip is free where it has no box; and the edges of a box are free -/
lemma free_strip {B : ℤ → Str → Bool} {p : ℂ} {a : Str} (ha : g.W a) (m : ℤ)
    (h1 : (m : ℝ) < p.re) (h2 : p.re < m + 1)
    (h3 : g.bot a - g.ex m ≤ p.im ∧ p.im ≤ g.bot a + g.V + g.ex m)
    (h4 : ∀ z, m = 2 * z + 1 → B z a = true → p.im = g.bot a - g.V ∨ p.im = g.bot a + 2 * g.V) :
    p ∈ (g.scn B).free := by
  rw [mem_free]
  intro i hi h5 h6 h7
  have hc : col i = m := col_eq h5 h6 h1 h2
  have hR := (g.inR_zero (e := g.ex m) a p.im).2 h3
  cases i with
  | slot z b =>
    have hm : m = 2 * z + 1 := hc.symm
    subst hm
    have h8 : g.inR (g.ex (2 * z + 1)) 0 b p.im := by
      rw [inR_zero, ex_odd]; constructor <;> linarith [h7.1, h7.2]
    have h9 := uniq (g.ex_nonneg _) (g.ex_le _) ha hi.2.1 0 hR h8
    have h10 : a = b := funext fun j => h9 j (Nat.zero_le _)
    subst h10
    rcases h4 z rfl hi.1 with h | h
    · linarith [h7.1]
    · linarith [h7.2]
  | gap k j b =>
    have hm : k = m := hc
    subst hm
    exact not_inG (g.ex_nonneg k) (g.ex_le k) ha hi.2.1 (hR.mono (g.ex_nonneg k) (Nat.zero_le j)) h7
  | below k =>
    have hm : k = m := hc
    subst hm
    linarith [(g.inR_top (g.ex_nonneg k) (Nat.zero_le _) hR).1, h7.2]
  | above k =>
    have hm : k = m := hc
    subst hm
    linarith [(g.inR_top (g.ex_nonneg k) (Nat.zero_le _) hR).2, h7.1]

/-- a free point in a column is in a strip, and if the place has a box, on its edge -/
lemma cover {B : ℤ → Str → Bool} {p : ℂ} (hp : p ∈ (g.scn B).free) (m : ℤ)
    (h1 : (m : ℝ) < p.re) (h2 : p.re < m + 1) (hm : -(2 * g.Z : ℤ) ≤ m) (hm' : m < 2 * g.Z)
    (h3 : -g.G < p.im) (h4 : p.im < g.G) :
    ∃ a, g.W a ∧ (g.bot a - g.ex m ≤ p.im ∧ p.im ≤ g.bot a + g.V + g.ex m) ∧
      ∀ z, m = 2 * z + 1 → B z a = true → p.im = g.bot a - g.V ∨ p.im = g.bot a + 2 * g.V := by
  rw [mem_free] at hp
  have h0 := g.ex_nonneg m
  have hH := g.H_pos g.L
  have hV := g.hV
  have h5 : -g.ex m ≤ p.im := by
    by_contra h
    exact hp (.below m) ⟨hm, hm'⟩ h1 h2 ⟨by linarith, by linarith⟩
  have h6 : p.im ≤ g.H g.L + g.ex m := by
    by_contra h
    exact hp (.above m) ⟨hm, hm'⟩ h1 h2 ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, h7⟩ := locate h0 (g.ex_le m) g.L p.im h5 h6
  rcases h7 with h7 | ⟨j, hj, h7⟩
  · refine ⟨a, ha, h7, ?_⟩
    rintro z rfl hz
    by_contra h8
    push_neg at h8
    rw [ex_odd] at h7
    have h9 : p.im ≠ g.bot a - g.V := h8.1
    have h10 := h8.2
    unfold bot at *
    refine hp (.slot z a) ⟨hz, ha, by omega, by omega⟩ ?_ ?_ ⟨?_, ?_⟩
    · simp only [col]; exact h1
    · simp only [col]; exact h2
    · exact lt_of_le_of_ne h7.1 (Ne.symm h9)
    · refine lt_of_le_of_ne ?_ h10
      show p.im ≤ g.lo g.L a + 2 * g.V
      linarith [h7.2]
  · exact absurd h7 (hp (.gap m j a) ⟨hj, ha, hm, hm'⟩ h1 h2)

end Geo

end

end WallLower
