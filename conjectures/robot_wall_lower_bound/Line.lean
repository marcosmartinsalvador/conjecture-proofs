import conjectures.robot_wall_lower_bound.Content

/-! The heights of the strips: a copy of level `l + 1` has two copies of level `l` above each other,
with a gap in between. -/

namespace WallLower

open Finset

noncomputable section

/-- the numbers of a drawing: `L` levels, strips of height `V`, gaps `E l`, and `Z`, `G` for the size
of the part of the plane that is filled -/
structure Geo where
  L : ℕ
  V : ℝ
  E : ℕ → ℝ
  G : ℝ
  Z : ℕ
  hV : 1 ≤ V
  hG : 1 ≤ G
  hE : ∀ l, 3 * V ≤ E l

namespace Geo

variable (g : Geo)

/-- height of a copy -/
def H : ℕ → ℝ
  | 0 => g.V
  | l + 1 => 2 * H l + g.E l

/-- the upper half of a copy starts at this height -/
def S (l : ℕ) : ℝ := g.H l + g.E l

/-- height of the bottom of the strip `a` in its copy of level `l` -/
def lo : ℕ → Str → ℝ
  | 0, _ => 0
  | l + 1, a => lo l a + if a l = true then g.S l else 0

/-- bottom of the strip `a` -/
def bot (a : Str) : ℝ := g.lo g.L a

/-- the bottom of the copy of level `l` in which the strip `a` lies -/
def base (l : ℕ) (a : Str) : ℝ := g.bot a - g.lo l a

/-- names of strips -/
def W (a : Str) : Prop := ∀ j, g.L ≤ j → a j = false

lemma E_pos (l : ℕ) : 0 < g.E l := by have := g.hE l; have := g.hV; linarith

lemma H_pos : ∀ l, g.V ≤ g.H l
  | 0 => le_rfl
  | l + 1 => by
    have h1 := H_pos l; have h2 := g.E_pos l; have := g.hV
    rw [H]; linarith

lemma H_succ (l : ℕ) : g.H (l + 1) = g.S l + g.H l := by rw [H, S]; ring

lemma lo_nonneg (a : Str) : ∀ l, 0 ≤ g.lo l a
  | 0 => le_rfl
  | l + 1 => by
    have h1 := lo_nonneg a l; have h2 := g.E_pos l; have h3 := g.H_pos l; have := g.hV
    rw [lo]; unfold S; split_ifs <;> linarith

lemma lo_le (a : Str) : ∀ l, g.lo l a + g.V ≤ g.H l
  | 0 => by simp [lo, H]
  | l + 1 => by
    have h1 := lo_le a l; have h2 := g.E_pos l; have h3 := g.H_pos l; have := g.hV
    rw [lo, H_succ]; unfold S; split_ifs <;> linarith

lemma lo_congr {a b : Str} : ∀ l, (∀ j < l, a j = b j) → g.lo l a = g.lo l b
  | 0, _ => rfl
  | l + 1, h => by
    rw [lo, lo, lo_congr l fun j hj => h j (by omega), h l (by omega)]

lemma lo_zero : ∀ l, g.lo l (fun _ => false) = 0
  | 0 => rfl
  | l + 1 => by rw [lo, lo_zero l]; simp

lemma base_succ (l : ℕ) (a : Str) :
    g.base l a = g.base (l + 1) a + if a l = true then g.S l else 0 := by
  unfold base; rw [lo]; ring

lemma base_top (a : Str) : g.base g.L a = 0 := sub_self _

/-- `y` is in the copy of level `l` of the strip `a`, up to `e` -/
def inR (e : ℝ) (l : ℕ) (a : Str) (y : ℝ) : Prop :=
  g.base l a - e ≤ y ∧ y ≤ g.base l a + g.H l + e

variable {g} {e : ℝ}

lemma inR.succ (h0 : 0 ≤ e) {l : ℕ} {a : Str} {y : ℝ} (h : g.inR e l a y) :
    g.inR e (l + 1) a y := by
  obtain ⟨h1, h2⟩ := h
  have h3 := g.H_pos l; have h4 := g.E_pos l; have := g.hV
  rw [base_succ] at h1 h2
  unfold inR
  rw [H_succ]; unfold S at *
  split_ifs at h1 h2 <;> constructor <;> linarith

lemma inR.mono (h0 : 0 ≤ e) {l k : ℕ} (hk : l ≤ k) {a : Str} {y : ℝ} (h : g.inR e l a y) :
    g.inR e k a y := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih.succ h0

lemma base_congr {l : ℕ} {a b : Str} (ha : g.W a) (hb : g.W b) (h : ∀ j, l ≤ j → a j = b j) :
    g.base l a = g.base l b := by
  by_cases hl : l ≤ g.L
  · induction hn : g.L - l generalizing l with
    | zero =>
      have : l = g.L := by omega
      rw [this, base_top, base_top]
    | succ n ih =>
      have h1 := ih (l := l + 1) (fun j hj => h j (by omega)) (by omega) (by omega)
      rw [g.base_succ l a, g.base_succ l b, h1, h l le_rfl]
  · have key : ∀ (c : Str), g.W c → ∀ l, g.L ≤ l → g.base l c = 0 := by
      intro c hc l hl
      induction l, hl using Nat.le_induction with
      | base => exact base_top g c
      | succ l hl ih =>
        rw [base_succ, hc l hl] at ih
        simpa using ih
    rw [key a ha l (by omega), key b hb l (by omega)]

/-- a height near a copy determines the copy -/
lemma uniq (h0 : 0 ≤ e) (he : e ≤ g.V) {a b : Str} (ha : g.W a) (hb : g.W b) {y : ℝ} (l : ℕ)
    (h1 : g.inR e l a y) (h2 : g.inR e l b y) : ∀ j, l ≤ j → a j = b j := by
  by_cases hl : l ≤ g.L
  · induction hn : g.L - l generalizing l with
    | zero =>
      intro j hj
      rw [ha j (by omega), hb j (by omega)]
    | succ n ih =>
      have h3 := ih (l + 1) (h1.succ h0) (h2.succ h0) (by omega) (by omega)
      have h4 := base_congr ha hb h3
      intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · obtain ⟨h5, h6⟩ := h1
        obtain ⟨h7, h8⟩ := h2
        have h9 := g.hE l; have := g.hV
        rw [base_succ] at h5 h6 h7 h8
        rw [h4] at h5 h6
        unfold S at *
        cases h10 : a l <;> cases h11 : b l
        · rfl
        · simp only [h10, h11, if_true, if_false, reduceCtorEq] at h5 h6 h7 h8; linarith
        · simp only [h10, h11, if_true, if_false, reduceCtorEq] at h5 h6 h7 h8; linarith
        · rfl
      · exact h3 j hj
  · intro j hj
    rw [ha j (by omega), hb j (by omega)]

variable (g) in
/-- `y` is in the gap of the copy of level `l + 1` in which the strip `a` lies, at least `e` from its ends -/
def inG (e : ℝ) (l : ℕ) (a : Str) (y : ℝ) : Prop :=
  g.base (l + 1) a + g.H l + e < y ∧ y < g.base (l + 1) a + g.S l - e

lemma inG.inR (h0 : 0 ≤ e) {l : ℕ} {a : Str} {y : ℝ} (h : g.inG e l a y) : g.inR e (l + 1) a y := by
  obtain ⟨h1, h2⟩ := h
  have h3 := g.H_pos l; have := g.hV
  unfold Geo.inR; rw [H_succ]
  constructor <;> linarith

lemma not_inG (h0 : 0 ≤ e) (he : e ≤ g.V) {a b : Str} (ha : g.W a) (hb : g.W b) {y : ℝ} {l : ℕ}
    (h1 : g.inR e l a y) (h2 : g.inG e l b y) : False := by
  have h3 := base_congr ha hb (uniq h0 he ha hb (l + 1) (h1.succ h0) (h2.inR h0))
  obtain ⟨h4, h5⟩ := h1
  obtain ⟨h6, h7⟩ := h2
  rw [base_succ, h3] at h4 h5
  split_ifs at h4 h5 <;> linarith

lemma inG_uniq (h0 : 0 ≤ e) (he : e ≤ g.V) {a b : Str} (ha : g.W a) (hb : g.W b) {y : ℝ} {l k : ℕ}
    (h1 : g.inG e l a y) (h2 : g.inG e k b y) : l = k ∧ g.base (l + 1) a = g.base (l + 1) b := by
  have h3 : l = k := by
    rcases lt_trichotomy l k with h | h | h
    · exact (not_inG h0 he ha hb ((h1.inR h0).mono h0 h) h2).elim
    · exact h
    · exact (not_inG h0 he hb ha ((h2.inR h0).mono h0 h) h1).elim
  subst h3
  exact ⟨rfl, base_congr ha hb (uniq h0 he ha hb (l + 1) (h1.inR h0) (h2.inR h0))⟩

/-- every height in a copy is near a strip or in a gap -/
lemma locate (h0 : 0 ≤ e) (he : e ≤ g.V) (l : ℕ) : ∀ y, -e ≤ y → y ≤ g.H l + e →
    ∃ a : Str, (∀ j, l ≤ j → a j = false) ∧
      ((g.lo l a - e ≤ y ∧ y ≤ g.lo l a + g.V + e) ∨
        ∃ j < l, g.lo l a - g.lo (j + 1) a + g.H j + e < y ∧ y < g.lo l a - g.lo (j + 1) a + g.S j - e) := by
  induction l with
  | zero =>
    intro y h1 h2
    exact ⟨fun _ => false, fun _ _ => rfl, Or.inl ⟨by simp only [lo]; linarith, by simpa [lo, H] using h2⟩⟩
  | succ l ih =>
    intro y h1 h2
    by_cases h3 : y ≤ g.H l + e
    · obtain ⟨a, ha, h4⟩ := ih y h1 h3
      have e1 : g.lo (l + 1) a = g.lo l a := by rw [lo, ha l le_rfl]; simp
      refine ⟨a, fun j hj => ha j (by omega), ?_⟩
      rw [e1]
      rcases h4 with h4 | ⟨j, hj, h4⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h4⟩
    · by_cases h5 : g.S l - e ≤ y
      · obtain ⟨a, ha, h4⟩ := ih (y - g.S l) (by linarith) (by rw [H_succ] at h2; linarith)
        have e0 : ∀ j ≤ l, g.lo j (Function.update a l true) = g.lo j a := fun j hj =>
          g.lo_congr j fun i hi => Function.update_of_ne (by omega) _ _
        have e1 : g.lo (l + 1) (Function.update a l true) = g.lo l a + g.S l := by
          rw [lo, e0 l le_rfl]; simp
        refine ⟨Function.update a l true, fun j hj => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact ha j (by omega)
        · rw [e1]
          rcases h4 with h4 | ⟨j, hj, h4⟩
          · left; constructor <;> linarith
          · refine Or.inr ⟨j, by omega, ?_⟩
            rw [e0 (j + 1) hj]
            constructor <;> linarith
      · refine ⟨fun _ => false, fun _ _ => rfl, Or.inr ⟨l, by omega, ?_⟩⟩
        rw [lo_zero]
        constructor <;> linarith

/-- distance between two different strips -/
lemma dist_strip {a b : Str} (ha : g.W a) (hb : g.W b) {i : ℕ} (h : a i ≠ b i)
    (h' : ∀ j, i < j → a j = b j) : g.V + g.E i ≤ |g.bot a - g.bot b| := by
  have key : ∀ a b : Str, g.W a → g.W b → a i = true → b i = false → (∀ j, i < j → a j = b j) →
      g.V + g.E i ≤ g.bot a - g.bot b := by
    intro a b ha hb h1 h2 h3
    have h4 := base_congr ha hb (l := i + 1) fun j hj => h3 j hj
    have h5 := g.base_succ i a
    have h6 := g.base_succ i b
    rw [h1] at h5; rw [h2] at h6
    simp only [if_true, if_false, reduceCtorEq] at h5 h6
    have h7 : g.bot a = g.base i a + g.lo i a := by unfold base; ring
    have h8 : g.bot b = g.base i b + g.lo i b := by unfold base; ring
    have h9 := g.lo_nonneg a i
    have h10 := g.lo_le b i
    unfold S at h5
    linarith
  cases h1 : a i <;> cases h2 : b i
  · exact absurd (h1.trans h2.symm) h
  · rw [abs_sub_comm]
    exact (key b a hb ha h2 h1 fun j hj => (h' j hj).symm).trans (le_abs_self _)
  · exact (key a b ha hb h1 h2 h').trans (le_abs_self _)
  · exact absurd (h1.trans h2.symm) h

lemma exists_top {a b : Str} (ha : g.W a) (hb : g.W b) (h : a ≠ b) :
    ∃ i, a i ≠ b i ∧ ∀ j, i < j → a j = b j := by
  classical
  have h1 : ∃ i, a i ≠ b i := by
    by_contra h2; push_neg at h2; exact h (funext h2)
  obtain ⟨i, hi⟩ := h1
  have h2 : ∀ i, a i ≠ b i → i ≤ g.L := by
    intro i hi
    by_contra h3
    exact hi ((ha i (by omega)).trans (hb i (by omega)).symm)
  refine ⟨Nat.findGreatest (fun i => a i ≠ b i) g.L, Nat.findGreatest_spec (P := fun i => a i ≠ b i) (h2 i hi) hi, fun j hj => ?_⟩
  by_contra h3
  exact absurd (Nat.le_findGreatest (P := fun i => a i ≠ b i) (h2 j h3) h3) (by omega)

lemma dist_strip' {a b : Str} (ha : g.W a) (hb : g.W b) (h : a ≠ b) :
    4 * g.V ≤ |g.bot a - g.bot b| := by
  obtain ⟨i, h1, h2⟩ := exists_top ha hb h
  have := dist_strip ha hb h1 h2
  have := g.hE i
  linarith

end Geo

end

end WallLower
