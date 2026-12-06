import Mathlib.Tactic.IntervalCases

/-!
# Non-crossing edge relations on positions

An edge relation on positions is an `E : ℕ → ℕ → Prop` whose edges `E a b` have `a < b`.
`NC E`: no two edges `(a, b)`, `(c, d)` with `a < c < b < d`.
-/

namespace OT

def NC (E : ℕ → ℕ → Prop) : Prop :=
  ∀ a b c d, E a b → E c d → a < c → c < b → b < d → False

/-- Adding all edges between consecutive positions keeps a relation non-crossing. -/
theorem nc_cons {E : ℕ → ℕ → Prop} (h : NC E) : NC (fun a b => b = a + 1 ∨ E a b) := by
  intro a b c d h1 h2 hac hcb hbd
  rcases h1 with h1 | h1
  · omega
  rcases h2 with h2 | h2
  · omega
  exact h a b c d h1 h2 hac hcb hbd

/-- Inserting a point `u + 1` between `u` and `u + 2` (where no edge ends at `u + 1`),
deleting the edge `(u, u + 2)` and joining the new point to an apex `z` that is joined to
both `u` and `u + 2`. -/
theorem nc_ins {E : ℕ → ℕ → Prop} (h : NC E) (z u : ℕ) (hz : z < u)
    (h1 : E z u) (h2 : E z (u + 2))
    (hq : ∀ a b, E a b → a ≠ u + 1 ∧ b ≠ u + 1) :
    NC (fun a b => (E a b ∧ ¬ (a = u ∧ b = u + 2)) ∨ (a = z ∧ b = u + 1)) := by
  intro a b c d h1' h2' hac hcb hbd
  rcases h1' with ⟨e1, n1⟩ | ⟨ha, hb⟩ <;> rcases h2' with ⟨e2, n2⟩ | ⟨hc, hd⟩
  · exact h a b c d e1 e2 hac hcb hbd
  · -- (a,b) in E, (z, u+1) new: a < z < b < u + 1
    have := hq a b e1
    by_cases hb : b < u
    · exact h a b z u e1 h1 (by omega) (by omega) hb
    · have hb' : b = u := by omega
      rw [hb'] at e1
      exact h a u z (u + 2) e1 h2 (by omega) (by omega) (by omega)
  · -- (z, u+1) new, (c, d) in E: z < c < u + 1 < d
    have := hq c d e2
    by_cases hc' : c < u
    · exact h z u c d h1 e2 (by omega) hc' (by omega)
    · have hc'' : c = u := by omega
      have hd' : d ≠ u + 2 := fun hd' => n2 ⟨hc'', hd'⟩
      rw [hc''] at e2
      exact h z (u + 2) u d h2 e2 (by omega) (by omega) (by omega)
  · omega

/-- Edges of the base graph that are not diameters, on positions `0 .. 4m-1` of the
circular order: consecutive positions, the wrap-around pair, and the fans of the four
corners `0, m, 2m, 3m`. -/
def ND (m a b : ℕ) : Prop :=
  b = a + 1 ∨ (a = 0 ∧ b = 4 * m - 1) ∨
    ((a = 0 ∨ a = m ∨ a = 2 * m ∨ a = 3 * m) ∧ b ≤ a + m) ∨ (a = 0 ∧ b = 3 * m)

/-- The base graph with diagonal `d` (0: positions `0, 2m`; 1: positions `m, 3m`). -/
def BaseE (m d a b : ℕ) : Prop :=
  a < b ∧ b < 4 * m ∧ (ND m a b ∨ (d = 0 ∧ a = 0 ∧ b = 2 * m) ∨ (d = 1 ∧ a = m ∧ b = 3 * m))

/-- The base graph on doubled positions. -/
def DB (m d a b : ℕ) : Prop := a % 2 = 0 ∧ b % 2 = 0 ∧ BaseE m d (a / 2) (b / 2)

/-- The graph `H`: doubled base graph, two tripod letters at odd positions `2 P1 + 1`,
`2 P2 + 1` with apexes `2 Z1`, `2 Z2`, and all consecutive pairs. -/
def HE (m d Z1 P1 Z2 P2 : ℕ) (a b : ℕ) : Prop :=
  b = a + 1 ∨
    ((((DB m d a b ∧ ¬ (a = 2 * P1 ∧ b = 2 * P1 + 2)) ∨ (a = 2 * Z1 ∧ b = 2 * P1 + 1)) ∧
        ¬ (a = 2 * P2 ∧ b = 2 * P2 + 2)) ∨ (a = 2 * Z2 ∧ b = 2 * P2 + 1))

theorem nc_base (m d : ℕ) : NC (BaseE m d) := by
  intro a b c e h1 h2 h3 h4 h5
  obtain ⟨l1, u1, h1⟩ := h1
  obtain ⟨l2, u2, h2⟩ := h2
  unfold ND at h1 h2
  rcases h1 with (h1 | h1 | ⟨h1 | h1 | h1 | h1, h1'⟩ | h1) | h1 | h1 <;>
  rcases h2 with (h2 | h2 | ⟨h2 | h2 | h2 | h2, h2'⟩ | h2) | h2 | h2 <;> omega

theorem nc_DB (m d : ℕ) : NC (DB m d) := by
  intro a b c e h1 h2 h3 h4 h5
  unfold DB at h1 h2
  exact nc_base m d _ _ _ _ h1.2.2 h2.2.2 (by omega) (by omega) (by omega)

theorem DB_two {m d a b : ℕ} (h : BaseE m d a b) : DB m d (2 * a) (2 * b) := by
  refine ⟨by omega, by omega, ?_⟩
  have e1 : 2 * a / 2 = a := by omega
  have e2 : 2 * b / 2 = b := by omega
  rw [e1, e2]; exact h

theorem fan_base {m d z p : ℕ} (hz : z = 0 ∨ z = m ∨ z = 2 * m ∨ z = 3 * m) (h1 : z < p)
    (h2 : p ≤ z + m) (h3 : p < 4 * m) : DB m d (2 * z) (2 * p) :=
  DB_two ⟨h1, h3, Or.inl (Or.inr (Or.inr (Or.inl ⟨hz, h2⟩)))⟩

theorem fan_base' {m d z p : ℕ} (hz : z = 0 ∨ z = m ∨ z = 2 * m ∨ z = 3 * m) (h1 : z < p)
    (h2 : p + 1 ≤ z + m) (h3 : p + 1 < 4 * m) : DB m d (2 * z) (2 * p + 2) := by
  have := fan_base (d := d) hz (p := p + 1) (by omega) h2 h3
  rwa [Nat.mul_succ] at this

theorem HE_lt {m d Z1 P1 Z2 P2 a b : ℕ} (h1 : Z1 < P1) (h2 : Z2 < P2)
    (h : HE m d Z1 P1 Z2 P2 a b) : a < b := by
  unfold HE DB BaseE at h; omega

theorem nc_H (m d Z1 P1 Z2 P2 : ℕ)
    (hZ1 : Z1 = 0 ∨ Z1 = m ∨ Z1 = 2 * m ∨ Z1 = 3 * m) (hP1 : Z1 < P1) (hP1' : P1 + 1 ≤ Z1 + m)
    (hP1'' : P1 + 1 < 4 * m)
    (hZ2 : Z2 = 0 ∨ Z2 = m ∨ Z2 = 2 * m ∨ Z2 = 3 * m) (hP2 : Z2 < P2) (hP2' : P2 + 1 ≤ Z2 + m)
    (hP2'' : P2 + 1 < 4 * m) (h12 : P1 ≠ P2) :
    NC (HE m d Z1 P1 Z2 P2) := by
  have n1 : NC (fun a b => (DB m d a b ∧ ¬ (a = 2 * P1 ∧ b = 2 * P1 + 2)) ∨
      (a = 2 * Z1 ∧ b = 2 * P1 + 1)) :=
    nc_ins (nc_DB m d) (2 * Z1) (2 * P1) (by omega)
      (fan_base hZ1 hP1 (by omega) (by omega)) (fan_base' hZ1 hP1 hP1' hP1'')
      (by intro a b h; unfold DB at h; omega)
  have n2 : NC (fun a b => (((DB m d a b ∧ ¬ (a = 2 * P1 ∧ b = 2 * P1 + 2)) ∨
      (a = 2 * Z1 ∧ b = 2 * P1 + 1)) ∧ ¬ (a = 2 * P2 ∧ b = 2 * P2 + 2)) ∨
      (a = 2 * Z2 ∧ b = 2 * P2 + 1)) := by
    refine nc_ins n1 (2 * Z2) (2 * P2) (by omega) ?_ ?_ ?_
    · left; refine ⟨fan_base hZ2 hP2 (by omega) (by omega), ?_⟩
      rcases hZ2 with h | h | h | h <;> omega
    · left; refine ⟨fan_base' hZ2 hP2 hP2' hP2'', ?_⟩
      rcases hZ2 with h | h | h | h <;> omega
    · intro a b h
      rcases h with ⟨h, _⟩ | h
      · unfold DB at h; omega
      · omega
  exact nc_cons n2

/-- The last graph `S`: letters at positions `0`, `12w+1`, `24w+2`, each joined to the
positions up to the next letter (the third one to everything after it), the triangle on the
letters, and all consecutive pairs. -/
def ES (w a b : ℕ) : Prop :=
  a < b ∧ (b = a + 1 ∨ (a = 0 ∧ (b ≤ 12 * w + 1 ∨ b = 24 * w + 2)) ∨
    (a = 12 * w + 1 ∧ b ≤ 24 * w + 2) ∨ a = 24 * w + 2)

theorem nc_S (w : ℕ) : NC (ES w) := by
  intro a b c d h1 h2 h3 h4 h5
  unfold ES at h1 h2
  omega

end OT
