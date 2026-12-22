import conjectures.dudeney_round_table.FourRound

/-! The order of `Four.lean` gives the round tables for `16m + 11` and `16m + 10` people. -/

namespace DudeneyRoundTable
namespace Four
open Ex

variable (m : ℕ)

theorem cha {r c : ℕ} (x : ℕ) (hr : r = 8 * m + 4) (h : (K x (x + 1) ∧ Col r c 1 (P r x + P r (x + 1))) ∨
    (¬ K x (x + 1) ∧ Col r c 0 (P r x + P r (x + 1)))) (hm : 1 ≤ m) : (E m hm).Cha c x := by
  subst hr; exact h

local macro "ch3 " a:term : tactic => `(tactic| (
  refine cha m $a rfl ?_ (by assumption)
  have p1 := P_spec (8 * m + 4) $a
  have p2 := P_spec (8 * m + 4) ($a + 1)
  unfold K Col; omega))

set_option maxHeartbeats 4000000

theorem hit (hm : 1 ≤ m) (c : ℕ) (hc : c < 8 * m + 4) (h0 : c ≠ 0) :
    (∃ x, 1 ≤ x ∧ x < 8 * m + 4 ∧ (E m hm).Cha c x) ∨ (E m hm).Zer c 1 ∨ (E m hm).Inf c (8 * m + 4) := by
  by_cases h1 : c = 1
  · exact Or.inl ⟨1, by omega, by omega, by ch3 1⟩
  by_cases h3 : c = 3
  · exact Or.inl ⟨2, by omega, by omega, by ch3 2⟩
  by_cases h4 : c = 8 * m + 4 - 1
  · right; left
    have p1 := P_spec (8 * m + 4) 1
    unfold Zer; dsimp only [E]; unfold Col Z; omega
  by_cases h5 : c = 8 * m + 4 - 2
  · right; right
    have p1 := P_spec (8 * m + 4) (8 * m + 4)
    unfold Inf; dsimp only [E]; unfold Col Z; omega
  left
  have h8 : c % 8 = 0 ∨ c % 8 = 1 ∨ c % 8 = 2 ∨ c % 8 = 3 ∨ c % 8 = 4 ∨ c % 8 = 5 ∨ c % 8 = 6 ∨ c % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · exact ⟨c / 2, by omega, by omega, by ch3 (c / 2)⟩
  · exact ⟨(c + 3) / 2, by omega, by omega, by ch3 ((c + 3) / 2)⟩
  · exact ⟨(c + (8 * m + 4)) / 2, by omega, by omega, by ch3 ((c + (8 * m + 4)) / 2)⟩
  · exact ⟨(c + (8 * m + 4) + 3) / 2, by omega, by omega, by ch3 ((c + (8 * m + 4) + 3) / 2)⟩
  · exact ⟨(c + (8 * m + 4)) / 2, by omega, by omega, by ch3 ((c + (8 * m + 4)) / 2)⟩
  · exact ⟨(c + (8 * m + 4) + 3) / 2, by omega, by omega, by ch3 ((c + (8 * m + 4) + 3) / 2)⟩
  · exact ⟨c / 2, by omega, by omega, by ch3 (c / 2)⟩
  · exact ⟨(c + 3) / 2, by omega, by omega, by ch3 ((c + 3) / 2)⟩

/-- The exchange keeps the part, for one colour and two numbers. -/
theorem keep (hm : 1 ≤ m) {r : ℕ} (hr : r = 8 * m + 4) (c : ℕ) (hc : c = cP r ∨ c = cQ r) (x y : ℕ) (h1 : 1 ≤ x) (h : x < y) (h2 : y ≤ r) :
    (Col r c 0 (P r x + P r y) → (In (wt r) (wf r) x (K x y) ↔ In (wt r) (wf r) y ((y - x) % 2 = 1))) ∧
    (Col r c 1 (P r x + P r y) → (In (wt r) (wf r) x (¬ K x y) ↔ In (wt r) (wf r) y ((y - x) % 2 = 1))) := by
  have key : c = r - 4 ∨ c = 0 := hc
  constructor <;> intro hs <;> rcases P_spec r x with p1 | p1 | p1 | p1 | p1 <;> rcases P_spec r y with p2 | p2 | p2 | p2 | p2 <;>
    rcases key with rfl | rfl <;> rcases hs with hs | hs | hs <;>
    first
    | (exfalso; clear hc; omega)
    | (clear hc; unfold In K wt wf; omega)

theorem keep0 (hm : 1 ≤ m) {r : ℕ} (hr : r = 8 * m + 4) (c : ℕ) (hc : c = r - 4 ∨ c = 0) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ r)
    (h : (Z r y ∧ Col r c 1 (P r y + P r y)) ∨ (¬ Z r y ∧ Col r c 0 (P r y + P r y))) :
    ¬ In (wt r) (wf r) y (y % 2 = 1) := by
  rcases P_spec r y with p1 | p1 | p1 | p1 | p1 <;> rcases hc with rfl | rfl <;> rcases h with ⟨h, h3 | h3 | h3⟩ | ⟨h, h3 | h3 | h3⟩ <;>
    first
    | (exfalso; clear h; omega)
    | (unfold Z at h; unfold In wt wf; omega)

theorem keepi (hm : 1 ≤ m) {r : ℕ} (hr : r = 8 * m + 4) (c : ℕ) (hc : c = r - 4 ∨ c = 0) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ r)
    (h : (¬ Z r y ∧ Col r c 1 (P r y + P r y)) ∨ (Z r y ∧ Col r c 0 (P r y + P r y))) : ¬ wf r y := by
  rcases P_spec r y with p1 | p1 | p1 | p1 | p1 <;> rcases hc with rfl | rfl <;> rcases h with ⟨h, h3 | h3 | h3⟩ | ⟨h, h3 | h3 | h3⟩ <;>
    first
    | (exfalso; clear h; omega)
    | (unfold Z at h; unfold wf; omega)

/-- The repair. -/
def rep (hm : 1 ≤ m) : (E m hm).Rep where
  cP := cP (8 * m + 4)
  cQ := cQ (8 * m + 4)
  hP := by unfold cP; omega
  hQ := by unfold cQ; omega
  hne := by unfold cP cQ; omega
  wt := wt (8 * m + 4)
  wf := wf (8 * m + 4)
  w0 := False
  wi := False
  keep := keep_of fun c hc x y h1 h h2 => keep m hm rfl c hc x y h1 h h2
  keep0 c hc y h1 h2 h := by
    have := keep0 m hm rfl c hc y h1 h2 h
    exact ⟨False.elim, this⟩
  keepi c hc y h1 h2 h := by
    have := keepi m hm rfl c hc y h1 h2 h
    exact ⟨False.elim, this⟩
  hit c hc h0 := hit m hm c hc h0
  one := ⟨8 * m + 3, by omega, by omega, by unfold cP; ch3 (8 * m + 3), by unfold wf; omega⟩
  two := ⟨4 * m, by omega, by omega, by unfold cP; ch3 (4 * m), by unfold wf; omega⟩
  round1 := roundP m hm
  round2 := roundQ m hm

theorem covers (hm : 1 ≤ m) : Covers (16 * m + 11) := by
  have := Ex.covers (E m hm) (rep m hm)
  rwa [show 2 * (8 * m + 4) + 3 = 16 * m + 11 by ring] at this

theorem covers_even (hm : 1 ≤ m) : Covers (16 * m + 10) := by
  have := Ex.covers_even (E m hm)
  rwa [show 2 * (8 * m + 4) + 2 = 16 * m + 10 by ring] at this

end Four
end DudeneyRoundTable
