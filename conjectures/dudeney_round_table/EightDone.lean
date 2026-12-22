import conjectures.dudeney_round_table.EightRound

/-! The order of `Eight.lean` gives the round tables for `16q + 3` and `16q + 2` people. -/

namespace DudeneyRoundTable
namespace Eight
open Ex

variable (q : ℕ)

theorem cha {r c : ℕ} (x : ℕ) (hr : r = 8 * q) (h : (K r x (x + 1) ∧ Col r c 1 (P r x + P r (x + 1))) ∨
    (¬ K r x (x + 1) ∧ Col r c 0 (P r x + P r (x + 1)))) (hq : 2 ≤ q) : (E q hq).Cha c x := by
  subst hr; exact h

local macro "ch3 " a:term : tactic => `(tactic| (
  refine cha q $a rfl ?_ (by assumption)
  have p1 := P_spec (8 * q) $a
  have p2 := P_spec (8 * q) ($a + 1)
  have b1 := b_spec (8 * q) $a
  unfold K Col; omega))

set_option maxHeartbeats 4000000

theorem hit (hq : 2 ≤ q) (c : ℕ) (hc : c < 8 * q) (h0 : c ≠ 8 * q - 6) :
    (∃ x, 1 ≤ x ∧ x < 8 * q ∧ (E q hq).Cha c x) ∨ (E q hq).Zer c 1 ∨ (E q hq).Inf c (8 * q) := by
  by_cases h1 : c = 0
  · right; left
    have p1 := P_spec (8 * q) 1
    unfold Zer; dsimp only [E]; unfold Col Z; omega
  by_cases h2 : c = 8 * q - 3
  · right; right
    have p1 := P_spec (8 * q) (8 * q)
    unfold Inf; dsimp only [E]; unfold Col Z; omega
  left
  by_cases h3 : c = 1
  · exact ⟨4 * q + 2, by omega, by omega, by ch3 (4 * q + 2)⟩
  by_cases h4 : c = 8 * q - 4
  · exact ⟨4 * q, by omega, by omega, by ch3 (4 * q)⟩
  by_cases h5 : c = 8 * q - 2
  · exact ⟨4 * q - 2, by omega, by omega, by ch3 (4 * q - 2)⟩
  by_cases h6 : c = 8 * q - 1
  · exact ⟨4 * q + 1, by omega, by omega, by ch3 (4 * q + 1)⟩
  have h8 : c % 8 = 0 ∨ c % 8 = 1 ∨ c % 8 = 2 ∨ c % 8 = 3 ∨ c % 8 = 4 ∨ c % 8 = 5 ∨ c % 8 = 6 ∨ c % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · exact ⟨(c + 8 * q) / 2, by omega, by omega, by ch3 ((c + 8 * q) / 2)⟩
  · exact ⟨(c + 8 * q + 3) / 2, by omega, by omega, by ch3 ((c + 8 * q + 3) / 2)⟩
  · exact ⟨c / 2, by omega, by omega, by ch3 (c / 2)⟩
  · exact ⟨(c + 3) / 2, by omega, by omega, by ch3 ((c + 3) / 2)⟩
  · exact ⟨c / 2, by omega, by omega, by ch3 (c / 2)⟩
  · exact ⟨(c + 3) / 2, by omega, by omega, by ch3 ((c + 3) / 2)⟩
  · exact ⟨(c + 8 * q) / 2, by omega, by omega, by ch3 ((c + 8 * q) / 2)⟩
  · exact ⟨(c + 8 * q + 3) / 2, by omega, by omega, by ch3 ((c + 8 * q + 3) / 2)⟩

/-- The exchange keeps the part, for one colour and two numbers. -/
theorem keep (hq : 2 ≤ q) {r : ℕ} (hr : r = 8 * q) (c : ℕ) (hc : c = cP r ∨ c = cQ r) (x y : ℕ) (h1 : 1 ≤ x) (h : x < y) (h2 : y ≤ r) :
    (Col r c 0 (P r x + P r y) → (In (wt r) (wf r) x (K r x y) ↔ In (wt r) (wf r) y ((y - x) % 2 = 1))) ∧
    (Col r c 1 (P r x + P r y) → (In (wt r) (wf r) x (¬ K r x y) ↔ In (wt r) (wf r) y ((y - x) % 2 = 1))) := by
  have key : c = r - 4 ∨ c = r - 6 := hc
  constructor <;> intro hs <;> rcases P_spec r x with p1 | p1 | p1 | p1 | p1 | p1 | p1 <;> rcases P_spec r y with p2 | p2 | p2 | p2 | p2 | p2 | p2 <;>
    rcases key with rfl | rfl <;> rcases hs with hs | hs | hs <;>
    first
    | (exfalso; clear hc; omega)
    | (clear hc; have b1 := b_spec r x; unfold In K wt wf; omega)

theorem keep0 (hq : 2 ≤ q) {r : ℕ} (hr : r = 8 * q) (c : ℕ) (hc : c = r - 4 ∨ c = r - 6) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ r)
    (h : (Z r y ∧ Col r c 1 (P r y + P r y)) ∨ (¬ Z r y ∧ Col r c 0 (P r y + P r y))) :
    ¬ In (wt r) (wf r) y (y % 2 = 1) := by
  rcases P_spec r y with p1 | p1 | p1 | p1 | p1 | p1 | p1 <;> rcases hc with rfl | rfl <;> rcases h with ⟨h, h3 | h3 | h3⟩ | ⟨h, h3 | h3 | h3⟩ <;>
    first
    | (exfalso; clear h; omega)
    | (unfold Z at h; unfold In wt wf; omega)

theorem keepi (hq : 2 ≤ q) {r : ℕ} (hr : r = 8 * q) (c : ℕ) (hc : c = r - 4 ∨ c = r - 6) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ r)
    (h : (¬ Z r y ∧ Col r c 1 (P r y + P r y)) ∨ (Z r y ∧ Col r c 0 (P r y + P r y))) : wf r y := by
  rcases P_spec r y with p1 | p1 | p1 | p1 | p1 | p1 | p1 <;> rcases hc with rfl | rfl <;> rcases h with ⟨h, h3 | h3 | h3⟩ | ⟨h, h3 | h3 | h3⟩ <;>
    first
    | (exfalso; clear h; omega)
    | (unfold Z at h; unfold wf; omega)

/-- The repair. -/
def rep (hq : 2 ≤ q) : (E q hq).Rep where
  cP := cP (8 * q)
  cQ := cQ (8 * q)
  hP := by unfold cP; omega
  hQ := by unfold cQ; omega
  hne := by unfold cP cQ; omega
  wt := wt (8 * q)
  wf := wf (8 * q)
  w0 := False
  wi := True
  keep := keep_of fun c hc x y h1 h h2 => keep q hq rfl c hc x y h1 h h2
  keep0 c hc y h1 h2 h := by
    have := keep0 q hq rfl c hc y h1 h2 h
    exact ⟨False.elim, this⟩
  keepi c hc y h1 h2 h := by
    have := keepi q hq rfl c hc y h1 h2 h
    exact ⟨fun _ => this, fun _ => trivial⟩
  hit c hc h0 := hit q hq c hc h0
  one := ⟨8 * q - 1, by omega, by omega, by unfold cP; ch3 (8 * q - 1), by unfold wf; omega⟩
  two := ⟨4 * q - 3, by omega, by omega, by unfold cP; ch3 (4 * q - 3), by unfold wf; omega⟩
  round1 := roundP q hq
  round2 := roundQ q hq

theorem covers (hq : 2 ≤ q) : Covers (16 * q + 3) := by
  have := Ex.covers (E q hq) (rep q hq)
  rwa [show 2 * (8 * q) + 3 = 16 * q + 3 by ring] at this

theorem covers_even (hq : 2 ≤ q) : Covers (16 * q + 2) := by
  have := Ex.covers_even (E q hq)
  rwa [show 2 * (8 * q) + 2 = 16 * q + 2 by ring] at this

end Eight
end DudeneyRoundTable
