import Mathlib

/-!
# Dudeney's round table problem

"Seat the same `n` persons at a round table on `(n - 1)(n - 2)/2` occasions so that no person shall
ever have the same two neighbours twice. This is, of course, equivalent to saying that every person
must sit once, and once only, between every possible pair." (H. E. Dudeney, *Amusements in
Mathematics*, 1917, no. 273. He first asked it for six people, in the *Daily Mail*, October 1905.)

The second sentence is what is stated here. `Checks.lean` proves that the two are the same.
-/

namespace DudeneyRoundTable

/-- The chairs around the table are `ZMod n`, so that chairs `i - 1` and `i + 1` are next to chair `i`.
In the seating `s`, the two neighbours of `y` are `x` and `z`. -/
def SitsBetween {n : ℕ} {X : Type} (s : ZMod n ≃ X) (x y z : X) : Prop :=
  ∃ i : ZMod n, s i = y ∧ ((s (i - 1) = x ∧ s (i + 1) = z) ∨ (s (i - 1) = z ∧ s (i + 1) = x))

end DudeneyRoundTable

open DudeneyRoundTable in
/-- For every `n ≥ 3` there are seatings of `n` people for `(n - 1)(n - 2)/2` days such that every
person sits between every two other people on exactly one day. -/
def Claim : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ seating : Fin ((n - 1) * (n - 2) / 2) → (ZMod n ≃ Fin n),
    ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → ∃! day, SitsBetween (seating day) x y z
