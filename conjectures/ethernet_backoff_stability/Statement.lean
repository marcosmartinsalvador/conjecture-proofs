import Mathlib

/-!
Binary exponential backoff (the waiting rule of Ethernet) with `n` stations that have queues,
the model of Goodman, Greenberg, Madras, March (1988), Håstad, Leighton, Rogoff (1996) and
Al-Ammal, Goldberg, MacKenzie (2001).

The claim: with total arrival rate at most `1 / (200 log (n + 1))` the system is stable, that is,
starting with no messages, the mean time until there are again no messages is finite.
-/

namespace EthernetBackoff

/-- A state of the system: for each station, how many messages wait there and how many collisions
the first of them has had. The state `0` is the empty system. -/
abbrev State (n : ℕ) := Fin n → ℕ × ℕ

/-- The arrivals of one step: each station in `Z` gets one more message. -/
def arrive {n : ℕ} (x : State n) (Z : Finset (Fin n)) : State n :=
  fun i => if i ∈ Z then ((x i).1 + 1, (x i).2) else x i

/-- A station with a message sends its first message with chance `2 ^ (-b)`, where `b` is the number
of collisions this message has had. A station without a message does not send. -/
noncomputable def sendProb {n : ℕ} (x : State n) (i : Fin n) : ℝ :=
  if (x i).1 = 0 then 0 else (1 / 2) ^ (x i).2

/-- What happens when exactly the stations in `S` send. If there is only one, its message leaves.
If there are more, the first message of each of them has had one more collision. -/
def resolve {n : ℕ} (x : State n) (S : Finset (Fin n)) : State n :=
  fun i =>
    if i ∈ S then
      if S = {i} then ((x i).1 - 1, 0) else ((x i).1, (x i).2 + 1)
    else x i

/-- The chance that exactly the stations in `S` are picked, when each station `i` is picked with
chance `w i`, independently of the others. -/
def pick {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∏ i, if i ∈ S then w i else 1 - w i

/-- The chance that the system, started in state `x`, is not empty after any of the steps
`1, ..., t`. In each step every station first gets a message with chance `p`, independently of the
others, and then the stations decide independently whether they send. -/
noncomputable def noReturn {n : ℕ} (p : ℝ) : ℕ → State n → ℝ
  | 0, _ => 1
  | t + 1, x =>
      ∑ Z : Finset (Fin n), pick (fun _ => p) Z *
        ∑ S : Finset (Fin n), pick (sendProb (arrive x Z)) S *
          if resolve (arrive x Z) S = 0 then 0 else noReturn p t (resolve (arrive x Z) S)

/-- Stability at total arrival rate `lam`: the mean return time to the empty system, which is the
sum over `t` of the chance that the return takes more than `t` steps, is finite. -/
def Stable (n : ℕ) (lam : ℝ) : Prop :=
  Summable fun t : ℕ => noReturn (lam / n) t (0 : State n)

end EthernetBackoff

open EthernetBackoff in
/-- Binary exponential backoff with `n` stations is stable at every arrival rate up to
`1 / (200 log (n + 1))`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 / (200 * Real.log (n + 1)) → Stable n lam
