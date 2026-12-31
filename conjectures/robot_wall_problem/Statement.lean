import Mathlib

/-!
# A randomized robot reaches a wall within `n ^ c` times the best route, for every `c > 0`

The wall problem of Blum, Raghavan and Schieber (STOC 1991), randomized: Berman, Blum, Fiat, Karloff,
Rosén and Saks (SODA 1996). A point robot starts at `0` and has to reach the vertical line `x = n`.
In between there are finitely many axis-parallel rectangles, unknown to the robot, with sides at least `1`
and disjoint interiors. The robot may touch them and may squeeze between two that touch.
It is blind: it only feels an obstacle that it touches.
-/

namespace RobotWall

/-- An obstacle: the rectangle `[left, right] × [bottom, top]`, both sides at least `1`. -/
structure Obstacle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  one_le_width : left + 1 ≤ right
  one_le_height : bottom + 1 ≤ top

/-- The open rectangle, as a set of points of the plane `ℂ`. -/
def Obstacle.interior (O : Obstacle) : Set ℂ :=
  {z | O.left < z.re ∧ z.re < O.right ∧ O.bottom < z.im ∧ z.im < O.top}

/-- A scene: finitely many obstacles with disjoint interiors, none of them on top of the start `0`. -/
structure Scene where
  obstacles : Set Obstacle
  finite : obstacles.Finite
  disjoint : obstacles.PairwiseDisjoint Obstacle.interior
  start_free : ∀ O ∈ obstacles, (0 : ℂ) ∉ O.interior

/-- The points where the robot, or any other traveller, may be. -/
def Scene.free (S : Scene) : Set ℂ :=
  {z | ∀ O ∈ S.obstacles, z ∉ O.interior}

/-- The four directions. -/
inductive Dir
  | right
  | left
  | up
  | down

/-- The unit vector of a direction. -/
def Dir.vec : Dir → ℂ
  | .right => 1
  | .left => -1
  | .up => Complex.I
  | .down => -Complex.I

/-- At `z` the robot feels an obstacle on its side `d`: it cannot move in that direction at all. -/
def Scene.Blocked (S : Scene) (z : ℂ) (d : Dir) : Prop :=
  ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < ε ∧ z + r * d.vec ∉ S.free

/-- What the robot can decide to do: walk in direction `dir`, at most `dist` far. It is stopped earlier
by an obstacle in its way. If `hand = some h`, it keeps a hand on the obstacle at its side `h`,
and also stops where that obstacle ends. -/
structure Command where
  dir : Dir
  hand : Option Dir
  dist : ℝ

/-- How far the robot gets from `z` with a command. -/
noncomputable def Scene.travel (S : Scene) (z : ℂ) (o : Command) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ s ≤ o.dist ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ s → z + r * o.dir.vec ∈ S.free) ∧
    (∀ h ∈ o.hand, ∀ r : ℝ, 0 ≤ r → r < s → S.Blocked (z + r * o.dir.vec) h)}

/-- A randomized blind robot. In each state of its memory it flips coins, which give the next command and
how it will update its memory once it knows how far it got. That distance is all it ever learns
about the scene. -/
structure Robot where
  Memory : Type
  start : Memory
  next : Memory → PMF (Command × (ℝ → Memory))

/-- The situation during a run: position, memory, and distance travelled so far. -/
structure Config (M : Type) where
  pos : ℂ
  memory : M
  length : ℝ

/-- One command; nothing more happens once the wall `x = n` is reached. -/
noncomputable def Robot.step (R : Robot) (S : Scene) (n : ℝ) (c : Config R.Memory) :
    PMF (Config R.Memory) :=
  open Classical in
  if n ≤ c.pos.re then PMF.pure c
  else (R.next c.memory).map fun a =>
    { pos := c.pos + S.travel c.pos a.1 * a.1.dir.vec
      memory := a.2 (S.travel c.pos a.1)
      length := c.length + S.travel c.pos a.1 }

/-- The random situation after `k` commands. -/
noncomputable def Robot.run (R : Robot) (S : Scene) (n : ℝ) : ℕ → PMF (Config R.Memory)
  | 0 => PMF.pure { pos := 0, memory := R.start, length := 0 }
  | k + 1 => (R.run S n k).bind (R.step S n)

/-- The probability that the robot has reached the wall after `k` commands. -/
noncomputable def Robot.probAtWall (R : Robot) (S : Scene) (n : ℝ) (k : ℕ) : ENNReal :=
  (R.run S n k).toOuterMeasure {c | n ≤ c.pos.re}

/-- The expected distance travelled until the wall is reached. -/
noncomputable def Robot.expectedLength (R : Robot) (S : Scene) (n : ℝ) : ENNReal :=
  ⨆ k, ∑' c, R.run S n k c * ENNReal.ofReal c.length

/-- At distance `n` the ratio `r` can be reached: some randomized blind robot does the following in every scene.
It reaches the wall with probability one, and its expected length is at most `r` times the length of any path
`γ` from the start to the wall that avoids the obstacles. -/
def Reachable (n r : ℝ) : Prop :=
  ∃ R : Robot, ∀ S : Scene, (⨆ k, R.probAtWall S n k) = 1 ∧
    ∀ w : ℂ, w.re = n → ∀ γ : Path 0 w, (∀ t, γ t ∈ S.free) →
      R.expectedLength S n ≤ ENNReal.ofReal r * eVariationOn γ Set.univ

end RobotWall

open RobotWall in
/-- For every `c > 0` the ratio `O(n ^ c)` can be reached, so no lower bound of order `n ^ c`, for any `c > 0`,
holds for the competitive ratio. More precisely, `exp (O (√(log n * log (log n))))` can be reached. -/
def Claim : Prop :=
  (∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → Reachable n (C * n ^ c)) ∧
  ∃ C : ℝ, ∀ n : ℝ, 3 ≤ n → Reachable n (Real.exp (C * √(Real.log n * Real.log (Real.log n))))
