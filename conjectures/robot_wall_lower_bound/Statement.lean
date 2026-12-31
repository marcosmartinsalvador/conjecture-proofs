import Mathlib

/-!
# No randomized robot reaches a wall within `O(log n)` times the best route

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

/-! ### A stronger robot

In the papers a robot that touches an obstacle learns more than how far it got. The robots below know the whole
of every obstacle that they have touched, and may follow any path. -/

open scoped NNReal ENNReal
open MeasureTheory

/-- The rectangle with its edges. -/
def Obstacle.closed (O : Obstacle) : Set ℂ :=
  {z | O.left ≤ z.re ∧ z.re ≤ O.right ∧ O.bottom ≤ z.im ∧ z.im ≤ O.top}

/-- The obstacles that the path `γ` has touched up to time `t`. -/
def Scene.touched (S : Scene) (γ : ℝ≥0 → ℂ) (t : ℝ≥0) : Set Obstacle :=
  {O ∈ S.obstacles | ∃ s ≤ t, γ s ∈ O.closed}

/-- A robot whose coins have been tossed beforehand. In the scene `S` it is at `path S t` at time `t`; its speed is
at most `1`. It only knows the obstacles that it has touched, but it knows them completely: if its path in the
scene `S` touches the same obstacles of `S` and of `S'` up to time `t`, then up to time `t` it walks in the same way
in both scenes. -/
structure Walk where
  path : Scene → ℝ≥0 → ℂ
  start : ∀ S, path S 0 = 0
  speed : ∀ S, LipschitzWith 1 (path S)
  free : ∀ S t, path S t ∈ S.free
  online : ∀ S S' t, S.touched (path S) t = S'.touched (path S) t → ∀ s ≤ t, path S s = path S' s

/-- The time when a path reaches the wall `x = n`, infinite if it never does. -/
noncomputable def arrival (γ : ℝ≥0 → ℂ) (n : ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : n ≤ (γ t).re), (t : ℝ≥0∞)

/-- At distance `n` the ratio `r` can be reached by a robot of this stronger kind: with the coins `ω` it follows the
walk `W ω`, and in every scene its expected time to the wall is at most `r` times the length of any path `γ` from
the start to the wall that avoids the obstacles. -/
def ReachableByAny (n r : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : Ω → Walk),
    (∀ S, Measurable fun ω => arrival ((W ω).path S) n) ∧
    ∀ S : Scene, ∀ w : ℂ, w.re = n → ∀ γ : Path 0 w, (∀ t, γ t ∈ S.free) →
      ∫⁻ ω, arrival ((W ω).path S) n ∂P ≤ ENNReal.ofReal r * eVariationOn γ Set.univ

end RobotWall

open RobotWall in
/-- For every `c < 2` and every constant `C`, the ratio `C * (log n) ^ c` cannot be reached when `n` is large, neither
by a robot that only learns how far it gets nor by one that knows the whole of every obstacle it has touched.
In particular (`c = 1`) no randomized robot has competitive ratio `O(log n)`. -/
def Claim : Prop :=
  ∀ c : ℝ, c < 2 → ∀ C : ℝ, ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n →
    ¬ Reachable n (C * (Real.log n) ^ c) ∧ ¬ ReachableByAny n (C * (Real.log n) ^ c)
