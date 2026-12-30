import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Preemptive acyclic job shops in time proportional to congestion plus dilation

**Background.** A job shop has jobs and machines. A job is a sequence of operations, to be done in
that order; each operation needs one given machine for a given whole number of time steps. A
machine works on at most one operation in a step, and a job has at most one operation in work in a
step. The job shop is *acyclic* if no job uses a machine twice. *Preemptive* means that an operation
may be interrupted after any step and continued later. `C` is the largest total work on a machine,
`D` the largest total work of a job, so every schedule needs at least `max C D` steps.

Leighton, Maggs and Rao (1988, 1994) proved that `O(C + D)` steps are enough if all operations take
one step. For operations of different lengths Feige and Scheideler (1998, 2002) proved
`O(C + D log log p)`, with `p` the largest length.

**What is stated here:** `O(C + D)` steps are always enough, with one constant for all job shops.
-/

/-- A job shop with jobs `J` and machines `M`. Job `j` has the operations
`0, 1, ..., numOps j - 1`, to be done in this order. -/
structure JobShop (J M : Type) where
  /-- The number of operations of a job. -/
  numOps : J → ℕ
  /-- The machine that an operation needs. -/
  machine : (j : J) → Fin (numOps j) → M
  /-- The number of time steps that an operation needs. -/
  time : (j : J) → Fin (numOps j) → ℕ
  /-- Every operation needs at least one step. -/
  time_pos : ∀ j k, 0 < time j k

namespace JobShop

variable {J M : Type} (I : JobShop J M)

/-- No job uses a machine twice. -/
def Acyclic : Prop := ∀ j, Function.Injective (I.machine j)

/-- The total work of a job. -/
def jobLength (j : J) : ℕ := ∑ k, I.time j k

/-- The total work on a machine. -/
def machineLoad [Fintype J] [DecidableEq M] (m : M) : ℕ :=
  ∑ j, ∑ k, if I.machine j k = m then I.time j k else 0

/-- A preemptive schedule of length `T`. `σ j t = some k` says that operation `k` of job `j` is in
work during time step `t`, and `σ j t = none` that job `j` waits. -/
structure IsSchedule (T : ℕ) (σ : (j : J) → ℕ → Option (Fin (I.numOps j))) : Prop where
  /-- Every operation gets all its time before time `T`. -/
  complete : ∀ j k, ((Finset.range T).filter fun t => σ j t = some k).card = I.time j k
  /-- A machine never works on two jobs in the same step. -/
  machine_free : ∀ t j j' k k', σ j t = some k → σ j' t = some k' →
    I.machine j k = I.machine j' k' → j = j'
  /-- An operation is in work only after all work on the earlier ones of its job. -/
  in_order : ∀ j t t' k k', σ j t = some k → σ j t' = some k' → k < k' → t < t'

end JobShop

/-- There is one constant `K` such that every acyclic job shop, with total work at most `C` on each
machine and at most `D` in each job, has a preemptive schedule of length `K * (C + D)`. -/
def Claim : Prop :=
  ∃ K : ℕ, ∀ (J M : Type) [Fintype J] [DecidableEq M] (I : JobShop J M), I.Acyclic →
    ∀ C D : ℕ, (∀ m, I.machineLoad m ≤ C) → (∀ j, I.jobLength j ≤ D) →
      ∃ σ, I.IsSchedule (K * (C + D)) σ
