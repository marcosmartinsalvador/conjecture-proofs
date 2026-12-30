import Mathlib

/-!
# Electing a leader from registers: the number of steps grows with the number of processes

`N` processes share atomic registers, as many as they like and of any size. Each may toss coins.
In one step a process reads one register or writes one register, and then tosses a coin.
A strong adversary decides who moves next. It sees everything, all earlier coins included, but not
the coins that are still to be tossed.

Giakkoupis and Woelfel (Distributed Computing 2019, arXiv 1902.04002), Conclusion: "no
super-constant lower bounds are known even in the strong adaptive adversary model."
Their measure is the expected max-step complexity: the expected value of the largest number of steps
that one process takes. The claim is that no constant is enough.
-/

namespace LeaderElection

open scoped ENNReal

/-- What a process does next: read a register, write a register, or stop with an answer
(`true` means "I am the leader"). -/
inductive Act (R V : Type)
  | read (r : R)
  | write (r : R) (v : V)
  | ret (won : Bool)

/-- Everything a process knows: for each step it has taken (the newest first), the value that it
read, or `none` if it wrote, and the coin that it tossed after that step. -/
abbrev View (V C : Type) := List (Option V × C)

/-- An algorithm: the first contents of the registers, and what each process does next,
as a function of what it knows. -/
structure Algorithm (P R V C : Type) where
  init : R → V
  next : P → View V C → Act R V

/-- What the processes know and what the registers contain. -/
structure Config (P R V C : Type) where
  view : P → View V C
  mem : R → V

variable {P R V C : Type}

/-- Nobody has moved. -/
def Algorithm.start (A : Algorithm P R V C) : Config P R V C := ⟨fun _ => [], A.init⟩

open Classical in
/-- Process `p` takes one step and then tosses the coin `c`. A process that has stopped
does nothing. -/
noncomputable def Algorithm.step (A : Algorithm P R V C) (p : P) (c : C)
    (s : Config P R V C) : Config P R V C :=
  match A.next p (s.view p) with
  | .read r => ⟨Function.update s.view p ((some (s.mem r), c) :: s.view p), s.mem⟩
  | .write r v => ⟨Function.update s.view p ((none, c) :: s.view p), Function.update s.mem r v⟩
  | .ret _ => s

/-- The configurations that can be reached when only processes in `S` take steps. -/
inductive Algorithm.Reach (A : Algorithm P R V C) (μ : PMF C) (S : Set P) : Config P R V C → Prop
  | start : Reach A μ S A.start
  | step {s : Config P R V C} (p : P) (c : C) :
      Reach A μ S s → p ∈ S → c ∈ μ.support → Reach A μ S (A.step p c s)

/-- Leader election: never two leaders, and if every process that takes part has stopped, one of them
is the leader. (Nothing is asked about how long a process may take.) -/
structure IsLeaderElection (A : Algorithm P R V C) (μ : PMF C) : Prop where
  atMostOne : ∀ s, A.Reach μ Set.univ s → ∀ p q : P,
    A.next p (s.view p) = .ret true → A.next q (s.view q) = .ret true → p = q
  atLeastOne : ∀ S : Set P, S.Nonempty → ∀ s, A.Reach μ S s →
    (∀ p ∈ S, ∃ b, A.next p (s.view p) = .ret b) → ∃ p ∈ S, A.next p (s.view p) = .ret true

/-- A strong adversary: it stops, or it lets a process `p` take a step and goes on in a way that
may depend on the coin that `p` tosses after the step. -/
inductive Adversary (P C : Type)
  | stop
  | sched (p : P) (next : C → Adversary P C)

/-- The expected value, over the coins, of the largest number of steps taken by one process when the
adversary `D` plays from the configuration `s`. -/
noncomputable def expMaxSteps (A : Algorithm P R V C) (μ : PMF C) :
    Adversary P C → Config P R V C → ℝ≥0∞
  | .stop, s => ⨆ p, ((s.view p).length : ℝ≥0∞)
  | .sched p next, s => ∑' c, μ c * expMaxSteps A μ (next c) (A.step p c s)

end LeaderElection

open LeaderElection ENNReal in
/-- For every `b`, if there are enough processes, every leader election algorithm from registers has
an adversary that makes the expected max-step complexity at least `b`. -/
def Claim : Prop :=
  ∀ b : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (R V C : Type) [Countable C] (μ : PMF C)
    (A : Algorithm (Fin N) R V C), IsLeaderElection A μ →
      ∃ D : Adversary (Fin N) C, (b : ℝ≥0∞) ≤ expMaxSteps A μ D A.start
