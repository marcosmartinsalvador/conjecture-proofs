import conjectures.leader_election_registers.Statement

/-! Small facts that would fail if a definition in `Statement` were wrong. -/

namespace LeaderElection
open scoped ENNReal

/-- Everybody answers `b` at once. -/
def always (P : Type) (b : Bool) : Algorithm P Unit Unit Unit := ⟨fun _ => (), fun _ _ => .ret b⟩

/-- Everybody reads for ever. -/
def reader (P : Type) : Algorithm P Unit Unit Unit := ⟨fun _ => (), fun _ _ => .read ()⟩

/-- One process alone may say "I am the leader" at once. -/
theorem one_process : IsLeaderElection (always (Fin 1) true) (PMF.pure ()) :=
  ⟨fun _ _ p q _ _ => Subsingleton.elim p q, fun _ ⟨p, hp⟩ _ _ _ => ⟨p, hp, rfl⟩⟩

/-- That costs no step at all, whatever the adversary does, so the claim is false for `N = 1`. -/
theorem one_process_cost (D : Adversary (Fin 1) Unit) :
    expMaxSteps (always (Fin 1) true) (PMF.pure ()) D (always (Fin 1) true).start = 0 := by
  induction D with
  | stop => simp [expMaxSteps, Algorithm.start]
  | sched p next ih =>
    simp only [expMaxSteps]
    refine ENNReal.tsum_eq_zero.2 fun c => ?_
    have : (always (Fin 1) true).step p c (always (Fin 1) true).start = (always (Fin 1) true).start :=
      rfl
    rw [this, ih c, mul_zero]

/-- Two processes may not both say so. -/
theorem two_leaders : ¬ IsLeaderElection (always (Fin 2) true) (PMF.pure ()) := fun h =>
  absurd (h.atMostOne _ .start 0 1 rfl rfl) (by decide)

/-- And they may not both give up. -/
theorem no_leader : ¬ IsLeaderElection (always (Fin 2) false) (PMF.pure ()) := fun h => by
  obtain ⟨p, -, hp⟩ := h.atLeastOne Set.univ ⟨0, trivial⟩ _ .start fun p _ => ⟨false, rfl⟩
  cases hp

/-- One step counts as one. -/
theorem one_step : expMaxSteps (reader (Fin 2)) (PMF.pure ()) (.sched 0 fun _ => .stop)
    (reader (Fin 2)).start = 1 := by
  simp only [expMaxSteps]
  rw [tsum_eq_single () (by simp)]
  simp only [PMF.pure_apply, if_true, one_mul]
  refine le_antisymm (iSup_le fun p => ?_) ?_
  · by_cases hp : p = 0
    · subst hp; simp [Algorithm.step, reader, Algorithm.start]
    · simp [Algorithm.step, reader, Algorithm.start, hp]
  · refine le_trans ?_ (le_iSup _ (0 : Fin 2))
    simp [Algorithm.step, reader, Algorithm.start]

/-- Two steps of two different processes still count as one: only the largest number matters. -/
theorem two_steps : expMaxSteps (reader (Fin 2)) (PMF.pure ())
    (.sched 0 fun _ => .sched 1 fun _ => .stop) (reader (Fin 2)).start = 1 := by
  simp only [expMaxSteps]
  rw [tsum_eq_single () (by simp), tsum_eq_single () (by simp)]
  simp only [PMF.pure_apply, if_true, one_mul]
  refine le_antisymm (iSup_le fun p => ?_) ?_
  · fin_cases p <;> simp [Algorithm.step, reader, Algorithm.start]
  · refine le_trans ?_ (le_iSup _ (0 : Fin 2))
    simp [Algorithm.step, reader, Algorithm.start]

end LeaderElection
