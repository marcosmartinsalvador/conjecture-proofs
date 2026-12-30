import conjectures.leader_election_registers.Statement

/-!
The best that an adversary can do from a configuration: `Val a s` is the supremum over all adversaries
of the probability that some process ends with at least `a` steps.
-/

namespace LeaderElection
open scoped ENNReal

variable {P R V C : Type}

instance : Nonempty (Adversary P C) := ⟨.stop⟩

/-- Some process has taken at least `a` steps. -/
def Old (a : ℕ) (s : Config P R V C) : Prop := ∃ p, a ≤ (s.view p).length

open Classical in
/-- Probability that some process ends with at least `a` steps. -/
noncomputable def pOld (A : Algorithm P R V C) (μ : PMF C) (a : ℕ) :
    Adversary P C → Config P R V C → ℝ≥0∞
  | .stop, s => if Old a s then 1 else 0
  | .sched p next, s => ∑' c, μ c * pOld A μ a (next c) (A.step p c s)

noncomputable def Val (A : Algorithm P R V C) (μ : PMF C) (a : ℕ) (s : Config P R V C) : ℝ≥0∞ :=
  ⨆ D, pOld A μ a D s

theorem one_le_val (A : Algorithm P R V C) (μ : PMF C) {a : ℕ} {s : Config P R V C}
    (h : Old a s) : 1 ≤ Val A μ a s := by
  refine le_trans ?_ (le_iSup _ Adversary.stop)
  simp [pOld, h]

theorem pOld_le_one (A : Algorithm P R V C) (μ : PMF C) (a : ℕ) (D : Adversary P C) :
    ∀ s, pOld A μ a D s ≤ 1 := by
  induction D with
  | stop => intro s; simp only [pOld]; split_ifs <;> simp
  | sched p next ih =>
    intro s
    simp only [pOld]
    calc ∑' c, μ c * pOld A μ a (next c) (A.step p c s) ≤ ∑' c, μ c * 1 :=
          ENNReal.tsum_le_tsum fun c => mul_le_mul_right (ih c _) _
      _ = 1 := by simp [μ.tsum_coe]

theorem val_le_one (A : Algorithm P R V C) (μ : PMF C) (a : ℕ) (s : Config P R V C) :
    Val A μ a s ≤ 1 := iSup_le fun D => pOld_le_one A μ a D s

/-- Letting a process move first cannot help more than the best adversary. -/
theorem tsum_val_le (A : Algorithm P R V C) (μ : PMF C) (a : ℕ) (p : P) (s : Config P R V C) :
    ∑' c, μ c * Val A μ a (A.step p c s) ≤ Val A μ a s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have : ∀ c, ∃ D, Val A μ a (A.step p c s) ≤ pOld A μ a D (A.step p c s) + ε := by
    intro c
    by_contra hcon
    push Not at hcon
    have h1 : Val A μ a (A.step p c s) + ε ≤ Val A μ a (A.step p c s) := by
      conv_lhs => rw [Val, ENNReal.iSup_add]
      exact iSup_le fun D => (hcon D).le
    have hfin : Val A μ a (A.step p c s) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one A μ a _)
    exact absurd h1 (not_le.2 (ENNReal.lt_add_right hfin hε'))
  choose next hnext using this
  calc ∑' c, μ c * Val A μ a (A.step p c s)
      ≤ ∑' c, (μ c * pOld A μ a (next c) (A.step p c s) + μ c * ε) :=
        ENNReal.tsum_le_tsum fun c => by rw [← mul_add]; exact mul_le_mul_right (hnext c) _
    _ = pOld A μ a (.sched p next) s + ε := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]; rfl
    _ ≤ Val A μ a s + ε := by gcongr; exact le_iSup (fun D => pOld A μ a D s) _

theorem mul_pOld_le (A : Algorithm P R V C) (μ : PMF C) (a : ℕ) (D : Adversary P C) :
    ∀ s, (a : ℝ≥0∞) * pOld A μ a D s ≤ expMaxSteps A μ D s := by
  induction D with
  | stop =>
    intro s
    simp only [pOld, expMaxSteps]
    split_ifs with h
    · obtain ⟨p, hp⟩ := h
      rw [mul_one]
      exact le_trans (by exact_mod_cast hp) (le_iSup (fun p => ((s.view p).length : ℝ≥0∞)) p)
    · simp
  | sched p next ih =>
    intro s
    simp only [pOld, expMaxSteps]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun c => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (ih c _) _

end LeaderElection
