import conjectures.robot_wall_lower_bound.Runs

/-! A robot that tosses coins is, on average over finitely many scenes, not better than some table of
fixed choices. -/

namespace WallLower

open RobotWall Finset
open scoped ENNReal

noncomputable section

/-- average of `F` -/
def av {α : Type*} (p : PMF α) (F : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * F a

lemma av_pure {α : Type*} (a : α) (F : α → ℝ≥0∞) : av (PMF.pure a) F = F a := by
  classical
  unfold av
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma av_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) :
    av (p.bind f) F = av p fun a => av (f a) F := by
  unfold av
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc]

lemma av_map {α β : Type*} (p : PMF α) (f : α → β) (F : β → ℝ≥0∞) :
    av (p.map f) F = av p fun a => F (f a) := by
  unfold PMF.map
  rw [av_bind]
  simp only [Function.comp, av_pure]

/-- some value is at most the average -/
lemma exists_le_av {α : Type*} (p : PMF α) (F : α → ℝ≥0∞) : ∃ a, F a ≤ av p F := by
  by_contra h
  push_neg at h
  obtain ⟨a₀, h0⟩ := p.support_nonempty
  have hne : av p F ≠ ∞ := ne_top_of_lt (h a₀)
  have h1 : ∑' a, p a * av p F < ∑' a, p a * F a := by
    refine ENNReal.tsum_lt_tsum (i := a₀) ?_ (fun a => mul_le_mul_right (h a).le _) ?_
    · rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]; exact hne
    · exact ENNReal.mul_lt_mul_right ((PMF.mem_support_iff _ _).1 h0) (p.apply_ne_top _) (h a₀)
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] at h1
  exact lt_irrefl _ h1

variable (R : Robot) (S : Scene) (n : ℝ)

lemma step_eq (c : Config R.Memory) :
    R.step S n c = (R.next c.memory).map fun α => act1 S n α c := by
  unfold Robot.step act1
  split_ifs with h
  · exact (PMF.map_const _ _).symm
  · rfl

/-- `k` more commands from a given situation -/
def frm : ℕ → Config R.Memory → PMF (Config R.Memory)
  | 0, c => PMF.pure c
  | k + 1, c => (R.step S n c).bind (frm k)

lemma run_eq (k : ℕ) : R.run S n k = frm R S n k (ini R.start) := by
  have key : ∀ j k, (R.run S n k).bind (frm R S n j) = R.run S n (k + j) := by
    intro j
    induction j with
    | zero =>
      intro k
      have : frm R S n 0 = PMF.pure := rfl
      rw [this, PMF.bind_pure]; rfl
    | succ j ih =>
      intro k
      have h1 : frm R S n (j + 1) = fun c => (R.step S n c).bind (frm R S n j) := rfl
      rw [h1, ← PMF.bind_bind]
      have h2 := ih (k + 1)
      rw [show k + (j + 1) = k + 1 + j by ring, ← h2]; rfl
  have h3 := key k 0
  rw [zero_add] at h3
  rw [← h3]
  exact (PMF.pure_bind _ _)

/-- a table that starts with `a` -/
def cons {M : Type} (a : M → Act M) (tb : ℕ → M → Act M) : ℕ → M → Act M
  | 0 => a
  | k + 1 => tb k

lemma runD_cons {M : Type} (a : M → Act M) (tb : ℕ → M → Act M) (c : Config M) (k : ℕ) :
    runD S n (cons a tb) c (k + 1) = runD S n tb (act1 S n (a c.memory) c) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change act1 S n (cons a tb (k + 1) (runD S n (cons a tb) c (k + 1)).memory)
      (runD S n (cons a tb) c (k + 1)) = _
    rw [ih]; rfl

variable {R n}

/-- one step: an action for every state of the memory -/
lemma one_step {Ω : Type*} [Fintype Ω] (Sc : Ω → Scene) (w : Ω → ℝ≥0∞) (q : Ω → Config R.Memory)
    (G : Ω → Config R.Memory → ℝ≥0∞) :
    ∃ a : R.Memory → Act R.Memory, ∑ ω, w ω * G ω (act1 (Sc ω) n (a (q ω).memory) (q ω))
      ≤ ∑ ω, w ω * av (R.step (Sc ω) n (q ω)) (G ω) := by
  classical
  have h1 : ∀ μ : R.Memory, ∃ α : Act R.Memory,
      ∑ ω ∈ univ.filter (fun ω => (q ω).memory = μ), w ω * G ω (act1 (Sc ω) n α (q ω))
        ≤ ∑ ω ∈ univ.filter (fun ω => (q ω).memory = μ), w ω * av (R.step (Sc ω) n (q ω)) (G ω) := by
    intro μ
    obtain ⟨α, hα⟩ := exists_le_av (R.next μ) fun α =>
      ∑ ω ∈ univ.filter (fun ω => (q ω).memory = μ), w ω * G ω (act1 (Sc ω) n α (q ω))
    refine ⟨α, hα.trans (le_of_eq ?_)⟩
    unfold av
    simp_rw [mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine sum_congr rfl fun ω hω => ?_
    have h2 : (q ω).memory = μ := (mem_filter.1 hω).2
    have h3 := av_map (R.next (q ω).memory) (fun α => act1 (Sc ω) n α (q ω)) (G ω)
    rw [← step_eq, h2] at h3
    unfold av at h3
    rw [h3, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun α => by ring
  choose a ha using h1
  refine ⟨a, ?_⟩
  let I : Finset R.Memory := univ.image fun ω => (q ω).memory
  have hI : ∀ ω ∈ (univ : Finset Ω), (q ω).memory ∈ I := fun ω _ => mem_image_of_mem _ (mem_univ ω)
  rw [← sum_fiberwise_of_maps_to hI, ← sum_fiberwise_of_maps_to hI]
  refine sum_le_sum fun μ _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun ω hω => ?_)) (ha μ)
  rw [(mem_filter.1 hω).2]

/-- **Fixed choices are enough.** -/
theorem derand {Ω : Type*} [Fintype Ω] (Sc : Ω → Scene) (w : Ω → ℝ≥0∞)
    (F : Config R.Memory → ℝ≥0∞) (k : ℕ) : ∀ q : Ω → Config R.Memory,
    ∃ tb : ℕ → R.Memory → Act R.Memory, ∑ ω, w ω * F (runD (Sc ω) n tb (q ω) k)
      ≤ ∑ ω, w ω * av (frm R (Sc ω) n k (q ω)) F := by
  induction k with
  | zero =>
    intro q
    refine ⟨fun _ _ => (⟨.up, none, 0⟩, fun _ => R.start), le_of_eq (sum_congr rfl fun ω _ => ?_)⟩
    rw [frm, av_pure]; rfl
  | succ k ih =>
    intro q
    obtain ⟨a, ha⟩ := one_step (n := n) Sc w q fun ω c => av (frm R (Sc ω) n k c) F
    obtain ⟨tb, htb⟩ := ih fun ω => act1 (Sc ω) n (a (q ω).memory) (q ω)
    refine ⟨cons a tb, ?_⟩
    simp_rw [runD_cons]
    refine htb.trans (ha.trans (le_of_eq (sum_congr rfl fun ω _ => ?_)))
    rw [frm, av_bind]

variable (R n)

/-- the wall is not left again -/
lemma prob_mono : Monotone (R.probAtWall S n) := by
  classical
  refine monotone_nat_of_le_succ fun k => ?_
  have h1 : ∀ j, R.probAtWall S n j = av (R.run S n j) fun c => if n ≤ c.pos.re then 1 else 0 := by
    intro j
    unfold Robot.probAtWall av
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun c => ?_
    simp only [Set.indicator, Set.mem_setOf_eq]
    split_ifs <;> simp
  rw [h1, h1]
  change _ ≤ av ((R.run S n k).bind (R.step S n)) _
  rw [av_bind]
  unfold av
  refine ENNReal.tsum_le_tsum fun c => mul_le_mul_right ?_ _
  dsimp only
  split_ifs with h
  · have h2 := av_pure c fun c : Config R.Memory => if n ≤ c.pos.re then (1 : ℝ≥0∞) else 0
    unfold av at h2
    unfold Robot.step
    rw [if_pos h, h2, if_pos h]
  · exact bot_le

open Classical in
/-- length, and a fine for not being at the wall -/
def fine (Q : ℝ≥0∞) (c : Config R.Memory) : ℝ≥0∞ :=
  ENNReal.ofReal c.length + if n ≤ c.pos.re then 0 else Q

lemma av_fine (Q : ℝ≥0∞) (k : ℕ) :
    av (R.run S n k) (fine R n Q) ≤ R.expectedLength S n + Q * (1 - R.probAtWall S n k) := by
  classical
  have h1 : av (R.run S n k) (fine R n Q) = (∑' c, R.run S n k c * ENNReal.ofReal c.length)
      + Q * ∑' c, R.run S n k c * (if n ≤ c.pos.re then 0 else 1) := by
    unfold av fine
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun c => ?_
    split_ifs <;> ring
  rw [h1]
  refine add_le_add (le_iSup (fun k => ∑' c, R.run S n k c * ENNReal.ofReal c.length) k)
    (mul_le_mul_right ?_ _)
  refine ENNReal.le_sub_of_add_le_right ?_ ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    unfold Robot.probAtWall
    rw [PMF.toOuterMeasure_apply, ← (R.run S n k).tsum_coe]
    exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a
  · refine le_of_eq ?_
    unfold Robot.probAtWall
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← (R.run S n k).tsum_coe]
    refine tsum_congr fun c => ?_
    simp only [Set.indicator, Set.mem_setOf_eq]
    split_ifs <;> simp

/-- **From a robot to a table**, for finitely many scenes in which the wall is reached with probability one -/
theorem table {Ω : Type*} [Fintype Ω] (Sc : Ω → Scene) (w : Ω → ℝ≥0∞) (hw : ∑ ω, w ω = 1)
    (h1 : ∀ ω, (⨆ k, R.probAtWall (Sc ω) n k) = 1) {Q δ : ℝ≥0∞} (hQ : Q ≠ ∞) (hδ : 0 < δ) :
    ∃ (k : ℕ) (tb : ℕ → R.Memory → Act R.Memory),
      ∑ ω, w ω * fine R n Q (runD (Sc ω) n tb (ini R.start) k)
        ≤ (∑ ω, w ω * R.expectedLength (Sc ω) n) + δ := by
  classical
  have h2 : ∀ ω, ∃ k, Q * (1 - R.probAtWall (Sc ω) n k) ≤ δ := by
    intro ω
    by_cases hQ0 : Q = 0
    · exact ⟨0, by rw [hQ0, zero_mul]; exact bot_le⟩
    by_cases hd : δ = ∞
    · exact ⟨0, by rw [hd]; exact le_top⟩
    have h3 : 1 - δ / Q < ⨆ k, R.probAtWall (Sc ω) n k := by
      rw [h1 ω]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.div_pos hδ.ne' hQ).ne'
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 h3
    refine ⟨k, ?_⟩
    have h4 : 1 - R.probAtWall (Sc ω) n k ≤ δ / Q := by
      rw [tsub_le_iff_right]
      rw [add_comm]
      exact tsub_le_iff_right.1 hk.le
    calc Q * (1 - R.probAtWall (Sc ω) n k) ≤ Q * (δ / Q) := mul_le_mul_right h4 _
      _ = δ := ENNReal.mul_div_cancel hQ0 hQ
  choose f hf using h2
  refine ⟨univ.sup f, ?_⟩
  obtain ⟨tb, htb⟩ := derand (R := R) (n := n) Sc w (fine R n Q) (univ.sup f) fun _ => ini R.start
  refine ⟨tb, htb.trans ?_⟩
  have h3 : ∀ ω, w ω * av (frm R (Sc ω) n (univ.sup f) (ini R.start)) (fine R n Q)
      ≤ w ω * R.expectedLength (Sc ω) n + w ω * δ := by
    intro ω
    rw [← mul_add, ← run_eq]
    refine mul_le_mul_right ((av_fine R (Sc ω) n Q _).trans (add_le_add le_rfl ?_)) _
    refine le_trans (mul_le_mul_right (tsub_le_tsub_left ?_ _) _) (hf ω)
    exact prob_mono R (Sc ω) n (le_sup (mem_univ ω))
  refine (sum_le_sum fun ω _ => h3 ω).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, hw, one_mul]

end

end WallLower
