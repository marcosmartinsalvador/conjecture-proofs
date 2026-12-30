import conjectures.leader_election_registers.World2

/-! Small facts about one step and about the covering steps, for one tape. -/

namespace LeaderElection
open scoped ENNReal

variable {P R V C : Type} {μ : PMF C} {a : ℕ} {I : Type}

/-- The register that a step uses. -/
def Act.reg : Act R V → Option R
  | .read r => some r
  | .write r _ => some r
  | .ret _ => none

theorem mv_lm {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x : I} {l : LS I P R V C} (c : C)
    {r : R} (h : l.lm r ≠ none) : (mv A S nm x c l).lm r ≠ none := by
  classical
  unfold mv
  split
  · exact h
  · rename_i r' v _
    by_cases e : r = r'
    · subst e; simp
    · simpa [Function.update_of_ne e] using h
  · exact h

theorem mv_lw_mem {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x : I} {l : LS I P R V C}
    {c : C} {m : R ⊕ P} (h : m ∈ (mv A S nm x c l).lw) :
    m ∈ l.lw ∨ ∃ r v, A.next (nm x) (l.view x) = .write r v ∧ r ∉ S ∧ m = .inl r := by
  classical
  unfold mv at h
  split at h
  · exact Or.inl h
  · rename_i r v e
    dsimp only at h
    split_ifs at h with hr
    · exact Or.inl h
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr ⟨r, v, e, hr, h⟩
      · exact Or.inl h
  · exact Or.inl h

theorem mv_acc_len {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x : I} {l : LS I P R V C}
    (c : C) : (mv A S nm x c l).acc.length ≤ l.acc.length + 1 := by
  unfold mv
  split <;> simp

theorem Samp.tstep_pos (W : Samp P C μ a I) {A : Algorithm P R V C} {S T : Set R} {x : I}
    {st : W.Ω → LS I P R V C} {ω : W.Ω} (h1 : ((st ω).view x).length < a)
    (h2 : Ex A S T (W.nm ω) x (st ω)) :
    W.tstep A S T x st ω = mv A S (W.nm ω) x (W.coin ω x ⟨_, h1⟩) (st ω) := dif_pos ⟨h1, h2⟩

theorem Samp.trun_acc_len (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R) (ω : W.Ω)
    (B : List (I × Set R)) : ∀ (st : W.Ω → LS I P R V C),
      (W.trun A S B st ω).acc.length ≤ (st ω).acc.length + B.length := by
  induction B with
  | nil => exact fun st => le_rfl
  | cons b B ih =>
    intro st
    obtain ⟨x, T⟩ := b
    refine (ih (W.tstep A S T x st)).trans ?_
    have : (W.tstep A S T x st ω).acc.length ≤ (st ω).acc.length + 1 := by
      unfold Samp.tstep
      split_ifs
      · exact mv_acc_len _
      · exact Nat.le_succ _
    simp only [List.length_cons]
    omega

theorem Samp.tstep_lw_mem (W : Samp P C μ a I) {A : Algorithm P R V C} {S T : Set R} {x : I}
    {st : W.Ω → LS I P R V C} {ω : W.Ω} {m : R ⊕ P} (h : m ∈ (W.tstep A S T x st ω).lw) :
    m ∈ (st ω).lw ∨ ∃ r v, A.next (W.nm ω x) ((st ω).view x) = .write r v ∧ r ∉ S ∧ r ∈ T ∧
      m = .inl r := by
  unfold Samp.tstep at h
  split_ifs at h with hc
  · rcases mv_lw_mem h with h | ⟨r, v, e, hr, hm⟩
    · exact Or.inl h
    · refine Or.inr ⟨r, v, e, hr, ?_, hm⟩
      have := hc.2
      unfold Ex at this
      rw [e] at this
      exact this.resolve_left hr
  · exact Or.inl h

theorem Samp.tstep_view_ne (W : Samp P C μ a I) {A : Algorithm P R V C} {S T : Set R} {x y : I}
    {st : W.Ω → LS I P R V C} {ω : W.Ω} (h : y ≠ x) :
    (W.tstep A S T x st ω).view y = (st ω).view y := by
  unfold Samp.tstep
  split_ifs
  · exact mv_view_ne _ h
  · rfl

theorem Samp.tstep_lm (W : Samp P C μ a I) {A : Algorithm P R V C} {S T : Set R} {x : I}
    {st : W.Ω → LS I P R V C} {ω : W.Ω} {r : R} (h : (st ω).lm r ≠ none) :
    (W.tstep A S T x st ω).lm r ≠ none := by
  unfold Samp.tstep
  split_ifs
  · exact mv_lm _ h
  · exact h

/-- Every member in `Q` takes one step and writes into `S`. -/
def covering (Q : List I) : List (I × Set R) := Q.map fun x => (x, ∅)

theorem Samp.cover_facts (W : Samp P C μ a I) {A : Algorithm P R V C} {S : Set R} {ω : W.Ω}
    {ρ : I → Option R} (Q : List I) : ∀ (st : W.Ω → LS I P R V C), Q.Nodup →
    (∀ x ∈ Q, ∃ r v, ρ x = some r ∧ r ∈ S ∧ A.next (W.nm ω x) ((st ω).view x) = .write r v) →
    (∀ x ∈ Q, ((st ω).view x).length < a) →
    (∀ x ∈ Q, ((W.trun A S (covering Q) st ω).view x).length = ((st ω).view x).length + 1) ∧
    (∀ x ∉ Q, (W.trun A S (covering Q) st ω).view x = (st ω).view x) ∧
    (∀ x ∈ Q, ∀ r, ρ x = some r → (W.trun A S (covering Q) st ω).lm r ≠ none) ∧
    (∀ r, (st ω).lm r ≠ none → (W.trun A S (covering Q) st ω).lm r ≠ none) := by
  induction Q with
  | nil => intro st _ _ _; simp [covering, Samp.trun]
  | cons x Q ih =>
    intro st hnd hw hl
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨r, v, hr, hrS, hn⟩ := hw x (by simp)
    have hlx := hl x (by simp)
    have hE : Ex A S ∅ (W.nm ω) x (st ω) := by unfold Ex; rw [hn]; exact Or.inl hrS
    have h1 := W.tstep_pos hlx hE
    set st1 := W.tstep A S ∅ x st with hst1
    have hv : ∀ y ≠ x, (st1 ω).view y = (st ω).view y := fun y hy => W.tstep_view_ne hy
    have e : W.trun A S (covering (x :: Q)) st = W.trun A S (covering Q) st1 := rfl
    have hne : ∀ y ∈ Q, y ≠ x := fun y hy e => hx (e ▸ hy)
    obtain ⟨g1, g2, g3, g4⟩ := ih st1 hnd'
      (fun y hy => by rw [hv y (hne y hy)]; exact hw y (by simp [hy]))
      (fun y hy => by rw [hv y (hne y hy)]; exact hl y (by simp [hy]))
    have hlm : (st1 ω).lm r ≠ none := by
      rw [h1]; unfold mv; rw [hn]; simp
    rw [e]
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy r' hr' => ?_, fun r' hr' => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [g2 y hx, h1, mv_len _ hE]
      · rw [g1 y hy, hv y (hne y hy)]
    · rw [List.mem_cons, not_or] at hy
      rw [g2 y hy.2, hv y hy.1]
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [hr] at hr'
        cases hr'
        exact g4 r hlm
      · exact g3 y hy r' hr'
    · exact g4 r' (W.tstep_lm hr')

theorem Samp.trun_covering_lw (W : Samp P C μ a I) {A : Algorithm P R V C} {S : Set R} {ω : W.Ω}
    {m : R ⊕ P} (Q : List I) : ∀ (st : W.Ω → LS I P R V C),
      m ∈ (W.trun A S (covering Q) st ω).lw → m ∈ (st ω).lw := by
  induction Q with
  | nil => exact fun _ h => h
  | cons x Q ih =>
    intro st h
    rcases W.tstep_lw_mem (ih (W.tstep A S ∅ x st) h) with h | ⟨r, v, _, _, hr, _⟩
    · exact h
    · exact absurd hr (Set.notMem_empty r)

end LeaderElection
