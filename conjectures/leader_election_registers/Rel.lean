import conjectures.leader_election_registers.Step

/-! The unused copy in the next stage runs like the group before it, as long as it meets no register
that has just been covered. -/

namespace LeaderElection
open scoped ENNReal

variable {P R V C : Type} {μ : PMF C} {a : ℕ} {I : Type}

/-- `l` is a state of the old group, `l'` a state of the new one, `l2` the used copy in it. -/
structure Rel (D S' : Set R) (l2 l : LS I P R V C) (l' : LS (I ⊕ I) P R V C) : Prop where
  view : ∀ x, l'.view (.inl x) = l.view x
  inn : ∀ r ∈ D, l'.lm r = l.lm r
  out : ∀ r ∉ S', l'.lm r = (l.lm r).or (l2.lm r)

theorem Rel.mono {D D' S' : Set R} {l2 l : LS I P R V C} {l' : LS (I ⊕ I) P R V C}
    (h : Rel D S' l2 l l') (hD : D' ⊆ D) : Rel D' S' l2 l l' :=
  ⟨h.view, fun r hr => h.inn r (hD hr), h.out⟩

theorem Rel.mv {A : Algorithm P R V C} {D S S' : Set R} {l2 l : LS I P R V C}
    {l' : LS (I ⊕ I) P R V C} (h : Rel D S' l2 l l') {nm : I → P} {nm' : I ⊕ I → P} {x : I}
    (hn : nm' (.inl x) = nm x) (c : C)
    (hr : ∀ r, A.next (nm x) (l.view x) = .read r → r ∈ D ∨ (r ∉ S' ∧ l2.lm r = none)) :
    Rel {r | r ∈ D ∨ ∃ v, A.next (nm x) (l.view x) = .write r v} S' l2 (LeaderElection.mv A S nm x c l)
      (LeaderElection.mv A S' nm' (.inl x) c l') := by
  classical
  have ev : ∀ (d : DecidableEq (I ⊕ I)) (e : View V C) (y : I),
      @Function.update _ _ d l'.view (Sum.inl x) e (Sum.inl y) = Function.update l.view x e y := by
    intro d e y
    by_cases hy : y = x
    · subst hy; simp
    · rw [Function.update_of_ne hy, Function.update_of_ne (fun h => hy (Sum.inl_injective h)), h.view]
  unfold LeaderElection.mv
  rw [hn, h.view]
  cases e : A.next (nm x) (l.view x) with
  | ret b => exact ⟨h.view, fun r hr => h.inn r (by simpa using hr), h.out⟩
  | read r =>
    have hlm : l'.lm r = l.lm r := by
      rcases hr r e with h1 | ⟨h1, h2⟩
      · exact h.inn r h1
      · rw [h.out r h1, h2, Option.or_none]
    refine ⟨fun y => ?_, fun r' hr' => h.inn r' (by simpa using hr'), h.out⟩
    dsimp only
    rw [hlm]
    exact ev _ _ y
  | write r v =>
    refine ⟨fun y => by dsimp only; exact ev _ _ y, fun r' hr' => ?_, fun r' hr' => ?_⟩
    · dsimp only
      by_cases e' : r' = r
      · subst e'; simp
      · rw [Function.update_of_ne e', Function.update_of_ne e']
        refine h.inn r' (Or.resolve_right hr' ?_)
        rintro ⟨v', hv⟩
        cases hv
        exact e' rfl
    · dsimp only
      by_cases e' : r' = r
      · subst e'; simp
      · rw [Function.update_of_ne e', Function.update_of_ne e']
        exact h.out r' hr'

variable [Countable C]

theorem Rel.tstep (W : Samp P C μ a I) {A : Algorithm P R V C} {D S S' T T' : Set R}
    {l2 : LS I P R V C} {st : W.Ω → LS I P R V C} {st' : W.Ω × W.Ω → LS (I ⊕ I) P R V C}
    {ω : W.Ω × W.Ω} (h : Rel D S' l2 (st ω.1) (st' ω)) {x : I}
    (hl : ((st ω.1).view x).length < a) (hE : Ex A S T (W.nm ω.1) x (st ω.1))
    (hE' : Ex A S' T' ((W.pair W).nm ω) (.inl x) (st' ω))
    (hr : ∀ r, A.next (W.nm ω.1 x) ((st ω.1).view x) = .read r →
      r ∈ D ∨ (r ∉ S' ∧ l2.lm r = none)) :
    Rel {r | r ∈ D ∨ ∃ v, A.next (W.nm ω.1 x) ((st ω.1).view x) = .write r v} S' l2
      (W.tstep A S T x st ω.1) ((W.pair W).tstep A S' T' (.inl x) st' ω) := by
  have hl' : ((st' ω).view (.inl x)).length < a := by rw [h.view]; exact hl
  rw [W.tstep_pos hl hE, (W.pair W).tstep_pos hl' hE']
  have : (W.pair W).coin ω (.inl x) ⟨_, hl'⟩ = W.coin ω.1 x ⟨_, hl⟩ := by
    change W.coin ω.1 x _ = _
    congr 2
    rw [h.view]
  rw [this]
  exact h.mv rfl _ hr

omit [Countable C] in
theorem Samp.trun_covering_view (W : Samp P C μ a I) {A : Algorithm P R V C} {S : Set R} {ω : W.Ω}
    {y : I} (Q : List I) : ∀ (st : W.Ω → LS I P R V C), y ∉ Q →
      (W.trun A S (covering Q) st ω).view y = (st ω).view y := by
  induction Q with
  | nil => exact fun _ _ => rfl
  | cons x Q ih =>
    intro st h
    rw [List.mem_cons, not_or] at h
    exact (ih (W.tstep A S ∅ x st) h.2).trans (W.tstep_view_ne h.1)

omit [Countable C] in
theorem Samp.trun_covering_lm (W : Samp P C μ a I) {A : Algorithm P R V C} {S : Set R} {ω : W.Ω}
    {r : R} (hr : r ∉ S) (Q : List I) : ∀ (st : W.Ω → LS I P R V C),
      (W.trun A S (covering Q) st ω).lm r = (st ω).lm r := by
  classical
  induction Q with
  | nil => exact fun _ => rfl
  | cons x Q ih =>
    intro st
    refine (ih (W.tstep A S ∅ x st)).trans ?_
    unfold Samp.tstep
    split_ifs with h
    · have hE := h.2
      unfold Ex at hE
      unfold LeaderElection.mv
      split
      · rfl
      · rename_i r' v e
        rw [e] at hE
        have : r' ∈ S := hE.resolve_right (Set.notMem_empty _)
        exact Function.update_of_ne (by rintro rfl; exact hr this) _ _
      · rfl
    · rfl

/-- The covering steps of the old members come last, so the old members see the same as before. -/
theorem Rel.cover (W : Samp P C μ a I) {A : Algorithm P R V C} {S S' : Set R}
    {l2 : LS I P R V C} {ω : W.Ω × W.Ω} {ρ : I → Option R} (hS : S ⊆ S') (Q : List I) :
    ∀ (D : Set R) (st : W.Ω → LS I P R V C) (st' : W.Ω × W.Ω → LS (I ⊕ I) P R V C),
      Rel D S' l2 (st ω.1) (st' ω) → Q.Nodup →
      (∀ x ∈ Q, ∃ r v, ρ x = some r ∧ r ∈ S ∧ A.next (W.nm ω.1 x) ((st ω.1).view x) = .write r v) →
      (∀ x ∈ Q, ((st ω.1).view x).length < a) →
      Rel {r | r ∈ D ∨ ∃ x ∈ Q, ρ x = some r} S' l2 (W.trun A S (covering Q) st ω.1)
        ((W.pair W).trun A S' (covering (Q.map Sum.inl)) st' ω) := by
  induction Q with
  | nil => intro D st st' h _ _ _; simpa [covering, Samp.trun] using h
  | cons x Q ih =>
    intro D st st' h hnd hw hl
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨r, v, hr, hrS, hn⟩ := hw x (by simp)
    have hlx := hl x (by simp)
    have hE : Ex A S ∅ (W.nm ω.1) x (st ω.1) := by unfold Ex; rw [hn]; exact Or.inl hrS
    have hE' : Ex A S' ∅ ((W.pair W).nm ω) (.inl x) (st' ω) := by
      unfold Ex
      rw [h.view]
      change match A.next (W.nm ω.1 x) _ with | .read r => _ | .write r _ => _ | .ret _ => _
      rw [hn]; exact Or.inl (hS hrS)
    have h1 := h.tstep W hlx hE hE' (fun r' hr' => by rw [hn] at hr'; cases hr')
    have hv : ∀ y ∈ Q, (W.tstep A S ∅ x st ω.1).view y = (st ω.1).view y :=
      fun y hy => W.tstep_view_ne fun e => hx (e ▸ hy)
    have h2 := ih _ _ _ h1 hnd' (fun y hy => by rw [hv y hy]; exact hw y (by simp [hy]))
      (fun y hy => by rw [hv y hy]; exact hl y (by simp [hy]))
    refine h2.mono ?_
    rintro r' (h' | ⟨y, hy, e⟩)
    · exact Or.inl (Or.inl h')
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [hr] at e; cases e; exact Or.inl (Or.inr ⟨v, hn⟩)
      · exact Or.inr ⟨y, hy, e⟩

end LeaderElection
