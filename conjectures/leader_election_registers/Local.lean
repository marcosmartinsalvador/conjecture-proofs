import conjectures.leader_election_registers.SampOps

/-!
One copy of a group, seen from inside. `LS` holds the views of its members, the registers whose
contents the group knows because it wrote them (`lm`), the list `lw` of names of members and of
registers written outside the covered set `S`, and the list `acc` of names and of all registers used.
-/

namespace LeaderElection
open scoped ENNReal

variable {P R V C : Type} {μ : PMF C} {a : ℕ} {I : Type}

structure LS (I P R V C : Type) where
  view : I → View V C
  lm : R → Option V
  lw : List (R ⊕ P)
  acc : List (R ⊕ P)

/-- Slot `x` may take its next step: it does not read a covered register that the group has not
written, and it writes only registers in `S` or in `T`. -/
def Ex (A : Algorithm P R V C) (S T : Set R) (nm : I → P) (x : I) (l : LS I P R V C) : Prop :=
  match A.next (nm x) (l.view x) with
  | .read r => r ∈ S → l.lm r ≠ none
  | .write r _ => r ∈ S ∨ r ∈ T
  | .ret _ => False

open Classical in
noncomputable def mv (A : Algorithm P R V C) (S : Set R) (nm : I → P) (x : I) (c : C)
    (l : LS I P R V C) : LS I P R V C :=
  match A.next (nm x) (l.view x) with
  | .read r => ⟨Function.update l.view x ((some ((l.lm r).getD (A.init r)), c) :: l.view x), l.lm,
      l.lw, .inl r :: l.acc⟩
  | .write r v => ⟨Function.update l.view x ((none, c) :: l.view x),
      Function.update l.lm r (some v), if r ∈ S then l.lw else .inl r :: l.lw, .inl r :: l.acc⟩
  | .ret _ => l

open Classical in
/-- The same step with the coin taken from the tape. -/
noncomputable def Samp.tstep (W : Samp P C μ a I) (A : Algorithm P R V C) (S T : Set R) (x : I)
    (st : W.Ω → LS I P R V C) : W.Ω → LS I P R V C := fun ω =>
  if h : ((st ω).view x).length < a ∧ Ex A S T (W.nm ω) x (st ω) then
    mv A S (W.nm ω) x (W.coin ω x ⟨_, h.1⟩) (st ω) else st ω

theorem mv_len {A : Algorithm P R V C} {S T : Set R} {nm : I → P} {x : I} {l : LS I P R V C}
    (c : C) (h : Ex A S T nm x l) :
    ((mv A S nm x c l).view x).length = (l.view x).length + 1 := by
  unfold Ex at h
  unfold mv
  split <;> simp_all

theorem mv_view_ne {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x y : I} {l : LS I P R V C}
    (c : C) (h : y ≠ x) : (mv A S nm x c l).view y = l.view y := by
  unfold mv
  split <;> simp_all

theorem mv_lw {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x : I} {l : LS I P R V C}
    (c : C) : l.lw ⊆ (mv A S nm x c l).lw := by
  unfold mv
  split
  · exact fun _ h => h
  · dsimp only
    split_ifs
    · exact fun _ h => h
    · exact List.subset_cons_self _ _
  · exact fun _ h => h

theorem mv_acc {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x : I} {l : LS I P R V C}
    (c : C) : l.acc ⊆ (mv A S nm x c l).acc := by
  unfold mv
  split
  · exact List.subset_cons_self _ _
  · exact List.subset_cons_self _ _
  · exact fun _ h => h

theorem Samp.tstep_lw (W : Samp P C μ a I) (A : Algorithm P R V C) (S T : Set R) (x : I)
    (st : W.Ω → LS I P R V C) (ω : W.Ω) : (st ω).lw ⊆ (W.tstep A S T x st ω).lw := by
  unfold Samp.tstep
  split_ifs
  · exact mv_lw _
  · exact fun _ h => h

theorem Samp.tstep_acc (W : Samp P C μ a I) (A : Algorithm P R V C) (S T : Set R) (x : I)
    (st : W.Ω → LS I P R V C) (ω : W.Ω) : (st ω).acc ⊆ (W.tstep A S T x st ω).acc := by
  unfold Samp.tstep
  split_ifs
  · exact mv_acc _
  · exact fun _ h => h

theorem Samp.tstep_len (W : Samp P C μ a I) (A : Algorithm P R V C) (S T : Set R) (x y : I)
    (st : W.Ω → LS I P R V C) (ω : W.Ω) :
    ((st ω).view y).length ≤ ((W.tstep A S T x st ω).view y).length := by
  unfold Samp.tstep
  split_ifs with h
  · by_cases hy : y = x
    · subst hy; rw [mv_len _ h.2]; exact Nat.le_succ _
    · rw [mv_view_ne _ hy]
  · exact le_rfl

/-- The state depends only on the coins that have been used. -/
def Samp.Loc (W : Samp P C μ a I) (st : W.Ω → LS I P R V C) : Prop :=
  ∀ x (s : Fin a) c ω, ((st ω).view x).length ≤ s → st (W.set x s c ω) = st ω

theorem Samp.Loc.tstep {W : Samp P C μ a I} {A : Algorithm P R V C} {S T : Set R} {x : I}
    {st : W.Ω → LS I P R V C} (h : W.Loc st) : W.Loc (W.tstep A S T x st) := by
  intro y s c ω hs
  have h0 : st (W.set y s c ω) = st ω := h y s c ω ((W.tstep_len A S T x y st ω).trans hs)
  unfold Samp.tstep at hs ⊢
  simp only [h0, W.nm_set]
  by_cases hE : ((st ω).view x).length < a ∧ Ex A S T (W.nm ω) x (st ω)
  · have hE' : ((st (W.set y s c ω)).view x).length < a ∧
        Ex A S T (W.nm (W.set y s c ω)) x (st (W.set y s c ω)) := by
      rw [h0, W.nm_set]; exact hE
    rw [dif_pos hE] at hs
    rw [dif_pos hE, dif_pos hE']
    congr 1
    refine W.coin_ne _ _ _ _ _ _ fun e => ?_
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [mv_len _ hE.2, ← e] at hs
    simp at hs
  · have hE' : ¬ (((st (W.set y s c ω)).view x).length < a ∧
        Ex A S T (W.nm (W.set y s c ω)) x (st (W.set y s c ω))) := by
      rw [h0, W.nm_set]; exact hE
    rw [dif_neg hE, dif_neg hE']

/-- What is known outside `S` was written as a light write, and the names are in both lists. -/
def LInv (S : Set R) (nm : I → P) (l : LS I P R V C) : Prop :=
  (∀ r ∉ S, l.lm r ≠ none → .inl r ∈ l.lw) ∧ ∀ x, .inr (nm x) ∈ l.lw ∧ .inr (nm x) ∈ l.acc

theorem LInv.mv {A : Algorithm P R V C} {S : Set R} {nm : I → P} {x : I} {l : LS I P R V C}
    (c : C) (h : LInv S nm l) : LInv S nm (mv A S nm x c l) := by
  refine ⟨fun r hr hl => ?_, fun y => ⟨mv_lw c (h.2 y).1, mv_acc c (h.2 y).2⟩⟩
  classical
  unfold LeaderElection.mv at hl ⊢
  split at hl
  · exact h.1 r hr hl
  · rename_i r' v _
    dsimp only at hl ⊢
    by_cases e : r = r'
    · subst e; simp [hr]
    · rw [Function.update_of_ne e] at hl
      have := h.1 r hr hl
      split_ifs
      · exact this
      · exact List.mem_cons_of_mem _ this
  · exact h.1 r hr hl

theorem LInv.tstep {W : Samp P C μ a I} {A : Algorithm P R V C} {S T : Set R} {x : I}
    {st : W.Ω → LS I P R V C} {ω : W.Ω} (h : LInv S (W.nm ω) (st ω)) :
    LInv S (W.nm ω) (W.tstep A S T x st ω) := by
  unfold Samp.tstep
  split_ifs
  · exact h.mv _
  · exact h

open Classical in
/-- Forget what is in `S`: other copies may have written there. -/
noncomputable def LS.forget (S : Set R) (l : LS I P R V C) : LS I P R V C :=
  { l with lm := fun r => if r ∈ S then none else l.lm r }

theorem LInv.forget {S : Set R} {nm : I → P} {l : LS I P R V C} (h : LInv S nm l) :
    LInv S nm (l.forget S) := by
  refine ⟨fun r hr hl => h.1 r hr ?_, h.2⟩
  simpa [LS.forget, hr] using hl

/-- A list of steps. -/
noncomputable def Samp.trun (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R) :
    List (I × Set R) → (W.Ω → LS I P R V C) → W.Ω → LS I P R V C
  | [], st => st
  | (x, T) :: B, st => W.trun A S B (W.tstep A S T x st)

theorem Samp.trun_append (W : Samp P C μ a I) (A : Algorithm P R V C) (S : Set R)
    (B B' : List (I × Set R)) (st : W.Ω → LS I P R V C) :
    W.trun A S (B ++ B') st = W.trun A S B' (W.trun A S B st) := by
  induction B generalizing st with
  | nil => rfl
  | cons b B ih => obtain ⟨x, T⟩ := b; exact ih _

end LeaderElection
