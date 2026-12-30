import conjectures.leader_election_registers.Statement

/-! For the review: the definitions in `Statement` let a real method in, at a finite cost.
The method is the one-shot form of the two-process test-and-set of Tromp and Vitányi
(Distributed Computing 2002, arXiv cs/0106056, Section IV). It is a leader election in the sense of
`IsLeaderElection`, and against every `Adversary` its `expMaxSteps` is at most 20. -/

namespace LeaderElection.Two
open scoped ENNReal
open LeaderElection

/-- Where a process is in its program. The flag is its last preference, `true` for "me". -/
inductive Loc
  | start | rd (b : Bool) | wc (b : Bool) | rc | wr (b : Bool) | done (b : Bool)
  deriving DecidableEq

/-- What its own register holds: 0 nothing yet, 1 "me", 2 "he", 3 "choose". -/
def val : Loc → Fin 4
  | .start => 0
  | .rd b | .wc b | .done b => if b then 1 else 2
  | .rc | .wr _ => 3

/-- The program: `write me; while read other = mine do (write choose; if read other = he or
(other = choose and coin) then write me else write he); return mine`. -/
def tr : Loc → Option (Fin 4) → Bool → Loc
  | .start, _, _ => .rd true
  | .rd b, o, _ => if o = some (val (.rd b)) then .wc b else .done b
  | .wc _, _, _ => .rc
  | .rc, o, c => .wr (o = some 2 || (o = some 3 && c))
  | .wr b, _, _ => .rd b
  | .done b, _, _ => .done b

def loc : View (Fin 4) Bool → Loc
  | [] => .start
  | e :: l => tr (loc l) e.1 e.2

def act (p : Fin 2) : Loc → Act (Fin 2) (Fin 4)
  | .start => .write p 1
  | .rd _ => .read (p + 1)
  | .wc _ => .write p 3
  | .rc => .read (p + 1)
  | .wr b => .write p (if b then 1 else 2)
  | .done b => .ret b

def alg : Algorithm (Fin 2) (Fin 2) (Fin 4) Bool := ⟨fun _ => 0, fun p v => act p (loc v)⟩

noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- The pairs of places that can occur, each with a bound on the expected number of steps still to come. -/
def table : List ((Loc × Loc) × ℕ) :=
  [((.start, .start), 20), ((.start, .done true), 6), ((.start, .rd true), 19),
   ((.rc, .rc), 14), ((.rc, .done false), 3), ((.rc, .done true), 3),
   ((.rc, .rd false), 4), ((.rc, .rd true), 4), ((.rc, .wc false), 15),
   ((.rc, .wc true), 15), ((.rc, .wr false), 13), ((.rc, .wr true), 13),
   ((.done false, .rc), 3), ((.done false, .done true), 0), ((.done false, .rd false), 5),
   ((.done false, .rd true), 1), ((.done false, .wc false), 4), ((.done false, .wc true), 4),
   ((.done false, .wr false), 6), ((.done false, .wr true), 2), ((.done true, .start), 6),
   ((.done true, .rc), 3), ((.done true, .done false), 0), ((.done true, .rd false), 1),
   ((.done true, .rd true), 5), ((.done true, .wc false), 4), ((.done true, .wc true), 4),
   ((.done true, .wr false), 2), ((.done true, .wr true), 6), ((.rd false, .rc), 4),
   ((.rd false, .done false), 5), ((.rd false, .done true), 1), ((.rd false, .rd false), 18),
   ((.rd false, .rd true), 2), ((.rd false, .wc false), 17), ((.rd false, .wc true), 5),
   ((.rd false, .wr false), 19), ((.rd false, .wr true), 3), ((.rd true, .start), 19),
   ((.rd true, .rc), 4), ((.rd true, .done false), 1), ((.rd true, .done true), 5),
   ((.rd true, .rd false), 2), ((.rd true, .rd true), 18), ((.rd true, .wc false), 5),
   ((.rd true, .wc true), 17), ((.rd true, .wr false), 3), ((.rd true, .wr true), 19),
   ((.wc false, .rc), 15), ((.wc false, .done false), 4), ((.wc false, .done true), 4),
   ((.wc false, .rd false), 17), ((.wc false, .rd true), 5), ((.wc false, .wc false), 16),
   ((.wc false, .wr true), 14), ((.wc true, .rc), 15), ((.wc true, .done false), 4),
   ((.wc true, .done true), 4), ((.wc true, .rd false), 5), ((.wc true, .rd true), 17),
   ((.wc true, .wc true), 16), ((.wc true, .wr false), 14), ((.wr false, .rc), 13),
   ((.wr false, .done false), 6), ((.wr false, .done true), 2), ((.wr false, .rd false), 19),
   ((.wr false, .rd true), 3), ((.wr false, .wc true), 14), ((.wr false, .wr false), 20),
   ((.wr false, .wr true), 4), ((.wr true, .rc), 13), ((.wr true, .done false), 2),
   ((.wr true, .done true), 6), ((.wr true, .rd false), 3), ((.wr true, .rd true), 19),
   ((.wr true, .wc false), 14), ((.wr true, .wr false), 4), ((.wr true, .wr true), 20)]

def pot (a b : Loc) : Option ℕ := table.lookup (a, b)

def isDone : Loc → Bool
  | .done _ => true
  | _ => false

def bools : List Bool := [true, false]
def locs : List Loc := [.start, .rc] ++ bools.flatMap fun b => [.rd b, .wc b, .wr b, .done b]

theorem mem_locs (a : Loc) : a ∈ locs := by
  cases a <;> (try rename_i b; cases b) <;> decide

/-- One step of the first process keeps the pair in the table and uses up at least one unit on average. -/
def okStep (a b : Loc) : Bool :=
  match pot a b with
  | none => true
  | some v =>
    match pot (tr a (some (val b)) true) b, pot (tr a (some (val b)) false) b with
    | some x, some y => isDone a || decide (2 + x + y ≤ 2 * v)
    | _, _ => false

theorem table_ok : (locs.all fun a => locs.all fun b => okStep a b && (pot a b == pot b a)) = true := by
  decide +kernel

theorem okStep_all (a b : Loc) : okStep a b = true ∧ pot a b = pot b a := by
  have h := table_ok
  rw [List.all_eq_true] at h
  have h1 := h a (mem_locs a)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (mem_locs b)
  rw [Bool.and_eq_true] at h2
  exact ⟨h2.1, by simpa using h2.2⟩

/-- The registers hold what the places say, and the pair of places is in the table. -/
def Inv (s : Config (Fin 2) (Fin 2) (Fin 4) Bool) : Prop :=
  (∀ p, s.mem p = val (loc (s.view p))) ∧ ∀ p, (pot (loc (s.view p)) (loc (s.view (p + 1)))).isSome

theorem cases_of : ∀ p q : Fin 2, (q = p ∧ q + 1 = p + 1) ∨ (q = p + 1 ∧ q + 1 = p) := by decide

theorem ne_add (p : Fin 2) : p + 1 ≠ p := by revert p; decide

theorem step_eq (s : Config (Fin 2) (Fin 2) (Fin 4) Bool) (h : Inv s) (p : Fin 2) (c : Bool) :
    loc ((alg.step p c s).view p) = tr (loc (s.view p)) (some (val (loc (s.view (p + 1))))) c ∧
    (alg.step p c s).view (p + 1) = s.view (p + 1) ∧
    (∀ q, (alg.step p c s).mem q = val (loc ((alg.step p c s).view q))) ∧
    ((alg.step p c s).view p).length = (s.view p).length + (if isDone (loc (s.view p)) then 0 else 1) := by
  have hm := h.1
  have hn := ne_add p
  have hv : ∀ (e : Option (Fin 4)) (m : Fin 2 → Fin 4), (∀ q, q ≠ p → m q = s.mem q) →
      m p = val (tr (loc (s.view p)) e c) →
      ∀ q, m q = val (loc (@Function.update _ _ (fun a b => Classical.propDecidable (a = b)) s.view p
        ((e, c) :: s.view p) q)) := by
    intro e m h1 h2 q
    by_cases hq : q = p
    · subst hq; simpa [loc] using h2
    · simp [Function.update, hq, h1 q hq, hm]
  have hr : ∀ b e, val (tr (.rd b) e c) = val (.rd b) := by
    intro b e; simp only [tr]; split <;> rfl
  have hmp := hm p
  cases ha : loc (s.view p) <;> rw [ha] at hv hmp <;>
    simp only [Algorithm.step, alg, ha, act, Function.update_self, ne_eq, hn, not_false_eq_true,
      Function.update_of_ne, List.length_cons, isDone, ite_true, Bool.false_eq_true, ite_false,
      Nat.add_zero, true_and, and_true]
  case start | wc b | wr b =>
    refine ⟨by simp [loc, tr, ha], hv _ _ ?_ ?_⟩
    · intro q hq; simp [hq]
    · simp [tr, val]
  case rd b =>
    refine ⟨by simp [loc, ha, hm], hv _ _ ?_ ?_⟩
    · intro q hq; rfl
    · rw [hr, hmp]
  case rc =>
    refine ⟨by simp [loc, ha, hm], hv _ _ ?_ ?_⟩
    · intro q hq; rfl
    · rw [hmp]; rfl
  case done b => exact ⟨rfl, hm⟩

theorem inv_step (s : Config (Fin 2) (Fin 2) (Fin 4) Bool) (h : Inv s) (p : Fin 2) (c : Bool) :
    Inv (alg.step p c s) := by
  obtain ⟨h1, h2, h3, -⟩ := step_eq s h p c
  have key : (pot (loc ((alg.step p c s).view p)) (loc ((alg.step p c s).view (p + 1)))).isSome := by
    rw [h1, h2]
    have h4 := h.2 p
    have h5 := (okStep_all (loc (s.view p)) (loc (s.view (p + 1)))).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h4
    unfold okStep at h5
    rw [hv] at h5
    split at h5
    · simp_all
    · split at h5
      · cases c <;> simp_all
      · simp at h5
  refine ⟨h3, fun q => ?_⟩
  rcases cases_of p q with ⟨rfl, -⟩ | ⟨h4, h5⟩
  · exact key
  · rw [h5, h4, (okStep_all _ _).2]; exact key

theorem inv_start : Inv alg.start := ⟨fun _ => rfl, fun _ => rfl⟩

theorem inv_reach {S : Set (Fin 2)} {s} (h : alg.Reach coin S s) : Inv s := by
  induction h with
  | start => exact inv_start
  | step p c _ _ _ ih => exact inv_step _ ih p c

theorem ret_iff (p : Fin 2) (v : View (Fin 4) Bool) (b : Bool) :
    alg.next p v = .ret b ↔ loc v = .done b := by
  change act p (loc v) = _ ↔ _
  cases loc v <;> simp [act]

/-- Who has not moved is still at the start. -/
theorem idle {S : Set (Fin 2)} {s} (h : alg.Reach coin S s) (p : Fin 2) (hp : p ∉ S) :
    s.view p = [] := by
  induction h with
  | start => rfl
  | step q c _ hq _ ih =>
    have hne : p ≠ q := fun e => hp (e ▸ hq)
    unfold Algorithm.step
    split <;> simp [Function.update, hne, ih]

/-- The method of Tromp and Vitányi is a leader election. -/
theorem isLeaderElection : IsLeaderElection alg coin where
  atMostOne s h p q hp hq := by
    by_contra hne
    obtain rfl : q = p + 1 := (cases_of p q).elim (fun h => absurd h.1.symm hne) And.left
    have h1 := (inv_reach h).2 p
    rw [(ret_iff _ _ _).1 hp, (ret_iff _ _ _).1 hq] at h1
    exact absurd h1 (by decide)
  atLeastOne S hS s h hall := by
    obtain ⟨p, hp⟩ := hS
    obtain ⟨b, hb⟩ := hall p hp
    cases b
    · refine ⟨p + 1, ?_⟩
      have h1 := (inv_reach h).2 p
      rw [(ret_iff _ _ _).1 hb] at h1
      by_cases hq : p + 1 ∈ S
      · obtain ⟨b', hb'⟩ := hall _ hq
        cases b'
        · rw [(ret_iff _ _ _).1 hb'] at h1
          exact absurd h1 (by decide)
        · exact ⟨hq, hb'⟩
      · rw [idle h _ hq] at h1
        exact absurd h1 (by decide)
    · exact ⟨p, hp, hb⟩

/-- Steps taken so far and the bound on those still to come. -/
def total (s : Config (Fin 2) (Fin 2) (Fin 4) Bool) : ℕ :=
  (s.view 0).length + (s.view 1).length + (pot (loc (s.view 0)) (loc (s.view 1))).getD 0

theorem total_eq (s : Config (Fin 2) (Fin 2) (Fin 4) Bool) (p : Fin 2) :
    total s = (s.view p).length + (s.view (p + 1)).length +
      (pot (loc (s.view p)) (loc (s.view (p + 1)))).getD 0 := by
  revert p
  refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
  change _ = (s.view 1).length + (s.view 0).length + (pot (loc (s.view 1)) (loc (s.view 0))).getD 0
  rw [(okStep_all (loc (s.view 1)) (loc (s.view 0))).2]
  unfold total; omega

theorem total_step (s : Config (Fin 2) (Fin 2) (Fin 4) Bool) (h : Inv s) (p : Fin 2) :
    total (alg.step p true s) + total (alg.step p false s) ≤ 2 * total s := by
  rw [total_eq s p, total_eq _ p, total_eq _ p]
  obtain ⟨h1, h2, -, h3⟩ := step_eq s h p true
  obtain ⟨g1, g2, -, g3⟩ := step_eq s h p false
  rw [h1, h2, h3, g1, g2, g3]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.2 p)
  have h5 := (okStep_all (loc (s.view p)) (loc (s.view (p + 1)))).1
  unfold okStep at h5
  rw [hv] at h5 ⊢
  by_cases hd : isDone (loc (s.view p)) = true
  · have : ∀ o c, tr (loc (s.view p)) o c = loc (s.view p) := by
      intro o c
      cases hl : loc (s.view p) <;> simp_all [isDone, tr]
    simp only [this, hv, hd, ite_true, Option.getD_some]
    omega
  · split at h5
    · simp_all
    · rename_i w hw
      obtain rfl : v = w := by simpa using hw
      split at h5
      · rename_i x y hx hy
        rw [hx, hy]
        simp only [hd, Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, ite_false,
          Option.getD_some] at h5 ⊢
        omega
      · simp at h5

theorem cost_le (D : Adversary (Fin 2) Bool) : ∀ s, Inv s →
    expMaxSteps alg coin D s ≤ (total s : ℝ≥0∞) := by
  induction D with
  | stop =>
    intro s _
    refine iSup_le fun p => ?_
    rw [total_eq s p]
    exact_mod_cast (by omega : (s.view p).length ≤ _)
  | sched p next ih =>
    intro s h
    simp only [expMaxSteps]
    rw [tsum_bool]
    have hc : ∀ c, coin c = 2⁻¹ := fun c => rfl
    rw [hc, hc, ← mul_add]
    have h1 := add_le_add (ih false _ (inv_step s h p false)) (ih true _ (inv_step s h p true))
    have h2 : ((total (alg.step p false s) : ℝ≥0∞) + total (alg.step p true s)) ≤ 2 * total s := by
      have := total_step s h p
      exact_mod_cast (by omega : total (alg.step p false s) + total (alg.step p true s) ≤ 2 * total s)
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * total s) := by gcongr; exact h1.trans h2
      _ = total s := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Its expected max-step complexity is at most 20 against every strong adversary. -/
theorem cost (D : Adversary (Fin 2) Bool) : expMaxSteps alg coin D alg.start ≤ 20 :=
  (cost_le D _ inv_start).trans (by exact_mod_cast (by decide : total alg.start ≤ 20))

end LeaderElection.Two
