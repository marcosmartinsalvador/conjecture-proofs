import conjectures.leader_election_registers.Fam
import conjectures.leader_election_registers.Step
import conjectures.leader_election_registers.Term

/-! A group that is ready for a block, and the history of its block on a positive event. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

variable {E : ℕ → Inst} {a : ℕ}

/-- A group before its block. The members in `cv` are about to write into the covered set, and
together they write all of it. Whoever is not in `M` has its answer. (Only at the very beginning, when
nothing is covered, `cv` is not all of `M`.) -/
structure Pre (E : ℕ → Inst) (a : ℕ) where
  I : Type
  W : Tapes E a I
  S : ∀ i, Set (E i).R
  gd : ∀ i, (W i).Ω → Prop
  st : States W
  M : List I
  cv : List I
  ρ : ∀ i, I → Option (E i).R
  s : I → ℕ
  G0 : ∀ i, (W i).Ω → Prop
  fine : Fine W S gd st
  nodup : M.Nodup
  cvnd : cv.Nodup
  cvsub : ∀ x ∈ cv, x ∈ M
  hS : ∀ i, S i = {r | ∃ x ∈ cv, ρ i x = some r}
  sub : ∀ i ω, G0 i ω → gd i ω
  pos : Pos (fun i => (W i).Pr) G0
  cov : ∀ i ω, G0 i ω → ∀ x ∈ cv, ∃ r v, ρ i x = some r ∧
    (E i).A.next ((W i).nm ω x) ((st i ω).view x) = .write r v
  done : ∀ i ω, G0 i ω → ∀ x ∉ M, ∃ b, (E i).A.next ((W i).nm ω x) ((st i ω).view x) = .ret b
  len : ∀ i ω, G0 i ω → ∀ x ∈ M, s x ≤ ((st i ω).view x).length ∧ ((st i ω).view x).length < a

/-- The steps of the block after the covering steps, for each index. -/
abbrev Pre.Steps (σ : Pre E a) := ∀ i, List (σ.I × Set (E i).R)

abbrev Pre.Event (σ : Pre E a) := ∀ i, (σ.W i).Ω → Prop

/-- The state after the covering steps and the steps `B`. -/
noncomputable def Pre.U (σ : Pre E a) (B : σ.Steps) : States σ.W := fun i =>
  (σ.W i).blk (E i).A (σ.S i) (covering σ.cv ++ B i) (σ.st i)

/-- What the member `x` does next. -/
noncomputable def Pre.act (σ : Pre E a) (B : σ.Steps) (x : σ.I) (i : ℕ) (ω : (σ.W i).Ω) :
    Act (E i).R (E i).V := (E i).A.next ((σ.W i).nm ω x) ((σ.U B i ω).view x)

theorem Pre.U_snoc (σ : Pre E a) (B : σ.Steps) (x : σ.I) (T : ∀ i, Set (E i).R) (i : ℕ) :
    σ.U (fun i => B i ++ [(x, T i)]) i = (σ.W i).tstep (E i).A (σ.S i) (T i) x (σ.U B i) := by
  unfold Pre.U Samp.blk
  rw [← List.append_assoc, Samp.trun_append]
  rfl

theorem Pre.U_nil (σ : Pre E a) (i : ℕ) : σ.U (fun _ => []) i =
    (σ.W i).trun (E i).A (σ.S i) (covering σ.cv) fun ω => (σ.st i ω).forget (σ.S i) := by
  unfold Pre.U Samp.blk
  rw [List.append_nil]

structure OK (σ : Pre E a) (B : σ.Steps) (G : σ.Event) : Prop where
  sub : ∀ i ω, G i ω → σ.G0 i ω
  pos : Pos (fun i => (σ.W i).Pr) G
  lt : ∀ i ω, G i ω → ∀ x ∈ σ.M, ((σ.U B i ω).view x).length < a
  diff : Diff (fun i => (σ.W i).Pr) fun i ω => (σ.U B i ω).lw

/-- On `G'` the member `x` takes a step of class `c`. -/
structure StepOK (σ : Pre E a) (B : σ.Steps) (G : σ.Event) (x : σ.I) (c : Cls)
    (T : ∀ i, Set (E i).R) (G' : σ.Event) : Prop where
  sub : ∀ i ω, G' i ω → G i ω
  cls : ∀ i ω, G' i ω → ∃ r, (σ.act B x i ω).reg = some r ∧
    ((c = .inn ∧ r ∈ σ.S i) ∨ (c = .out ∧ r ∉ σ.S i))
  ex : ∀ i ω, G' i ω → Ex (E i).A (σ.S i) (T i) ((σ.W i).nm ω) x (σ.U B i ω)
  ok : OK σ (fun i => B i ++ [(x, T i)]) G'

/-- On `G'` the member `x` is about to write into the uncovered register `ρ`. -/
structure StopOK (σ : Pre E a) (B : σ.Steps) (G : σ.Event) (x : σ.I) (ρ : ∀ i, Option (E i).R)
    (G' : σ.Event) : Prop where
  sub : ∀ i ω, G' i ω → G i ω
  pos : Pos (fun i => (σ.W i).Pr) G'
  hw : ∀ i ω, G' i ω → ∃ r v, ρ i = some r ∧ σ.act B x i ω = .write r v ∧ r ∉ σ.S i

/-- On `G'` the member `x` has its answer. -/
structure FinOK (σ : Pre E a) (B : σ.Steps) (G : σ.Event) (x : σ.I) (G' : σ.Event) : Prop where
  sub : ∀ i ω, G' i ω → G i ω
  pos : Pos (fun i => (σ.W i).Pr) G'
  hr : ∀ i ω, G' i ω → ∃ b, σ.act B x i ω = .ret b

/-- The history of a block. Members run in turn; `j` members are through, number `j` has made `p`
steps; `tr` holds the classes of the steps, those of member `j` from place `(a+1) j` on. -/
inductive Hist (σ : Pre E a) : ℕ → ℕ → (ℕ → Option Cls) → σ.Steps → σ.Event → Prop
  | start {G} : OK σ (fun _ => []) G → Hist σ 0 0 (fun _ => none) (fun _ => []) G
  | step {j p tr B G x c T G'} : Hist σ j p tr B G → σ.M[j]? = some x → StepOK σ B G x c T G' →
      Hist σ j (p + 1) (Function.update tr ((a + 1) * j + p) (some c)) (fun i => B i ++ [(x, T i)]) G'
  | stop {j p tr B G x ρ G'} : Hist σ j p tr B G → σ.M[j]? = some x → StopOK σ B G x ρ G' →
      Hist σ (j + 1) 0 (Function.update tr ((a + 1) * j + p) (some .stop)) B G'
  | fin {j p tr B G x G'} : Hist σ j p tr B G → σ.M[j]? = some x → FinOK σ B G x G' →
      Hist σ (j + 1) 0 (Function.update tr ((a + 1) * j + p) (some .fin)) B G'

/-- What the history gives. -/
structure Facts (σ : Pre E a) (j p : ℕ) (tr : ℕ → Option Cls) (B : σ.Steps) (G : σ.Event) : Prop where
  ok : OK σ B G
  known : ∀ i ω, G i ω → ∀ r ∈ σ.S i, (σ.U B i ω).lm r ≠ none
  len1 : ∀ i ω, G i ω → ∀ x ∈ σ.cv, σ.s x + 1 ≤ ((σ.U B i ω).view x).length
  lenp : ∀ x, σ.M[j]? = some x → ∀ i ω, G i ω → p ≤ ((σ.U B i ω).view x).length
  same : ∀ i ω, G i ω → ∀ x ∉ σ.M, (σ.U B i ω).view x = (σ.st i ω).view x
  clear : ∀ q ≥ (a + 1) * j + p, tr q = none
  jle : j ≤ σ.M.length
  p0 : j = σ.M.length → p = 0
  bdd : ∃ n, ∀ i, (B i).length ≤ n
  run : ∀ p' ≤ a, tr ((a + 1) * j + p') ≠ some .stop
  past : ∀ j' < j, ∀ x, σ.M[j']? = some x →
    (Stuck a tr j' ∧ ∃ ρ : ∀ i, Option (E i).R, ∀ i ω, G i ω → ∃ r v, ρ i = some r ∧
      σ.act B x i ω = .write r v ∧ r ∉ σ.S i) ∨
    (¬ Stuck a tr j' ∧ ∀ i ω, G i ω → ∃ b, σ.act B x i ω = .ret b)

theorem code_inj {a j p j' p' : ℕ} (hp : p ≤ a) (hp' : p' ≤ a)
    (h : (a + 1) * j + p = (a + 1) * j' + p') : j = j' ∧ p = p' := by
  have h1 : j = j' := by
    have := congrArg (· / (a + 1)) h
    simp only [Nat.mul_add_div (Nat.succ_pos a), Nat.div_eq_of_lt (Nat.lt_succ_of_le hp),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hp'), add_zero] at this
    exact this
  subst h1
  exact ⟨rfl, by omega⟩

theorem Pos.gne {σ : Pre E a} {G : σ.Event} (h : Pos (fun i => (σ.W i).Pr) G) : ∃ i ω, G i ω :=
  h.nonempty

theorem Facts.p_lt {σ : Pre E a} {j p : ℕ} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    (h : Facts σ j p tr B G) {x : σ.I} (hx : σ.M[j]? = some x) : p < a := by
  obtain ⟨i, ω, hG⟩ := h.ok.pos.nonempty
  exact lt_of_le_of_lt (h.lenp x hx i ω hG) (h.ok.lt i ω hG x (List.mem_of_getElem? hx))

theorem Facts.p_le {σ : Pre E a} {j p : ℕ} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    (h : Facts σ j p tr B G) : p ≤ a := by
  rcases h.jle.lt_or_eq with hj | hj
  · exact (h.p_lt (List.getElem?_eq_getElem hj)).le
  · rw [h.p0 hj]; exact Nat.zero_le _

theorem OK.mono {σ : Pre E a} {B : σ.Steps} {G G' : σ.Event} (h : OK σ B G)
    (hs : ∀ i ω, G' i ω → G i ω) (hp : Pos (fun i => (σ.W i).Pr) G') : OK σ B G' :=
  ⟨fun i ω hG => h.sub i ω (hs i ω hG), hp, fun i ω hG => h.lt i ω (hs i ω hG), h.diff⟩

theorem stuck_update {tr : ℕ → Option Cls} {j p j' : ℕ} {c : Option Cls} (hp : p ≤ a) (h : j' ≠ j) :
    Stuck a (Function.update tr ((a + 1) * j + p) c) j' ↔ Stuck a tr j' := by
  unfold Stuck
  refine exists_congr fun p' => and_congr_right fun hp' => ?_
  rw [Function.update_of_ne]
  intro e
  exact h (code_inj hp' hp e).1

theorem nodup_ne {X : Type} {M : List X} (h : M.Nodup) {j j' : ℕ} {x x' : X} (hj : j' < j)
    (hx : M[j]? = some x) (hx' : M[j']? = some x') : x' ≠ x := by
  rintro rfl
  have h1 : j' < M.length := by
    by_contra hc
    rw [List.getElem?_eq_none (not_lt.1 hc)] at hx'
    cases hx'
  exact absurd ((List.getElem?_inj h1 h).1 (hx'.trans hx.symm)) hj.ne

theorem Hist.facts {σ : Pre E a} {j p : ℕ} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    (h : Hist σ j p tr B G) : Facts σ j p tr B G := by
  induction h with
  | @start G hok =>
    have hS : ∀ i x, x ∈ σ.cv → ∀ r, σ.ρ i x = some r → r ∈ σ.S i := by
      intro i x hx r hr; rw [σ.hS]; exact ⟨x, hx, hr⟩
    have key := fun i ω (hG : G i ω) => (σ.W i).cover_facts (A := (E i).A) (S := σ.S i) (ω := ω)
      (ρ := σ.ρ i) σ.cv (fun ω => (σ.st i ω).forget (σ.S i)) σ.cvnd
      (fun x hx => by
        obtain ⟨r, v, h1, h2⟩ := σ.cov i ω (hok.sub i ω hG) x hx
        exact ⟨r, v, h1, hS i x hx r h1, h2⟩)
      (fun x hx => (σ.len i ω (hok.sub i ω hG) x (σ.cvsub x hx)).2)
    refine ⟨hok, ?_, ?_, fun _ _ _ _ _ => Nat.zero_le _, ?_, fun _ _ => rfl, Nat.zero_le _,
      fun _ => rfl, ⟨0, fun _ => le_rfl⟩, fun _ _ => by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · intro i ω hG r hr
      rw [σ.hS] at hr
      obtain ⟨x, hx, e⟩ := hr
      rw [σ.U_nil]
      exact (key i ω hG).2.2.1 x hx r e
    · intro i ω hG x hx
      rw [σ.U_nil, (key i ω hG).1 x hx]
      exact Nat.succ_le_succ (σ.len i ω (hok.sub i ω hG) x (σ.cvsub x hx)).1
    · intro i ω hG x hx
      rw [σ.U_nil, (key i ω hG).2.1 x (fun h => hx (σ.cvsub x h))]
      rfl
  | @step j p tr B G x c T G' h hx hs ih =>
    have hxM := List.mem_of_getElem? hx
    have hjlt : j < σ.M.length := by
      by_contra hc
      rw [List.getElem?_eq_none (not_lt.1 hc)] at hx
      cases hx
    have hp := ih.p_le
    have hc : c ≠ .stop := by
      obtain ⟨i, ω, hG⟩ := hs.ok.pos.nonempty
      obtain ⟨r, -, h⟩ := hs.cls i ω hG
      rintro rfl
      rcases h with h | h <;> cases h.1
    have hne : ∀ {j' x'}, j' < j → σ.M[j']? = some x' → x' ≠ x := fun hj hx' =>
      nodup_ne σ.nodup hj hx hx'
    refine ⟨hs.ok, ?_, ?_, ?_, ?_, ?_, ih.jle, fun e => absurd e hjlt.ne, ?_, ?_, ?_⟩
    · intro i ω hG r hr
      rw [σ.U_snoc]
      exact (σ.W i).tstep_lm (ih.known i ω (hs.sub i ω hG) r hr)
    · intro i ω hG y hy
      rw [σ.U_snoc]
      exact (ih.len1 i ω (hs.sub i ω hG) y hy).trans ((σ.W i).tstep_len _ _ _ _ _ _ _)
    · intro y hy i ω hG
      rw [hx] at hy
      cases hy
      have hG1 := hs.sub i ω hG
      rw [σ.U_snoc, (σ.W i).tstep_pos (ih.ok.lt i ω hG1 x hxM) (hs.ex i ω hG),
        mv_len _ (hs.ex i ω hG)]
      exact Nat.succ_le_succ (ih.lenp x hx i ω hG1)
    · intro i ω hG y hy
      rw [σ.U_snoc, (σ.W i).tstep_view_ne (fun e : y = x => hy (by rw [e]; exact hxM))]
      exact ih.same i ω (hs.sub i ω hG) y hy
    · intro q hq
      rw [Function.update_of_ne (by omega)]
      exact ih.clear q (by omega)
    · obtain ⟨n, hn⟩ := ih.bdd
      exact ⟨n + 1, fun i => by simpa using hn i⟩
    · intro p' hp'
      by_cases e : p' = p
      · subst e; simpa using hc
      · rw [Function.update_of_ne (by omega)]
        exact ih.run p' hp'
    · intro j' hj' x' hx'
      rw [stuck_update hp hj'.ne]
      have e : ∀ i ω, σ.act (fun i => B i ++ [(x, T i)]) x' i ω = σ.act B x' i ω := by
        intro i ω
        unfold Pre.act
        rw [σ.U_snoc, (σ.W i).tstep_view_ne (hne hj' hx')]
      simp only [e]
      rcases ih.past j' hj' x' hx' with ⟨h1, ρ, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, ρ, fun i ω hG => h2 i ω (hs.sub i ω hG)⟩
      · exact Or.inr ⟨h1, fun i ω hG => h2 i ω (hs.sub i ω hG)⟩
  | @stop j p tr B G x ρ G' h hx hs ih =>
    have hjlt : j < σ.M.length := by
      by_contra hc
      rw [List.getElem?_eq_none (not_lt.1 hc)] at hx
      cases hx
    have hp := ih.p_le
    refine ⟨ih.ok.mono hs.sub hs.pos, fun i ω hG => ih.known i ω (hs.sub i ω hG),
      fun i ω hG => ih.len1 i ω (hs.sub i ω hG), fun _ _ _ _ _ => Nat.zero_le _,
      fun i ω hG => ih.same i ω (hs.sub i ω hG), ?_, hjlt, fun _ => rfl, ih.bdd, ?_, ?_⟩
    · intro q hq
      have : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
      rw [Function.update_of_ne (by omega)]
      exact ih.clear q (by omega)
    · intro p' hp'
      have : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
      rw [Function.update_of_ne (by omega), ih.clear _ (by omega)]
      simp
    · intro j' hj' x' hx'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [stuck_update hp hj'.ne]
        rcases ih.past j' hj' x' hx' with ⟨h1, ρ, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, ρ, fun i ω hG => h2 i ω (hs.sub i ω hG)⟩
        · exact Or.inr ⟨h1, fun i ω hG => h2 i ω (hs.sub i ω hG)⟩
      · rw [hx] at hx'
        cases hx'
        exact Or.inl ⟨⟨p, hp, by simp⟩, ρ, hs.hw⟩
  | @fin j p tr B G x G' h hx hs ih =>
    have hjlt : j < σ.M.length := by
      by_contra hc
      rw [List.getElem?_eq_none (not_lt.1 hc)] at hx
      cases hx
    have hp := ih.p_le
    refine ⟨ih.ok.mono hs.sub hs.pos, fun i ω hG => ih.known i ω (hs.sub i ω hG),
      fun i ω hG => ih.len1 i ω (hs.sub i ω hG), fun _ _ _ _ _ => Nat.zero_le _,
      fun i ω hG => ih.same i ω (hs.sub i ω hG), ?_, hjlt, fun _ => rfl, ih.bdd, ?_, ?_⟩
    · intro q hq
      have : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
      rw [Function.update_of_ne (by omega)]
      exact ih.clear q (by omega)
    · intro p' hp'
      have : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
      rw [Function.update_of_ne (by omega), ih.clear _ (by omega)]
      simp
    · intro j' hj' x' hx'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [stuck_update hp hj'.ne]
        rcases ih.past j' hj' x' hx' with ⟨h1, ρ, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, ρ, fun i ω hG => h2 i ω (hs.sub i ω hG)⟩
        · exact Or.inr ⟨h1, fun i ω hG => h2 i ω (hs.sub i ω hG)⟩
      · rw [hx] at hx'
        cases hx'
        refine Or.inr ⟨?_, hs.hr⟩
        rintro ⟨p', hp', e⟩
        by_cases e' : p' = p
        · subst e'; simp at e
        · rw [Function.update_of_ne (by omega)] at e
          exact ih.run p' hp' e

end LeaderElection
