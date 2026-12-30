import conjectures.leader_election_registers.Hist

/-! A history can always be continued until every member is through. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

variable {E : ℕ → Inst} {a : ℕ}

theorem Pre.S_sub (σ : Pre E a) (B : σ.Steps) (hB : ∃ n, ∀ i, (B i).length ≤ n) :
    ∃ L : ℕ, ∀ i ω, (σ.U B i ω).acc.length ≤ L := by
  obtain ⟨n, hn⟩ := hB
  obtain ⟨L, hL⟩ := σ.fine.bdd
  refine ⟨L + (σ.cv.length + n), fun i ω => ?_⟩
  refine ((σ.W i).trun_acc_len _ _ _ _ _).trans ?_
  have h1 : ((σ.st i ω).forget (σ.S i)).acc.length ≤ L := hL i ω
  have h2 : (covering σ.cv ++ B i : List (σ.I × Set (E i).R)).length ≤ σ.cv.length + n := by
    simp only [covering, List.length_append, List.length_map]
    exact Nat.add_le_add_left (hn i) _
  omega

theorem Pre.fineU (σ : Pre E a) (B : σ.Steps) (hB : ∃ n, ∀ i, (B i).length ≤ n)
    (hd : Diff (fun i => (σ.W i).Pr) fun i ω => (σ.U B i ω).lw) :
    Fine σ.W σ.S σ.gd (σ.U B) where
  loc i := (σ.fine.loc i).forget.trun _
  inv i ω := (σ.fine.inv i ω).forget.trun _
  gdok := σ.fine.gdok
  world i := (σ.fine.world i).blk (σ.fine.gdok i) _ (σ.fine.loc i) (σ.fine.inv i)
  gdnull := σ.fine.gdnull
  diff := hd
  bdd := σ.S_sub B hB

theorem Pre.ex_iff (σ : Pre E a) (B : σ.Steps) (x : σ.I) (i : ℕ) (ω : (σ.W i).Ω)
    (T : Set (E i).R) : Ex (E i).A (σ.S i) T ((σ.W i).nm ω) x (σ.U B i ω) ↔
      match σ.act B x i ω with
      | .read r => r ∈ σ.S i → (σ.U B i ω).lm r ≠ none
      | .write r _ => r ∈ σ.S i ∨ r ∈ T
      | .ret _ => False := by
  unfold Ex Pre.act
  cases (E i).A.next ((σ.W i).nm ω x) ((σ.U B i ω).view x) <;> exact Iff.rfl

/-- The register of an uncovered write. -/
noncomputable def Pre.wr (σ : Pre E a) (B : σ.Steps) (x : σ.I) (i : ℕ) (ω : (σ.W i).Ω) :
    Option (E i).R := by
  classical
  exact match σ.act B x i ω with
    | .write r _ => if r ∈ σ.S i then none else some r
    | _ => none

theorem Pre.wr_eq (σ : Pre E a) (B : σ.Steps) (x : σ.I) (i : ℕ) (ω : (σ.W i).Ω) (r : (E i).R) :
    σ.wr B x i ω = some r ↔ ∃ v, σ.act B x i ω = .write r v ∧ r ∉ σ.S i := by
  classical
  unfold Pre.wr
  cases h : σ.act B x i ω with
  | read r' => simp
  | ret b => simp
  | write r' v =>
    simp only [Act.write.injEq]
    split_ifs with hr
    · constructor
      · intro h; cases h
      · rintro ⟨_, ⟨rfl, -⟩, h⟩; exact absurd hr h
    · constructor
      · intro h; cases h; exact ⟨v, ⟨rfl, rfl⟩, hr⟩
      · rintro ⟨_, ⟨rfl, -⟩, h⟩; rfl

/-- A step into rare registers keeps the light writes spread out. -/
theorem Pre.diff_snoc (σ : Pre E a) {B : σ.Steps} {x : σ.I} {T : ∀ i, Set (E i).R}
    (hd : Diff (fun i => (σ.W i).Pr) fun i ω => (σ.U B i ω).lw)
    (hT : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), ∀ r ∈ T i,
      (σ.W i).Pr {ω | σ.wr B x i ω = some r} < ε) :
    Diff (fun i => (σ.W i).Pr) fun i ω => (σ.U (fun i => B i ++ [(x, T i)]) i ω).lw := by
  classical
  let l2 : ∀ i, (σ.W i).Ω → List ((E i).R ⊕ (E i).P) := fun i ω =>
    match σ.wr B x i ω with
    | some r => if r ∈ T i then [.inl r] else []
    | none => []
  refine hd.or (l2 := l2) ?_ ?_
  · intro ε h0
    filter_upwards [hT ε h0] with i hi m
    by_cases h : ∃ r ∈ T i, m = .inl r
    · obtain ⟨r, hr, rfl⟩ := h
      refine lt_of_le_of_lt (measure_mono ?_) (hi r hr)
      intro ω hω
      simp only [Set.mem_setOf_eq, l2] at hω ⊢
      split at hω
      · rename_i r' e
        split_ifs at hω with h
        · simp only [List.mem_singleton, Sum.inl.injEq] at hω
          rw [hω]; exact e
        · simp at hω
      · simp at hω
    · have : {ω | m ∈ l2 i ω} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, l2]
        intro hω
        split at hω
        · rename_i r' e
          split_ifs at hω with h'
          · simp only [List.mem_singleton] at hω
            exact h ⟨r', h', hω⟩
          · simp at hω
        · simp at hω
      rw [this, measure_empty]; exact h0
  · intro i ω m hm
    rw [σ.U_snoc] at hm
    rcases (σ.W i).tstep_lw_mem hm with h | ⟨r, v, h1, h2, h3, h4⟩
    · exact Or.inl h
    · right
      have : σ.wr B x i ω = some r := (σ.wr_eq B x i ω r).2 ⟨v, h1, h2⟩
      simp only [l2, this, h3, if_true, h4, List.mem_singleton]

theorem Hist.mkStep {σ : Pre E a} {j p : ℕ} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2)
    (h : Hist σ j p tr B G) {x : σ.I} {c : Cls} {T : ∀ i, Set (E i).R} {G1 : σ.Event}
    (hp : Pos (fun i => (σ.W i).Pr) G1) (hs : ∀ i ω, G1 i ω → G i ω)
    (hT : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), ∀ r ∈ T i,
      (σ.W i).Pr {ω | σ.wr B x i ω = some r} < ε)
    (hcls : ∀ i ω, G1 i ω → ∃ r, (σ.act B x i ω).reg = some r ∧
      ((c = .inn ∧ r ∈ σ.S i) ∨ (c = .out ∧ r ∉ σ.S i)))
    (hex : ∀ i ω, G1 i ω → Ex (E i).A (σ.S i) (T i) ((σ.W i).nm ω) x (σ.U B i ω)) :
    ∃ G', StepOK σ B G x c T G' := by
  have F := h.facts
  have hd := σ.diff_snoc F.ok.diff hT
  have hB : ∃ n, ∀ i, (B i ++ [(x, T i)]).length ≤ n := by
    obtain ⟨n, hn⟩ := F.bdd
    exact ⟨n + 1, fun i => by simpa using hn i⟩
  have hF := σ.fineU _ hB hd
  have hN : Null (fun i => (σ.W i).Pr) fun i ω => ∃ y ∈ σ.M,
      a ≤ ((σ.U (fun i => B i ++ [(x, T i)]) i ω).view y).length :=
    Null.exists_mem _ fun y _ => hF.not_old hV y
  refine ⟨_, fun i ω hG => hs i ω hG.1, fun i ω hG => hcls i ω hG.1, fun i ω hG => hex i ω hG.1,
    fun i ω hG => F.ok.sub i ω (hs i ω hG.1), hp.sdiff hN, fun i ω hG y hy => ?_, hd⟩
  by_contra hc
  exact hG.2 ⟨y, hy, not_lt.1 hc⟩

/-- One more step, or one more member is through. -/
theorem Hist.ext_one {σ : Pre E a} {j p : ℕ} {tr : ℕ → Option Cls} {B : σ.Steps} {G : σ.Event}
    (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2)
    (h : Hist σ j p tr B G) (x : σ.I) :
    (∃ c T G', StepOK σ B G x c T G') ∨ (∃ ρ G', StopOK σ B G x ρ G') ∨ ∃ G', FinOK σ B G x G' := by
  have F := h.facts
  have hT0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), ∀ r ∈ (∅ : Set (E i).R),
      (σ.W i).Pr {ω | σ.wr B x i ω = some r} < ε :=
    fun ε _ => Eventually.of_forall fun i r hr => absurd hr (Set.notMem_empty r)
  rcases F.ok.pos.or (G1 := fun i ω => G i ω ∧ ∃ b, σ.act B x i ω = .ret b)
      (G2 := fun i ω => G i ω ∧ ∃ r, (σ.act B x i ω).reg = some r)
      (fun i ω hG => by
        cases e : σ.act B x i ω with
        | ret b => exact Or.inl ⟨hG, b, rfl⟩
        | read r => exact Or.inr ⟨hG, r, rfl⟩
        | write r v => exact Or.inr ⟨hG, r, rfl⟩) with h1 | h1
  · exact Or.inr (Or.inr ⟨_, fun i ω hG => hG.1, h1, fun i ω hG => hG.2⟩)
  rcases h1.or (G1 := fun i ω => G i ω ∧ ∃ r, (σ.act B x i ω).reg = some r ∧ r ∈ σ.S i)
      (G2 := fun i ω => G i ω ∧ ∃ r, (σ.act B x i ω).reg = some r ∧ r ∉ σ.S i)
      (fun i ω hG => by
        obtain ⟨hG, r, hr⟩ := hG
        by_cases h : r ∈ σ.S i
        · exact Or.inl ⟨hG, r, hr, h⟩
        · exact Or.inr ⟨hG, r, hr, h⟩) with h2 | h2
  · left
    obtain ⟨G', hG'⟩ := h.mkStep hV (c := .inn) (T := fun i => ∅) h2 (fun i ω hG => hG.1) hT0
      (fun i ω hG => by obtain ⟨-, r, h1, h2⟩ := hG; exact ⟨r, h1, Or.inl ⟨rfl, h2⟩⟩)
      (fun i ω hG => by
        obtain ⟨hG, r, h1, h2⟩ := hG
        rw [σ.ex_iff]
        cases e : σ.act B x i ω with
        | ret b => rw [e] at h1; cases h1
        | read r' => rw [e] at h1; cases h1; exact fun hr => F.known i ω hG _ hr
        | write r' v => rw [e] at h1; cases h1; exact Or.inl h2)
    exact ⟨_, _, G', hG'⟩
  rcases h2.or (G1 := fun i ω => G i ω ∧ ∃ r, σ.act B x i ω = .read r ∧ r ∉ σ.S i)
      (G2 := fun i ω => G i ω ∧ σ.wr B x i ω ≠ none)
      (fun i ω hG => by
        obtain ⟨hG, r, hr, hS⟩ := hG
        cases e : σ.act B x i ω with
        | ret b => rw [e] at hr; cases hr
        | read r' => rw [e] at hr; cases hr; exact Or.inl ⟨hG, _, rfl, hS⟩
        | write r' v =>
          rw [e] at hr; cases hr
          refine Or.inr ⟨hG, ?_⟩
          rw [(σ.wr_eq B x i ω _).2 ⟨v, e, hS⟩]; simp) with h3 | h3
  · left
    obtain ⟨G', hG'⟩ := h.mkStep hV (c := .out) (T := fun i => ∅) h3 (fun i ω hG => hG.1) hT0
      (fun i ω hG => by
        obtain ⟨-, r, h1, h2⟩ := hG; exact ⟨r, by rw [h1]; rfl, Or.inr ⟨rfl, h2⟩⟩)
      (fun i ω hG => by
        obtain ⟨hG, r, h1, h2⟩ := hG
        rw [σ.ex_iff]
        rw [h1]
        exact fun hr => absurd hr h2)
    exact ⟨_, _, G', hG'⟩
  rcases heavy_or_light h3 (σ.wr B x) (fun i ω hG => hG.2) with ⟨ρ, h4⟩ | ⟨T, h4, hT⟩
  · refine Or.inr (Or.inl ⟨ρ, _, fun i ω hG => hG.1.1, h4, fun i ω hG => ?_⟩)
    obtain ⟨⟨hG, hne⟩, e⟩ := hG
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨v, h5, h6⟩ := (σ.wr_eq B x i ω r).1 hr
    exact ⟨r, v, e.symm.trans hr, h5, h6⟩
  · left
    obtain ⟨G', hG'⟩ := h.mkStep hV (c := .out) (T := T) h4 (fun i ω hG => hG.1.1) hT
      (fun i ω hG => by
        obtain ⟨⟨hG, hne⟩, -⟩ := hG
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨v, h5, h6⟩ := (σ.wr_eq B x i ω r).1 hr
        exact ⟨r, by rw [h5]; rfl, Or.inr ⟨rfl, h6⟩⟩)
      (fun i ω hG => by
        obtain ⟨⟨hG, hne⟩, hT⟩ := hG
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨v, h5, h6⟩ := (σ.wr_eq B x i ω r).1 hr
        rw [σ.ex_iff]
        rw [h5]
        exact Or.inr (hT r hr))
    exact ⟨_, _, G', hG'⟩

/-- The history goes on until all members are through; what has happened stays. -/
theorem Hist.complete {σ : Pre E a} (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2) :
    ∀ (n j p : ℕ) (tr : ℕ → Option Cls) (B : σ.Steps) (G : σ.Event), Hist σ j p tr B G →
      (a + 1) * σ.M.length ≤ (a + 1) * j + p + n →
      ∃ tr' B' G', Hist σ σ.M.length 0 tr' B' G' ∧ ∀ q < (a + 1) * j + p, tr' q = tr q := by
  intro n
  induction n with
  | zero =>
    intro j p tr B G h hn
    have F := h.facts
    rcases F.jle.lt_or_eq with hj | hj
    · exfalso
      have h1 := F.p_lt (List.getElem?_eq_getElem hj)
      have h2 : (a + 1) * (j + 1) ≤ (a + 1) * σ.M.length := Nat.mul_le_mul_left _ hj
      have h3 : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
      omega
    · obtain rfl := F.p0 hj
      subst hj
      exact ⟨tr, B, G, h, fun _ _ => rfl⟩
  | succ n ih =>
    intro j p tr B G h hn
    have F := h.facts
    rcases F.jle.lt_or_eq with hj | hj
    · have hx := List.getElem?_eq_getElem hj
      have h1 := F.p_lt hx
      have h3 : (a + 1) * (j + 1) = (a + 1) * j + (a + 1) := by ring
      rcases h.ext_one hV (σ.M[j]) with ⟨c, T, G', h'⟩ | ⟨ρ, G', h'⟩ | ⟨G', h'⟩
      · obtain ⟨tr', B', G'', h1, h2⟩ := ih _ _ _ _ _ (Hist.step h hx h') (by omega)
        exact ⟨tr', B', G'', h1, fun q hq => by
          rw [h2 q (by omega), Function.update_of_ne (by omega)]⟩
      · obtain ⟨tr', B', G'', h1, h2⟩ := ih _ _ _ _ _ (Hist.stop h hx h') (by omega)
        exact ⟨tr', B', G'', h1, fun q hq => by
          rw [h2 q (by omega), Function.update_of_ne (by omega)]⟩
      · obtain ⟨tr', B', G'', h1, h2⟩ := ih _ _ _ _ _ (Hist.fin h hx h') (by omega)
        exact ⟨tr', B', G'', h1, fun q hq => by
          rw [h2 q (by omega), Function.update_of_ne (by omega)]⟩
    · obtain rfl := F.p0 hj
      subst hj
      exact ⟨tr, B, G, h, fun _ _ => rfl⟩

end LeaderElection
