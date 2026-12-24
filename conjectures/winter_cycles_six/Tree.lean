import conjectures.winter_cycles_six.Check

/-!
# Case trees read from a stream of numbers, and their soundness

The checker is written so that Lean's kernel takes few steps: numbers are combined with
`Nat.add`, `Nat.mul`, ... (which the kernel computes directly), vectors are packed into single
numbers, and each configuration's packed vectors are computed once, in its table.
-/

namespace WinterSix

theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-- Lower bound of chord `e` in parity class `p`: 1 if odd, 2 if even. -/
def lbOf (p : List ℕ) (e : ℕ) : ℕ := if p.getD e 0 = 1 then 1 else 2

/-- `x` has the parities `p`. -/
def hasPar (s : ℕ) (p : List ℕ) (x : ℕ → ℕ) : Prop := ∀ e < 2 * s, x e % 2 = p.getD e 0

theorem lbOf_le {s : ℕ} {p : List ℕ} {x : ℕ → ℕ} (hx : ∀ e < 2 * s, 1 ≤ x e)
    (hp : hasPar s p x) (e : ℕ) (he : e < 2 * s) : lbOf p e ≤ x e := by
  unfold lbOf
  have := hx e he; have := hp e he
  split_ifs <;> omega

theorem lbOf_lt (p : List ℕ) (e : ℕ) : lbOf p e < Bw := by
  unfold lbOf Bw; split_ifs <;> omega

/-! ## Configurations with their packed vectors, in a table -/

/-- A configuration, its chords (for parities), its packed chord vectors and their lengths. -/
structure CfgP where
  c : Cfg
  ch : List ℕ
  v1 : ℕ
  v2 : ℕ
  vS : ℕ
  vF : ℕ
  l1 : ℕ
  l2 : ℕ
  lS : ℕ
  lF : ℕ

/-- Pack a configuration. -/
def CfgP.ofCfg (c : Cfg) : CfgP :=
  ⟨c, c.z1.map (· / 2) ++ c.z2.map (· / 2), pkL (c.z1.map (· / 2)), pkL (c.z2.map (· / 2)),
    pkL (c.S.map (· / 2)), pkL (c.F.map (· / 2)), c.z1.length, c.z2.length, c.S.length,
    c.F.length⟩

/-- A table of configurations as a Braun tree: index 0 at the root, odd indices on the left,
even ones on the right, so that a lookup takes a few steps. -/
inductive CTree where
  | nil : CTree
  | node : CfgP → CTree → CTree → CTree

/-- Look up configuration `i`. -/
def CTree.get : CTree → ℕ → Option CfgP
  | .nil, _ => none
  | .node c l r, i =>
      if Nat.beq i 0 then some c
      else if Nat.beq (Nat.mod i 2) 1 then l.get (Nat.div i 2) else r.get (Nat.sub (Nat.div i 2) 1)

/-- Test every configuration of the table. -/
def CTree.all (f : CfgP → Bool) : CTree → Bool
  | .nil => true
  | .node c l r => f c && l.all f && r.all f

/-- Every stored configuration carries its own packed vectors. -/
def CTree.WF : CTree → Prop
  | .nil => True
  | .node cp l r => cp = CfgP.ofCfg cp.c ∧ l.WF ∧ r.WF

theorem CTree.get_spec {f : CfgP → Bool} : ∀ (t : CTree) (i : ℕ) (cp : CfgP), t.WF →
    t.all f = true → t.get i = some cp → f cp = true ∧ cp = CfgP.ofCfg cp.c
  | .nil, _, _, _, _, h => by simp [CTree.get] at h
  | .node c' l r, i, cp, hw, ha, h => by
      simp only [CTree.all, Bool.and_eq_true] at ha
      simp only [CTree.WF] at hw
      simp only [CTree.get] at h
      split_ifs at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨ha.1.1, hw.1⟩
      · exact CTree.get_spec l _ cp hw.2.1 ha.1.2 h
      · exact CTree.get_spec r _ cp hw.2.2 ha.2 h

/-- Read one configuration: `len z1, z1, len z2, z2, a, f`. -/
def readCfg : List ℕ → Option (Cfg × List ℕ)
  | [] => none
  | l1 :: rest =>
      match rest.drop l1 with
      | [] => none
      | l2 :: r2 =>
          match r2.drop l2 with
          | a :: f :: r3 => some (⟨rest.take l1, r2.take l2, a, f⟩, r3)
          | _ => none

/-- Read a table written in preorder: `0` for an empty tree, `1` and a configuration and two
subtrees for a node. -/
def readTree : ℕ → List ℕ → Option (CTree × List ℕ)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, 0 :: rest => some (.nil, rest)
  | n + 1, (_ + 1) :: rest =>
      match readCfg rest with
      | none => none
      | some (c, r1) =>
          match readTree n r1 with
          | none => none
          | some (l, r2) =>
              match readTree n r2 with
              | none => none
              | some (r, r3) => some (.node (CfgP.ofCfg c) l r, r3)

theorem readTree_wf : ∀ (n : ℕ) (st : List ℕ) (t : CTree) (r : List ℕ),
    readTree n st = some (t, r) → t.WF
  | 0, _, _, _, h => by simp [readTree] at h
  | _ + 1, [], _, _, h => by simp [readTree] at h
  | _ + 1, 0 :: _, t, _, h => by
      simp only [readTree, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; trivial
  | n + 1, (_ + 1) :: rest, t, r, h => by
      simp only [readTree] at h
      split at h
      · simp at h
      split at h
      · simp at h
      rename_i l r2 hl
      split at h
      · simp at h
      rename_i rr r3 hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨rfl, readTree_wf n _ l r2 hl, readTree_wf n _ rr r3 hr⟩

/-- The table of a pattern (empty if the stream is broken). -/
def readTable (st : List ℕ) : CTree :=
  match readTree 64 st with
  | some (t, _) => t
  | none => .nil

theorem readTable_wf (st : List ℕ) : (readTable st).WF := by
  unfold readTable
  split
  · rename_i t r h; exact readTree_wf 64 st t r h
  · trivial

theorem pkL_append (l m : List ℕ) : pkL (l ++ m) = pkL l + pkL m := by simp [pkL]

/-! ## Rows with their packed vectors -/

/-- A row, with both sides packed, its constants and the total length of its two lists. -/
structure PRow where
  row : Row
  P : ℕ
  N : ℕ
  rp : ℕ
  rn : ℕ
  len : ℕ

/-- Pack a row. -/
def mkP (r : Row) : PRow := ⟨r, pkL r.pos, pkL r.neg, r.rp, r.rn, r.pos.length + r.neg.length⟩

/-- The four rows of a configuration, from its packed vectors. -/
def rowA (s : ℕ) (cp : CfgP) : PRow := ⟨opt s cp.c 0, cp.v1, cp.v2, 0, 2, Nat.add cp.l1 cp.l2⟩

def rowB (s RED : ℕ) (cp : CfgP) : PRow :=
  ⟨opt s cp.c 1, Nat.add cp.v1 cp.v2, Nat.mul 2 RED, 0, 2,
    Nat.add (Nat.add cp.l1 cp.l2) (Nat.mul 2 s)⟩

def rowC (s RED : ℕ) (cp : CfgP) : PRow :=
  ⟨opt s cp.c 2, Nat.mul 2 (Nat.add RED cp.vS), Nat.add cp.v1 cp.v2, 0, 0,
    Nat.add (Nat.mul 2 (Nat.add s cp.lS)) (Nat.add cp.l1 cp.l2)⟩

def rowD (s : ℕ) (cp : CfgP) : PRow :=
  ⟨opt s cp.c 3, Nat.add cp.v2 (Nat.mul 2 cp.vF), cp.v1, 0, 0,
    Nat.add (Nat.add cp.l2 (Nat.mul 2 cp.lF)) cp.l1⟩

theorem rows_eq (s : ℕ) (c : Cfg) :
    rowA s (CfgP.ofCfg c) = mkP (opt s c 0) ∧
    rowB s (pkL (List.range s)) (CfgP.ofCfg c) = mkP (opt s c 1) ∧
    rowC s (pkL (List.range s)) (CfgP.ofCfg c) = mkP (opt s c 2) ∧
    rowD s (CfgP.ofCfg c) = mkP (opt s c 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [rowA, rowB, rowC, rowD, mkP, opt, CfgP.ofCfg, pkL_append, List.length_append,
      List.length_map, List.length_range, Nat.add_eq, Nat.mul_eq, PRow.mk.injEq, true_and]
    all_goals (and_intros <;> first | trivial | ring)

/-- A packed row that holds at `x`. -/
def Good (s : ℕ) (x : ℕ → ℕ) (q : PRow) : Prop := ∃ r, q = mkP r ∧ r.holds x ∧ r.small s

/-! ## Leaves -/

/-- Running sums at a leaf. -/
structure Acc where
  L : ℕ
  R : ℕ
  lc : ℕ
  rc : ℕ
  bd : ℕ

/-- Add `y` times a row. -/
def Acc.step (a : Acc) (q : PRow) (y : ℕ) : Acc :=
  ⟨Nat.add a.L (Nat.mul y q.P), Nat.add a.R (Nat.mul y q.N), Nat.add a.lc (Nat.mul y q.rn),
    Nat.add a.rc (Nat.mul y q.rp), Nat.add a.bd (Nat.mul y q.len)⟩

/-- The running sums are those of two lists of chords that satisfy the summed inequality. -/
def AccOK (s : ℕ) (x : ℕ → ℕ) (a : Acc) : Prop :=
  ∃ Lb Rb : List ℕ, pkL Lb = a.L ∧ pkL Rb = a.R ∧ sumL x Lb + a.lc ≤ sumL x Rb + a.rc ∧
    (∀ e ∈ Lb, e < 2 * s) ∧ (∀ e ∈ Rb, e < 2 * s) ∧ Lb.length + Rb.length ≤ a.bd

/-- `y` copies of `l`, one after the other. -/
def rep (y : ℕ) (l : List ℕ) : List ℕ := (List.replicate y l).flatten

theorem sum_rep (f : ℕ → ℕ) (l : List ℕ) : ∀ y, ((rep y l).map f).sum = y * (l.map f).sum
  | 0 => by simp [rep]
  | y + 1 => by
      have := sum_rep f l y
      simp only [rep, List.replicate_succ, List.flatten_cons, List.map_append,
        List.sum_append] at this ⊢
      rw [this]; ring

theorem length_rep (l : List ℕ) : ∀ y, (rep y l).length = y * l.length
  | 0 => by simp [rep]
  | y + 1 => by
      have := length_rep l y
      simp only [rep, List.replicate_succ, List.flatten_cons, List.length_append] at this ⊢
      rw [this]; ring

theorem pkL_rep (y : ℕ) (l : List ℕ) : pkL (rep y l) = y * pkL l := sum_rep _ l y

theorem mem_rep {l : List ℕ} {y e : ℕ} (h : e ∈ rep y l) : e ∈ l := by
  simp only [rep, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨m, ⟨_, rfl⟩, hm⟩ := h
  exact hm

theorem accOK_step {s : ℕ} {x : ℕ → ℕ} {a : Acc} {q : PRow} (y : ℕ) (ha : AccOK s x a)
    (hq : Good s x q) : AccOK s x (a.step q y) := by
  obtain ⟨Lb, Rb, h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨r, rfl, hr, hs⟩ := hq
  refine ⟨Lb ++ rep y r.pos, Rb ++ rep y r.neg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pkL_append, h1]; simp only [Acc.step, mkP, pkL, sum_rep, Nat.add_eq, Nat.mul_eq]
  · rw [pkL_append, h2]; simp only [Acc.step, mkP, pkL, sum_rep, Nat.add_eq, Nat.mul_eq]
  · simp only [sumL, Acc.step, mkP, List.map_append, List.sum_append, sum_rep, Nat.add_eq,
      Nat.mul_eq] at h3 ⊢
    unfold Row.holds sumL at hr
    have := Nat.mul_le_mul_left y hr
    rw [Nat.mul_add, Nat.mul_add] at this
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h4 e he
    · exact hs e (List.mem_append_left _ (mem_rep he))
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h5 e he
    · exact hs e (List.mem_append_right _ (mem_rep he))
  · simp only [List.length_append, length_rep, Acc.step, mkP, Nat.add_eq, Nat.mul_eq]
    rw [Nat.mul_add]; omega

/-- Read `m` numbers `gap + 64 * y` and add up the rows they pick: each skips `gap` rows. -/
def walk : ℕ → List PRow → List ℕ → Acc → Option (Acc × List ℕ)
  | 0, _, st, a => some (a, st)
  | m + 1, rows, v :: st, a =>
      match rows.drop (Nat.mod v 64) with
      | q :: rest => walk m rest st (a.step q (Nat.div v 64))
      | [] => none
  | _ + 1, _, [], _ => none

theorem walk_ok {s : ℕ} {x : ℕ → ℕ} : ∀ (m : ℕ) (rows : List PRow) (st : List ℕ) (a a' : Acc)
    (st' : List ℕ), walk m rows st a = some (a', st') → (∀ q ∈ rows, Good s x q) →
    AccOK s x a → AccOK s x a'
  | 0, _, _, a, a', _, h, _, ha => by
      simp only [walk, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ha
  | m + 1, rows, v :: st, a, a', st', h, hr, ha => by
      simp only [walk] at h
      split at h
      · rename_i q rest hq
        have hmem : ∀ z ∈ q :: rest, z ∈ rows := fun z hz => by
          rw [← hq] at hz; exact List.mem_of_mem_drop hz
        exact walk_ok m rest st _ a' st' h
          (fun z hz => hr z (hmem z (List.mem_cons_of_mem q hz)))
          (accOK_step _ ha (hr q (hmem q List.mem_cons_self)))
      · simp at h
  | _ + 1, _, [], _, _, _, h, _, _ => by simp [walk] at h

/-- Read `k` numbers `e + 16 * u`: the bounds `x e ≥ lb e`, `u` times each. Adds up the packed
vector, the weighted bounds and the count. -/
def uwalk (s LB : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × List ℕ)
  | 0, st, U, W, su => some (U, W, su, st)
  | k + 1, v :: st, U, W, su =>
      if Nat.blt (Nat.mod v 16) (Nat.mul 2 s) then
        uwalk s LB k st (Nat.add U (Nat.mul (Nat.div v 16) (Nat.pow Bw (Nat.mod v 16))))
          (Nat.add W (Nat.mul (Nat.div v 16) (Nat.mod (Nat.div LB (Nat.pow Bw (Nat.mod v 16))) Bw)))
          (Nat.add su (Nat.div v 16))
      else none
  | _ + 1, [], _, _, _ => none

theorem uwalk_ok (s LB : ℕ) : ∀ (k : ℕ) (st : List ℕ) (U W su U' W' su' : ℕ) (st' : List ℕ),
    uwalk s LB k st U W su = some (U', W', su', st') →
    ∃ Ub : List ℕ, U' = U + pkL Ub ∧ W' = W + sumL (fun e => LB / Bw ^ e % Bw) Ub ∧
      su' = su + Ub.length ∧ ∀ e ∈ Ub, e < 2 * s
  | 0, _, U, W, su, U', W', su', _, h => by
      simp only [uwalk, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], by simp [pkL, h.1], by simp [sumL, h.2.1], by simp [h.2.2.1], by simp⟩
  | k + 1, v :: st, U, W, su, U', W', su', st', h => by
      simp only [uwalk] at h
      split_ifs at h with hv
      obtain ⟨Ub, h1, h2, h3, h4⟩ := uwalk_ok s LB k st _ _ _ U' W' su' st' h
      simp only [Nat.blt_eq, nmod, Nat.mul_eq] at hv
      refine ⟨rep (v / 16) [v % 16] ++ Ub, ?_, ?_, ?_, ?_⟩
      · rw [h1, pkL_append]; simp only [pkL, sum_rep, Nat.add_eq, Nat.mul_eq, ndiv, nmod, npow]
        simp; ring
      · rw [h2]; simp only [sumL, List.map_append, List.sum_append, sum_rep, Nat.add_eq,
          Nat.mul_eq, ndiv, nmod, npow]
        simp; ring
      · rw [h3]; simp only [List.length_append, length_rep, Nat.add_eq, ndiv]; simp; ring
      · intro e he
        rcases List.mem_append.mp he with he | he
        · have := mem_rep he; simp at this; omega
        · exact h4 e he
  | _ + 1, [], _, _, _, _, _, _, _, h => by simp [uwalk] at h

/-- A leaf: `m`, the row picks, `k`, the bound picks, then the multipliers `zp`, `zn` of
`red = blue`. The two packed sides must be equal and the constants must clash. -/
def leafOK (s LB RED BLUE : ℕ) (rows : List PRow) : List ℕ → Option (List ℕ)
  | m :: st =>
    match walk m rows st ⟨0, 0, 0, 0, 0⟩ with
    | some (a, k :: st2) =>
      match uwalk s LB k st2 0 0 0 with
      | some (U, W, su, zp :: zn :: st3) =>
        if Nat.blt (Nat.add (Nat.add a.bd su) (Nat.mul (Nat.mul 2 (Nat.add zp zn)) s)) Bw &&
           Nat.beq (Nat.add (Nat.add a.L (Nat.mul zp RED)) (Nat.mul zn BLUE))
             (Nat.add (Nat.add (Nat.add a.R (Nat.mul zp BLUE)) (Nat.mul zn RED)) U) &&
           Nat.blt a.rc (Nat.add W a.lc)
        then some st3 else none
      | _ => none
    | _ => none
  | [] => none

theorem leafOK_false {s : ℕ} {p : List ℕ} {rows : List PRow} {st st' : List ℕ}
    (h : leafOK s (pkF (lbOf p) (2 * s)) (pkL (List.range s))
      (pkL ((List.range s).map (s + ·))) rows st = some st') (x : ℕ → ℕ)
    (hsum : sumL x (List.range s) = sumL x ((List.range s).map (s + ·)))
    (hlb : ∀ e < 2 * s, lbOf p e ≤ x e) (hr : ∀ q ∈ rows, Good s x q) : False := by
  unfold leafOK at h
  split at h
  · rename_i m st1
    split at h
    · rename_i a k st2 hw
      split at h
      · rename_i U W su zp zn st3 hu
        split_ifs at h with hc
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hc
        obtain ⟨⟨hb, heq⟩, hv⟩ := hc
        have h0 : AccOK s x ⟨0, 0, 0, 0, 0⟩ := ⟨[], [], by simp [pkL], by simp [pkL],
          by simp [sumL], by simp, by simp, by simp⟩
        obtain ⟨Lb, Rb, h1, h2, h3, h4, h5, h6⟩ := walk_ok m rows st1 _ _ _ hw hr h0
        obtain ⟨Ub, u1, u2, u3, u4⟩ := uwalk_ok s _ k st2 0 0 0 U W su _ hu
        simp only [zero_add] at u1 u2 u3
        set red := List.range s
        set blue := (List.range s).map (s + ·)
        have hred : ∀ e ∈ red, e < 2 * s := fun e he => by
          have := List.mem_range.mp he; omega
        have hblue : ∀ e ∈ blue, e < 2 * s := fun e he => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
          have := List.mem_range.mp hj; omega
        have lred : red.length = s := by simp [red]
        have lblue : blue.length = s := by simp [blue]
        have lbF : ∀ e < 2 * s, pkF (lbOf p) (2 * s) / Bw ^ e % Bw = lbOf p e := fun e he =>
          pkF_digit _ _ _ he (fun e _ => lbOf_lt p e)
        have hW : W ≤ sumL x Ub := by
          rw [u2, sumL, sumL, sum_count _ (2 * s) Ub u4, sum_count _ (2 * s) Ub u4]
          refine Finset.sum_le_sum (fun e he => ?_)
          have he' := Finset.mem_range.mp he
          rw [lbF e he']
          exact Nat.mul_le_mul_left _ (hlb e he')
        have key := sumL_eq_of_pkL_eq (2 * s) x (Lb ++ rep zp red ++ rep zn blue)
          (Rb ++ rep zp blue ++ rep zn red ++ Ub) ?_ ?_ ?_ ?_ ?_
        · simp only [sumL, List.map_append, List.sum_append, sum_rep] at key h3 hsum hW
          rw [hsum] at key
          omega
        · intro e he
          simp only [List.mem_append] at he
          rcases he with (he | he) | he
          · exact h4 e he
          · exact hred e (mem_rep he)
          · exact hblue e (mem_rep he)
        · intro e he
          simp only [List.mem_append] at he
          rcases he with ((he | he) | he) | he
          · exact h5 e he
          · exact hblue e (mem_rep he)
          · exact hred e (mem_rep he)
          · exact u4 e he
        · simp only [List.length_append, length_rep, lred, lblue]; nlinarith
        · simp only [List.length_append, length_rep, lred, lblue]; nlinarith
        · rw [u1] at heq
          simp only [pkL_append, h1, h2, pkL_rep]
          omega
      · simp at h
    · simp at h
  · simp at h

/-! ## Nodes -/

/-- Sum of the digits of `PD` at the places listed in `l`. -/
def sumDig (PD : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: l => Nat.add (Nat.mod (Nat.div PD (Nat.pow Bw e)) Bw) (sumDig PD l)

/-- The two cycles have lengths of the same parity, `PD` holding the parities of the chords. -/
def usable (PD : ℕ) (cp : CfgP) : Bool := Nat.beq (Nat.mod (sumDig PD cp.ch) 2) 0

theorem sumDig_mod {s : ℕ} {p : List ℕ} {x : ℕ → ℕ} (hp : hasPar s p x) :
    ∀ l : List ℕ, (∀ e ∈ l, e < 2 * s) →
      sumDig (pkF (fun e => p.getD e 0) (2 * s)) l % 2 = sumL x l % 2
  | [], _ => by simp [sumDig, sumL]
  | e :: l, h => by
      have ih := sumDig_mod hp l (fun e' he' => h e' (List.mem_cons_of_mem e he'))
      have he := h e List.mem_cons_self
      have hd : pkF (fun e => p.getD e 0) (2 * s) / Bw ^ e % Bw = p.getD e 0 :=
        pkF_digit _ _ _ he (fun e' he' => by
          have := hp e' he'; have : x e' % 2 < 2 := Nat.mod_lt _ (by norm_num)
          unfold Bw; omega)
      have := hp e he
      simp only [sumDig, sumL, List.map_cons, List.sum_cons, Nat.add_eq, nmod, ndiv, npow, hd]
        at ih ⊢
      omega

/-- The case tree: `0` and a leaf, or `i + 1` for a node with configuration `i`, followed by
its four subtrees. Returns the rest of the stream. -/
def checkTree (s PD LB RED BLUE : ℕ) (cfgs : CTree) : ℕ → List PRow → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, rows, 0 :: rest => leafOK s LB RED BLUE rows rest
  | n + 1, rows, (i + 1) :: rest =>
      match cfgs.get i with
      | none => none
      | some cp =>
        if usable PD cp then
          (checkTree s PD LB RED BLUE cfgs n (rowA s cp :: rows) rest).bind fun r1 =>
          (checkTree s PD LB RED BLUE cfgs n (rowB s RED cp :: rows) r1).bind fun r2 =>
          (checkTree s PD LB RED BLUE cfgs n (rowC s RED cp :: rows) r2).bind fun r3 =>
          checkTree s PD LB RED BLUE cfgs n (rowD s cp :: rows) r3
        else none

theorem checkTree_sound (s : ℕ) (π : List ℕ) (p : List ℕ) (cfgs : CTree) (hwf : cfgs.WF)
    (hcf : cfgs.all (fun cp => valid s π cp.c) = true) (x : ℕ → ℕ)
    (hx1 : ∀ e < 2 * s, 1 ≤ x e)
    (hsum : sumL x (List.range s) = sumL x ((List.range s).map (s + ·)))
    (hp : hasPar s p x) :
    ∀ (n : ℕ) (rows : List PRow) (st r : List ℕ),
      checkTree s (pkF (fun e => p.getD e 0) (2 * s)) (pkF (lbOf p) (2 * s))
        (pkL (List.range s)) (pkL ((List.range s).map (s + ·))) cfgs n rows st = some r →
      (∀ q ∈ rows, Good s x q) → ∃ c, valid s π c = true ∧ works s x c := by
  intro n
  induction n with
  | zero => intro rows st r h; simp [checkTree] at h
  | succ n ih =>
    intro rows st r h hr
    match st, h with
    | 0 :: rest, h =>
      simp only [checkTree] at h
      exact (leafOK_false h x hsum (fun e he => lbOf_le hx1 hp e he) hr).elim
    | (i + 1) :: rest, h =>
      simp only [checkTree] at h
      split at h
      · simp at h
      rename_i cp hget
      split_ifs at h with hus
      obtain ⟨hv, hcp⟩ := CTree.get_spec cfgs i cp hwf hcf hget
      set c := cp.c
      by_cases hw : works s x c
      · exact ⟨c, hv, hw⟩
      obtain ⟨h1, h2⟩ := valid_lt hv
      have hpar : (len x c.z1 + len x c.z2) % 2 = 0 := by
        have hch : ∀ e ∈ cp.ch, e < 2 * s := by
          rw [hcp]
          intro e he
          simp only [CfgP.ofCfg, List.mem_append, List.mem_map] at he
          rcases he with ⟨δ, hδ, rfl⟩ | ⟨δ, hδ, rfl⟩
          · exact h1 δ hδ
          · exact h2 δ hδ
        have := sumDig_mod hp cp.ch hch
        simp only [usable, Nat.beq_eq, nmod] at hus
        rw [hus] at this
        have e3 : sumL x cp.ch = len x c.z1 + len x c.z2 := by
          rw [hcp]; simp only [CfgP.ofCfg, len, sumL_append]
        omega
      obtain ⟨t, ht, hot⟩ := fail_opt s c x hpar hw
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨r1, h1', r2, h2', r3, h3', h4'⟩ := h
      have hgood : ∀ q : PRow, q = mkP (opt s c t) → ∀ (st' r' : List ℕ),
          checkTree s (pkF (fun e => p.getD e 0) (2 * s)) (pkF (lbOf p) (2 * s))
            (pkL (List.range s)) (pkL ((List.range s).map (s + ·))) cfgs n (q :: rows) st' =
            some r' → ∃ c, valid s π c = true ∧ works s x c :=
        fun q hq st' r' hh => ih _ _ _ hh (fun q' hq' => by
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact ⟨_, hq, hot, opt_small hv t⟩
          · exact hr q' hq')
      obtain ⟨eA, eB, eC, eD⟩ := rows_eq s c
      rw [← hcp] at eA eB eC eD
      interval_cases t
      · exact hgood _ eA _ _ h1'
      · exact hgood _ eB _ _ h2'
      · exact hgood _ eC _ _ h3'
      · exact hgood _ eD _ _ h4'
    | [], h => simp [checkTree] at h

/-! ## One parity class -/

/-- Same ends, as a test. -/
def parB (s : ℕ) (π : List ℕ) (e g : ℕ) : Bool :=
  (Nat.beq (ends s π e).1 (ends s π g).1 && Nat.beq (ends s π e).2 (ends s π g).2) ||
  (Nat.beq (ends s π e).1 (ends s π g).2 && Nat.beq (ends s π e).2 (ends s π g).1)

/-- `x e + x g ≥ 3` for every red `e` and blue `g` with the same ends. -/
def baseRows (s : ℕ) (π : List ℕ) : List Row :=
  (List.range s).flatMap fun e => (List.range s).filterMap fun j =>
    if parB s π e (s + j) then some ⟨[], [e, s + j], 0, 3⟩ else none

theorem baseRows_ok (s : ℕ) (π : List ℕ) (x : ℕ → ℕ) (hx : admissible s π x) :
    ∀ r ∈ baseRows s π, r.holds x ∧ r.small s := by
  intro r hr
  simp only [baseRows, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hr
  obtain ⟨e, he, j, hj, hr⟩ := hr
  split_ifs at hr with hp
  simp only [Option.some.injEq] at hr
  subst hr
  have hpar : parallel s π e (s + j) := by
    simp only [parB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
    unfold parallel
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  have h3 := hx.2.2 e he j hj hpar
  refine ⟨?_, ?_⟩
  · simp only [Row.holds, sumL, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
    omega
  · intro i hi
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega

/-- Check the case tree of one parity class, given the configurations of the pattern. -/
def classOK (s : ℕ) (π : List ℕ) (cfgs : CTree) (p : List ℕ) (st : List ℕ) : Bool :=
  (checkTree s (pkF (fun e => p.getD e 0) (2 * s)) (pkF (lbOf p) (2 * s)) (pkL (List.range s))
    (pkL ((List.range s).map (s + ·))) cfgs 1024 ((baseRows s π).map mkP) st).isSome

theorem classOK_sound {s : ℕ} {π : List ℕ} {cfgs : CTree} {p st : List ℕ} (hwf : cfgs.WF)
    (hcf : cfgs.all (fun cp => valid s π cp.c) = true) (h : classOK s π cfgs p st = true)
    (x : ℕ → ℕ) (hx : admissible s π x) (hp : hasPar s p x) :
    ∃ c, valid s π c = true ∧ works s x c := by
  simp only [classOK, Option.isSome_iff_exists] at h
  obtain ⟨r, hr⟩ := h
  refine checkTree_sound s π p cfgs hwf hcf x hx.1 hx.2.1 hp _ _ _ _ hr ?_
  intro q hq
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hq
  exact ⟨row, rfl, (baseRows_ok s π x hx row hrow).1, (baseRows_ok s π x hx row hrow).2⟩

/-- Check a pattern: its table, then each parity class with its stream. -/
def patOK (s : ℕ) (π : List ℕ) (tbl : List ℕ) (cls : List (List ℕ × List ℕ)) : Bool :=
  (readTable tbl).all (fun cp => valid s π cp.c) &&
    cls.all (fun q => classOK s π (readTable tbl) q.1 q.2)

theorem patOK_sound {s : ℕ} {π tbl : List ℕ} {cls : List (List ℕ × List ℕ)}
    (h : patOK s π tbl cls = true) (p : List ℕ) (hp : p ∈ cls.map Prod.fst) (x : ℕ → ℕ)
    (hx : admissible s π x) (hpx : hasPar s p x) : ∃ c, valid s π c = true ∧ works s x c := by
  simp only [patOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact classOK_sound (readTable_wf tbl) h.1 (h.2 q hq) x hx hpx

end WinterSix
