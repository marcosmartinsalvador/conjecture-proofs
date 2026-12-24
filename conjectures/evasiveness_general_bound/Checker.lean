import conjectures.evasiveness_general_bound.Finite

/-!
# A checker for certificates that no `F` satisfies `Hyps F`, and its soundness

The checker keeps a table of derived values `F k` (a binary trie on the 20 bits of `k`) and runs
steps: fixings, implications (a superset, or a relabelling, each followed by a permutation of the
groups), consequences of tests, and probes (assume a value, derive a contradiction, keep the other).
-/

namespace Evasive.Fin20

/-! ## Tries -/

/-- A binary trie keyed by the low bits of a number. -/
inductive Trie : Type
  | empty : Trie
  | leaf : Bool → Trie
  | node : Trie → Trie → Trie

/-- The two children (empty for a leaf or the empty trie). -/
def Trie.children : Trie → Trie × Trie
  | .node l r => (l, r)
  | _ => (.empty, .empty)

/-- The value at a leaf. -/
def Trie.leafVal : Trie → Option Bool
  | .leaf b => some b
  | _ => none

/-- Look up the key `k`, using `n` bits. -/
def Trie.get : Trie → ℕ → ℕ → Option Bool
  | t, 0, _ => t.leafVal
  | t, n + 1, k => if k % 2 = 0 then t.children.1.get n (k / 2) else t.children.2.get n (k / 2)

/-- Store the value `b` at key `k`, using `n` bits. -/
def Trie.set : Trie → ℕ → ℕ → Bool → Trie
  | _, 0, _, b => .leaf b
  | t, n + 1, k, b =>
    if k % 2 = 0 then .node (t.children.1.set n (k / 2) b) t.children.2
    else .node t.children.1 (t.children.2.set n (k / 2) b)

theorem Trie.get_empty : ∀ (n k : ℕ), Trie.empty.get n k = none
  | 0, _ => rfl
  | n + 1, k => by
    simp only [Trie.get, Trie.children]
    split_ifs <;> exact Trie.get_empty n _

theorem Trie.get_set : ∀ (n : ℕ) (t : Trie) (k k' : ℕ) (b : Bool), k < 2 ^ n → k' < 2 ^ n →
    (t.set n k b).get n k' = if k = k' then some b else t.get n k'
  | 0, t, k, k', b, hk, hk' => by
    have h1 : k = 0 := by simpa using hk
    have h2 : k' = 0 := by simpa using hk'
    subst h1; subst h2
    simp [Trie.set, Trie.get, Trie.leafVal]
  | n + 1, t, k, k', b, hk, hk' => by
    have h1 : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have h2 : k' / 2 < 2 ^ n := by rw [pow_succ] at hk'; omega
    have ih := fun t => Trie.get_set n t (k / 2) (k' / 2) b h1 h2
    have key : k = k' ↔ (k % 2 = k' % 2 ∧ k / 2 = k' / 2) := by omega
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one k' with h' | h' <;>
      simp [Trie.set, Trie.get, Trie.children, h, h', ih, key]

/-- Look up a key of a world state. -/
def look (t : Trie) (k : ℕ) : Option Bool := if k < 2 ^ 20 then t.get 20 k else none

/-- The trie agrees with `F` on every stored key. -/
def Agrees (F : ℕ → Bool) (t : Trie) : Prop :=
  ∀ k b, look t k = some b → F k = b

theorem agrees_empty (F : ℕ → Bool) : Agrees F .empty := by
  intro k b h
  simp [look, Trie.get_empty] at h

theorem agrees_set {F : ℕ → Bool} {t : Trie} (h : Agrees F t) {k : ℕ} (hk : k < 2 ^ 20)
    {b : Bool} (hb : F k = b) : Agrees F (t.set 20 k b) := by
  intro k' b' h'
  unfold look at h'
  split_ifs at h' with hk'
  rw [Trie.get_set 20 t k k' b hk hk'] at h'
  split_ifs at h' with he
  · subst he; cases h'; exact hb
  · exact h k' b' (by rw [look, if_pos hk']; exact h')

/-! ## Steps -/

/-- The group permutation with index `s`. -/
def symAt (s : ℕ) : List ℕ := syms.getD s []

theorem symAt_mem {s : ℕ} (hs : s < 24) : symAt s ∈ syms := by
  unfold symAt
  rw [List.getD_eq_getElem _ _ (by simpa [syms] using hs)]
  exact List.getElem_mem _

/-- How an implication `F a → F b` is obtained: `mono S₂ g` (`a ⊆ S₂`, `b = g S₂`) or
`rel g₁ m g₂` (`b = g₂ (rel m (g₁ a))`). Permutations are indices into `syms`. -/
inductive Lab : Type
  | mono : ℕ → ℕ → Lab
  | relab : ℕ → ℕ → ℕ → Lab

/-- The target `b` of the implication from `a`, if the label is well formed. -/
def Lab.target (a : ℕ) : Lab → Option ℕ
  | .mono S₂ g =>
      if a &&& S₂ = a ∧ S₂ < 2 ^ 20 ∧ g < 24 then some (act (symAt g) S₂) else none
  | .relab g₁ m g₂ =>
      if a < 2 ^ 20 ∧ g₁ < 24 ∧ m < 4 ∧ g₂ < 24 then
        some (act (symAt g₂) (Fin20.rel m (act (symAt g₁) a))) else none

/-- A step of a certificate. -/
inductive Step : Type
  | fix : ℕ → Step
  | fwd : ℕ → Lab → Step
  | bwd : ℕ → Lab → Step
  | test : ℕ → ℕ → Bool → Step
  | off : ℕ → ℕ → Bool → Step
  | testc : ℕ → ℕ → Step
  | probe : ℕ → Bool → List Step → Step

/-- A test in compact form: if `F kA = false` and `F kB = true` then `∑ c · [F k] = tot`. -/
structure CTest where
  kA : ℕ
  kB : ℕ
  tot : ℤ
  terms : List (ℕ × ℤ)

/-- The value of a term. -/
def tval (F : ℕ → Bool) (e : ℕ × ℤ) : ℤ := if F e.1 then e.2 else 0

/-- The meaning of a compact test. -/
def CompactHolds (F : ℕ → Bool) (c : CTest) : Prop :=
  F c.kA = false → F c.kB = true → (c.terms.map (tval F)).sum = c.tot

/-- The value of key `k` as far as known, with the test active (`kA` false, `kB` true). -/
def known (t : Trie) (kA kB k : ℕ) : Option Bool :=
  if k = kA then some false else if k = kB then some true else look t k

/-- The result of scanning the terms of a test, setting aside one key `x`. -/
structure Scan where
  s : ℤ
  lo : ℤ
  hi : ℤ
  cx : ℤ

/-- One term of the scan. -/
def scanStep (t : Trie) (kA kB x : ℕ) (e : ℕ × ℤ) (r : Scan) : Scan :=
  if e.1 = x then ⟨r.s, r.lo, r.hi, r.cx + e.2⟩
  else match known t kA kB e.1 with
    | some b => ⟨r.s + (if b then e.2 else 0), r.lo, r.hi, r.cx⟩
    | none => ⟨r.s, r.lo + min e.2 0, r.hi + max e.2 0, r.cx⟩

/-- Scan the terms, setting aside key `x`: the sum of the known terms, the least and the largest
possible sum of the unknown ones, and the total coefficient of `x`. -/
def scan (t : Trie) (kA kB x : ℕ) : List (ℕ × ℤ) → Scan
  | [] => ⟨0, 0, 0, 0⟩
  | e :: es => scanStep t kA kB x e (scan t kA kB x es)

/-- With the test active, `F x = v` is impossible. -/
def infeasible (t : Trie) (c : CTest) (x : ℕ) (v : Bool) : Bool :=
  let r := scan t c.kA c.kB x c.terms
  let need := c.tot - r.s - (if v then r.cx else 0)
  !(decide (r.lo ≤ need) && decide (need ≤ r.hi))

/-- The result of running steps. -/
inductive Res : Type
  | ok : Trie → Res
  | contra : Res
  | fail : Res

/-- Is the result a contradiction? -/
def Res.isContra : Res → Bool
  | .contra => true
  | _ => false

/-- Add the fact `F k = v`. -/
def addFact (t : Trie) (k : ℕ) (v : Bool) : Res :=
  if k < 2 ^ 20 then
    match t.get 20 k with
    | some b => if b = v then .ok t else .contra
    | none => .ok (t.set 20 k v)
  else .fail

/-- The `i`-th entry of a list. -/
def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nth l i

theorem nth_mem {α : Type} : ∀ {l : List α} {i : ℕ} {a : α}, nth l i = some a → a ∈ l
  | [], _, _, h => by simp [nth] at h
  | b :: l, 0, a, h => by simp only [nth, Option.some.injEq] at h; simp [h]
  | b :: l, i + 1, a, h => List.mem_cons_of_mem _ (nth_mem (l := l) (i := i) h)

/-- One step other than a probe. -/
def step (cts : List CTest) (t : Trie) : Step → Res
  | .fix r =>
      if r < 2 ^ 20 then
        (if dom r then addFact t r true else if iso r then addFact t r false else .fail)
      else .fail
  | .fwd a l =>
      match l.target a with
      | some b => if look t a = some true then addFact t b true else .fail
      | none => .fail
  | .bwd a l =>
      match l.target a with
      | some b => if look t b = some false then addFact t a false else .fail
      | none => .fail
  | .test i x v =>
      match nth cts i with
      | some c =>
          if look t c.kA = some false ∧ look t c.kB = some true ∧ infeasible t c x (!v) = true
          then addFact t x v else .fail
      | none => .fail
  | .off i x v =>
      match nth cts i with
      | some c =>
          if (x = c.kA ∧ v = true ∧ look t c.kB = some true ∧ infeasible t c x false = true) ∨
             (x = c.kB ∧ v = false ∧ look t c.kA = some false ∧ infeasible t c x true = true)
          then addFact t x v else .fail
      | none => .fail
  | .testc i x =>
      match nth cts i with
      | some c =>
          if look t c.kA = some false ∧ look t c.kB = some true ∧
             infeasible t c x false = true ∧ infeasible t c x true = true
          then .contra else .fail
      | none => .fail
  | .probe _ _ _ => .fail

/-- After a probe's sub-run: keep the other value. -/
def afterProbe (cts : List CTest) (t : Trie) (x : ℕ) (v : Bool) (sub : Res)
    (k : Trie → Res) : Res :=
  match sub with
  | .contra =>
    match addFact t x (!v) with
    | .ok t'' => k t''
    | r => r
  | _ => .fail

/-- Run a list of steps, with `n` as fuel. -/
def run (cts : List CTest) : ℕ → Trie → List Step → Res
  | 0, _, _ => .fail
  | _ + 1, t, [] => .ok t
  | n + 1, t, s :: ss =>
    match s with
    | .probe x v sub =>
      match addFact t x v with
      | .ok t' => afterProbe cts t x v (run cts n t' sub) (fun t'' => run cts n t'' ss)
      | _ => .fail
    | s =>
      match step cts t s with
      | .ok t' => run cts n t' ss
      | r => r

/-! ## Soundness -/

section Sound

variable {F : ℕ → Bool}

theorem look_sound {t : Trie} (ht : Agrees F t) {k : ℕ} {b : Bool} (h : look t k = some b) :
    F k = b := ht k b h

theorem addFact_contra {t : Trie} (ht : Agrees F t) {k : ℕ} {v : Bool}
    (h : addFact t k v = .contra) : F k ≠ v := by
  unfold addFact at h
  split_ifs at h with hk
  rcases hget : t.get 20 k with _ | b <;> rw [hget] at h
  · simp at h
  · have hb : F k = b := ht k b (by rw [look, if_pos hk]; exact hget)
    by_cases hbv : b = v
    · simp [hbv] at h
    · rw [hb]; exact hbv

theorem addFact_ok {t : Trie} (ht : Agrees F t) {k : ℕ} {v : Bool} {t' : Trie}
    (h : addFact t k v = .ok t') (hv : F k = v) : Agrees F t' := by
  unfold addFact at h
  split_ifs at h with hk
  rcases hget : t.get 20 k with _ | b <;> rw [hget] at h
  · simp only [Res.ok.injEq] at h; subst h; exact agrees_set ht hk hv
  · by_cases hbv : b = v
    · simp only [hbv, ite_true, Res.ok.injEq] at h; subst h; exact ht
    · simp [hbv] at h

theorem scan_spec {t : Trie} (ht : Agrees F t) {kA kB : ℕ} (x : ℕ) (hA : F kA = false)
    (hB : F kB = true) (L : List (ℕ × ℤ)) :
    ∃ u : ℤ, (L.map (tval F)).sum = (scan t kA kB x L).s + u +
        (if F x then (scan t kA kB x L).cx else 0) ∧
      (scan t kA kB x L).lo ≤ u ∧ u ≤ (scan t kA kB x L).hi := by
  induction L with
  | nil => exact ⟨0, by simp [scan]⟩
  | cons e es ih =>
    obtain ⟨u, hu, hlo, hhi⟩ := ih
    simp only [List.map_cons, List.sum_cons, scan, scanStep]
    by_cases hx : e.1 = x
    · simp only [hx, ite_true]
      refine ⟨u, ?_, hlo, hhi⟩
      rw [hu]; unfold tval; rw [hx]
      cases F x <;> simp <;> ring
    · simp only [hx, ite_false]
      rcases hkn : known t kA kB e.1 with _ | b
      · simp only
        refine ⟨u + tval F e, ?_, ?_, ?_⟩
        · rw [hu]; ring
        · unfold tval; split_ifs <;> simp only [min_def] <;> split_ifs <;> omega
        · unfold tval; split_ifs <;> simp only [max_def] <;> split_ifs <;> omega
      · have hFb : F e.1 = b := by
          unfold known at hkn
          split_ifs at hkn with h1 h2
          · cases hkn; rw [h1, hA]
          · cases hkn; rw [h2, hB]
          · exact ht _ _ hkn
        simp only
        refine ⟨u, ?_, hlo, hhi⟩
        rw [hu]; unfold tval; rw [hFb]; ring

theorem infeasible_sound {t : Trie} (ht : Agrees F t) {c : CTest} (hc : CompactHolds F c)
    (hA : F c.kA = false) (hB : F c.kB = true) {x : ℕ} {v : Bool}
    (h : infeasible t c x v = true) : F x ≠ v := by
  intro hxv
  have hsum := hc hA hB
  obtain ⟨u, hu, hlo, hhi⟩ := scan_spec ht x hA hB c.terms
  unfold infeasible at h
  rw [hxv] at hu
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  rcases h with h | h <;> omega

theorem foldl_or_lt (p : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (T : ℕ), T < 2 ^ 20 → (∀ j ∈ l, f j < 2 ^ 20) →
      l.foldl (fun T j => if p j then T ||| f j else T) T < 2 ^ 20
  | [], T, hT, _ => by simpa using hT
  | j :: l, T, hT, hl => by
    simp only [List.foldl_cons]
    apply foldl_or_lt p f l _ _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
    split_ifs
    · exact Nat.or_lt_two_pow hT (hl j (List.mem_cons_self ..))
    · exact hT

theorem classImg_lt : ∀ g ∈ syms, ∀ j < 20, classImg g j < 20 := by decide +kernel

theorem act_lt {g : List ℕ} (hg : g ∈ syms) (S : ℕ) : act g S < 2 ^ 20 := by
  unfold act
  apply foldl_or_lt (fun j => S.testBit j) (fun j => 1 <<< classImg g j) _ 0 (by norm_num)
  intro j hj
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by norm_num) (classImg_lt g hg j (List.mem_range.mp hj))

theorem relTab_lt : ∀ m < 4, ∀ j < 20, (relTab.getD m []).getD j 0 < 2 ^ 20 := by decide +kernel

theorem rel_lt {m : ℕ} (hm : m < 4) (S : ℕ) : rel m S < 2 ^ 20 := by
  unfold rel
  apply foldl_or_lt (fun j => S.testBit j) (fun j => (relTab.getD m []).getD j 0) _ 0
    (by norm_num)
  intro j hj
  exact relTab_lt m hm j (List.mem_range.mp hj)

theorem target_sound (hH : Hyps F) {a b : ℕ} {l : Lab} (h : l.target a = some b) :
    F a = true → F b = true := by
  cases l with
  | mono S₂ g =>
    simp only [Lab.target] at h
    split_ifs at h with hc
    cases h
    obtain ⟨hsub, hS, hg⟩ := hc
    intro ha
    rw [hH.sym _ (symAt_mem hg) _ hS]
    exact hH.mono a S₂ hS hsub ha
  | relab g₁ m g₂ =>
    simp only [Lab.target] at h
    split_ifs at h with hc
    cases h
    obtain ⟨ha, hg₁, hm, hg₂⟩ := hc
    intro hFa
    rw [hH.sym _ (symAt_mem hg₂) _ (rel_lt hm _)]
    apply hH.rel m hm _ (act_lt (symAt_mem hg₁) _)
    rw [hH.sym _ (symAt_mem hg₁) _ ha]
    exact hFa

theorem step_sound (hH : Hyps F) {cts : List CTest} (hT : ∀ c ∈ cts, CompactHolds F c)
    {t : Trie} (ht : Agrees F t) (s : Step) :
    (step cts t s = .contra → False) ∧ (∀ t', step cts t s = .ok t' → Agrees F t') := by
  cases s with
  | fix r =>
    simp only [step]
    split_ifs with hr hd hi
    · exact ⟨fun h => addFact_contra ht h (hH.dom r hr hd),
        fun t' h => addFact_ok ht h (hH.dom r hr hd)⟩
    · exact ⟨fun h => addFact_contra ht h (hH.iso r hr hi),
        fun t' h => addFact_ok ht h (hH.iso r hr hi)⟩
    all_goals simp
  | fwd a l =>
    simp only [step]
    rcases htg : l.target a with _ | b
    · simp
    · simp only
      split_ifs with hg
      · have hFb := target_sound hH htg (look_sound ht hg)
        exact ⟨fun h => addFact_contra ht h hFb, fun t' h => addFact_ok ht h hFb⟩
      · simp
  | bwd a l =>
    simp only [step]
    rcases htg : l.target a with _ | b
    · simp
    · simp only
      split_ifs with hg
      · have hFb : F b = false := look_sound ht hg
        have hFa : F a = false := by
          cases hFa : F a
          · rfl
          · have := target_sound hH htg hFa; rw [hFb] at this; exact absurd this (by simp)
        exact ⟨fun h => addFact_contra ht h hFa, fun t' h => addFact_ok ht h hFa⟩
      · simp
  | test i x v =>
    simp only [step]
    rcases hc : nth cts i with _ | c
    · simp
    · simp only
      split_ifs with hg
      · obtain ⟨hA, hB, hinf⟩ := hg
        have hFx : F x = v := by
          have := infeasible_sound ht (hT c (nth_mem hc)) (look_sound ht hA) (look_sound ht hB)
            hinf
          cases v <;> cases hF : F x <;> simp_all
        exact ⟨fun h => addFact_contra ht h hFx, fun t' h => addFact_ok ht h hFx⟩
      · simp
  | off i x v =>
    simp only [step]
    rcases hc : nth cts i with _ | c
    · simp
    · simp only
      have hcH := hT c (nth_mem hc)
      split_ifs with hg
      · have hFx : F x = v := by
          rcases hg with ⟨hx, hv, hB, hinf⟩ | ⟨hx, hv, hA, hinf⟩
          · subst hv
            by_contra hne
            have hA : F c.kA = false := by rw [← hx]; simpa using hne
            exact infeasible_sound ht hcH hA (look_sound ht hB) hinf (by rw [hx]; exact hA)
          · subst hv
            by_contra hne
            have hB : F c.kB = true := by rw [← hx]; simpa using hne
            exact infeasible_sound ht hcH (look_sound ht hA) hB hinf (by rw [hx]; exact hB)
        exact ⟨fun h => addFact_contra ht h hFx, fun t' h => addFact_ok ht h hFx⟩
      · simp
  | testc i x =>
    simp only [step]
    rcases hc : nth cts i with _ | c
    · simp
    · simp only
      split_ifs with hg
      · obtain ⟨hA, hB, h0, h1⟩ := hg
        have hcH := hT c (nth_mem hc)
        have e0 := infeasible_sound ht hcH (look_sound ht hA) (look_sound ht hB) h0
        have e1 := infeasible_sound ht hcH (look_sound ht hA) (look_sound ht hB) h1
        refine ⟨fun _ => ?_, fun t' h => by simp at h⟩
        cases hF : F x <;> simp_all
      · simp
  | probe x v sub => simp [step]

theorem cont_sound {cts : List CTest} {t : Trie} {s : Step} {n : ℕ} {ss : List Step}
    (hs : (step cts t s = .contra → False) ∧ (∀ t', step cts t s = .ok t' → Agrees F t'))
    (ih : ∀ t', Agrees F t' → run cts n t' ss ≠ .contra) :
    (match step cts t s with
      | .ok t' => run cts n t' ss
      | r => r) ≠ .contra := by
  rcases h : step cts t s with t' | _ | _
  · exact ih t' (hs.2 t' h)
  · exact absurd h (fun h' => hs.1 h')
  · simp

theorem run_sound (hH : Hyps F) {cts : List CTest} (hT : ∀ c ∈ cts, CompactHolds F c) :
    ∀ (n : ℕ) (t : Trie) (ss : List Step), Agrees F t → run cts n t ss ≠ .contra
  | 0, t, ss, _ => by simp [run]
  | n + 1, t, [], _ => by simp [run]
  | n + 1, t, s :: ss, ht => by
    cases s
    case probe x v sub =>
      simp only [run]
      rcases h1 : addFact t x v with t' | _ | _ <;> simp only [ne_eq, reduceCtorEq,
        not_false_eq_true]
      unfold afterProbe
      rcases h2 : run cts n t' sub with _ | _ | _ <;> simp only [ne_eq, reduceCtorEq,
        not_false_eq_true]
      have hne : F x ≠ v := fun hv => run_sound hH hT n t' sub (addFact_ok ht h1 hv) h2
      have hv' : F x = !v := by cases v <;> cases hF : F x <;> simp_all
      rcases h3 : addFact t x (!v) with t'' | _ | _
      · exact run_sound hH hT n t'' ss (addFact_ok ht h3 hv')
      · exact absurd hv' (addFact_contra ht h3)
      · simp
    all_goals
      exact cont_sound (step_sound hH hT ht _) (fun t' ht' => run_sound hH hT n t' ss ht')

/-- If the checker finds a contradiction, no `F` satisfies the hypotheses. -/
theorem no_function_of_run {cts : List CTest} {n : ℕ} {ss : List Step}
    (hrun : (run cts n .empty ss).isContra = true) (hH : Hyps F)
    (hT : ∀ c ∈ cts, CompactHolds F c) : False := by
  apply run_sound hH hT n .empty ss (agrees_empty F)
  revert hrun
  cases run cts n .empty ss <;> simp [Res.isContra]

end Sound

end Evasive.Fin20
