import conjectures.infinite_chess_undecidable.Programs

/-!
Number rules: every program on registers becomes a finite list of rules "`b q + r` becomes
`a q + s`", and so no algorithm tells what can be reached with a fixed list of such rules.
-/

namespace InfiniteChess
open Relation

/-! ### Labels and numbers -/

/-- What an instruction in front of the list of things to do is replaced by. -/
def next : Prog → List (List Prog)
  | .inc _ => [[]]
  | .dec _ => [[]]
  | .tst _ => [[]]
  | .seq p q => [[p, q]]
  | .star p => [[], [p, .star p]]

inductive Small : List Prog × Regs → List Prog × Regs → Prop
  | inc (i k s) : Small (.inc i :: k, s) (k, Function.update s i (s i + 1))
  | dec (i k s) : 0 < s i → Small (.dec i :: k, s) (k, Function.update s i (s i - 1))
  | tst (i k s) : s i = 0 → Small (.tst i :: k, s) (k, s)
  | seq (p q k s) : Small (.seq p q :: k, s) (p :: q :: k, s)
  | star0 (p k s) : Small (.star p :: k, s) (k, s)
  | star1 (p k s) : Small (.star p :: k, s) (p :: .star p :: k, s)

theorem small_of_sem : ∀ (p : Prog) (k : List Prog) (s s' : Regs), sem p s s' →
    ReflTransGen Small (p :: k, s) (k, s')
  | .inc i, k, s, s', h => by rw [show s' = _ from h]; exact .single (.inc i k s)
  | .dec i, k, s, s', h => by rw [h.2]; exact .single (.dec i k s h.1)
  | .tst i, k, s, s', h => by rw [h.2]; exact .single (.tst i k s h.1)
  | .seq p q, k, s, s', ⟨t, h1, h2⟩ =>
    .head (.seq p q k s) ((small_of_sem p (q :: k) s t h1).trans (small_of_sem q k t s' h2))
  | .star p, k, s, s', h => by
    have h' : ReflTransGen (sem p) s s' := h
    clear h
    induction h' using ReflTransGen.head_induction_on with
    | refl => exact .single (.star0 p k _)
    | head h1 _ ih => exact .head (.star1 p k _) ((small_of_sem p _ _ _ h1).trans ih)

def semL : List Prog → Regs → Regs → Prop
  | [], s, s' => s = s'
  | p :: k, s, s' => ∃ t, sem p s t ∧ semL k t s'

theorem sem_of_small {c : List Prog × Regs} {s' : Regs} (h : ReflTransGen Small c ([], s')) :
    semL c.1 c.2 s' := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head h1 _ ih =>
    cases h1 with
    | inc i k s => exact ⟨_, rfl, ih⟩
    | dec i k s h => exact ⟨_, ⟨h, rfl⟩, ih⟩
    | tst i k s h => exact ⟨_, ⟨h, rfl⟩, ih⟩
    | seq p q k s =>
      obtain ⟨t, h1, u, h2, h3⟩ := ih
      exact ⟨u, ⟨t, h1, h2⟩, h3⟩
    | star0 p k s => exact ⟨s, ReflTransGen.refl, ih⟩
    | star1 p k s =>
      obtain ⟨t, h1, u, h2, h3⟩ := ih
      exact ⟨u, ReflTransGen.head h1 h2, h3⟩

theorem sem_iff_small (p : Prog) (s s' : Regs) :
    sem p s s' ↔ ReflTransGen Small ([p], s) ([], s') := by
  refine ⟨small_of_sem p [] s s', fun h => ?_⟩
  obtain ⟨t, h1, h2⟩ := sem_of_small h
  exact (show t = s' from h2) ▸ h1

def Closed (F : Set (List Prog)) : Prop := ∀ a k, a :: k ∈ F → ∀ n ∈ next a, n ++ k ∈ F

theorem finite_todo : ∀ p : Prog, ∃ F : Set (List Prog), F.Finite ∧ [p] ∈ F ∧ [] ∈ F ∧ Closed F := by
  intro p
  induction p with
  | inc i => exact ⟨{[.inc i], []}, by simp, by simp, by simp, by
      intro a k h n hn; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [next] at hn; simp [hn]⟩
  | dec i => exact ⟨{[.dec i], []}, by simp, by simp, by simp, by
      intro a k h n hn; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [next] at hn; simp [hn]⟩
  | tst i => exact ⟨{[.tst i], []}, by simp, by simp, by simp, by
      intro a k h n hn; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [next] at hn; simp [hn]⟩
  | seq p q hp hq =>
    obtain ⟨F, f1, f2, f3, f4⟩ := hp
    obtain ⟨G, g1, g2, g3, g4⟩ := hq
    refine ⟨{[.seq p q]} ∪ ((· ++ [q]) '' F ∪ G), by simp [f1.image, g1], by simp,
      by simp [g3], ?_⟩
    intro a k h n hn
    rcases h with h | ⟨l, hl, h⟩ | h
    · simp only [Set.mem_singleton_iff, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [next, List.mem_singleton] at hn
      subst hn
      exact Or.inr (Or.inl ⟨[p], f2, by simp⟩)
    · rcases l with _ | ⟨b, l⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inr (g4 _ _ g2 n hn))
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨n ++ l, f4 _ _ hl n hn, by simp⟩)
    · exact Or.inr (Or.inr (g4 _ _ h n hn))
  | star p hp =>
    obtain ⟨F, f1, f2, f3, f4⟩ := hp
    refine ⟨{[]} ∪ (· ++ [.star p]) '' F, by simp [f1.image], Or.inr ⟨[], f3, by simp⟩,
      by simp, ?_⟩
    intro a k h n hn
    rcases h with h | ⟨l, hl, h⟩
    · simp at h
    · rcases l with _ | ⟨b, l⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [next, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr ⟨[p], f2, by simp⟩
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨n ++ l, f4 _ _ hl n hn, by simp⟩

/-- `b q + r` becomes `a q + s`, for `q` at least 1. -/
structure Rule where
  (b r a s : ℕ)

def Step (R : List Rule) (m n : ℕ) : Prop :=
  ∃ ρ ∈ R, ∃ q, 0 < q ∧ m = ρ.b * q + ρ.r ∧ n = ρ.a * q + ρ.s

noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem prime_pr (i : ℕ) : (pr i).Prime := Nat.prime_nth_prime i

theorem pr_inj {i j : ℕ} (h : pr i = pr j) : i = j :=
  Nat.nth_injective Nat.infinite_setOfPred_prime h

theorem pr_mono {i j : ℕ} (h : i < j) : pr i < pr j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime h

/-- the prime that stands for a list of things to do; the first `B + 1` primes are taken -/
noncomputable def lab (B : ℕ) (l : List Prog) : ℕ := pr (B + 1 + Encodable.encode l)

noncomputable def mass (B : ℕ) (s : Regs) : ℕ := pr B * ∏ i ∈ Finset.range B, pr i ^ s i

noncomputable def code (B : ℕ) (c : List Prog × Regs) : ℕ := lab B c.1 * mass B c.2

noncomputable def rules (B : ℕ) : List Prog → List Rule
  | [] => []
  | .inc i :: k => [⟨lab B (.inc i :: k), 0, lab B k * pr i, 0⟩]
  | .dec i :: k => [⟨lab B (.dec i :: k) * pr i, 0, lab B k, 0⟩]
  | .tst i :: k => (List.range (pr i - 1)).map fun r =>
      ⟨lab B (.tst i :: k) * pr i, lab B (.tst i :: k) * (r + 1), lab B k * pr i, lab B k * (r + 1)⟩
  | .seq p q :: k => [⟨lab B (.seq p q :: k), 0, lab B (p :: q :: k), 0⟩]
  | .star p :: k => [⟨lab B (.star p :: k), 0, lab B k, 0⟩,
      ⟨lab B (.star p :: k), 0, lab B (p :: .star p :: k), 0⟩]

theorem lab_pos (B l) : 0 < lab B l := (prime_pr _).pos

theorem mass_pos (B s) : 0 < mass B s :=
  Nat.mul_pos (prime_pr _).pos (Finset.prod_pos fun i _ => pow_pos (prime_pr i).pos _)

theorem mass_inc {B i : ℕ} (hi : i < B) (s : Regs) (x : ℕ) :
    mass B (Function.update s i (x + 1)) = pr i * mass B (Function.update s i x) := by
  unfold mass
  have h : ∀ y, ∏ j ∈ Finset.range B, pr j ^ (Function.update s i y) j =
      pr i ^ y * ∏ j ∈ (Finset.range B).erase i, pr j ^ s j := by
    intro y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hi)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, h]; ring

theorem dvd_mass {B j : ℕ} {s : Regs} (h : pr j ∣ mass B s) : j = B ∨ (j < B ∧ 0 < s j) := by
  rcases (prime_pr j).dvd_mul.1 h with h | h
  · exact Or.inl (pr_inj ((Nat.prime_dvd_prime_iff_eq (prime_pr j) (prime_pr B)).1 h))
  · obtain ⟨i, hi, h⟩ := (Prime.dvd_finsetProd_iff (prime_pr j).prime _).1 h
    have h2 := (prime_pr j).dvd_of_dvd_pow h
    have h3 := pr_inj ((Nat.prime_dvd_prime_iff_eq (prime_pr j) (prime_pr i)).1 h2)
    subst h3
    refine Or.inr ⟨Finset.mem_range.1 hi, Nat.pos_of_ne_zero fun h0 => ?_⟩
    rw [h0, pow_zero] at h
    exact (prime_pr j).one_lt.ne' (Nat.dvd_one.1 h)

theorem lab_dvd {B : ℕ} {l : List Prog} {c : List Prog × Regs} (h : lab B l ∣ code B c) : l = c.1 := by
  rcases (prime_pr _).dvd_mul.1 h with h | h
  · have := pr_inj ((Nat.prime_dvd_prime_iff_eq (prime_pr _) (prime_pr _)).1 h)
    exact Encodable.encode_injective (by omega)
  · rcases dvd_mass h with h | h <;> omega

theorem rules_dvd {B : ℕ} {l : List Prog} {ρ : Rule} (h : ρ ∈ rules B l) :
    lab B l ∣ ρ.b ∧ lab B l ∣ ρ.r ∧ 0 < ρ.b ∧ 0 < ρ.a := by
  have hl := lab_pos B
  have hp := fun i => (prime_pr i).pos
  unfold rules at h
  split at h
  · simp at h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
  · subst h; simp [hl, hp]
  · subst h; simp [hl, hp]
  · obtain ⟨r, -, rfl⟩ := h; simp [hl, hp]
  · subst h; simp [hl]
  · rcases h with rfl | rfl <;> simp [hl]

def reg : List Prog → ℕ
  | .inc i :: _ => i
  | .dec i :: _ => i
  | .tst i :: _ => i
  | _ => 0

theorem step_code {F : Finset (List Prog)} {B : ℕ} (hB : ∀ l ∈ F, reg l < B)
    (c : List Prog × Regs) (hc : c.1 ∈ F) (n : ℕ) :
    Step (F.toList.flatMap (rules B)) (code B c) n ↔ ∃ d, Small c d ∧ n = code B d := by
  obtain ⟨l, s⟩ := c
  have hL := lab_pos B
  have hl := hB l hc
  have e1 : ∀ i, Function.update s i (s i) = s := fun i => by simp
  constructor
  · rintro ⟨ρ, hρ, q, hq, h1, rfl⟩
    obtain ⟨l', -, hρ⟩ := List.mem_flatMap.1 hρ
    obtain ⟨d1, d2, -, -⟩ := rules_dvd hρ
    have := lab_dvd (h1 ▸ (d1.mul_right q).add d2 : lab B l' ∣ code B (l, s))
    subst this
    unfold code at h1
    dsimp only at h1 hc hl
    unfold rules at hρ
    split at hρ
    · simp at hρ
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hρ
    · rename_i i k
      subst hρ
      have h2 : mass B s = q := by
        simpa [hL, (hL _).ne'] using h1
      refine ⟨_, .inc i k s, ?_⟩
      simp only [code]
      rw [mass_inc (i := i) hl, e1, h2]; ring
    · rename_i i k
      subst hρ
      have h2 : mass B s = pr i * q := by
        have : lab B (.dec i :: k) * mass B s = lab B (.dec i :: k) * (pr i * q) := by
          simpa [mul_assoc] using h1
        exact Nat.eq_of_mul_eq_mul_left (hL _) this
      have h3 : 0 < s i := by
        rcases dvd_mass (h2 ▸ Dvd.intro _ rfl : pr i ∣ mass B s) with h | h
        · exact absurd hl (by simp [reg, h])
        · exact h.2
      refine ⟨_, .dec i k s h3, ?_⟩
      have h4 := mass_inc hl s (s i - 1)
      rw [Nat.sub_add_cancel h3] at h4
      simp only [reg] at h4
      rw [e1, h2] at h4
      have h5 := Nat.eq_of_mul_eq_mul_left (prime_pr i).pos h4
      simp only [code]
      rw [← h5]; rfl
    · rename_i i k
      obtain ⟨r, hr, rfl⟩ := hρ
      have h2 : mass B s = pr i * q + (r + 1) := by
        have : lab B (.tst i :: k) * mass B s = lab B (.tst i :: k) * (pr i * q + (r + 1)) := by
          rw [h1]; ring
        exact Nat.eq_of_mul_eq_mul_left (hL _) this
      have h3 : s i = 0 := by
        by_contra h
        have h4 := mass_inc hl s (s i - 1)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at h4
        simp only [reg] at h4
        rw [e1] at h4
        have h5 : pr i ∣ r + 1 := by
          have : pr i ∣ pr i * q + (r + 1) := h2 ▸ h4 ▸ Dvd.intro _ rfl
          exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 this
        have := Nat.le_of_dvd (by omega) h5
        omega
      refine ⟨_, .tst i k s h3, ?_⟩
      simp only [code]
      rw [h2]; ring
    · rename_i p q' k
      subst hρ
      have h2 : mass B s = q := by simpa [hL, (hL _).ne'] using h1
      exact ⟨_, .seq p q' k s, by simp [code, h2]⟩
    · rename_i p k
      rcases hρ with rfl | rfl
      · have h2 : mass B s = q := by simpa [hL, (hL _).ne'] using h1
        exact ⟨_, .star0 p k s, by simp [code, h2]⟩
      · have h2 : mass B s = q := by simpa [hL, (hL _).ne'] using h1
        exact ⟨_, .star1 p k s, by simp [code, h2]⟩
  · rintro ⟨d, hd, rfl⟩
    have mem : ∀ ρ ∈ rules B l, ρ ∈ F.toList.flatMap (rules B) := fun ρ h =>
      List.mem_flatMap.2 ⟨l, Finset.mem_toList.2 hc, h⟩
    cases hd with
    | inc i k s =>
      refine ⟨_, mem _ (by simp [rules]; rfl), mass B s, mass_pos _ _, by simp [code], ?_⟩
      simp only [code]
      rw [mass_inc (i := i) hl, e1]; ring
    | dec i k s h =>
      refine ⟨_, mem _ (by simp [rules]; rfl), _, mass_pos B (Function.update s i (s i - 1)), ?_, by
        simp [code]⟩
      have h4 := mass_inc hl s (s i - 1)
      rw [Nat.sub_add_cancel h] at h4
      simp only [reg] at h4
      rw [e1] at h4
      simp only [code]
      rw [h4]; ring
    | tst i k s h =>
      have h1 : pr i < pr B := pr_mono hl
      have h2 : pr i < mass B s := h1.trans_le (Nat.le_of_dvd (mass_pos _ _) (Dvd.intro _ rfl))
      have h3 : mass B s % pr i ≠ 0 := by
        intro h0
        rcases dvd_mass (Nat.dvd_of_mod_eq_zero h0) with h | h'
        · exact absurd hl (by simp [reg, h])
        · omega
      have h4 := Nat.mod_lt (mass B s) (prime_pr i).pos
      have h5 := Nat.div_add_mod (mass B s) (pr i)
      refine ⟨_, mem _ (by
        simp only [rules, List.mem_map, List.mem_range]
        exact ⟨mass B s % pr i - 1, by omega, rfl⟩), mass B s / pr i,
        Nat.div_pos h2.le (prime_pr i).pos, ?_, ?_⟩
      · simp only [code]
        rw [Nat.sub_add_cancel (by omega)]
        conv_lhs => rw [← h5]
        ring
      · simp only [code]
        rw [Nat.sub_add_cancel (by omega)]
        conv_lhs => rw [← h5]
        ring
    | seq p q k s =>
      exact ⟨_, mem _ (by simp [rules]; rfl), mass B s, mass_pos _ _, by simp [code], by simp [code]⟩
    | star0 p k s =>
      exact ⟨_, mem _ (by simp only [rules]; exact List.mem_cons_self), mass B s, mass_pos _ _, by simp [code],
        by simp [code]⟩
    | star1 p k s =>
      exact ⟨_, mem _ (by simp only [rules]; exact List.mem_cons_of_mem _ List.mem_cons_self), mass B s,
        mass_pos _ _, by simp [code], by simp [code]⟩

theorem small_mem {F : Set (List Prog)} (hF : Closed F) {c d : List Prog × Regs} (h : Small c d)
    (hc : c.1 ∈ F) : d.1 ∈ F := by
  cases h with
  | inc i k s => exact hF _ _ hc [] (by simp [next])
  | dec i k s h => exact hF _ _ hc [] (by simp [next])
  | tst i k s h => exact hF _ _ hc [] (by simp [next])
  | seq p q k s => exact hF _ _ hc [p, q] (by simp [next])
  | star0 p k s => exact hF _ _ hc [] (by simp [next])
  | star1 p k s => exact hF _ _ hc [p, .star p] (by simp [next])

theorem prog_rules (p : Prog) : ∃ (R : List Rule) (B : ℕ), 0 < B ∧ (∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) ∧
    ∀ s, (∃ n, ReflTransGen (Step R) (code B ([p], s)) n ∧ lab B [] ∣ n) ↔ ∃ s', sem p s s' := by
  classical
  obtain ⟨F, f1, f2, -, f4⟩ := finite_todo p
  obtain ⟨G, rfl⟩ := f1.exists_finset_coe
  let B := G.sup reg + 1
  have hB : ∀ l ∈ G, reg l < B := fun l hl => Nat.lt_succ_of_le (Finset.le_sup hl)
  refine ⟨G.toList.flatMap (rules B), B, by omega, ?_, fun s => ?_⟩
  · intro ρ hρ
    obtain ⟨l, -, h⟩ := List.mem_flatMap.1 hρ
    exact (rules_dvd h).2.2
  have key : ∀ n, ReflTransGen (Step (G.toList.flatMap (rules B))) (code B ([p], s)) n ↔
      ∃ d, d.1 ∈ G ∧ ReflTransGen Small ([p], s) d ∧ n = code B d := by
    intro n
    constructor
    · intro h
      induction h with
      | refl => exact ⟨_, f2, .refl, rfl⟩
      | tail _ h ih =>
        obtain ⟨d, h1, h2, rfl⟩ := ih
        obtain ⟨e, h3, rfl⟩ := (step_code hB d h1 _).1 h
        exact ⟨e, small_mem f4 h3 h1, h2.tail h3, rfl⟩
    · rintro ⟨d, -, h, rfl⟩
      have : d.1 ∈ G ∧ ReflTransGen (Step (G.toList.flatMap (rules B))) (code B ([p], s))
          (code B d) := by
        induction h with
        | refl => exact ⟨f2, .refl⟩
        | tail _ h ih => exact ⟨small_mem f4 h ih.1, ih.2.tail ((step_code hB _ ih.1 _).2 ⟨_, h, rfl⟩)⟩
      exact this.2
  constructor
  · rintro ⟨n, h1, h2⟩
    obtain ⟨⟨l, s'⟩, -, h3, rfl⟩ := (key n).1 h1
    have := lab_dvd h2
    subst this
    exact ⟨s', (sem_iff_small _ _ _).2 h3⟩
  · rintro ⟨s', h⟩
    have h := (sem_iff_small _ _ _).1 h
    refine ⟨code B ([], s'), ?_, Dvd.intro _ rfl⟩
    have : ∀ d, ReflTransGen Small ([p], s) d → d.1 ∈ G := by
      intro d h
      induction h with
      | refl => exact f2
      | tail _ h ih => exact small_mem f4 h ih
    exact (key _).2 ⟨_, this _ h, h, rfl⟩

/-- **The rules can do everything a computer can.** For a fixed finite list of rules, no algorithm
tells from which numbers `f k` a multiple of `h` can be reached. -/
theorem universal : ∃ (R : List Rule) (h : ℕ) (f : ℕ → ℕ), (∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) ∧ 0 < h ∧
    Primrec f ∧ (∀ k, 0 < f k) ∧
    ¬ ComputablePred fun k => ∃ n, ReflTransGen (Step R) (f k) n ∧ h ∣ n := by
  let g : ℕ →. ℕ := fun k => (Denumerable.ofNat Nat.Partrec.Code k).eval 0
  have hg : Partrec g := Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨p, hp⟩ := comp_partrec (Nat.Partrec'.part_iff₁.2 hg) (fun _ => 0) 1 2 (by simp) (by simp)
    (by simp)
  obtain ⟨R, B, hB, hR, h⟩ := prog_rules p
  let s0 : ℕ → Regs := fun k => Function.update (fun _ => 0) 0 k
  have e : ∀ k, code B ([p], s0 k) = code B ([p], s0 0) * pr 0 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := mass_inc hB (fun _ => 0) k
      simp only [code, s0] at ih ⊢
      rw [this, mul_left_comm, ih, pow_succ]
      ring
  refine ⟨R, lab B [], fun k => code B ([p], s0 k), hR, lab_pos _ _, ?_,
    fun k => Nat.mul_pos (lab_pos _ _) (mass_pos _ _), fun hc => ?_⟩
  · have : Primrec fun k => code B ([p], s0 0) * pr 0 ^ k :=
      Primrec.nat_mul.comp (Primrec.const _) ((Primrec.nat_rec₁ 1 (f := fun _ x => x * pr 0)
        (Primrec.nat_mul.comp Primrec.snd (Primrec.const _)).to₂).of_eq fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, ← ih])
    exact this.of_eq fun k => (e k).symm
  · refine ComputablePred.halting_problem 0 ?_
    have h1 : ∀ k, (∃ n, ReflTransGen (Step R) (code B ([p], s0 k)) n ∧ lab B [] ∣ n) ↔ (g k).Dom := by
      intro k
      rw [h]
      have h2 := hp (s0 k) (by simp [s0]) (fun j hj => by
        simp only [s0]; rw [Function.update_of_ne (by omega)])
      have h3 : (List.Vector.ofFn fun _ : Fin 1 => s0 k 0).head = k := by simp [s0]
      simp only [h2, h3]
      constructor
      · rintro ⟨_, y, hy, -⟩; exact Part.dom_iff_mem.2 ⟨y, hy⟩
      · intro hd
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hd
        exact ⟨_, y, hy, rfl⟩
    have h2 : ComputablePred fun k => (g k).Dom := hc.of_eq h1
    have h3 : ComputablePred fun c : Nat.Partrec.Code => (g (Encodable.encode c)).Dom :=
      ⟨fun c => h2.choose _, h2.choose_spec.comp Computable.encode⟩
    exact h3.of_eq fun c => by simp [g]

end InfiniteChess
