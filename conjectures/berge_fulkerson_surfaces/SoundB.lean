import conjectures.berge_fulkerson_surfaces.SoundA

/-!
The checker of `Check.lean` is right, part two: the trees.
-/

namespace BFS

open Finset

variable {V : Type} {n k : ℕ}

/-! ### The lowest bit -/

theorem cl_spec : ∀ C : ℕ, C ≠ 0 → ∃ i, C.testBit i = true ∧ cl C = C ^^^ 2 ^ i := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
    intro h0
    rcases Nat.even_or_odd' C with ⟨m, h | h⟩
    · have hm : m ≠ 0 := by omega
      obtain ⟨i, h1, h2⟩ := ih m (by omega) hm
      refine ⟨i + 1, ?_, ?_⟩
      · rw [h, Nat.testBit_succ]; simpa using h1
      · apply Nat.eq_of_testBit_eq
        intro q
        have h2' := congrArg (fun t => t.testBit (q - 1)) h2
        change (C &&& (C - 1)).testBit q = _
        change (m &&& (m - 1)).testBit (q - 1) = _ at h2'
        rw [Nat.testBit_and] at h2' ⊢
        cases q with
        | zero => simp [h, Nat.testBit_zero]
        | succ q =>
          simp only [Nat.add_sub_cancel] at h2'
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ, show C / 2 = m by omega, show (C - 1) / 2 = m - 1 by omega, h2',
            Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
          simp
    · refine ⟨0, by rw [h]; simp [Nat.testBit_zero], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro q
      change (C &&& (C - 1)).testBit q = _
      rw [Nat.testBit_and]
      cases q with
      | zero => simp [h, Nat.testBit_zero]
      | succ q =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ, show C / 2 = m by omega, show (C - 1) / 2 = m by omega,
          Nat.testBit_two_pow]
        simp

theorem lo_spec (C i : ℕ) (h : cl C = C ^^^ 2 ^ i) : lo C = 2 ^ i := by
  change C ^^^ cl C = _; rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ### The trees, for any test `lf` at the leaves -/

variable {F : Frame n k} {G : Cubic V}

/-- The ends with exactly one colour of a pair, as numbers `20 z + e`. -/
def Pos (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (q : ℕ) : Prop := ∃ (z : Fin 3) (e : Fin k), q = 20 * z.val + e.val ∧ Kem M z (E.d (F.en e))

/-- `m` is a union of pairs. -/
def Swi (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (π : Fin 3 → Fin k → Fin k) (m : ℕ) : Prop :=
  (∀ q, m.testBit q = true → Pos E M q) ∧
    ∀ z e, Kem M z (E.d (F.en e)) → m.testBit (20 * z.val + (π z e).val) = m.testBit (20 * z.val + e.val)

theorem swi_zero (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (π : Fin 3 → Fin k → Fin k) : Swi E M π 0 :=
  ⟨fun q h => by simp at h, fun _ _ _ => by simp⟩

theorem Swi.xor {E : F.P.Emb G} {M : Dart V → Fin 6 → Bool} {π : Fin 3 → Fin k → Fin k} {a b : ℕ} (ha : Swi E M π a) (hb : Swi E M π b) :
    Swi E M π (a ^^^ b) := by
  constructor
  · intro q h
    rw [Nat.testBit_xor] at h
    cases h1 : a.testBit q
    · rw [h1, Bool.false_xor] at h; exact hb.1 q h
    · exact ha.1 q h1
  · intro z e h
    rw [Nat.testBit_xor, Nat.testBit_xor, ha.2 z e h, hb.2 z e h]

theorem swi_sel {E : F.P.Emb G} {M : Dart V → Fin 6 → Bool} {π : Fin 3 → Fin k → Fin k} (K : List ℕ) (hK : ∀ m ∈ K, Swi E M π m) :
    ∀ r, Swi E M π (sel K r) := by
  induction K with
  | nil => intro r; exact swi_zero E M π
  | cons m K ih =>
    intro r
    change Swi E M π (Nat.mul m (Nat.mod r 2) ^^^ sel K (Nat.div r 2))
    refine Swi.xor ?_ (ih (fun m' h => hK m' (List.mem_cons_of_mem _ h)) _)
    change Swi E M π (m * (r % 2))
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h]
    · rw [Nat.mul_zero]; exact swi_zero E M π
    · rw [Nat.mul_one]; exact hK m (List.mem_cons_self)

theorem kids_sound (T : ℕ → ℕ → List ℕ → (ℕ → Bool) → Bool) (b D : ℕ) (K : List ℕ)
    (hT : ∀ D s K c, T D s K c = true → ∃ s', c s' = true) :
    ∀ m Q s c, kids T b D K m Q s c = true → (∃ s', c s' = true) ∧
      ∀ i, Q.testBit i = true → ∃ s' c', T (D ^^^ 2 ^ i) s' ((b ^^^ 2 ^ i) :: K) c' = true := by
  intro m
  induction m with
  | zero => intro Q s c h; exact absurd h (by simp [kids])
  | succ m ih =>
    intro Q s c h
    change br (Nat.beq Q 0) (c s) (T (D ^^^ lo Q) s ((b ^^^ lo Q) :: K) fun s' => kids T b D K m (cl Q) s' c) = true at h
    rw [br_eq] at h
    by_cases h0 : Q = 0
    · subst h0
      refine ⟨⟨s, by simpa using h⟩, fun i hi => by simp at hi⟩
    · have : Nat.beq Q 0 = false := by
        cases h1 : Nat.beq Q 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h1) h0
      rw [this, ite_eq_right Bool.false_ne_true] at h
      obtain ⟨i, h1, h2⟩ := cl_spec Q h0
      rw [lo_spec Q i h2] at h
      obtain ⟨s', hs'⟩ := hT _ _ _ _ h
      obtain ⟨a1, a2⟩ := ih _ _ _ hs'
      refine ⟨a1, fun j hj => ?_⟩
      by_cases hij : j = i
      · subst hij; exact ⟨_, _, h⟩
      · refine a2 j ?_
        rw [h2, Nat.testBit_xor, hj, Nat.testBit_two_pow]
        simp [Ne.symm hij]

theorem tree_cont (lf : ℕ → ℕ → Bool) (w ws : ℕ) : ∀ m D s K c, tree lf w ws m D s K c = true → ∃ s', c s' = true := by
  intro m
  induction m with
  | zero => intro D s K c h; exact absurd h (by simp [tree])
  | succ m ih =>
    intro D s K c h
    change br _ _ _ = true at h
    rw [br_eq] at h
    split_ifs at h with h1
    · rw [an_true] at h; exact ⟨_, h.2⟩
    · rw [fr_eq, an_true] at h
      exact (kids_sound _ _ _ _ ih _ _ _ _ h.2).1

/-- the ends whose partner is not known: closed under `π` -/
def Rest (E : F.P.Emb G) (M : Dart V → Fin 6 → Bool) (π : Fin 3 → Fin k → Fin k) (D : ℕ) : Prop := Swi E M π D

theorem two_pow_swi {E : F.P.Emb G} {M : Dart V → Fin 6 → Bool} {π : Fin 3 → Fin k → Fin k} (hk : k ≤ 9)
    (hπ : ∀ z e, Kem M z (E.d (F.en e)) → Kem M z (E.d (F.en (π z e))) ∧ π z e ≠ e ∧ π z (π z e) = e)
    (z : Fin 3) (e : Fin k) (h : Kem M z (E.d (F.en e))) :
    Swi E M π (2 ^ (20 * z.val + e.val) ^^^ 2 ^ (20 * z.val + (π z e).val)) := by
  have hne : ∀ (z z' : Fin 3) (e e' : Fin k), 20 * z.val + e.val = 20 * z'.val + e'.val ↔ z = z' ∧ e = e' := by
    intro z z' e e'
    constructor
    · intro h; have := e.isLt; have := e'.isLt
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  constructor
  · intro q hq
    rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow] at hq
    by_cases h1 : 20 * z.val + e.val = q
    · exact ⟨z, e, h1.symm, h⟩
    · by_cases h2 : 20 * z.val + (π z e).val = q
      · exact ⟨z, _, h2.symm, (hπ z e h).1⟩
      · simp [h1, h2] at hq
  · intro z' e' h'
    simp only [Nat.testBit_xor, Nat.testBit_two_pow, hne]
    by_cases hz : z = z'
    · subst hz
      simp only [true_and]
      have a1 := hπ z e h; have a2 := hπ z e' h'
      have b1 : (e = π z e') ↔ (π z e = e') := by
        constructor
        · intro h3; rw [h3]; exact a2.2.2
        · intro h3; rw [← h3]; exact a1.2.2.symm
      have b2 : (π z e = π z e') ↔ (e = e') := by
        constructor
        · intro h3; rw [← a1.2.2, h3, a2.2.2]
        · intro h3; rw [h3]
      rw [decide_eq_decide.2 b1, decide_eq_decide.2 b2, Bool.xor_comm]
    · simp [hz]

theorem tree_sound {E : F.P.Emb G} {M : Dart V → Fin 6 → Bool} {π : Fin 3 → Fin k → Fin k} (hk : k ≤ 9)
    (hπ : ∀ z e, Kem M z (E.d (F.en e)) → Kem M z (E.d (F.en (π z e))) ∧ π z e ≠ e ∧ π z (π z e) = e)
    (lf : ℕ → ℕ → Bool) (w ws : ℕ) (P : Prop) (hlf : ∀ m r, lf m r = true → Swi E M π m → P) :
    ∀ m D s K c, tree lf w ws m D s K c = true → (∀ m ∈ K, Swi E M π m) → Swi E M π D → P := by
  intro m
  induction m with
  | zero => intro D s K c h; exact absurd h (by simp [tree])
  | succ m ih =>
    intro D s K c h hK hD
    change br _ _ _ = true at h
    rw [br_eq] at h
    split_ifs at h with h1
    · rw [an_true] at h
      exact hlf _ _ h.1 (swi_sel K hK _)
    · rw [fr_eq, an_true] at h
      obtain ⟨h2, h3⟩ := h
      set p := Nat.mod (Nat.div s 2) 64 with hp
      have h2 := Nat.eq_of_beq_eq_true h2
      have e1 : Nat.shiftLeft 1 p = 2 ^ p := Nat.one_shiftLeft p
      rw [e1] at h2 h3
      have hDp : D.testBit p = true := by
        have := congrArg (fun t => t.testBit p) h2
        change (D &&& 2 ^ p).testBit p = (2 ^ p).testBit p at this
        rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at this
        exact this
      obtain ⟨z, e, hpe, hKe⟩ := hD.1 p hDp
      obtain ⟨a1, a2, a3⟩ := hπ z e hKe
      have a4 : D.testBit (20 * z.val + (π z e).val) = true := by rw [hD.2 z e hKe, ← hpe]; exact hDp
      have a5 : (π z e).val ≠ e.val := fun h => a2 (Fin.ext h)
      have b1 := e.isLt; have b2 := (π z e).isLt; have b3 := z.isLt
      obtain ⟨-, h4⟩ := kids_sound _ _ _ _ (tree_cont lf w ws m) _ _ _ _ h3
      obtain ⟨s', c', h5⟩ := h4 (20 * z.val + (π z e).val) (by
        change ((D ^^^ 2 ^ p) &&& ((0x3ff : ℕ) <<< (20 * (p / 20)))).testBit _ = true
        have e2 : (0x3ff : ℕ) = 2 ^ 10 - 1 := by norm_num
        rw [Nat.testBit_and, Nat.testBit_xor, a4, Nat.testBit_two_pow, e2, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        have c1 : ¬ p = 20 * z.val + (π z e).val := by omega
        have c2 : p / 20 = z.val := by omega
        have c3 : 20 * (p / 20) ≤ 20 * z.val + (π z e).val := by omega
        have c4 : 20 * z.val + (π z e).val - 20 * (p / 20) < 10 := by omega
        simp [c1, c3, c4])
      have a6 := two_pow_swi hk hπ z e hKe
      rw [← hpe] at a6
      refine ih _ _ _ _ h5 ?_ ?_
      · intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact a6
        · exact hK m hm
      · change Swi E M π ((D ^^^ 2 ^ p) ^^^ _)
        rw [Nat.xor_assoc]; exact hD.xor a6

/-! ### Switching on types -/

theorem reach {E : F.P.Emb G} {M : Dart V → Fin 6 → Bool} {π : Fin 3 → Fin k → Fin k} (hk : k ≤ 9) (T : ℕ) (hT : HasTy E M T)
    (hS : ∀ S : Fin 3 → Fin k → Bool, (∀ z e, S z e = true → Kem M z (E.d (F.en e))) →
        (∀ z e, Kem M z (E.d (F.en e)) → S z (π z e) = S z e) →
        ∃ M', Outer E M' ∧ ∀ e c, M' (E.d (F.en e)) c = (M (E.d (F.en e)) c ^^ S (half c) e)) (m : ℕ) (hm : Swi E M π m) :
    ∃ M', Outer E M' ∧ HasTy E M' (sw T m) := by
  have hpos : ∀ q, m.testBit q = true → q % 20 < 9 ∧ q < 60 := by
    intro q hq
    obtain ⟨z, e, h1, -⟩ := hm.1 q hq
    have := e.isLt; have := z.isLt; omega
  have hsw : ∀ q, (sw T m).testBit q = ((T.testBit q ^^ m.testBit q) ^^ (decide (10 ≤ q) && m.testBit (q - 10))) := by
    intro q
    change (((T ^^^ m) ^^^ (m <<< 10))).testBit q = _
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft]
  obtain ⟨M', h1, h2⟩ := hS (fun z e => m.testBit (20 * z.val + e.val)) (by
      intro z e h
      obtain ⟨z', e', h3, h4⟩ := hm.1 _ h
      have := e.isLt; have := e'.isLt
      have e1 : z' = z := Fin.ext (by omega)
      have e2 : e' = e := Fin.ext (by omega)
      rwa [e1, e2] at h4) (fun z e h => hm.2 z e h)
  have hz : ∀ q, ¬ (q % 20 < 9) → m.testBit q = false := by
    intro q hq
    cases h : m.testBit q
    · rfl
    · exact absurd (hpos q h).1 hq
  refine ⟨M', h1, fun c => ?_, fun e c => ?_⟩
  · rw [hsw, hT.1 c, hz _ (by have := c.isLt; omega)]
    by_cases h10 : 10 ≤ 10 * c.val + 9
    · rw [hz (10 * c.val + 9 - 10) (by omega)]; simp
    · simp [h10]
  · rw [h2, hsw, hT.2]
    have b1 := e.isLt; have b2 := c.isLt
    have e0 : (half c).val = c.val / 2 := rfl
    rcases Nat.even_or_odd' c.val with ⟨z, h | h⟩
    · rw [show 20 * (half c).val + e.val = 10 * c.val + e.val by omega]
      by_cases h10 : 10 ≤ 10 * c.val + e.val
      · rw [hz (10 * c.val + e.val - 10) (by omega)]; simp
      · simp [h10]
    · rw [show 20 * (half c).val + e.val = 10 * c.val + e.val - 10 by omega, hz (10 * c.val + e.val) (by omega)]
      have h10 : 10 ≤ 10 * c.val + e.val := by omega
      simp [h10]

end BFS
