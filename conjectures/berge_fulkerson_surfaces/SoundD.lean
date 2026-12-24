import conjectures.berge_fulkerson_surfaces.SoundC
import conjectures.berge_fulkerson_surfaces.Patches

/-!
The checker of `Check.lean` is right, part four: the labellings of the patch without the deleted edges.
-/

namespace BFS

open Finset

variable {V : Type} {n k : ℕ} {F : Frame n k} {G : Cubic V}

/-- `a`, `b`, `c` are numbers of three pairs that together use each colour once. -/
def tri3 (a b c : ℕ) : Bool := decide (a < 15) && decide (b < 15) && decide (c < 15) && decide (spr a + spr b + spr c = 0x4010040100401)

theorem tri_split : ∀ a < 15, ∀ b < 15, ∀ c < 15, tri3 a b c = true → ∃ j < 6, sb a j = b ∧ sc a j = c := by decide +kernel
theorem tri_thd : ∀ a < 15, ∀ b < 15, ∀ c < 15, tri3 a b c = true → thd a b = c := by decide +kernel

theorem tri_lt {a b c : ℕ} (h : tri3 a b c = true) : a < 15 ∧ b < 15 ∧ c < 15 := by
  simp only [tri3, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- `f` accepts a tape only if `P` holds, and goes on with the rest of the tape. -/
def Dn (P : Prop) (f : St) : Prop := ∀ s c, f s c = true → P ∧ ∃ s', c s' = true

theorem dn_nx {P : Prop} {f : St} (h : Dn P f) : Dn P (nx f) := by
  intro s c hs
  cases s with
  | nil => exact absurd hs (by simp [nx])
  | cons r s => exact h s c hs

theorem dn_sp {Q : ℕ → ℕ → Prop} (a : ℕ) {f : ℕ → ℕ → St} (h : ∀ b c, Dn (Q b c) (f b c)) : Dn (∀ b c, tri3 a b c = true → Q b c) (sp a f) := by
  intro s c hs
  unfold sp at hs
  rw [fr_eq] at hs
  obtain ⟨h0, s, hs⟩ := h _ _ _ _ hs
  obtain ⟨h1, s, hs⟩ := h _ _ _ _ hs
  obtain ⟨h2, s, hs⟩ := h _ _ _ _ hs
  obtain ⟨h3, s, hs⟩ := h _ _ _ _ hs
  obtain ⟨h4, s, hs⟩ := h _ _ _ _ hs
  obtain ⟨h5, s, hs⟩ := h _ _ _ _ hs
  refine ⟨?_, s, hs⟩
  intro b d hb
  obtain ⟨l1, l2, l3⟩ := tri_lt hb
  obtain ⟨j, hj, rfl, rfl⟩ := tri_split a l1 b l2 d l3 hb
  interval_cases j <;> assumption

theorem dn_la {Q : ℕ → Prop} (a b : ℕ) {f : ℕ → St} (h : ∀ d, Dn (Q d) (f d)) : Dn (∀ d, tri3 a b d = true → Q d) (la a b f) := by
  intro s c hs
  unfold la at hs
  rw [fr_eq, fr_eq, fr_eq, br_eq] at hs
  split_ifs at hs with h1
  · refine ⟨fun d hd => ?_, s, hs⟩
    obtain ⟨l1, l2, l3⟩ := tri_lt hd
    have := tri_thd a l1 b l2 d l3 hd
    have := Nat.eq_of_beq_eq_true h1
    omega
  · obtain ⟨h2, h3⟩ := h _ _ _ hs
    refine ⟨fun d hd => ?_, h3⟩
    obtain ⟨l1, l2, l3⟩ := tri_lt hd
    rw [tri_thd a l1 b l2 d l3 hd] at h2
    exact h2

theorem dn_al {Q : ℕ → Prop} {f : ℕ → St} (h : ∀ q, Dn (Q q) (f q)) : Dn (∀ q < 15, Q q) (al f) := by
  have key : ∀ (m q : ℕ) (s : List ℕ) (c : List ℕ → Bool), Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ s => c s) (fun _ ih q s => f q s (ih (Nat.succ q))) m q s = true →
      (∀ j < m, Q (q + j)) ∧ ∃ s', c s' = true := by
    intro m
    induction m with
    | zero => intro q s c hs; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), s, hs⟩
    | succ m ih =>
      intro q s c hs
      obtain ⟨h1, s', h2⟩ := h _ _ _ hs
      obtain ⟨h3, h4⟩ := ih _ _ _ h2
      refine ⟨fun j hj => ?_, h4⟩
      cases j with
      | zero => exact h1
      | succ j => have := h3 j (by omega); rwa [Nat.succ_add_eq_add_succ] at this
  intro s c hs
  obtain ⟨h1, h2⟩ := key 15 0 s c hs
  exact ⟨fun q hq => by have := h1 q hq; rwa [Nat.zero_add] at this, h2⟩

theorem dn_lf {C : Prm} (hF : Fit F C) (N : ℕ) (hN : ∀ j < N, Good F G (tab C.t j)) (l : List ℕ) : Dn (Win F G (Nat.lor mk6 (hor l))) (lf C N l) := by
  intro s c hs
  cases s with
  | nil => exact absurd hs (by simp [lf])
  | cons r s =>
    change an _ _ = true at hs
    rw [an_true] at hs
    exact ⟨hit_sound hF.le C hF.sym N _ r hN hs.1, _, hs.2⟩

/-! ### Pairs of colours and their numbers -/

theorem spr_bits : ∀ q < 15, ∀ p < 60, (spr q).testBit p = true → p % 10 = 0 := by decide +kernel
theorem spr_lt : ∀ q < 15, spr q < 2 ^ 60 := by decide +kernel

theorem hor_testBit : ∀ (l : List ℕ), (∀ q ∈ l, q < 15) → l.length ≤ 9 → ∀ p, (hor l).testBit p = true ↔
    ∃ e, ∃ h : e < l.length, p % 10 = e ∧ (spr l[e]).testBit (p - e) = true := by
  intro l
  induction l with
  | nil => intro _ _ p; simp [hor]
  | cons q l ih =>
    intro h1 h2 p
    have h3 : (hor (q :: l)).testBit p = ((spr q).testBit p || (decide (1 ≤ p) && (hor l).testBit (p - 1))) := by
      change ((spr q) ||| ((hor l) <<< 1)).testBit p = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hq := h1 q (List.mem_cons_self)
    have hl : l.length + 1 ≤ 9 := h2
    have ih := ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (by omega)
    have hb : ∀ q < 15, ∀ p, (spr q).testBit p = true → p % 10 = 0 := by
      intro q hq p hp
      by_cases h : p < 60
      · exact spr_bits q hq p h hp
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (spr_lt q hq) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hp
        exact absurd hp (by decide)
    rw [h3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨h0, e, he, h4, h5⟩)
      · exact ⟨0, by simp, hb q hq p h, h⟩
      · refine ⟨e + 1, by simpa using he, by omega, ?_⟩
        rw [List.getElem_cons_succ, show p - (e + 1) = p - 1 - e by omega]; exact h5
    · rintro ⟨e, he, h4, h5⟩
      cases e with
      | zero => left; exact h5
      | succ e =>
        right
        have he' : e < l.length := by simpa using he
        refine ⟨by omega, e, he', by omega, ?_⟩
        rw [List.getElem_cons_succ, show p - (e + 1) = p - 1 - e by omega] at h5; exact h5

/-- `q` is the number of the pair `s`. -/
def Num (q : ℕ) (s : Finset (Fin 6)) : Prop := q < 15 ∧ ∀ c : Fin 6, (spr q).testBit (10 * c.val) = decide (c ∈ s)

theorem num_ex : ∀ s : Finset (Fin 6), s.card = 2 → ∃ q < 15, ∀ c : Fin 6, (spr q).testBit (10 * c.val) = decide (c ∈ s) := by decide +kernel
theorem num_dis : ∀ a < 15, ∀ b < 15, (∀ i : Fin 6, (spr a).testBit (10 * i.val) = true → (spr b).testBit (10 * i.val) = false) →
    Nat.land (spr a) (spr b) = 0 := by decide +kernel
theorem num_tri : ∀ a < 15, ∀ b < 15, ∀ c < 15, (decide (Nat.land (spr a) (spr b) = 0) && decide (Nat.land (spr a) (spr c) = 0) &&
    decide (Nat.land (spr b) (spr c) = 0)) = true → tri3 a b c = true := by decide +kernel

theorem tri_of {a b c : ℕ} {x y z : Finset (Fin 6)} (ha : Num a x) (hb : Num b y) (hc : Num c z) (h1 : Disjoint x y) (h2 : Disjoint x z)
    (h3 : Disjoint y z) : tri3 a b c = true := by
  have h4 : Nat.land (spr a) (spr b) = 0 := num_dis _ ha.1 _ hb.1 fun i => by
    rw [ha.2, hb.2, decide_eq_true_iff, decide_eq_false_iff_not]; exact fun h => Finset.disjoint_left.1 h1 h
  have h5 : Nat.land (spr a) (spr c) = 0 := num_dis _ ha.1 _ hc.1 fun i => by
    rw [ha.2, hc.2, decide_eq_true_iff, decide_eq_false_iff_not]; exact fun h => Finset.disjoint_left.1 h2 h
  have h6 : Nat.land (spr b) (spr c) = 0 := num_dis _ hb.1 _ hc.1 fun i => by
    rw [hb.2, hc.2, decide_eq_true_iff, decide_eq_false_iff_not]; exact fun h => Finset.disjoint_left.1 h3 h
  exact num_tri a ha.1 b hb.1 c hc.1 (by rw [h4, h5, h6]; rfl)

theorem num_eq : ∀ a < 15, ∀ b < 15, (∀ i : Fin 6, (spr a).testBit (10 * i.val) = (spr b).testBit (10 * i.val)) → a = b := by decide +kernel

/-! ### From a labelling without the deleted edges to types -/

/-- Colours can be renamed so that three disjoint pairs become 01, 23, 45. -/
theorem rename (x y z : Finset (Fin 6)) (hx : x.card = 2) (hy : y.card = 2) (hz : z.card = 2) (h1 : Disjoint x y) (h2 : Disjoint x z)
    (h3 : Disjoint y z) : ∃ g : Equiv.Perm (Fin 6), Num 0 (univ.filter (g · ∈ x)) ∧ Num 9 (univ.filter (g · ∈ y)) ∧ Num 14 (univ.filter (g · ∈ z)) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hx
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 hy
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.1 hz
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 h3
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h1
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := h2
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := h3
  have hinj : Function.Injective ![a, b, c, d, e, f] := by
    have h : [a, b, c, d, e, f].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨hab, q1, q2, r1, r2⟩, ⟨q3, q4, r3, r4⟩, ⟨hcd, s1, s2⟩, ⟨s3, s4⟩, hef⟩
    have h' := List.nodup_iff_injective_get.1 h
    intro i j hij
    have := @h' ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ (by fin_cases i <;> fin_cases j <;> exact hij)
    exact Fin.ext (congrArg Fin.val this)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun i => ?_⟩
    simp only [Equiv.ofBijective_apply, mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · simp; decide
    · simp; decide
    · simp [Ne.symm q1, Ne.symm q3]; decide
    · simp [Ne.symm q2, Ne.symm q4]; decide
    · simp [Ne.symm r1, Ne.symm r3]; decide
    · simp [Ne.symm r2, Ne.symm r4]; decide
  · refine ⟨by norm_num, fun i => ?_⟩
    simp only [Equiv.ofBijective_apply, mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · simp [q1, q2]; decide
    · simp [q3, q4]; decide
    · simp; decide
    · simp; decide
    · simp [Ne.symm s1, Ne.symm s3]; decide
    · simp [Ne.symm s2, Ne.symm s4]; decide
  · refine ⟨by norm_num, fun i => ?_⟩
    simp only [Equiv.ofBijective_apply, mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · simp [r1, r2]; decide
    · simp [r3, r4]; decide
    · simp [s1, s2]; decide
    · simp [s3, s4]; decide
    · simp; decide
    · simp; decide

/-- A labelling of `G` without `S`, seen on the patch: numbers `q p i` of the pairs on the darts, and the type at the ends. -/
theorem outer_of_del [Finite V] (E : F.P.Emb G) (S : V → Option (Fin 3)) (SP : Fin n → Option (Fin 3)) (hF : F.P.Ok SP)
    (hS : ∀ p, S (E.f p) = (SP p).map (E.g p)) (hS' : ∀ v, v ∉ Set.range E.f → S v = none) (hk : k ≤ 9)
    (L : Dart V → Finset (Fin 6)) (h1 : ∀ d, L (G.mate d) = L d) (h2 : ∀ d, S d.1 ≠ some d.2 → (L d).card = 2)
    (h3 : ∀ v, S v = none → ∀ i j, i ≠ j → Disjoint (L (v, i)) (L (v, j)))
    (h4 : ∀ v i, S v = some i → ∀ j k, j ≠ i → k ≠ i → L (v, j) = L (v, k)) :
    ∃ q : Fin n → Fin 3 → ℕ, (∀ p i, SP p ≠ some i → Num (q p i) (L (E.d (p, i)))) ∧
      (∀ p i, SP p ≠ some i → q p i < 15) ∧
      (∀ p i p' j, F.P.pm p i = some (p', j) → SP p ≠ some i → q p' j = q p i) ∧
      (∀ p, SP p = none → ∀ i j l, i ≠ j → i ≠ l → j ≠ l → tri3 (q p i) (q p j) (q p l) = true) ∧
      (∀ p i, SP p = some i → ∀ j l, j ≠ i → l ≠ i → q p j = q p l) ∧
      (Win F G (Nat.lor mk6 (hor (List.ofFn fun e : Fin k => q (F.en e).1 (F.en e).2))) → G.BF) := by
  classical
  have hdel : ∀ p i, S (E.f p) = some (E.g p i) ↔ SP p = some i := by
    intro p i; rw [hS]
    cases h : SP p with
    | none => simp
    | some j => simp
  have hc : ∀ p i, SP p ≠ some i → (L (E.d (p, i))).card = 2 := by
    intro p i h; exact h2 _ (fun h' => h ((hdel p i).1 h'))
  have hq : ∀ p i, ∃ q, SP p ≠ some i → Num q (L (E.d (p, i))) := by
    intro p i
    by_cases h : SP p = some i
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨q, h5, h6⟩ := num_ex _ (hc p i h); exact ⟨q, fun _ => ⟨h5, h6⟩⟩
  choose q hq using hq
  have heq : ∀ p i p' j, SP p ≠ some i → SP p' ≠ some j → L (E.d (p, i)) = L (E.d (p', j)) → q p i = q p' j := by
    intro p i p' j a b h
    have c := hq p i a; have d := hq p' j b
    exact num_eq _ c.1 _ d.1 fun i => by rw [c.2, d.2, h]
  refine ⟨q, hq, fun p i h => (hq p i h).1, ?_, ?_, ?_, ?_⟩
  · intro p i p' j h h'
    have h5 : SP p' ≠ some j := by
      intro h6
      obtain ⟨a, b, h7, h8⟩ := hF.del _ _ h6
      rw [hF.symm _ _ _ _ h] at h7
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h7)
      exact h' h8
    refine heq _ _ _ _ h5 h' ?_
    rw [← h1 (E.d (p, i))]; congr 1; exact (E.edge p i p' j h).symm
  · intro p h i j l hij hil hjl
    have hn : ∀ i, SP p ≠ some i := fun i => by rw [h]; simp
    have hs : S (E.f p) = none := by rw [hS, h]; rfl
    exact tri_of (hq p i (hn i)) (hq p j (hn j)) (hq p l (hn l)) (h3 _ hs _ _ fun h => hij ((E.g p).injective h))
      (h3 _ hs _ _ fun h => hil ((E.g p).injective h)) (h3 _ hs _ _ fun h => hjl ((E.g p).injective h))
  · intro p i h j l hj hl
    refine heq _ _ _ _ (by rw [h]; exact fun h => hj (Option.some.inj h).symm) (by rw [h]; exact fun h => hl (Option.some.inj h).symm) ?_
    exact h4 _ _ ((hdel p i).2 h) _ _ (fun h => hj ((E.g p).injective h)) (fun h => hl ((E.g p).injective h))
  · intro hW
    have hin : ∀ d, ¬ E.Inner d → S d.1 ≠ some d.2 := by
      intro d hd hs
      by_cases hv : d.1 ∈ Set.range E.f
      · obtain ⟨p, hp⟩ := hv
        have h5 : S (E.f p) = some (E.g p ((E.g p).symm d.2)) := by rw [hp, Equiv.apply_symm_apply]; exact hs
        obtain ⟨a, b, h6, -⟩ := hF.del _ _ ((hdel _ _).1 h5)
        exact hd ⟨(p, (E.g p).symm d.2), by simp [Patch.Emb.d, hp], by simp [h6]⟩
      · rw [hS' _ hv] at hs; exact absurd hs (by simp)
    have hen : ∀ e, SP (F.en e).1 ≠ some (F.en e).2 := by
      intro e h
      obtain ⟨a, b, h6, -⟩ := hF.del _ _ h
      rw [(F.out _ _).2 ⟨e, rfl⟩] at h6; exact absurd h6 (by simp)
    refine hW E (fun d c => decide (c ∈ L d)) ⟨?_, ?_, ?_⟩ ⟨?_, ?_⟩
    · intro d _; funext c; rw [h1]
    · intro d hd
      rw [← h2 d (hin d hd)]; congr 1; ext c; simp
    · intro v hv c
      have hs := hS' v hv
      have hcard : ∀ i, (L (v, i)).card = 2 := fun i => h2 _ (by rw [hs]; simp)
      have hun : L (v, 0) ∪ L (v, 1) ∪ L (v, 2) = univ := by
        apply Finset.eq_univ_of_card
        rw [card_union_of_disjoint, card_union_of_disjoint (h3 v hs 0 1 (by decide)), hcard, hcard, hcard]; rfl
        rw [disjoint_union_left]; exact ⟨h3 v hs 0 2 (by decide), h3 v hs 1 2 (by decide)⟩
      have hex : ∃ i, c ∈ L (v, i) := by
        have : c ∈ L (v, 0) ∪ L (v, 1) ∪ L (v, 2) := by rw [hun]; exact mem_univ c
        simp only [mem_union] at this
        rcases this with (h | h) | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, fun j => ?_⟩
      rw [decide_eq_true_iff]
      constructor
      · intro hj; by_contra hne; exact Finset.disjoint_left.1 (h3 v hs j i hne) hj hi
      · rintro rfl; exact hi
    · intro c
      change (mk6 ||| _).testBit _ = true
      rw [Nat.testBit_or]
      have : mk6.testBit (10 * c.val + 9) = true := by revert c; decide
      rw [this, Bool.true_or]
    · intro e c
      have hlen : (List.ofFn fun e : Fin k => q (F.en e).1 (F.en e).2).length = k := List.length_ofFn
      have h5 := hor_testBit (List.ofFn fun e : Fin k => q (F.en e).1 (F.en e).2) (by
        intro x hx
        obtain ⟨e, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact (hq _ _ (hen e)).1) (by rw [hlen]; exact hk) (10 * c.val + e.val)
      have he := e.isLt
      have h6 : mk6.testBit (10 * c.val + e.val) = false := by
        have : ∀ c : Fin 6, ∀ e < 9, mk6.testBit (10 * c.val + e) = false := by decide
        exact this c e.val (by omega)
      change decide _ = (mk6 ||| _).testBit _
      rw [Nat.testBit_or, h6, Bool.false_or, Bool.eq_iff_iff, h5]
      have h7 := (hq _ _ (hen e)).2 c
      constructor
      · intro h
        refine ⟨e.val, by rw [hlen]; exact he, by omega, ?_⟩
        rw [List.getElem_ofFn, Nat.add_sub_cancel, h7]; exact h
      · rintro ⟨e', he', a, b⟩
        have : e' = e.val := by rw [hlen] at he'; omega
        subst this
        rw [List.getElem_ofFn, Nat.add_sub_cancel, h7] at b; exact b

end BFS
