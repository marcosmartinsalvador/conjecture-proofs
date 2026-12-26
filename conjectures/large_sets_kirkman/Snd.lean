import conjectures.large_sets_kirkman.Chk
import conjectures.large_sets_kirkman.Fam

/-! The checker is right, first part: a member that passes `Rp.ok` is a `Mem`. -/
namespace Kirk
namespace Chk

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
theorem beq_ff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← not_iff_not, Bool.not_eq_false, beq_iff, not_not]
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.ble_eq
theorem or_iff {a b : Bool} : br a true b = true ↔ a = true ∨ b = true := by cases a <;> simp [br]
theorem or_ff {a b : Bool} : br a true b = false ↔ a = false ∧ b = false := by cases a <;> simp [br]
theorem br_ff {b y : Bool} : br b false y = true ↔ b = false ∧ y = true := by cases b <;> simp [br]

/-- the sizes are as they should be -/
structure Sz.Ok (S : Sz) : Prop where
  v : 0 < S.v
  s : S.s < 2 * S.v
  N : 2 * S.v * S.k + S.s ≤ 511

variable {S : Sz}
theorem Sz.w_eq : S.w = 2 * S.v := rfl
theorem Sz.n0_eq : S.n0 = 2 * S.v * S.k := rfl
theorem Sz.N_eq : S.N = 2 * S.v * S.k + S.s := rfl
theorem Sz.g_eq (x : ℕ) : S.g x = x / (2 * S.v) := rfl

theorem gk (h : S.Ok) {x : ℕ} (hx : x < 2 * S.v * S.k + S.s) : x / (2 * S.v) ≤ S.k := by
  have := h.s
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
theorem gk' (h : S.Ok) {x : ℕ} : S.k ≤ x / (2 * S.v) ↔ 2 * S.v * S.k ≤ x := by
  rw [Nat.le_div_iff_mul_le (by have := h.v; omega), Nat.mul_comm]
theorem glt (h : S.Ok) {x : ℕ} : x / (2 * S.v) < S.k ↔ x < 2 * S.v * S.k := by
  have := gk' h (x := x); omega

theorem tb_full (n y : ℕ) : (full n).testBit y = decide (y < n) := by
  unfold full; exact Nat.testBit_two_pow_sub_one n y
theorem tb_one (a y : ℕ) : (Nat.shiftLeft 1 a).testBit y = decide (a = y) := by
  have : Nat.shiftLeft 1 a = 2 ^ a := Nat.one_shiftLeft a
  rw [this, Nat.testBit_two_pow]
theorem tb_G (h : S.Ok) (g y : ℕ) : (G S g).testBit y = decide (y / (2 * S.v) = g) := by
  have hv := h.v
  have e : G S g = (2 ^ (2 * S.v) - 1) <<< (2 * S.v * g) := rfl
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1) (by rw [Nat.add_mul, Nat.mul_comm g]; omega)
  · rintro rfl
    have := Nat.div_add_mod y (2 * S.v)
    have := Nat.mod_lt y (show 0 < 2 * S.v by omega)
    omega

/-- the kind and the group of a member fit -/
def Typ (S : Sz) (t : Bool) (r : ℕ) : Prop := (t = true ∧ S.s ≠ 0 ∧ r < S.k) ∨ (t = false ∧ ((S.s = 0 ∧ r < S.k) ∨ (S.s ≠ 0 ∧ r = S.k)))

theorem mask_iff (h : S.Ok) {t : Bool} {r x y : ℕ} (ht : Typ S t r) (hx : x < 2 * S.v * S.k + S.s) :
    (mask S t r x).testBit y = true ↔ y < 2 * S.v * S.k + S.s ∧ Al S.v S.k t r x y := by
  have hy1 := gk' h (x := y)
  have hy2 := glt h (x := y)
  have hy3 : y < 2 * S.v * S.k + S.s → y / (2 * S.v) ≤ S.k := fun a => gk h a
  have hx1 := gk h hx
  have hx2 := glt h (x := x)
  rcases ht with ⟨rfl, hs, hr⟩ | ⟨rfl, ht⟩
  · by_cases hc : x / (2 * S.v) = r ∨ x / (2 * S.v) = S.k
    · have e : mask S true r x = Nat.xor (full S.n0) (G S r) := by
        have : br (Nat.beq (S.g x) r) true (Nat.beq (S.g x) S.k) = true := by rw [or_iff, beq_iff, beq_iff]; exact hc
        simp only [mask, nm, this]
      have e' : ∀ a b : ℕ, (Nat.xor a b).testBit y = ((a.testBit y) ^^ (b.testBit y)) := fun a b => Nat.testBit_xor a b y
      rw [e, e', tb_full, tb_G h, S.n0_eq, bne_iff_ne]
      simp only [Al, ite_true, ne_eq, decide_eq_decide]
      constructor
      · intro h1
        have h2 : y < 2 * S.v * S.k ∧ y / (2 * S.v) ≠ r := by
          by_contra hh; apply h1; constructor <;> intro h3 <;> omega
        exact ⟨by omega, fun h => by subst h; omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩ h4; omega
    · have e : mask S true r x = Nat.xor (full S.N) (Nat.shiftLeft 1 x) := by
        have : br (Nat.beq (S.g x) r) true (Nat.beq (S.g x) S.k) = false := by
          rw [← Bool.not_eq_true, or_iff, beq_iff, beq_iff]; exact hc
        simp only [mask, nm, this]
      have e' : ∀ a b : ℕ, (Nat.xor a b).testBit y = ((a.testBit y) ^^ (b.testBit y)) := fun a b => Nat.testBit_xor a b y
      rw [e, e', tb_full, tb_one, S.N_eq, bne_iff_ne]
      simp only [Al, ite_true, ne_eq, decide_eq_decide]
      constructor
      · intro h1; exact ⟨by omega, by omega, fun h => hc h.1⟩
      · rintro ⟨h1, h2, h3⟩ h4; omega
  · by_cases hc : x / (2 * S.v) = r
    · have e : mask S false r x = 0 := by
        have : Nat.beq (S.g x) r = true := beq_iff.mpr hc
        simp only [mask, nm, this]
      rw [e, Nat.zero_testBit]
      simp [Al, hc]
    · have c1 : Nat.beq (S.g x) r = false := beq_ff.mpr hc
      have e' : ∀ a b : ℕ, (Nat.xor a b).testBit y = ((a.testBit y) ^^ (b.testBit y)) := fun a b => Nat.testBit_xor a b y
      rcases ht with ⟨hs, hr⟩ | ⟨hs, rfl⟩
      · have c2 : Nat.beq r S.k = false := beq_ff.mpr (by omega)
        have e : mask S false r x = Nat.xor (Nat.xor (full S.n0) (G S (S.g x))) (G S r) := by simp only [mask, nm, c1, c2]
        rw [e, e', e', tb_full, tb_G h, tb_G h, S.n0_eq, S.g_eq]
        have := Nat.zero_testBit y
        by_cases a1 : y < 2 * S.v * S.k <;> by_cases a2 : y / (2 * S.v) = x / (2 * S.v) <;> by_cases a3 : y / (2 * S.v) = r <;> simp [a1, a2, a3, Al] <;> omega
      · have c2 : Nat.beq S.k S.k = true := beq_iff.mpr rfl
        have e : mask S false S.k x = Nat.xor (Nat.xor (full S.n0) (G S (S.g x))) 0 := by simp only [mask, nm, c1, c2]
        rw [e, e', e', tb_full, tb_G h, S.n0_eq, S.g_eq]
        by_cases a1 : y < 2 * S.v * S.k <;> by_cases a2 : y / (2 * S.v) = x / (2 * S.v) <;> simp [a1, a2, Al] <;> omega

theorem msb_iff {t : Bool} {r c x : ℕ} : msb S t r c x = true ↔ Ms S.v S.k t r c x := by
  have e1 : Nat.ble S.n0 (Nat.mul 2 c) = true ↔ S.v * S.k ≤ c := by
    rw [ble_iff, S.n0_eq, Nat.mul_eq, Nat.mul_assoc]; omega
  have e2 : Nat.ble S.n0 (Nat.mul 2 c) = false ↔ c < S.v * S.k := by rw [← not_iff_not, Bool.not_eq_false, e1, not_lt]
  cases t
  · have : msb S false r c x = br (Nat.beq (S.g x) r) true (br (Nat.beq (S.g x) (Nat.div c S.v)) true (Nat.beq (Nat.div c S.v) r)) := rfl
    rw [this, or_iff, or_iff, beq_iff, beq_iff, beq_iff]
    simp only [Ms, Bool.false_eq_true, ite_false]; rfl
  · have : msb S true r c x = br (Nat.ble S.n0 (Nat.mul 2 c)) (br (Nat.beq (S.g x) r) true (Nat.beq (S.g x) S.k)) (Nat.beq (Nat.div c S.v) r) := rfl
    rw [this, br_iff, or_iff, beq_iff, beq_iff, beq_iff, e1, e2]
    simp only [Ms, ite_true]; exact or_comm

/-- the class number `i` of a list, as a map -/
def cl (ps : List ℕ) (i x : ℕ) : ℕ := E (ps.getD i 0) x
theorem cl_zero (p : ℕ) (ps : List ℕ) (x : ℕ) : cl (p :: ps) 0 x = E p x := rfl
theorem cl_succ (p : ℕ) (ps : List ℕ) (i x : ℕ) : cl (p :: ps) (i + 1) x = cl ps i x := rfl

/-- `y` is in the triple of `x` -/
def On (ps : List ℕ) (i x y : ℕ) : Prop := cl ps i x ≠ x ∧ (y = cl ps i x ∨ y = cl ps i (cl ps i x))

theorem acc_or (acc a b y : ℕ) : (Nat.lor acc (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))).testBit y = true ↔ acc.testBit y = true ∨ y = a ∨ y = b := by
  have : Nat.lor acc (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) = acc ||| (Nat.shiftLeft 1 a ||| Nat.shiftLeft 1 b) := rfl
  rw [this, Nat.testBit_or, Nat.testBit_or, tb_one, tb_one, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, @eq_comm _ a, @eq_comm _ b]
theorem acc_and {acc a b : ℕ} (h : Nat.land acc (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) = 0) : acc.testBit a = false ∧ acc.testBit b = false := by
  have e : Nat.land acc (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) = acc &&& (Nat.shiftLeft 1 a ||| Nat.shiftLeft 1 b) := rfl
  rw [e] at h
  have h1 := congrArg (fun n => n.testBit a) h
  have h2 := congrArg (fun n => n.testBit b) h
  simp only [Nat.testBit_and, Nat.testBit_or, tb_one, Nat.zero_testBit, decide_true, Bool.true_or, Bool.or_true, Bool.and_true] at h1 h2
  exact ⟨h1, h2⟩

theorem row_ok {t : Bool} {r x z : ℕ} (ps : List ℕ) : ∀ {c acc : ℕ}, row S t r x z ps c acc = true →
    c + ps.length = Kc S.v S.k t ∧
    (∀ i < ps.length, (cl ps i x = x ∧ Ms S.v S.k t r (c + i) x) ∨ (cl ps i x ≠ x ∧ ¬ Ms S.v S.k t r (c + i) x ∧ cl ps i (cl ps i (cl ps i x)) = x ∧
      E z (cl ps i x) = cl ps i (cl ps i x) ∧ E z (cl ps i (cl ps i x)) = cl ps i x)) ∧
    (∀ y, acc.testBit y = true → (mask S t r x).testBit y = true) ∧
    (∀ i < ps.length, ∀ y, On ps i x y → acc.testBit y = false ∧ (mask S t r x).testBit y = true) ∧
    (∀ y, (mask S t r x).testBit y = true → acc.testBit y = true ∨ ∃ i < ps.length, On ps i x y) ∧
    (∀ i < ps.length, ∀ j < ps.length, ∀ y, On ps i x y → On ps j x y → i = j) := by
  induction ps with
  | nil =>
    intro c acc h
    have h : an (Nat.beq c (nm t (Nat.add (Nat.mul S.v S.k) 4) (Nat.mul S.v S.k))) (Nat.beq acc (mask S t r x)) = true := h
    rw [an_iff, beq_iff, beq_iff] at h
    obtain ⟨h1, rfl⟩ := h
    refine ⟨?_, by simp, fun y h => h, by simp, fun y h => .inl h, by simp⟩
    rw [h1]; cases t <;> rfl
  | cons p ps ih =>
    intro c acc h
    have h : br (Nat.beq (E p x) x) (an (msb S t r c x) (row S t r x z ps (c + 1) acc))
      (br (msb S t r c x) false
        (an (Nat.beq (E p (E p (E p x))) x) (an (Nat.beq (E z (E p x)) (E p (E p x))) (an (Nat.beq (E z (E p (E p x))) (E p x))
          (an (Nat.beq (Nat.land acc (Nat.lor (Nat.shiftLeft 1 (E p x)) (Nat.shiftLeft 1 (E p (E p x))))) 0)
            (row S t r x z ps (c + 1) (Nat.lor acc (Nat.lor (Nat.shiftLeft 1 (E p x)) (Nat.shiftLeft 1 (E p (E p x)))))))))))  = true := h
    rw [br_iff, beq_iff, beq_ff, an_iff, br_ff, an_iff, an_iff, an_iff, an_iff, beq_iff, beq_iff, beq_iff, beq_iff, msb_iff] at h
    have sh : ∀ i, c + 1 + i = c + (i + 1) := fun i => by omega
    have os : ∀ i y, On (p :: ps) (i + 1) x y ↔ On ps i x y := fun i y => Iff.rfl
    have oz : ∀ y, On (p :: ps) 0 x y ↔ E p x ≠ x ∧ (y = E p x ∨ y = E p (E p x)) := fun y => Iff.rfl
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih h3
      refine ⟨by rw [List.length_cons]; omega, ?_, i3, ?_, ?_, ?_⟩
      · rintro (_ | i) hi
        · exact .inl ⟨h1, h2⟩
        · have := i2 i (by simpa using hi); rwa [sh] at this
      · rintro (_ | i) hi y hy
        · exact absurd h1 hy.1
        · exact i4 i (by simpa using hi) y hy
      · intro y hy
        rcases i5 y hy with h | ⟨i, hi, h⟩
        · exact .inl h
        · exact .inr ⟨i + 1, by simpa using hi, h⟩
      · rintro (_ | i) hi (_ | j) hj y h h'
        · rfl
        · exact absurd h1 h.1
        · exact absurd h1 h'.1
        · rw [i6 i (by simpa using hi) j (by simpa using hj) y h h']
    · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih h7
      have h6 := acc_and h6
      have h2 : ¬ Ms S.v S.k t r c x := fun h => by rw [msb_iff.mpr h] at h2; cases h2
      refine ⟨by rw [List.length_cons]; omega, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (_ | i) hi
        · exact .inr ⟨h1, h2, h3, h4, h5⟩
        · have := i2 i (by simpa using hi); rwa [sh] at this
      · exact fun y hy => i3 y ((acc_or _ _ _ _).mpr (.inl hy))
      · rintro (_ | i) hi y hy
        · refine ⟨?_, i3 y ((acc_or _ _ _ _).mpr (.inr hy.2))⟩
          rcases hy.2 with h | h
          · rw [h]; exact h6.1
          · rw [h]; exact h6.2
        · obtain ⟨g1, g2⟩ := i4 i (by simpa using hi) y hy
          refine ⟨?_, g2⟩
          rw [← Bool.not_eq_true] at g1 ⊢
          exact fun h => g1 ((acc_or _ _ _ _).mpr (.inl h))
      · intro y hy
        rcases i5 y hy with h | ⟨i, hi, h⟩
        · rcases (acc_or _ _ _ _).mp h with h | h
          · exact .inl h
          · exact .inr ⟨0, by simp, h1, h⟩
        · exact .inr ⟨i + 1, by simpa using hi, h⟩
      · have key : ∀ j < ps.length, ∀ y, On (p :: ps) 0 x y → On ps j x y → False := by
          intro j hj y h h'
          have h1 := (i4 j hj y h').1
          have h2 := (acc_or acc (E p x) (E p (E p x)) y).mpr (.inr h.2)
          rw [h1] at h2; cases h2
        rintro (_ | i) hi (_ | j) hj y h h'
        · rfl
        · exact (key j (by simpa using hj) y h h').elim
        · exact (key i (by simpa using hi) y h' h).elim
        · rw [i6 i (by simpa using hi) j (by simpa using hj) y h h']

theorem Rp.mem (h : S.Ok) {R : Rp} (ht : Typ S R.t R.r) (hR : R.ok S = true) : Mem S.v S.k S.s R.t R.r (cl R.p) (fun x y => E (R.z.get x) y) := by
  have H := fun {x} (hx : x < 2 * S.v * S.k + S.s) => row_ok R.p (T.all_get hR (i := x) hx)
  have lp : 2 * S.v * S.k + S.s ≠ 0 → R.p.length = Kc S.v S.k R.t := fun h0 => by
    have := (H (Nat.pos_of_ne_zero h0)).1; omega
  have key : ∀ {c x}, c < Kc S.v S.k R.t → x < 2 * S.v * S.k + S.s → ¬ Ms S.v S.k R.t R.r c x → cl R.p c x ≠ x ∧ cl R.p c (cl R.p c (cl R.p c x)) = x ∧
      E (R.z.get x) (cl R.p c x) = cl R.p c (cl R.p c x) ∧ E (R.z.get x) (cl R.p c (cl R.p c x)) = cl R.p c x ∧
      cl R.p c x < 2 * S.v * S.k + S.s ∧ Al S.v S.k R.t R.r x (cl R.p c x) := by
    intro c x hc hx hm
    have hc : c < R.p.length := by rw [lp (by omega)]; exact hc
    obtain ⟨-, h2, -, h4, -, -⟩ := H hx
    rcases h2 c hc with h' | h'
    · rw [Nat.zero_add] at h'; exact absurd h'.2 hm
    · have := (mask_iff h ht hx).mp (h4 c hc _ ⟨h'.1, .inl rfl⟩).2
      exact ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2, this.1, this.2⟩
  have onm : ∀ {c x y}, c < Kc S.v S.k R.t → x < 2 * S.v * S.k + S.s → On R.p c x y → ¬ Ms S.v S.k R.t R.r c x := by
    intro c x y hc hx ho hm
    have hc : c < R.p.length := by rw [lp (by omega)]; exact hc
    rcases (H hx).2.1 c hc with h' | h'
    · exact ho.1 h'.1
    · rw [Nat.zero_add] at h'; exact h'.2.1 hm
  refine ⟨fun a b c => (key a b c).2.2.2.2.1, fun a b c => (key a b c).1, fun a b c => (key a b c).2.1, ?_, fun a b c => (key a b c).2.2.2.2.2,
    fun a b c => ⟨(key a b c).2.2.1, (key a b c).2.2.2.1⟩, ?_, ?_⟩
  · intro c x hc hx hm
    have k := key hc hx hm
    refine onm (y := cl R.p c (cl R.p c x)) hc k.2.2.2.2.1 ⟨fun e => k.1 ?_, .inl rfl⟩
    have := k.2.1
    rw [e, e] at this; exact this
  · intro x y hx hy ha
    rcases (H hx).2.2.2.2.1 y ((mask_iff h ht hx).mpr ⟨hy, ha⟩) with h' | ⟨c, hc, h'⟩
    · rw [Nat.zero_testBit] at h'; cases h'
    · have hc : c < Kc S.v S.k R.t := by rw [← lp (by omega)]; exact hc
      exact ⟨c, hc, onm hc hx h', h'.2⟩
  · intro c c' x y hc hc' hx hm hm' hy hy'
    have l := lp (by omega)
    exact (H hx).2.2.2.2.2 c (by omega) c' (by omega) y ⟨(key hc hx hm).1, hy⟩ ⟨(key hc' hx hm').1, hy'⟩
end Chk
end Kirk
