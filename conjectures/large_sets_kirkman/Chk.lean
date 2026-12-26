import Mathlib.Tactic

/-! The checker for a block: small functions with bare recursors, run by Lean's kernel. -/
namespace Kirk
namespace Chk
noncomputable section

/-- `b && x` -/
def an (b x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false x b
/-- `if b then x else y` -/
def br (b x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x b
/-- entry `i` of a row: 9 bits each, after a header of 64 bits -/
def E (r i : ℕ) : ℕ := Nat.land (Nat.shiftRight r (Nat.add 64 (Nat.mul 9 i))) 511
/-- all `i < n` -/
def al (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => an (f i) ih) n

/-- A table; the place is found by its binary digits, lowest first. -/
inductive T (α : Type) | l (a : α) | n (x y : T α)
def T.get {α : Type} (t : T α) : ℕ → α :=
  T.rec (motive := fun _ => ℕ → α) (fun a _ => a)
    (fun _ _ f g i => Bool.rec (motive := fun _ => α) (f (Nat.div i 2)) (g (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 1)) t
def T.go {α : Type} (N : ℕ) (f : ℕ → α → Bool) (t : T α) : ℕ → ℕ → Bool :=
  T.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a i s => an (Nat.ble N (Nat.add i s)) (f i a))
    (fun _ _ g h i s => an (g i (Nat.mul 2 s)) (h (Nat.add i s) (Nat.mul 2 s))) t
/-- all places `i < N` -/
def T.all {α : Type} (N : ℕ) (f : ℕ → α → Bool) (t : T α) : Bool := t.go N f 0 1

theorem an_iff {b x : Bool} : an b x = true ↔ b = true ∧ x = true := by cases b <;> simp [an]
theorem br_iff {b x y : Bool} : br b x y = true ↔ (b = true ∧ x = true) ∨ (b = false ∧ y = true) := by cases b <;> simp [br]
theorem E_lt (r i : ℕ) : E r i < 512 := by
  have : E r i ≤ 511 := Nat.and_le_right
  omega
theorem al_iff {n : ℕ} {f : ℕ → Bool} : al n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [al]
  | succ n ih =>
    have : al (n + 1) f = an (f n) (al n f) := rfl
    rw [this, an_iff, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      exacts [h' i h1, h]
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩
theorem T.go_get {α : Type} {N : ℕ} {f : ℕ → α → Bool} (t : T α) : ∀ {a s : ℕ}, t.go N f a s = true → ∀ i, i * s + a < N → f (i * s + a) (t.get i) = true := by
  induction t with
  | l x =>
    intro a s h i hi
    have h : an (Nat.ble N (a + s)) (f a x) = true := h
    rw [an_iff] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    have : i = 0 := by
      rcases i with _ | i
      · rfl
      · have : (i + 1) * s = i * s + s := by ring
        omega
    subst this
    rw [Nat.zero_mul, Nat.zero_add]
    exact h.2
  | n x y hx hy =>
    intro a s h i hi
    have h : an (x.go N f a (2 * s)) (y.go N f (a + s) (2 * s)) = true := h
    rw [an_iff] at h
    have e : (T.n x y).get i = Bool.rec (motive := fun _ => α) (x.get (i / 2)) (y.get (i / 2)) (Nat.beq (i % 2) 1) := rfl
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · have h3 : i = 2 * (i / 2) := by omega
      have h4 : i / 2 * (2 * s) + a = i * s + a := by conv_rhs => rw [h3]
                                                      ring
      rw [e, h2, ← h4]
      exact hx h.1 _ (by omega)
    · have h3 : i = 2 * (i / 2) + 1 := by omega
      have h4 : i / 2 * (2 * s) + (a + s) = i * s + a := by conv_rhs => rw [h3]
                                                            ring
      rw [e, h2, ← h4]
      exact hy h.2 _ (by omega)
theorem T.all_get {α : Type} {N : ℕ} {f : ℕ → α → Bool} {t : T α} (h : t.all N f = true) {i : ℕ} (hi : i < N) : f i (t.get i) = true := by
  simpa using t.go_get h i (by omega)

/-- the sizes: `v`, `k`, `s` as in `Fam`, and `w = 2 v` -/
structure Sz where
  v : ℕ
  k : ℕ
  s : ℕ
def Sz.w (S : Sz) : ℕ := Nat.mul 2 S.v
def Sz.n0 (S : Sz) : ℕ := Nat.mul S.w S.k
def Sz.N (S : Sz) : ℕ := Nat.add S.n0 S.s
def Sz.g (S : Sz) (x : ℕ) : ℕ := Nat.div x S.w

/-- the points of the group `g` -/
def G (S : Sz) (g : ℕ) : ℕ := Nat.shiftLeft (Nat.sub (Nat.pow 2 S.w) 1) (Nat.mul S.w g)
def nm (b : Bool) (x y : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) y x b
def full (n : ℕ) : ℕ := Nat.sub (Nat.pow 2 n) 1

/-- all partners of `x` in a member (`t`: second kind, `r`: its group) -/
def mask (S : Sz) (t : Bool) (r x : ℕ) : ℕ :=
  nm t (nm (br (Nat.beq (S.g x) r) true (Nat.beq (S.g x) S.k)) (Nat.xor (full S.n0) (G S r)) (Nat.xor (full S.N) (Nat.shiftLeft 1 x)))
    (nm (Nat.beq (S.g x) r) 0 (Nat.xor (Nat.xor (full S.n0) (G S (S.g x))) (nm (Nat.beq r S.k) 0 (G S r))))

/-- the class `c` misses `x` -/
def msb (S : Sz) (t : Bool) (r c x : ℕ) : Bool :=
  br t (br (Nat.ble S.n0 (Nat.mul 2 c)) (br (Nat.beq (S.g x) r) true (Nat.beq (S.g x) S.k)) (Nat.beq (Nat.div c S.v) r))
    (br (Nat.beq (S.g x) r) true (br (Nat.beq (S.g x) (Nat.div c S.v)) true (Nat.beq (Nat.div c S.v) r)))

/-- one point `x` with all classes; `z`: the row of third points -/
def row (S : Sz) (t : Bool) (r x z : ℕ) (ps : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun c acc => an (Nat.beq c (nm t (Nat.add (Nat.mul S.v S.k) 4) (Nat.mul S.v S.k))) (Nat.beq acc (mask S t r x)))
    (fun p _ ih c acc => br (Nat.beq (E p x) x) (an (msb S t r c x) (ih (Nat.succ c) acc))
      (br (msb S t r c x) false
        (an (Nat.beq (E p (E p (E p x))) x) (an (Nat.beq (E z (E p x)) (E p (E p x))) (an (Nat.beq (E z (E p (E p x))) (E p x))
          (an (Nat.beq (Nat.land acc (Nat.lor (Nat.shiftLeft 1 (E p x)) (Nat.shiftLeft 1 (E p (E p x))))) 0)
            (ih (Nat.succ c) (Nat.lor acc (Nat.lor (Nat.shiftLeft 1 (E p x)) (Nat.shiftLeft 1 (E p (E p x)))))))))))) ps

/-- a member written out: second kind or not, its group, the classes, the third points, some symmetries (their number and the maps) -/
structure Rp where
  t : Bool
  r : ℕ
  p : List ℕ
  z : T ℕ
  n : ℕ
  h : T ℕ
def Rp.ok (S : Sz) (R : Rp) : Bool := R.z.all S.N fun x z => row S R.t R.r x z R.p 0 0

/-- the member `m`: it goes to the written-out member `j` by the map `a`, with inverse `b` -/
structure Mb where
  j : ℕ
  a : ℕ
  b : ℕ
/-- a map of the points that keeps the groups, and its inverse -/
def prm (S : Sz) (a b : ℕ) : Bool :=
  al S.N fun x => an (Nat.blt (E a x) S.N) (an (Nat.beq (E b (E a x)) x) (Nat.beq (S.g (E a (Nat.mul S.w (S.g x)))) (S.g (E a x))))
def prm2 (S : Sz) (a b : ℕ) : Bool := an (prm S a b) (an (prm S b a) (br (Nat.beq S.s 0) true (Nat.beq (S.g (E a S.n0)) S.k)))
def Sz.M (S : Sz) : ℕ := Nat.add S.n0 (nm (Nat.beq S.s 0) 0 1)
def Mb.ok (S : Sz) (R : T Rp) (m : ℕ) (b : Mb) : Bool :=
  an (prm2 S b.a b.b) (an (Nat.beq (S.g (E b.a m)) (R.get b.j).r) (br (R.get b.j).t (br (Nat.beq S.s 0) false (Nat.blt m S.n0)) (br (Nat.beq S.s 0) true (Nat.beq m S.n0))))

/-- the point `x`: the third point of `x`, `y` in the member `m` determines `m`; `W`: a table that gives it back -/
def sep (S : Sz) (R : T Rp) (B : T Mb) (x : ℕ) (W : T ℕ) : Bool :=
  B.all S.M fun m b => (fun zr => W.all S.N fun y wr => (fun q => br (Nat.beq q 511) true (Nat.beq (E wr (E b.b q)) m)) (E zr (E b.a y))) ((R.get b.j).z.get (E b.a x))

/-- `h` is a symmetry of the written-out member -/
def aut (S : Sz) (R : Rp) (h : ℕ) : Bool :=
  R.z.all S.N fun x z => (fun z' => al S.N fun y => br (Nat.beq (E z y) 511) true (Nat.beq (E z' (E h y)) (E h (E z y)))) (R.z.get (E h x))
def Rp.auts (S : Sz) (R : Rp) : Bool := br (Nat.beq R.n 0) true (R.h.all R.n fun _ h => aut S R h)

/-- a symmetry: the map of the points with its inverse, the map of the members with its inverse, and for each member the number of a symmetry of the written-out member (511: identity) -/
structure Gn where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
def Gn.ok (S : Sz) (R : T Rp) (B : T Mb) (g : Gn) : Bool :=
  an (prm2 S g.a g.b) (an (al S.M fun m => an (Nat.blt (E g.c m) S.M) (an (Nat.beq (E g.d (E g.c m)) m) (an (Nat.blt (E g.d m) S.M) (an (Nat.beq (E g.c (E g.d m)) m)
      (Nat.beq (S.g (E g.c m)) (S.g (E g.a (Nat.mul S.w (S.g m)))))))))
    (B.all S.M fun m b => (fun b' => (fun i => an (Nat.beq b'.j b.j) (br (Nat.beq i 511) (al S.N fun x => Nat.beq (E b'.a (E g.a x)) (E b.a x))
      (an (Nat.blt i (R.get b.j).n) ((fun h => al S.N fun x => Nat.beq (E b'.a (E g.a x)) (E h (E b.a x))) ((R.get b.j).h.get i))))) (E g.e m)) (B.get (E g.c m))))

/-- all points are reached from the points in `acc`; each step: number of the symmetry, and a point that is there already -/
def orb (S : Sz) (gs : T Gn) (st : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun acc => Nat.beq acc (full S.N))
    (fun p _ ih acc => an (Nat.testBit acc p.2) (ih (Nat.lor acc (Nat.shiftLeft 1 (E (gs.get p.1).a p.2))))) st
end
end Chk
end Kirk
