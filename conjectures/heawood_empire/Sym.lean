import conjectures.heawood_empire.Explicit

/-! # One whole map with a rotation of order `k`, as a few long numbers

The borders are the pairs `(d, s)` with `d < q` and `s` modulo `k`; the rotation is `s ↦ s + 1`.
The borders that leave one country stand in one row (`stt c, stt c + 1, …`), in the order in which they follow round it.
The first `cl` classes of empires have `k` empires each, moved round by the rotation; the last `f` empires stay in place. -/

open Function

namespace HeawoodEmpire

structure Sym where
  k : ℕ
  cl : ℕ
  f : ℕ
  m : ℕ
  q : ℕ
  /-- `2 ^ b` is more than the number of rows and of borders -/
  b : ℕ
  /-- digits per entry in the two long numbers -/
  w : ℕ
  wc : ℕ
  /-- per border: the same border from the other side (`2 ^ 14`), the shift (`2 ^ 7`), the country -/
  X : ℕ
  /-- per country: first border (`2 ^ 14`), a border to a country nearer to the first one (`2 ^ 14`), how far, the turn -/
  Y : ℕ
  /-- a closed walk with shift 1 -/
  P : List ℕ

namespace Sym
variable (T : Sym)

def n : ℕ := T.cl * T.k + T.f
def nc : ℕ := (T.cl + T.f) * T.m
def x (d : ℕ) : ℕ := (T.X >>> (T.w * d)) &&& (2 ^ T.w - 1)
def y (c : ℕ) : ℕ := (T.Y >>> (T.wc * c)) &&& (2 ^ T.wc - 1)
def r (d : ℕ) : ℕ := T.x d % 2 ^ 14
def v (d : ℕ) : ℕ := T.x d / 2 ^ 14 % 2 ^ 7
def c (d : ℕ) : ℕ := T.x d / 2 ^ 21
def stt (c : ℕ) : ℕ := T.y c % 2 ^ 14
def con (c : ℕ) : ℕ := T.y c / 2 ^ 14 % 2 ^ 14
def ht (c : ℕ) : ℕ := T.y c / 2 ^ 28 % 2 ^ 7
def tu (c : ℕ) : ℕ := T.y c / 2 ^ 35
def last (d : ℕ) : Bool := Nat.beq (d + 1) (T.stt (T.c d + 1))
/-- The next border round the same country, and its shift. -/
def sg (d : ℕ) : ℕ := bif T.last d then T.stt (T.c d) else d + 1
def u (d : ℕ) : ℕ := bif T.last d then T.tu (T.c d) else 0
def nx (d : ℕ) : ℕ := T.sg (T.r d)
def a (d : ℕ) : ℕ := T.v d + T.u (T.r d)

def okD (d : ℕ) : Bool := Nat.ble T.q d ||
  (Nat.blt (T.r d) T.q && Nat.blt (T.c d) T.nc && Nat.beq (T.r (T.r d)) d &&
    Nat.beq ((T.v d + T.v (T.r d)) % T.k) 0 && !(Nat.beq (T.r d) d && Nat.beq (T.v d % T.k) 0) &&
    Nat.blt (T.sg d) T.q && Nat.beq (T.c (T.sg d)) (T.c d) &&
    (Nat.beq (T.stt (T.c d)) d || (Nat.blt 0 d && Nat.beq (T.c (d - 1)) (T.c d) && !(Nat.beq d (T.stt (T.c d + 1))))) &&
    Nat.beq (T.nx (T.nx (T.nx d))) d && Nat.beq ((T.a d + T.a (T.nx d) + T.a (T.nx (T.nx d))) % T.k) 0 &&
    !(Nat.beq (T.nx d) d && Nat.beq (T.a d % T.k) 0))
def okC (c : ℕ) : Bool := Nat.ble T.nc c ||
  (Nat.blt (T.stt c) T.q && Nat.beq (T.c (T.stt c)) c &&
    (bif Nat.blt (c / T.m) T.cl then Nat.beq (T.tu c) 0 else Nat.beq (Nat.gcd (T.tu c) T.k) 1) &&
    (Nat.beq c 0 || (Nat.blt (T.con c) T.q && Nat.beq (T.c (T.con c)) c && Nat.blt (T.ht (T.c (T.r (T.con c)))) (T.ht c))))
/-- which joins a border makes: from class `i` to column `j` -/
def col (d : ℕ) : ℕ := bif Nat.blt (T.c (T.r d) / T.m) T.cl then T.c (T.r d) / T.m * T.k + T.v d % T.k
  else T.cl * T.k + (T.c (T.r d) / T.m - T.cl)
def ky (d : ℕ) : ℕ := bif Nat.blt d T.q then 2 ^ (T.c d / T.m * T.n + T.col d) else 0
def dg (i : ℕ) : ℕ := bif Nat.blt i T.cl then 2 ^ (i * T.n + i * T.k) else
  bif Nat.blt i (T.cl + T.f) then ((2 ^ (T.cl * T.k) - 1) ||| 2 ^ (T.cl * T.k + (i - T.cl))) <<< (i * T.n) else 0
/-- where a walk along the borders of `P` ends -/
def walk : List ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | [], p => some p
  | d :: l, p => bif Nat.blt d T.q && Nat.beq (T.c d) p.1 then walk l (T.c (T.r d), p.2 + T.v d) else none

def ok : Bool := Nat.blt 0 T.q && Nat.blt 0 T.m && Nat.blt 0 T.k && Nat.ble T.q (2 ^ T.b) && Nat.ble T.nc (2 ^ T.b) &&
  allN T.okD T.b 0 && allN T.okC T.b 0 &&
  Nat.beq (orN T.ky T.b 0 ||| orN T.dg T.b 0) (2 ^ ((T.cl + T.f) * T.n) - 1) &&
  (match T.walk T.P (0, 0) with
    | some p => Nat.beq p.1 0 && Nat.beq (p.2 % T.k) (1 % T.k)
    | none => false) &&
  Nat.blt 3 (T.q * T.k) && Nat.beq ((T.q * T.k + 6 * (T.n * T.m)) % 12) 0 && Nat.blt (T.q * T.k) (T.n * (T.n - 1) + 12)

variable {T}

/-- the empire of class `i` at place `s` -/
def emp (T : Sym) (i : ℕ) (s : ZMod T.k) : ℕ := if i < T.cl then i * T.k + s.val else T.cl * T.k + (i - T.cl)

theorem emp_lt (k0 : 0 < T.k) {i : ℕ} (h : i < T.cl + T.f) (s : ZMod T.k) : T.emp i s < T.n := by
  haveI : NeZero T.k := ⟨k0.ne'⟩
  have := s.val_lt
  unfold emp n
  split_ifs with h1
  · have : (i + 1) * T.k ≤ T.cl * T.k := Nat.mul_le_mul_right _ h1
    have e : (i + 1) * T.k = i * T.k + T.k := by ring
    omega
  · omega

theorem emp_inj (k0 : 0 < T.k) {i j : ℕ} {s t : ZMod T.k} (h : T.emp i s = T.emp j t) : i = j ∧ (i < T.cl → s = t) := by
  haveI : NeZero T.k := ⟨k0.ne'⟩
  have hs := s.val_lt
  have ht := t.val_lt
  have big : ∀ i (s : ZMod T.k), i < T.cl → i * T.k + s.val < T.cl * T.k := fun i s h1 => by
    have := s.val_lt
    have : (i + 1) * T.k ≤ T.cl * T.k := Nat.mul_le_mul_right _ h1
    have e : (i + 1) * T.k = i * T.k + T.k := by ring
    omega
  unfold emp at h
  split_ifs at h with h1 h2 h2
  · have e1 := congrArg (· / T.k) h
    have e2 := congrArg (· % T.k) h
    simp only [Nat.mul_comm _ T.k, Nat.mul_add_div k0, Nat.mul_add_mod, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt ht,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht, Nat.add_zero] at e1 e2
    exact ⟨e1, fun _ => ZMod.val_injective _ e2⟩
  · have := big i s h1; omega
  · have := big j t h2; omega
  · exact ⟨by omega, fun h => absurd h h1⟩

theorem emp_sur (k0 : 0 < T.k) {i : ℕ} (h : i < T.n) : ∃ j s, j < T.cl + T.f ∧ T.emp j s = i := by
  haveI : NeZero T.k := ⟨k0.ne'⟩
  unfold n at h
  by_cases h1 : i < T.cl * T.k
  · have h2 : i / T.k < T.cl := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine ⟨i / T.k, (i : ZMod T.k), by omega, ?_⟩
    rw [emp, if_pos h2, ZMod.val_natCast, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  · refine ⟨T.cl + (i - T.cl * T.k), 0, by omega, ?_⟩
    rw [emp, if_neg (by omega)]; omega

theorem best (h : T.ok = true) : Best2 T.m T.n := by
  unfold ok at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beqN] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q0, m0⟩, k0⟩, w1⟩, w2⟩, hD⟩, hC⟩, hK⟩, hW⟩, k1⟩, k2⟩, k3⟩ := h
  haveI : NeZero T.k := ⟨k0.ne'⟩
  have z0 : ∀ x : ℕ, x % T.k = 0 ↔ (x : ZMod T.k) = 0 := fun x => by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have A : ∀ d < T.q, T.r d < T.q ∧ T.c d < T.nc ∧ T.r (T.r d) = d ∧ ((T.v d : ZMod T.k) + T.v (T.r d) = 0) ∧
      ¬(T.r d = d ∧ (T.v d : ZMod T.k) = 0) ∧ T.sg d < T.q ∧ T.c (T.sg d) = T.c d ∧
      (T.stt (T.c d) = d ∨ (0 < d ∧ T.c (d - 1) = T.c d ∧ d ≠ T.stt (T.c d + 1))) ∧
      T.nx (T.nx (T.nx d)) = d ∧ ((T.a d : ZMod T.k) + T.a (T.nx d) + T.a (T.nx (T.nx d)) = 0) ∧
      ¬(T.nx d = d ∧ (T.a d : ZMod T.k) = 0) := by
    intro d hd
    have := of_allN hD d (Nat.zero_le _) (by omega)
    simp only [okD, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beqN, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.eq_false_iff, ne_eq, z0, Nat.cast_add] at this
    rcases this with h | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    · omega
    · refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11⟩
      rcases h8 with h | ⟨⟨h, h'⟩, h''⟩
      · exact .inl h
      · exact .inr ⟨h, h', h''⟩
  have C : ∀ c < T.nc, T.stt c < T.q ∧ T.c (T.stt c) = c ∧ (c / T.m < T.cl → T.tu c = 0) ∧
      (¬c / T.m < T.cl → Nat.Coprime (T.tu c) T.k) ∧
      (c = 0 ∨ (T.con c < T.q ∧ T.c (T.con c) = c ∧ T.ht (T.c (T.r (T.con c))) < T.ht c)) := by
    intro c hc
    have := of_allN hC c (Nat.zero_le _) (by omega)
    simp only [okC, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beqN] at this
    rcases this with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · omega
    · refine ⟨h1, h2, fun h => ?_, fun h => ?_, ?_⟩
      · rw [show Nat.blt (c / T.m) T.cl = true from by simpa using h, Bool.cond_true, beqN] at h3; exact h3
      · rw [show Nat.blt (c / T.m) T.cl = false from Bool.eq_false_iff.2 (fun h' => h (by simpa using h')), Bool.cond_false, beqN] at h3
        exact h3
      · rcases h4 with h | ⟨⟨h, h'⟩, h''⟩
        · exact .inl h
        · exact .inr ⟨h, h', h''⟩
  have cl' : ∀ c < T.nc, c / T.m < T.cl + T.f := fun c hc => Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
  have nxl : ∀ d < T.q, T.nx d < T.q := fun d hd => (A _ (A d hd).1).2.2.2.2.2.1
  let rv : Fin T.q × ZMod T.k → Fin T.q × ZMod T.k := fun p => (⟨_, (A p.1 p.1.2).1⟩, p.2 + T.v p.1)
  let nx : Fin T.q × ZMod T.k → Fin T.q × ZMod T.k := fun p => (⟨_, nxl p.1 p.1.2⟩, p.2 + T.a p.1)
  have rr : ∀ p, rv (rv p) = p := fun p => Prod.ext (Fin.ext (A p.1 p.1.2).2.2.1) (by
    change p.2 + (T.v p.1 : ZMod T.k) + T.v (T.r p.1) = p.2
    rw [add_assoc, (A p.1 p.1.2).2.2.2.1, add_zero])
  -- a property that does not change along `g`, by number
  let G : (Fin T.q × ZMod T.k → Prop) → ℕ → ZMod T.k → Prop := fun g d s => ∃ h : d < T.q, g (⟨d, h⟩, s)
  have G1 : ∀ g (p : Fin T.q × ZMod T.k), g p = G g p.1 p.2 := fun g p => propext ⟨fun h => ⟨p.1.2, h⟩, fun ⟨_, h⟩ => h⟩
  have step : ∀ g : Fin T.q × ZMod T.k → Prop, (∀ p, g (rv p) = g (nx p)) → ∀ d < T.q, ∀ s, G g (T.sg d) (s + T.u d) = G g d s := by
    intro g hg d hd s
    have h1 := hg (rv (⟨d, hd⟩, s))
    rw [rr] at h1
    rw [G1 g (⟨d, hd⟩, s), G1 g (nx _)] at h1
    rw [show G g d s = _ from h1]
    change G g (T.sg d) (s + T.u d) = G g (T.sg (T.r (T.r d))) (s + T.v d + ((T.v (T.r d) + T.u (T.r (T.r d)) : ℕ) : ZMod T.k))
    rw [(A d hd).2.2.1, Nat.cast_add, ← add_assoc, add_assoc s, (A d hd).2.2.2.1, add_zero]
  have row : ∀ g : Fin T.q × ZMod T.k → Prop, (∀ p, g (rv p) = g (nx p)) → ∀ d < T.q, ∀ s, G g d s = G g (T.stt (T.c d)) s := by
    intro g hg d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd s
      rcases (A d hd).2.2.2.2.2.2.2.1 with h | ⟨h1, h2, h3⟩
      · rw [h]
      · have l : T.last (d - 1) = false := Bool.eq_false_iff.2 (fun h => h3 (by
          rw [last, beqN, h2] at h; omega))
        have h4 := step g hg (d - 1) (by omega) s
        rw [sg, u, l, Bool.cond_false, Bool.cond_false, Nat.cast_zero, add_zero, Nat.sub_add_cancel h1,
          ih (d - 1) (by omega) (by omega) s, h2] at h4
        exact h4
  let E : Darts (Fin T.q × ZMod T.k) :=
    { nxt := nx
      nxt3 := fun p => Prod.ext (Fin.ext (A p.1 p.1.2).2.2.2.2.2.2.2.2.1) (by
        change p.2 + (T.a p.1 : ZMod T.k) + T.a (T.nx p.1) + T.a (T.nx (T.nx p.1)) = p.2
        rw [add_assoc, add_assoc, ← add_assoc (T.a p.1 : ZMod T.k), (A p.1 p.1.2).2.2.2.2.2.2.2.2.2.1, add_zero])
      nxt_ne := fun p h => (A p.1 p.1.2).2.2.2.2.2.2.2.2.2.2 ⟨congrArg (fun x => x.1.1) h, by
        have h2 : p.2 + (T.a p.1 : ZMod T.k) = p.2 := congrArg (fun x => x.2) h
        simpa using h2⟩
      rev := rv
      rev_rev := rr
      rev_ne := fun p h => (A p.1 p.1.2).2.2.2.2.1 ⟨congrArg (fun x => x.1.1) h, by
        have h2 : p.2 + (T.v p.1 : ZMod T.k) = p.2 := congrArg (fun x => x.2) h
        simpa using h2⟩
      tw := fun _ => false
      tw_rev := fun _ => rfl
      root := (⟨0, q0⟩, 0)
      conn := by
        intro g h1 h2
        have R := row g (fun p => (h2 p).trans (h1 p).symm)
        have V : ∀ d < T.q, ∀ s, G g d s = G g (T.stt (T.c (T.r d))) (s + T.v d) := fun d hd s => by
          rw [← R _ (A d hd).1]
          have := h2 (⟨d, hd⟩, s)
          rw [G1 g (rv _), G1 g (_, s)] at this
          exact this.symm
        have B : ∀ t, ∀ c < T.nc, T.ht c = t → ∀ s, ∃ s', G g (T.stt c) s = G g (T.stt 0) s' := by
          intro t
          induction t using Nat.strong_induction_on with
          | _ t ih =>
            intro c hc ht s
            rcases (C c hc).2.2.2.2 with h | ⟨h3, h4, h5⟩
            · exact ⟨s, by rw [h]⟩
            · obtain ⟨s', e⟩ := ih _ (ht ▸ h5) _ (A _ (A _ h3).1).2.1 rfl (s + T.v (T.con c))
              exact ⟨s', by rw [← e, ← V _ h3, R _ h3, h4]⟩
        have W : ∀ (l : List ℕ) (p p' : ℕ × ℕ), T.walk l p = some p' → ∀ s : ZMod T.k,
            G g (T.stt p.1) (s + p.2) = G g (T.stt p'.1) (s + p'.2) := by
          intro l
          induction l with
          | nil => intro p p' h s; rw [Option.some.inj h]
          | cons d l ih =>
            intro p p' h s
            rw [walk] at h
            cases hb : (Nat.blt d T.q && Nat.beq (T.c d) p.1) with
            | false => rw [hb] at h; cases h
            | true =>
              rw [hb, Bool.cond_true] at h
              simp only [Bool.and_eq_true, Nat.blt_eq, beqN] at hb
              rw [← ih _ _ h s, ← hb.2, ← R _ hb.1, V _ hb.1]
              change _ = G g _ (s + ((p.2 + T.v d : ℕ) : ZMod T.k))
              rw [Nat.cast_add, add_assoc]
        have one : ∀ s : ZMod T.k, G g (T.stt 0) s = G g (T.stt 0) (s + 1) := by
          intro s
          cases hw : T.walk T.P (0, 0) with
          | none => rw [hw] at hW; cases hW
          | some p =>
            rw [hw] at hW
            simp only [Bool.and_eq_true, beqN] at hW
            have h3 := W _ _ _ hw s
            have h4 : (p.2 : ZMod T.k) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).2 hW.2
            rw [hW.1, h4] at h3
            simpa using h3
        have all : ∀ j : ℕ, G g (T.stt 0) 0 = G g (T.stt 0) (j : ZMod T.k) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => rw [ih, one, Nat.cast_succ]
        have fin : ∀ p, g p = G g (T.stt 0) 0 := by
          intro p
          rw [G1 g p, R _ p.1.2]
          obtain ⟨s', e⟩ := B _ _ (A _ p.1.2).2.1 rfl p.2
          rw [e, all s'.val, ZMod.natCast_zmod_val]
        exact fun p => (fin p).trans (fin _).symm }
  let vt : Fin T.q × ZMod T.k → Fin T.n × Fin T.m := fun p =>
    (⟨T.emp (T.c p.1 / T.m) p.2, emp_lt k0 (cl' _ (A p.1 p.1.2).2.1) _⟩, ⟨T.c p.1 % T.m, Nat.mod_lt _ m0⟩)
  have hv : ∀ p, vt (rv p) = vt (nx p) := by
    intro p
    have h1 := (A _ (A p.1 p.1.2).1).2.2.2.2.2.2.1
    have h2 := (A _ (A p.1 p.1.2).1).2.1
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change T.emp (T.c (T.r p.1) / T.m) (p.2 + T.v p.1) = T.emp (T.c (T.sg (T.r p.1)) / T.m) (p.2 + ((T.v p.1 + T.u (T.r p.1) : ℕ) : ZMod T.k))
      rw [h1]
      by_cases h : T.c (T.r p.1) / T.m < T.cl
      · have : T.u (T.r p.1) = 0 := by
          rw [u, (C _ h2).2.2.1 h]; cases T.last (T.r p.1) <;> rfl
        rw [this, Nat.add_zero]
      · rw [emp, emp, if_neg h, if_neg h]
    · change T.c (T.r p.1) % T.m = T.c (T.sg (T.r p.1)) % T.m
      rw [h1]
  refine ⟨T.q * T.k, T.n * T.m, Tp.tq ⟨_, inferInstance, E, vt, ⟨fun _ => rfl, hv, ?_, ?_⟩, ?_, ?_⟩, k1, by omega,
    by rw [Nat.mul_comm T.m T.n]; omega⟩
  · rintro ⟨i, j⟩
    obtain ⟨I, s, hI, e⟩ := emp_sur k0 i.2
    have hc : I * T.m + j.1 < T.nc := by
      calc I * T.m + j.1 < I * T.m + T.m := by omega
        _ = (I + 1) * T.m := by ring
        _ ≤ T.nc := Nat.mul_le_mul_right _ hI
    have h1 := C _ hc
    refine ⟨(⟨_, h1.1⟩, s), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change T.emp (T.c (T.stt (I * T.m + j.1)) / T.m) s = i
      rw [h1.2.1, Nat.mul_comm, Nat.mul_add_div m0, Nat.div_eq_of_lt j.2, Nat.add_zero, e]
    · change T.c (T.stt (I * T.m + j.1)) % T.m = j
      rw [h1.2.1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  · intro g hg p p' h
    have R := row g hg
    have h1 : T.emp (T.c p.1 / T.m) p.2 = T.emp (T.c p'.1 / T.m) p'.2 := congrArg (fun x => x.1.1) h
    have h2 : T.c p.1 % T.m = T.c p'.1 % T.m := congrArg (fun x => x.2.1) h
    obtain ⟨h3, h4⟩ := emp_inj k0 h1
    have h5 : T.c p.1 = T.c p'.1 := by rw [← Nat.div_add_mod (T.c p.1) T.m, h3, h2, Nat.div_add_mod]
    rw [G1 g p, G1 g p', R _ p.1.2, R _ p'.1.2, ← h5]
    by_cases hc : T.c p.1 / T.m < T.cl
    · rw [h4 hc]
    · have hn := (A _ p.1.2).2.1
      have cop := (C _ hn).2.2.2.1 hc
      -- the last border of the row
      have ex : ∀ j d, T.q - d = j → d < T.q → T.c d = T.c p.1 → ∃ d' < T.q, T.c d' = T.c p.1 ∧ T.last d' = true := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro d hj hd hcd
          cases hl : T.last d with
          | true => exact ⟨d, hd, hcd, hl⟩
          | false =>
            have e1 := (A d hd).2.2.2.2.2.1
            have e2 := (A d hd).2.2.2.2.2.2.1
            rw [sg, hl, Bool.cond_false] at e1 e2
            exact ih _ (by omega) (d + 1) rfl e1 (e2.trans hcd)
      obtain ⟨d, hd, e1, e2⟩ := ex _ p.1.1 rfl p.1.2 rfl
      have t1 : ∀ s, G g (T.stt (T.c p.1)) (s + T.tu (T.c p.1)) = G g (T.stt (T.c p.1)) s := by
        intro s
        have := step g hg d hd s
        rw [sg, u, e2, Bool.cond_true, Bool.cond_true, R d hd, e1] at this
        exact this
      have t2 : ∀ (j : ℕ) s, G g (T.stt (T.c p.1)) (s + j * T.tu (T.c p.1)) = G g (T.stt (T.c p.1)) s := by
        intro j
        induction j with
        | zero => intro s; simp
        | succ j ih => intro s; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, t1, ih]
      have := t2 ((p'.2 - p.2) * (T.tu (T.c p.1) : ZMod T.k)⁻¹).val p.2
      rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (T.tu (T.c p.1) : ZMod T.k), ZMod.coe_mul_inv_eq_one _ cop, mul_one,
        add_sub_cancel] at this
      exact this.symm
  · rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  · have col_e : ∀ d, T.col d = T.emp (T.c (T.r d) / T.m) (T.v d) := by
      intro d
      unfold col emp
      split_ifs with h
      · rw [show Nat.blt (T.c (T.r d) / T.m) T.cl = true from by simpa using h, Bool.cond_true, ZMod.val_natCast]
      · rw [show Nat.blt (T.c (T.r d) / T.m) T.cl = false from Bool.eq_false_iff.2 (fun h' => h (by simpa using h')), Bool.cond_false]
    have un : ∀ i j i' j', j < T.n → j' < T.n → i' * T.n + j' = i * T.n + j → i' = i ∧ j' = j := by
      intro i j i' j' hj hj' e
      have e1 := congrArg (· / T.n) e
      have e2 := congrArg (· % T.n) e
      simp only [Nat.mul_comm _ T.n, Nat.mul_add_div (by omega : T.n > 0), Nat.mul_add_mod, Nat.div_eq_of_lt hj',
        Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj, Nat.add_zero] at e1 e2
      exact ⟨e1, e2⟩
    have main : ∀ I s J t, I < T.cl + T.f → J < T.cl + T.f → (I < T.cl ∨ ¬J < T.cl) → T.emp I s ≠ T.emp J t →
        ∃ p, (vt p).1.1 = T.emp I s ∧ (vt (nx p)).1.1 = T.emp J t := by
      intro I s J t hI hJ hIJ hne
      have hj := emp_lt k0 hJ (t - s)
      have hlt : I * T.n + T.emp J (t - s) < (T.cl + T.f) * T.n := by
        calc I * T.n + T.emp J (t - s) < I * T.n + T.n := by omega
          _ = (I + 1) * T.n := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hI
      have h1 := Nat.testBit_two_pow_sub_one ((T.cl + T.f) * T.n) (I * T.n + T.emp J (t - s))
      rw [← hK, Nat.testBit_or, decide_eq_true hlt, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · obtain ⟨d, hd⟩ := of_orN h1
        unfold ky at hd
        by_cases hdN : d < T.q
        · rw [show Nat.blt d T.q = true from by simpa using hdN, Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq, col_e] at hd
          have hr := (A _ (A d hdN).1).2.1
          obtain ⟨e1, e2⟩ := un _ _ _ _ hj (emp_lt k0 (cl' _ hr) _) hd
          obtain ⟨e3, e4⟩ := emp_inj k0 e2
          refine ⟨(⟨d, hdN⟩, s), ?_, ?_⟩
          · change T.emp (T.c d / T.m) s = _
            rw [e1]
          · rw [← hv]
            change T.emp (T.c (T.r d) / T.m) (s + T.v d) = _
            rw [e3] at e4 ⊢
            by_cases h : J < T.cl
            · rw [e4 h, add_sub_cancel]
            · rw [emp, emp, if_neg h, if_neg h]
        · rw [show Nat.blt d T.q = false from Bool.eq_false_iff.2 (fun h => hdN (by simpa using h))] at hd
          simp at hd
      · exfalso
        obtain ⟨i, hd⟩ := of_orN h1
        unfold dg at hd
        by_cases hi : i < T.cl
        · rw [show Nat.blt i T.cl = true from by simpa using hi, Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at hd
          have e0 : i * T.k = T.emp i 0 := by rw [emp, if_pos hi, ZMod.val_zero, Nat.add_zero]
          rw [e0] at hd
          obtain ⟨e1, e2⟩ := un _ _ _ _ hj (emp_lt k0 (by omega) _) hd
          obtain ⟨e3, e4⟩ := emp_inj k0 e2
          have e5 := e4 hi
          rw [← e1, ← e3] at hne
          exact hne (by rw [sub_eq_zero.1 e5.symm])
        · rw [show Nat.blt i T.cl = false from Bool.eq_false_iff.2 (fun h => hi (by simpa using h)), Bool.cond_false] at hd
          by_cases hi' : i < T.cl + T.f
          · rw [show Nat.blt i (T.cl + T.f) = true from by simpa using hi', Bool.cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
              decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
              decide_eq_true_eq, decide_eq_true_eq] at hd
            obtain ⟨e0, hd⟩ := hd
            have hz : I * T.n + T.emp J (t - s) - i * T.n < T.n := by unfold n at hd ⊢; omega
            obtain ⟨e1, e2⟩ := un i (I * T.n + T.emp J (t - s) - i * T.n) I (T.emp J (t - s)) hz hj (by omega)
            subst e1
            rcases hIJ with h | h
            · exact hi h
            · rw [← e2, emp, if_neg h] at hd
              apply hne
              rw [emp, emp, if_neg hi, if_neg h]
              omega
          · rw [show Nat.blt i (T.cl + T.f) = false from Bool.eq_false_iff.2 (fun h => hi' (by simpa using h))] at hd
            simp at hd
    intro i j hne
    obtain ⟨I, s, hI, e1⟩ := emp_sur k0 i.2
    obtain ⟨J, t, hJ, e2⟩ := emp_sur k0 j.2
    have hne' : T.emp I s ≠ T.emp J t := fun h => hne (Fin.ext (by rw [← e1, ← e2, h]))
    by_cases h : I < T.cl ∨ ¬J < T.cl
    · obtain ⟨p, h1, h2⟩ := main I s J t hI hJ h hne'
      exact .inl ⟨p, Fin.ext (h1.trans e1), Fin.ext (h2.trans e2)⟩
    · obtain ⟨p, h1, h2⟩ := main J t I s hJ hI (by tauto) hne'.symm
      exact .inr ⟨p, Fin.ext (h1.trans e2), Fin.ext (h2.trans e1)⟩

end Sym
end HeawoodEmpire
