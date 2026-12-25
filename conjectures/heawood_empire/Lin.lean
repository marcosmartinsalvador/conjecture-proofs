import Mathlib

/-!
# Places that depend linearly on the size

`n = N1 t + N0`.  A place is `z t + c`.  Two questions about rows of places `o + a h`, `h < q`, modulo
`n` get certificates that `decide` can check: do two rows ever meet, and do some rows cover everything.
-/

namespace HeawoodEmpire
namespace Lin

abbrev P := ℤ × ℤ

/-- The number `z t + c`. -/
def lv (t : ℕ) (x : P) : ℤ := x.1 * t + x.2
/-- Sizes `a t + b`. -/
def ln (t : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * t + x.2
def smul (a : ℤ) (x : P) : P := (a * x.1, a * x.2)
def nat (x : ℕ × ℕ) : P := (x.1, x.2)

theorem lv_add (t x y) : lv t (x + y) = lv t x + lv t y := by simp only [lv, Prod.fst_add, Prod.snd_add]; ring
theorem lv_sub (t x y) : lv t (x - y) = lv t x - lv t y := by simp only [lv, Prod.fst_sub, Prod.snd_sub]; ring
theorem lv_neg (t x) : lv t (-x) = -lv t x := by simp only [lv, Prod.fst_neg, Prod.snd_neg]; ring
theorem lv_smul (t a x) : lv t (smul a x) = a * lv t x := by simp only [lv, smul]; ring
theorem lv_nat (t x) : lv t (nat x) = (ln t x : ℤ) := by simp [lv, ln, nat]
theorem lv_const (t : ℕ) (c : ℤ) : lv t (0, c) = c := by simp [lv]

/-- A multiple of `n` for every `t`. -/
def Eq0 (N : ℕ × ℕ) (x : P) : Prop := x.1 % N.1 = 0 ∧ N.1 * x.2 = N.2 * x.1

instance (N x) : Decidable (Eq0 N x) := inferInstanceAs (Decidable (_ ∧ _))

theorem Eq0.zmod {N : ℕ × ℕ} {x : P} (h : Eq0 N x) (h0 : 0 < N.1) (t : ℕ) :
    ((lv t x : ℤ) : ZMod (ln t N)) = 0 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h1
  have h3 : x.2 = N.2 * k := by
    have : (N.1 : ℤ) * (x.2 - N.2 * k) = 0 := by rw [mul_sub, h2, hk]; ring
    rcases mul_eq_zero.1 this with h | h
    · omega
    · linarith
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨k, by rw [lv, ln, hk, h3]; push_cast; ring⟩

theorem Eq0.sub {N : ℕ × ℕ} {x y : P} (h : Eq0 N (x - y)) (h0 : 0 < N.1) (t : ℕ) :
    ((lv t x : ℤ) : ZMod (ln t N)) = ((lv t y : ℤ) : ZMod (ln t N)) := by
  have := h.zmod h0 t
  rw [lv_sub] at this; push_cast at this
  exact sub_eq_zero.1 this

/-! ### Rows that never meet -/

/-- A row of places on triangle number `c`. -/
structure Occ where
  c : ℕ
  o : P
  a : ℕ
  q : ℕ × ℕ
deriving DecidableEq

/-- Positive from `t0` on. -/
def Pos1 (t0 : ℕ) (x : P) : Prop := 0 ≤ x.1 ∧ 0 < x.1 * t0 + x.2
instance (t0 x) : Decidable (Pos1 t0 x) := inferInstanceAs (Decidable (_ ∧ _))

theorem Pos1.pos {t0 t : ℕ} {x : P} (h : Pos1 t0 x) (ht : t0 ≤ t) : 0 < lv t x := by
  have h1 : x.1 * t0 ≤ x.1 * t := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) h.1
  have := h.2
  unfold lv; linarith

/-- `n w - (o1 - o2)`. -/
def gap (N : ℕ × ℕ) (f g : Occ) (w : ℤ) : P := smul w (nat N) - (f.o - g.o)
def last (f : Occ) : P := smul f.a (nat f.q - (0, 1))

def Up (N : ℕ × ℕ) (t0 : ℕ) (f g : Occ) (w : ℤ) : Prop := Pos1 t0 (gap N f g w - last f)
def Dn (N : ℕ × ℕ) (t0 : ℕ) (f g : Occ) (w : ℤ) : Prop := Pos1 t0 (-gap N f g w - last g)
def Md (N : ℕ × ℕ) (f g : Occ) (w : ℤ) : Prop :=
  ∃ d ∈ [2, 3, 4, 6, 8, 9, 12], f.a % d = 0 ∧ g.a % d = 0 ∧ (gap N f g w).1 % (d : ℕ) = 0 ∧
    (gap N f g w).2 % (d : ℕ) ≠ 0
instance (N t0 f g w) : Decidable (Up N t0 f g w) := inferInstanceAs (Decidable (Pos1 _ _))
instance (N t0 f g w) : Decidable (Dn N t0 f g w) := inferInstanceAs (Decidable (Pos1 _ _))
instance (N f g w) : Decidable (Md N f g w) := by unfold Md; infer_instance

/-- The two rows never meet. -/
def Sep (N : ℕ × ℕ) (t0 B : ℕ) (f g : Occ) : Prop :=
  f.c = g.c → Up N t0 f g B ∧ Dn N t0 f g (-B) ∧
    ∀ i < 2 * B, 0 < i → Up N t0 f g ((i : ℤ) - B) ∨ Dn N t0 f g ((i : ℤ) - B) ∨ Md N f g ((i : ℤ) - B)
/-- A row does not meet itself. -/
def Self (N : ℕ × ℕ) (t0 B : ℕ) (f : Occ) : Prop :=
  0 < f.a ∧ Up N t0 f f B ∧ Dn N t0 f f (-B) ∧
    ∀ i < 2 * B, 0 < i → i ≠ B → Up N t0 f f ((i : ℤ) - B) ∨ Dn N t0 f f ((i : ℤ) - B) ∨ Md N f f ((i : ℤ) - B)
instance (N t0 B f g) : Decidable (Sep N t0 B f g) := by unfold Sep; infer_instance
instance (N t0 B f) : Decidable (Self N t0 B f) := by unfold Self; infer_instance

section
variable {N : ℕ × ℕ} {t0 t B : ℕ} {f g : Occ} (ht : t0 ≤ t) {h h' : ℕ} (h1 : h < ln t f.q) (h2 : h' < ln t g.q)
include ht

theorem last_ge {f : Occ} {h : ℕ} (h1 : h < ln t f.q) : (f.a : ℤ) * h ≤ lv t (last f) := by
  rw [last, lv_smul, lv_sub, lv_nat, lv_const]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

include h1 in
theorem up_no {w v : ℤ} (hu : Up N t0 f g w) (hv : w ≤ v)
    (e : lv t f.o + f.a * h = lv t g.o + g.a * h' + ln t N * v) : False := by
  have a1 := Pos1.pos hu ht
  rw [lv_sub, gap, lv_sub, lv_smul, lv_nat, lv_sub] at a1
  have a2 := last_ge ht h1
  have a3 : (ln t N : ℤ) * w ≤ ln t N * v := mul_le_mul_of_nonneg_left hv (by positivity)
  have a4 : (0 : ℤ) ≤ g.a * h' := by positivity
  linarith

include h2 in
theorem dn_no {w v : ℤ} (hu : Dn N t0 f g w) (hv : v ≤ w)
    (e : lv t f.o + f.a * h = lv t g.o + g.a * h' + ln t N * v) : False := by
  have a1 := Pos1.pos hu ht
  rw [lv_sub, lv_neg, gap, lv_sub, lv_smul, lv_nat, lv_sub] at a1
  have a2 := last_ge ht h2
  have a3 : (ln t N : ℤ) * v ≤ ln t N * w := mul_le_mul_of_nonneg_left hv (by positivity)
  have a4 : (0 : ℤ) ≤ f.a * h := by positivity
  linarith

omit ht in
theorem md_no {v : ℤ} (hu : Md N f g v)
    (e : lv t f.o + f.a * h = lv t g.o + g.a * h' + ln t N * v) : False := by
  obtain ⟨d, -, a1, a2, a3, a4⟩ := hu
  obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero a1
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero a2
  obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero a3
  apply a4
  apply Int.emod_eq_zero_of_dvd
  have e1 : lv t (gap N f g v) = f.a * h - g.a * h' := by
    rw [gap, lv_sub, lv_smul, lv_nat, lv_sub]; linarith
  have e2 : (gap N f g v).2 = f.a * h - g.a * h' - (gap N f g v).1 * t := by rw [← e1, lv]; ring
  rw [e2, hz, hx, hy]
  exact ⟨x * h - y * h' - z * t, by push_cast; ring⟩

include h1 h2 in
theorem Sep.no (hs : Sep N t0 B f g) (hc : f.c = g.c) :
    ((lv t f.o + f.a * h : ℤ) : ZMod (ln t N)) ≠ ((lv t g.o + g.a * h' : ℤ) : ZMod (ln t N)) := by
  intro e
  obtain ⟨u, d, m⟩ := hs hc
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨v, hv⟩ := e
  have e : lv t f.o + f.a * h = lv t g.o + g.a * h' + ln t N * (-v) := by linarith
  by_cases b1 : (B : ℤ) ≤ -v
  · exact up_no ht h1 u b1 e
  by_cases b2 : -v ≤ -B
  · exact dn_no ht h2 d b2 e
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = -v + B := ⟨(-v + B).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hi' : (i : ℤ) - B = -v := by omega
  rcases m i (by omega) (by omega) with h | h | h <;> rw [hi'] at h
  · exact up_no ht h1 h le_rfl e
  · exact dn_no ht h2 h le_rfl e
  · exact md_no h e

theorem Self.inj (hs : Self N t0 B f) {h h' : ℕ} (h1 : h < ln t f.q) (h2 : h' < ln t f.q)
    (e : ((lv t f.o + f.a * h : ℤ) : ZMod (ln t N)) = ((lv t f.o + f.a * h' : ℤ) : ZMod (ln t N))) : h = h' := by
  obtain ⟨a0, u, d, m⟩ := hs
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨v, hv⟩ := e
  have e : lv t f.o + f.a * h = lv t f.o + f.a * h' + ln t N * (-v) := by linarith
  by_cases b1 : (B : ℤ) ≤ -v
  · exact (up_no ht h1 u b1 e).elim
  by_cases b2 : -v ≤ -B
  · exact (dn_no ht h2 d b2 e).elim
  by_cases b3 : v = 0
  · have : (f.a : ℤ) * h = f.a * h' := by rw [b3] at e; linarith
    have := mul_left_cancel₀ (by exact_mod_cast a0.ne') this
    exact_mod_cast this
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = -v + B := ⟨(-v + B).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hi' : (i : ℤ) - B = -v := by omega
  rcases m i (by omega) (by omega) (by omega) with h | h | h <;> rw [hi'] at h
  · exact (up_no ht h1 h le_rfl e).elim
  · exact (dn_no ht h2 h le_rfl e).elim
  · exact (md_no h e).elim

end

/-! ### Rows that cover everything -/

/-- A row `st + a h`, `h < q`, which begins `pos` steps after the start of its class. -/
structure Rn where
  st : P
  pos : ℕ × ℕ
  q : ℕ × ℕ

structure Kl where
  e : P
  runs : List Rn

/-- The rows cover everything from `p` to `M`. -/
def Chn (M : ℕ × ℕ) : ℕ × ℕ → List Rn → Prop
  | p, [] => M.1 ≤ p.1 ∧ M.2 ≤ p.2
  | p, R :: l => (R.pos.1 ≤ p.1 ∧ R.pos.2 ≤ p.2) ∧ Chn M (R.pos.1 + R.q.1, R.pos.2 + R.q.2) l

instance decChn (M) : ∀ p l, Decidable (Chn M p l)
  | _, [] => inferInstanceAs (Decidable (_ ∧ _))
  | _, _ :: l => @instDecidableAnd _ _ _ (decChn M _ l)

theorem chn_find {M : ℕ × ℕ} {t : ℕ} : ∀ (l : List Rn) (p : ℕ × ℕ), Chn M p l → ∀ j < ln t M,
    ln t p ≤ j → ∃ R ∈ l, ln t R.pos ≤ j ∧ j < ln t R.pos + ln t R.q
  | [], p, h, j, h1, h2 => by
    have : M.1 * t ≤ p.1 * t := Nat.mul_le_mul_right _ h.1
    have := h.2
    unfold ln at h1 h2; omega
  | R :: l, p, h, j, h1, h2 => by
    have : R.pos.1 * t ≤ p.1 * t := Nat.mul_le_mul_right _ h.1.1
    have := h.1.2
    by_cases h3 : j < ln t R.pos + ln t R.q
    · exact ⟨R, by simp, by unfold ln at *; omega, h3⟩
    · obtain ⟨R', h4, h5⟩ := chn_find l _ h.2 j h1 (by
        unfold ln at *; simp only [add_mul]; omega)
      exact ⟨R', List.mem_cons_of_mem _ h4, h5⟩

structure Cv where
  a : ℕ
  g : ℕ
  nu : P
  M : ℕ × ℕ
  cs : List Kl

def Cv.Ok (N : ℕ × ℕ) (C : Cv) : Prop :=
  0 < C.g ∧ C.a % C.g = 0 ∧ C.g * C.M.1 = N.1 ∧ C.g * C.M.2 = N.2 ∧
  Eq0 N (smul C.a C.nu - (0, (C.g : ℤ))) ∧
  (∀ c ∈ C.cs, (∀ R ∈ c.runs, Eq0 N (R.st - (c.e + smul C.a (nat R.pos)))) ∧ Chn C.M (0, 0) c.runs) ∧
  ∀ τ < C.g, ∀ ρ < C.g, ∃ c ∈ C.cs, ((ρ : ℤ) - (c.e.1 * τ + c.e.2)) % C.g = 0

instance (N) (C : Cv) : Decidable (C.Ok N) := by unfold Cv.Ok; infer_instance

theorem Cv.Ok.cover {N : ℕ × ℕ} {C : Cv} (hC : C.Ok N) (h0 : 0 < N.1) (h2 : 0 < N.2) (t : ℕ) (y : ZMod (ln t N)) :
    ∃ c ∈ C.cs, ∃ R ∈ c.runs, ∃ h < ln t R.q, y = ((lv t R.st + C.a * h : ℤ) : ZMod (ln t N)) := by
  obtain ⟨g0, ga, m1, m2, hnu, hc, hr⟩ := hC
  have hN : 0 < ln t N := by unfold ln; omega
  haveI : NeZero (ln t N) := ⟨hN.ne'⟩
  have hn : C.g * ln t C.M = ln t N := by unfold ln; rw [← m1, ← m2]; ring
  obtain ⟨c, hcm, h3⟩ := hr (t % C.g) (Nat.mod_lt _ g0) (y.val % C.g) (Nat.mod_lt _ g0)
  obtain ⟨hR, hch⟩ := hc c hcm
  have hg : ((C.g : ℕ) : ℤ) ∣ (y.val : ℤ) - (c.e.1 * t + c.e.2) := by
    apply Int.dvd_of_emod_eq_zero
    rw [← h3]; push_cast
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod]
  obtain ⟨z, hz⟩ := hg
  have hz' : y = ((lv t c.e : ℤ) : ZMod (ln t N)) + C.g * (z : ZMod (ln t N)) := by
    have := congrArg (Int.cast : ℤ → ZMod (ln t N)) hz
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    unfold lv; push_cast
    linear_combination this
  have hnu' : (C.a : ZMod (ln t N)) * ((lv t C.nu : ℤ) : ZMod (ln t N)) = C.g := by
    have := hnu.sub h0 t
    rw [lv_smul, lv_const] at this
    exact_mod_cast this
  have hMpos : 0 < ln t C.M := by
    rcases Nat.eq_zero_or_pos (ln t C.M) with h | h
    · rw [h] at hn; omega
    · exact h
  have haM : (C.a : ZMod (ln t N)) * (ln t C.M : ℕ) = 0 := by
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero ga
    have : C.a * ln t C.M = b * ln t N := by rw [hb, ← hn]; ring
    rw [← Nat.cast_mul, this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  let W := (((lv t C.nu : ℤ) : ZMod (ln t N)) * z).val
  have hW : ((W : ℕ) : ZMod (ln t N)) = ((lv t C.nu : ℤ) : ZMod (ln t N)) * z := ZMod.natCast_zmod_val _
  have hJ : W % ln t C.M < ln t C.M := Nat.mod_lt _ hMpos
  obtain ⟨R, hRm, l1, l2⟩ := chn_find (t := t) c.runs _ hch _ hJ (by simp [ln])
  refine ⟨c, hcm, R, hRm, W % ln t C.M - ln t R.pos, by omega, ?_⟩
  have e1 := (hR R hRm).sub h0 t
  rw [lv_add, lv_smul, lv_nat] at e1
  push_cast at e1
  have e2 : ((ln t C.M : ℕ) : ZMod (ln t N)) * (W / ln t C.M : ℕ) + (W % ln t C.M : ℕ) = W := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (ln t N)) (Nat.div_add_mod W (ln t C.M))
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub l1, e1, hz']
  linear_combination -(z : ZMod (ln t N)) * hnu' - (C.a : ZMod (ln t N)) * hW - (C.a : ZMod (ln t N)) * e2 +
    ((W / ln t C.M : ℕ) : ZMod (ln t N)) * haM

end Lin
end HeawoodEmpire
