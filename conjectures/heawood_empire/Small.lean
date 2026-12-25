import conjectures.heawood_empire.Walk
import conjectures.heawood_empire.Cyclic2

/-! # Single sizes: a table of triangles for one `n` and one `m` -/

open Function

namespace HeawoodEmpire

/-- `3 k` sides (three in a row are a triangle), their steps, what they are glued to, and certificates. -/
structure Num where
  /-- the shifts by multiples of `M` keep the triangulation -/
  M : ℕ
  n : ℕ
  m : ℕ
  k : ℕ
  cur : List ℤ
  gl : List ℕ
  twl : List Bool
  kap : List ℕ
  rk : List ℕ
  roots : List ℕ
  pot : List ℤ
  ent : List ℕ
  ht : List ℕ
  cmb : List (ℕ × ℤ)
  L : List (ℤ × ℕ)
  wk : List Bool

namespace Num
open Head (HS hnx hnx3 hnx_ne)
variable (T : Num)

def cu (s : HS T.k) : ℤ := T.cur.getD s 0
def tw (s : HS T.k) : Bool := T.twl.getD s false
def g (s : HS T.k) : HS T.k := ⟨T.gl.getD s 0 % (3 * T.k), Nat.mod_lt _ (by have := s.2; omega)⟩
def sh (s : HS T.k) : ℤ := if T.tw s then 0 else T.cu s
def hpos (s : HS T.k) : ℤ :=
  if s.1 % 3 = 0 then 0 else if s.1 % 3 = 1 then T.cur.getD (s - 1) 0
  else T.cur.getD (s - 2) 0 + T.cur.getD (s - 1) 0
def pl (s : HS T.k) : ℤ := T.pot.getD (s.1 / 3) 0 + T.hpos s
def hol (s : HS T.k) : ℤ := T.pl s + T.sh s - T.pl (T.g s)
def link (s : HS T.k) : Bool → HS T.k
  | true => if T.tw s then T.g s else hnx (T.g s)
  | false => if T.tw (hnx (hnx s)) then hnx (T.g (hnx (hnx s))) else T.g (hnx (hnx s))
def ka (s : HS T.k) : ℕ := T.kap.getD s 0
def rN (s : HS T.k) : ℕ := T.rk.getD s 0
def jA (s : HS T.k) : Fin 3 → ℤ := ![-T.cu (hnx (hnx s)), 0, T.cu s]
def jB (s : HS T.k) : Fin 3 → ℤ :=
  ![T.sh s - T.cu (hnx (hnx (T.g s))), T.cu s + T.sh (hnx s) - T.cu (hnx (hnx (T.g (hnx s)))),
    -T.cu (hnx (hnx s)) + T.sh (hnx (hnx s)) - T.cu (hnx (hnx (T.g (hnx (hnx s)))))]
def cl (s : HS T.k) : List ℕ :=
  [s.1 / 3, (T.g s).1 / 3, (T.g (hnx (hnx s))).1 / 3, (T.g (hnx s)).1 / 3]
def comb : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (s, a) :: l => (if h : s < 3 * T.k then a * T.hol ⟨s, h⟩ else 0) + comb l
/-- the stars, as places and sides -/
def st (h : 0 < T.k) (a : ℤ × ℕ) : HS T.k := ⟨a.2 % (3 * T.k), Nat.mod_lt _ (by omega)⟩

/-- A walk: next side of the triangle (`false`), or over the side to the other triangle (`true`). -/
def walk : List Bool → ℤ × HS T.k → ℤ × HS T.k
  | [], d => d
  | false :: l, d => walk l (d.1 + T.cu d.2, hnx d.2)
  | true :: l, d => walk l (d.1 + T.sh d.2, T.g d.2)
/-- Does the walk turn the sides over? -/
def turns : List Bool → ℤ × HS T.k → Bool
  | [], _ => false
  | false :: l, d => turns l (d.1 + T.cu d.2, hnx d.2)
  | true :: l, d => xor (T.tw d.2) (turns l (d.1 + T.sh d.2, T.g d.2))
/-- One-sidedness without stars: a walk that comes back to its place and turns the sides over. -/
def Signs : Prop := ∃ h : 0 < 3 * T.k, (T.walk T.wk (0, ⟨0, h⟩)).1 % T.n = 0 ∧
  (T.walk T.wk (0, ⟨0, h⟩)).2 = ⟨0, h⟩ ∧ T.turns T.wk (0, ⟨0, h⟩) = true
instance : Decidable T.Signs := by unfold Signs; infer_instance

/-- The labels `y` and `y + x` meet in a star. -/
def Joins (h : 0 < T.k) (x y : ℤ) : Prop :=
  ∃ a ∈ T.L, ∃ i, ((a.1 + T.jA (T.st h a) i - y) % T.n = 0 ∧ (a.1 + T.jB (T.st h a) i - (y + x)) % T.n = 0) ∨
    ((a.1 + T.jB (T.st h a) i - y) % T.n = 0 ∧ (a.1 + T.jA (T.st h a) i - (y + x)) % T.n = 0)
instance (h x y) : Decidable (T.Joins h x y) := by unfold Joins; infer_instance

def Ok1 : Prop := (∀ s, (T.cu s + T.cu (hnx s) + T.cu (hnx (hnx s))) % T.n = 0) ∧
  ∀ s, T.g (T.g s) = s ∧ T.tw (T.g s) = T.tw s ∧
    (T.cu (T.g s) - (if T.tw s then T.cu s else -T.cu s)) % T.n = 0 ∧
    (T.g s = s → T.tw s = false ∧ T.cu s % T.n ≠ 0)
instance : Decidable T.Ok1 := by unfold Ok1; infer_instance

def Ok2 : Prop := (∀ s, T.ka s < T.m) ∧
  (∀ s b, T.ka (T.link s b) = T.ka s ∧ (T.pl (T.link s b) - T.pl s) % T.M = 0) ∧
  (∀ s, T.rN s = 0 ∧ T.roots.getD (T.ka s * T.M + (T.pl s % T.M).toNat) 0 = s.1 ∨
    ∃ b, T.rN (T.link s b) < T.rN s) ∧
  ∀ (c : Fin T.m) (p : Fin T.M), ∃ h : T.roots.getD (c * T.M + p) 0 < 3 * T.k, T.ka ⟨_, h⟩ = c ∧
    (T.pl ⟨_, h⟩ - p.1) % T.M = 0
instance : Decidable T.Ok2 := by unfold Ok2; infer_instance

def Ok3 : Prop := T.pot.getD 0 0 = 0 ∧ (∀ s, T.hol s % T.M = 0) ∧
  (∀ c : Fin T.k, c.1 = 0 ∨ ∃ h : T.ent.getD c 0 < 3 * T.k, T.ent.getD c 0 / 3 = c ∧
      T.hol ⟨_, h⟩ % T.n = 0 ∧ T.ht.getD ((T.g ⟨_, h⟩).1 / 3) 0 < T.ht.getD c 0) ∧
    (T.comb T.cmb - T.M) % T.n = 0
instance : Decidable T.Ok3 := by unfold Ok3; infer_instance

def Ok4 (k0 : 0 < T.k) : Prop := (∀ a ∈ T.L, (T.cl (T.st k0 a)).Nodup ∧ (a.1 - T.pl (T.st k0 a)) % T.M = 0) ∧
  (T.L.Pairwise fun a b => T.st k0 a = T.st k0 b ∧ (a.1 - b.1) % T.n ≠ 0 ∨
    ∀ x ∈ T.cl (T.st k0 a), ∀ y ∈ T.cl (T.st k0 b), x ≠ y)
instance (k0) : Decidable (T.Ok4 k0) := by unfold Ok4; infer_instance

def Ok5 (k0 : 0 < T.k) : Prop := ∀ x < T.n / 2, ∀ p < T.M,
    (∃ s, (T.cu s - (x + 1 : ℕ)) % T.n = 0 ∧ (T.pl s - p) % T.M = 0) ∨
    (∃ s, (T.cu s + (x + 1 : ℕ)) % T.n = 0 ∧ (T.pl s - (p + (x + 1 : ℕ))) % T.M = 0) ∨
    ∀ y < T.n, y % T.M = p → T.Joins k0 (x + 1 : ℕ) y
instance (k0) : Decidable (T.Ok5 k0) := by unfold Ok5; infer_instance

def Ok : Prop := (0 < T.n ∧ 0 < T.M ∧ T.M ∣ T.n) ∧ T.Ok1 ∧ T.Ok2 ∧ T.Ok3 ∧ (∃ k0 : 0 < T.k, T.Ok4 k0 ∧ T.Ok5 k0) ∧
  (T.L ≠ [] ∨ T.Signs) ∧ T.n * (3 * T.k) + 6 * T.M * T.L.length < T.M * (T.n * (T.n - 1) + 6)
instance : Decidable T.Ok := by unfold Ok; infer_instance

variable {T}

theorem cast_eq {n : ℕ} {a b : ℤ} (h : (a - b) % n = 0) : (a : ZMod n) = b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_of_emod_eq_zero h
theorem cast_zero {n : ℕ} {a : ℤ} (h : a % n = 0) : (a : ZMod n) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.dvd_of_emod_eq_zero h

theorem hpos_nx (o1 : T.Ok1) (s : HS T.k) :
    (T.hpos (hnx s) : ZMod T.n) = T.hpos s + T.cu s := by
  have hm : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · have e : (hnx s).1 = s.1 + 1 := by simp [hnx, hm]
    have e2 : (s.1 + 1) % 3 = 1 := by omega
    simp only [hpos, e, hm, e2, cu]; simp
  · have e : (hnx s).1 = s.1 + 1 := by simp [hnx, hm]
    have e2 : (s.1 + 1) % 3 = 2 := by omega
    simp only [hpos, e, hm, e2, cu]; simp
  · have e : (hnx s).1 = s.1 - 2 := by simp [hnx, hm]
    have e2 : (s.1 - 2) % 3 = 0 := by omega
    have e3 : (hnx (hnx s)).1 = s.1 - 1 := by
      rw [show hnx (hnx s) = ⟨s.1 - 2 + 1, by omega⟩ from ?_]
      · simp only; omega
      · ext; rw [hnx]; simp only [e, e2]; simp
    have := cast_zero (o1.1 s)
    push_cast at this
    rw [cu, cu, cu, e3, e] at this
    have q1 : T.hpos (hnx s) = 0 := by rw [hpos, e, if_pos e2]
    have q2 : T.hpos s = T.cur.getD (s.1 - 2) 0 + T.cur.getD (s.1 - 1) 0 := by
      rw [hpos, if_neg (by omega), if_neg (by omega)]
    rw [q1, q2, cu]; push_cast
    linear_combination -this

section
variable (k0 : 0 < T.k) (o1 : T.Ok1)

def cyc : Cyc T.n (HS T.k) where
  c := fun s => T.cu s
  nx := hnx
  nx3 := hnx3
  nx_ne := hnx_ne
  sum := fun s => by have := cast_zero (o1.1 s); push_cast at this; exact this
  g := T.g
  g_g := fun s => (o1.2 s).1
  tw := T.tw
  tw_g := fun s => (o1.2 s).2.1
  c_g0 := fun s h => by have := cast_eq (o1.2 s).2.2.1; rw [h] at this; simpa using this
  c_g1 := fun s h => by have := cast_eq (o1.2 s).2.2.1; rw [h] at this; simpa using this
  g_ne := fun s h => ⟨((o1.2 s).2.2.2 h).1, fun h2 => ((o1.2 s).2.2.2 h).2 (by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2; exact Int.emod_eq_zero_of_dvd h2)⟩
  root := ⟨0, by omega⟩
  pos := fun s => T.hpos s
  pos_nx := fun s => hpos_nx o1 s

theorem sh_val (s) : (cyc k0 o1).sh s = T.sh s := by
  have : (cyc k0 o1).tw s = T.tw s := rfl
  simp only [Cyc.sh, sh, this]
  split_ifs <;> simp [cyc]

/-- A function on the sides that is constant on the countries has the value of the root. -/
theorem sep (o2 : T.Ok2) {β : Type*}
    (φ : HS T.k → β) (hφ : ∀ s b, φ (T.link s b) = φ s) {s s'} (h : T.ka s = T.ka s')
    (h' : T.pl s % T.M = T.pl s' % T.M) : φ s = φ s' := by
  have key : ∀ r, ∀ s, T.rN s = r →
      ∃ s', T.roots.getD (T.ka s * T.M + (T.pl s % T.M).toNat) 0 = s'.1 ∧ φ s' = φ s := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro s hr
      rcases o2.2.2.1 s with ⟨-, h3⟩ | ⟨b, h3⟩
      · exact ⟨s, h3, rfl⟩
      · obtain ⟨s', e1, e2⟩ := ih _ (hr ▸ h3) _ rfl
        obtain ⟨h4, h5⟩ := o2.2.1 s b
        exact ⟨s', by rw [← h4, ← Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.emod_eq_emod_iff_emod_sub_eq_zero.2 h5, Int.emod_emod_of_dvd _ (dvd_refl _), e1], e2.trans (hφ s b)⟩
  obtain ⟨a, a1, a2⟩ := key _ s rfl
  obtain ⟨b, b1, b2⟩ := key _ s' rfl
  have : a = b := by ext; rw [← a1, ← b1, h, h']
  rw [← a2, ← b2, this]

include o1 in
theorem link_inv {β : Type*} (φ : HS T.k → β) (r0 : ∀ s, T.tw s = false → φ (T.g s) = φ (hnx s))
    (r1 : ∀ s, T.tw s = true → φ (T.g s) = φ s)
    (r2 : ∀ s, T.tw s = true → φ (hnx (T.g s)) = φ (hnx s)) (s b) : φ (T.link s b) = φ s := by
  cases b
  · rcases h : T.tw (hnx (hnx s)) with _ | _ <;> simp only [link, h]
    · simpa [hnx3] using r0 _ h
    · simpa [hnx3] using r2 _ h
  · rcases h : T.tw s with _ | _ <;> simp only [link, h]
    · have := r0 (T.g s) ((o1.2 s).2.1.trans h)
      rw [(o1.2 s).1] at this; simpa using this.symm
    · simpa using r1 s h

/-- The place of a side modulo `M`. -/
def par (T : Num) (s : HS T.k) : ZMod T.M := (T.pl s : ℤ)

theorem hnx_div (s : HS T.k) : (hnx s).1 / 3 = s.1 / 3 := by simp only [hnx]; split_ifs <;> omega

include o1 in
theorem pl_nx (s : HS T.k) : (T.pl (hnx s) : ZMod T.n) = T.pl s + T.cu s := by
  simp only [pl, hnx_div]; push_cast; rw [hpos_nx o1]; ring

theorem tri_cases {s s' : HS T.k} (h : s.1 / 3 = s'.1 / 3) : s' = s ∨ s' = hnx s ∨ s' = hnx (hnx s) := by
  have : (hnx s).1 = if s.1 % 3 = 2 then s.1 - 2 else s.1 + 1 := rfl
  have e2 : (hnx (hnx s)).1 = if (hnx s).1 % 3 = 2 then (hnx s).1 - 2 else (hnx s).1 + 1 := rfl
  simp only [Fin.ext_iff]
  split_ifs at this e2 <;> omega

theorem pl_rt (o3 : T.Ok3) : T.pl ⟨0, by omega⟩ = 0 := by
  simp only [pl, hpos]; simp; exact o3.1

theorem toPar (o3 : T.Ok3) (hM : T.M ∣ T.n) : (cyc k0 o1).Par T.M T.par where
  dvd := hM
  nx := fun s => by
    have := congrArg (ZMod.castHom hM (ZMod T.M)) (pl_nx o1 s)
    rw [map_add, map_intCast, map_intCast, map_intCast] at this
    exact this.trans (congrArg _ (map_intCast _ _).symm)
  g := fun s => by
    rw [sh_val]
    have := cast_zero (o3.2.1 s)
    unfold hol at this
    push_cast at this
    simp only [par, map_intCast]
    exact (sub_eq_zero.1 this).symm
  root := by
    change ((T.pl ⟨0, by omega⟩ : ℤ) : ZMod T.M) = 0
    rw [pl_rt k0 o3]; simp

theorem F_const [NeZero T.n] (o3 : T.Ok3) (hM : T.M ∣ T.n) {F : ZMod T.n × HS T.k → Bool}
    (hF : (toPar k0 o1 o3 hM).Joined (fun _ => false) F) (d) (hd : (toPar k0 o1 o3 hM).On d) :
    F d = F (0, (cyc k0 o1).root) := by
  let Q := toPar k0 o1 o3 hM
  obtain ⟨-, -, tr, one⟩ := id o3
  have onn : ∀ (y : ZMod T.n) (s : HS T.k), Q.red y = 0 → Q.On (y + T.pl s, s) := fun y s h => by
    simp only [Cyc.Par.On]; rw [Q.red_add, h, zero_add]; exact map_intCast _ _
  have nx : ∀ x s, Q.On (x, s) → F (x + T.cu s, hnx s) = F (x, s) := hF.1
  have gl : ∀ x s, Q.On (x, s) → F (x + T.sh s, T.g s) = F (x, s) := fun x s h => by
    have := hF.2 x s h
    rw [sh_val, Bool.false_xor] at this; exact this
  have tri : ∀ y (s s' : HS T.k), Q.red y = 0 → s.1 / 3 = s'.1 / 3 →
      F (y + T.pl s, s) = F (y + T.pl s', s') := by
    intro y s s' hy h
    have step : ∀ s : HS T.k, F (y + T.pl (hnx s), hnx s) = F (y + T.pl s, s) := fun s => by
      rw [← nx _ s (onn y s hy), pl_nx o1, add_assoc]
    rcases tri_cases h with rfl | rfl | rfl
    · rfl
    · exact (step _).symm
    · exact ((step _).trans (step _)).symm
  let rt : HS T.k := ⟨0, by omega⟩
  have prt : T.pl rt = 0 := pl_rt k0 o3
  have key : ∀ r, ∀ s : HS T.k, T.ht.getD (s.1 / 3) 0 = r → ∀ y, Q.red y = 0 →
      F (y + T.pl s, s) = F (y, rt) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro s h y hy
      rcases tr ⟨s.1 / 3, by omega⟩ with h0 | ⟨h1, h2, h3, h4⟩
      · rw [tri y s rt hy (by simpa [rt] using h0), prt]; simp
      · generalize T.ent.getD (⟨s.1 / 3, by omega⟩ : Fin T.k).1 0 = e at h1 h2 h3 h4
        replace h2 : e / 3 = s.1 / 3 := h2
        rw [tri y s ⟨e, h1⟩ hy h2.symm, ← gl _ _ (onn y _ hy), ← ih _ (h ▸ h4) (T.g ⟨e, h1⟩) rfl y hy]
        have := cast_zero h3
        unfold hol at this; push_cast at this
        congr 2; linear_combination this
  let A := Head.stab fun y => decide (Q.red y = 0) && F (y, rt)
  have hA : ∀ z, Q.red z = 0 → (∀ y, Q.red y = 0 → F (y + z, rt) = F (y, rt)) → z ∈ A := by
    intro z hz h y
    simp only [Q.red_add, hz, add_zero]
    by_cases hy : Q.red y = 0
    · rw [h y hy]
    · simp [hy]
  have cm : ∀ l, ((T.comb l : ℤ) : ZMod T.n) ∈ A := by
    intro l
    induction l with
    | nil => simp [comb]
    | cons a l ih =>
      obtain ⟨s, a⟩ := a
      rw [comb]
      by_cases h : s < 3 * T.k
      · have h1 : ((T.hol ⟨s, h⟩ : ℤ) : ZMod T.n) ∈ A := by
          refine hA _ ((map_intCast _ _).trans (cast_zero (o3.2.1 ⟨s, h⟩))) fun y hy => ?_
          rw [← key _ ⟨s, h⟩ rfl y hy, ← gl _ _ (onn y _ hy), ← key _ (T.g ⟨s, h⟩) rfl]
          · unfold hol; push_cast; congr 2; ring
          · rw [Q.red_add, hy, zero_add]; exact (map_intCast _ _).trans (cast_zero (o3.2.1 ⟨s, h⟩))
        have h2 := A.add_mem (A.zsmul_mem h1 a) ih
        simp only [h, dite_true]
        convert h2 using 1
        push_cast; simp
      · simpa [h] using ih
  have h1 : ((T.M : ℕ) : ZMod T.n) ∈ A := by
    have := cast_eq one; push_cast at this; rw [← this]; exact cm _
  obtain ⟨x, s⟩ := d
  have hx : Q.red (x - T.pl s) = 0 := by
    rw [Q.red_sub, show Q.red x = T.par s from hd]; exact sub_eq_zero.2 (map_intCast _ _).symm
  have := key _ s rfl (x - T.pl s) hx
  rw [sub_add_cancel] at this
  rw [this]
  obtain ⟨j, hj⟩ : T.M ∣ (x - T.pl s).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h2 : Q.red (((x - T.pl s).val : ℕ) : ZMod T.n) = 0 := by rw [ZMod.natCast_zmod_val]; exact hx
    exact (map_natCast _ _).symm.trans h2
  have h3 := A.nsmul_mem h1 j 0
  have h4 : j • ((T.M : ℕ) : ZMod T.n) = x - T.pl s := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hj, ZMod.natCast_zmod_val]
  rw [h4, zero_add] at h3
  have h5 : F (x - T.pl s, rt) = F (0, rt) := by simpa [hx, Q.red_zero] using h3
  exact h5

theorem no_signs [NeZero T.n] (o3 : T.Ok3) (hM : T.M ∣ T.n) (hT : T.Signs) (F : ZMod T.n × HS T.k → Bool) :
    ¬ (toPar k0 o1 o3 hM).Joined T.tw F := by
  intro hF
  obtain ⟨h, h1, h2, h3⟩ := hT
  have key : ∀ l (d : ℤ × HS T.k), (toPar k0 o1 o3 hM).On ((d.1 : ZMod T.n), d.2) →
      F (((T.walk l d).1 : ZMod T.n), (T.walk l d).2) = xor (T.turns l d) (F ((d.1 : ZMod T.n), d.2)) := by
    intro l
    induction l with
    | nil => intro d _; simp [walk, turns]
    | cons b l ih =>
      intro d hd
      cases b
      · have e1 := hF.1 _ _ hd
        have e2 := Cyc.Par.on_nx _ hd
        change F ((d.1 : ZMod T.n) + (T.cu d.2 : ℤ), hnx d.2) = _ at e1
        change (toPar k0 o1 o3 hM).On ((d.1 : ZMod T.n) + (T.cu d.2 : ℤ), hnx d.2) at e2
        rw [← Int.cast_add] at e1 e2
        simp only [walk, turns]
        rw [ih _ e2, e1]
      · have e1 := hF.2 _ _ hd
        have e2 := Cyc.Par.on_g _ hd
        rw [sh_val] at e1 e2
        change F ((d.1 : ZMod T.n) + (T.sh d.2 : ℤ), T.g d.2) = _ at e1
        change (toPar k0 o1 o3 hM).On ((d.1 : ZMod T.n) + (T.sh d.2 : ℤ), T.g d.2) at e2
        rw [← Int.cast_add] at e1 e2
        simp only [walk, turns]
        rw [ih _ e2, e1]
        cases T.tw d.2 <;> cases T.turns l (d.1 + T.sh d.2, T.g d.2) <;> simp
  have := key T.wk (0, ⟨0, h⟩) (by
    have := Cyc.Par.on_root (toPar k0 o1 o3 hM)
    simp only [Int.cast_zero]; exact this)
  rw [h2, h3, cast_zero h1] at this
  simp at this

end

theorem getD_mem {α : Type*} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[i]? with _ | a
  · right; rfl
  · left; exact List.mem_of_getElem? h

/-- A table that passes gives a map. -/
theorem map (h : T.Ok) : ∃ χ : ℤ, Possible false χ T.m T.n ∧
    6 * ((T.m * T.n : ℤ) - χ) < (T.n * (T.n - 1) : ℤ) + 6 := by
  obtain ⟨⟨n0, M0, hM⟩, o1, o2, o3, ⟨k0, o4, o5⟩, h3, hc⟩ := h
  haveI : NeZero T.n := ⟨by omega⟩
  haveI : NeZero T.M := ⟨by omega⟩
  let E := cyc k0 o1
  let Q : E.Par T.M T.par := toPar k0 o1 o3 hM
  have par_eq : ∀ s (a : ℤ), (T.pl s - a) % T.M = 0 → T.par s = a := fun s a h => cast_eq h
  have main : ∃ χ : ℤ, 12 * T.M * χ = 12 * T.M * (T.m * T.n) -
      (2 * (T.n * Fintype.card (HS T.k)) + 12 * T.M * (T.L.map fun a => ((a.1 : ZMod T.n), T.st k0 a)).length) ∧
      Possible false χ T.m T.n := by
   refine Q.possible (m := T.m) (fun s => s.1 / 3) hnx_div
    (fun F hF d hd => F_const k0 o1 o3 hM hF d hd) (fun s => ⟨T.ka s, o2.1 s⟩)
    (fun s h => ?_) (fun s h => ?_) (fun s h => ?_) (fun j p => ?_) (fun G g0 g1 g2 s s' h h' => ?_)
    (T.L.map fun a => ((a.1 : ZMod T.n), T.st k0 a)) ?_ ?_ ?_ ?_ ?_
   · replace h : T.tw s = false := h
     have := (o2.2.1 (T.g s) true).1
     simp only [link, (o1.2 s).1, (o1.2 s).2.1, h] at this
     exact Fin.ext this.symm
   · replace h : T.tw s = true := h
     have := (o2.2.1 s true).1
     simp only [link, h] at this
     exact Fin.ext this
   · replace h : T.tw s = true := h
     have := (o2.2.1 (hnx s) false).1
     simp only [link, hnx3, h] at this
     exact Fin.ext this
   · obtain ⟨h, h', h''⟩ := o2.2.2.2 j ⟨p.val, ZMod.val_lt p⟩
     refine ⟨⟨_, h⟩, Fin.ext h', (par_eq _ _ h'').trans ?_⟩
     simp
   · refine sep o2 G (link_inv o1 G g0 g1 g2) (congrArg Fin.val h) ?_
     exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 h'
   · intro a ha
     obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
     have := (o4.1 b hb).2
     exact (map_intCast _ _).trans (cast_eq this)
   · intro a ha
     obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
     exact (o4.1 b hb).1
   · rw [List.pairwise_map]
     refine o4.2.imp fun {a b} h => ?_
     rcases h with ⟨h, h'⟩ | h
     · refine .inl ⟨h, fun e => h' ?_⟩
       have : ((a.1 - b.1 : ℤ) : ZMod T.n) = 0 := by push_cast; exact sub_eq_zero.2 e
       rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
       exact Int.emod_eq_zero_of_dvd this
     · exact .inr fun x hx y hy => h _ (List.mem_map_of_mem (f := fun s : HS T.k => s.1 / 3) hx) _
         (List.mem_map_of_mem (f := fun s : HS T.k => s.1 / 3) hy)
   · refine h3.imp (fun h => by simpa using h) fun h F => no_signs k0 o1 o3 hM h F
   · -- every two labels meet
     have jA : ∀ s i, E.jA s i = (T.jA s i : ℤ) := fun s i => by
       fin_cases i <;> simp [Cyc.jA, Num.jA, E, cyc]
     have jB : ∀ s i, E.jB s i = (T.jB s i : ℤ) := fun s i => by
       fin_cases i <;> simp [Cyc.jB, Num.jB, E, sh_val] <;> simp [cyc]
     have half : ∀ x : ℕ, x < T.n / 2 → ∀ y : ZMod T.n, let z : ZMod T.n := ((x + 1 : ℕ) : ℤ)
         (∃ s, E.c s = z ∧ T.par s = Q.red y) ∨ (∃ s, E.c s = -z ∧ T.par s = Q.red (y + z)) ∨
         ∃ a ∈ T.L.map fun a => ((a.1 : ZMod T.n), T.st k0 a), ∃ i,
           (a.1 + E.jA a.2 i = y ∧ a.1 + E.jB a.2 i = y + z) ∨
             (a.1 + E.jB a.2 i = y ∧ a.1 + E.jA a.2 i = y + z) := by
       intro x hx y z
       have hy : Q.red y = ((y.val % T.M : ℕ) : ℤ) := by
         conv_lhs => rw [← ZMod.natCast_zmod_val y]
         rw [Int.cast_natCast, ZMod.natCast_mod]; exact map_natCast _ _
       have hz : Q.red z = ((x + 1 : ℕ) : ℤ) := map_intCast _ _
       rcases o5 x hx (y.val % T.M) (Nat.mod_lt _ M0) with ⟨s, h, h'⟩ | ⟨s, h, h'⟩ | h
       · exact .inl ⟨s, cast_eq h, (par_eq s _ h').trans hy.symm⟩
       · refine .inr (.inl ⟨s, ?_, ?_⟩)
         · rw [← sub_neg_eq_add] at h
           exact (cast_eq h).trans (Int.cast_neg _)
         · rw [par_eq s _ h', Q.red_add, hy, hz, Int.cast_add]
       · obtain ⟨a, ha, i, h⟩ := h y.val (ZMod.val_lt y) rfl
         refine .inr (.inr ⟨_, List.mem_map_of_mem ha, i, ?_⟩)
         have ey : (((y.val : ℕ) : ℤ) : ZMod T.n) = y := by simp
         simp only [jA, jB]
         refine h.imp (fun h => ?_) (fun h => ?_) <;>
         · have h5 := cast_eq h.1
           have h6 := cast_eq h.2
           rw [Int.cast_add, ey] at h5 
           rw [Int.cast_add, Int.cast_add, ey] at h6
           exact ⟨h5, h6⟩
     intro x hx y
     have hv : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).1 h)
     have hl := ZMod.val_lt x
     by_cases h : x.val ≤ T.n / 2
     · have := half (x.val - 1) (by omega) y
       simpa [Nat.sub_add_cancel hv] using this
     · have := half (T.n - x.val - 1) (by omega) (y + x)
       have e : (((T.n - x.val - 1 + 1 : ℕ) : ℤ) : ZMod T.n) = -x := by
         rw [Nat.sub_add_cancel (by omega), Int.cast_natCast, Nat.cast_sub hl.le]; simp
       simp only [e, neg_neg, add_neg_cancel_right] at this
       rcases this with h | h | ⟨a, ha, i, h⟩
       · exact .inr (.inl h)
       · exact .inl h
       · exact .inr (.inr ⟨a, ha, i, by tauto⟩)
  obtain ⟨χ, h1, h2⟩ := main
  refine ⟨χ, h2, ?_⟩
  rw [List.length_map, Fintype.card_fin] at h1
  have hc' : (T.n * (3 * T.k) + 6 * T.M * T.L.length : ℤ) < T.M * (T.n * (T.n - 1) + 6) := by
    have := hc
    zify [show 1 ≤ T.n from n0] at this
    exact this
  push_cast at h1
  have hM' : (0 : ℤ) < T.M := by exact_mod_cast M0
  refine lt_of_mul_lt_mul_left (a := (T.M : ℤ)) ?_ hM'.le
  linarith

end Num
end HeawoodEmpire
