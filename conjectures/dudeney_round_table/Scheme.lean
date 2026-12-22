import conjectures.dudeney_round_table.Reduction

/-! Matchings read off from a circular order of the numbers `1, ..., r`. -/

namespace DudeneyRoundTable

variable {r : ℕ}

/-- The point `x` (sign `true`) or `-x` (sign `false`). -/
def sp (r x : ℕ) (s : Bool) : Pt r := some (if s then (x : ZMod (2 * r + 1)) else -(x : ZMod (2 * r + 1)))

theorem val_cast {x : ℕ} (h : x ≤ 2 * r) : ((x : ZMod (2 * r + 1))).val = x :=
  ZMod.val_natCast_of_lt (by omega)

theorem val_neg {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ 2 * r) : (-(x : ZMod (2 * r + 1))).val = 2 * r + 1 - x := by
  have h1 : (x : ZMod (2 * r + 1)) ≠ 0 := fun h2 => by
    have := congrArg ZMod.val h2
    rw [val_cast h, ZMod.val_zero] at this
    omega
  have : NeZero (x : ZMod (2 * r + 1)) := ⟨h1⟩
  rw [ZMod.val_neg_of_ne_zero, val_cast h]

/-- The size of a residue: `x` for the points `x` and `-x`. -/
def nd (a : ZMod (2 * r + 1)) : ℕ := if a.val ≤ r then a.val else 2 * r + 1 - a.val

/-- The sign of a residue. -/
def sn (a : ZMod (2 * r + 1)) : Bool := decide (a.val ≤ r)

theorem sp_ne_zero {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (s : Bool) :
    (if s then (x : ZMod (2 * r + 1)) else -(x : ZMod (2 * r + 1))) ≠ 0 := by
  intro h2
  have := congrArg ZMod.val h2
  cases s
  · simp only [Bool.false_eq_true, ite_false] at this
    rw [val_neg h0 (by omega), ZMod.val_zero] at this; omega
  · simp only [ite_true] at this
    rw [val_cast (by omega), ZMod.val_zero] at this; omega

theorem nd_sp {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (s : Bool) :
    nd (if s then (x : ZMod (2 * r + 1)) else -(x : ZMod (2 * r + 1))) = x := by
  cases s
  · simp only [nd, Bool.false_eq_true, ite_false]
    rw [val_neg h0 (by omega)]; split_ifs <;> omega
  · simp only [nd, ite_true]
    rw [val_cast (by omega)]; split_ifs; rfl

theorem sn_sp {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (s : Bool) :
    sn (if s then (x : ZMod (2 * r + 1)) else -(x : ZMod (2 * r + 1))) = s := by
  cases s
  · simp only [sn, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    rw [val_neg h0 (by omega)]; omega
  · simp only [sn, ite_true, decide_eq_true_eq]
    rw [val_cast (by omega)]; exact h

theorem sp_nd {a : ZMod (2 * r + 1)} (h : a ≠ 0) : 1 ≤ nd a ∧ nd a ≤ r ∧ sp r (nd a) (sn a) = some a := by
  have h1 : 0 < a.val := ZMod.val_pos.2 h
  have h2 := ZMod.val_lt a
  by_cases h3 : a.val ≤ r
  · have e1 : nd a = a.val := by simp [nd, h3]
    have e2 : sn a = true := by simp [sn, h3]
    rw [e1, e2]
    exact ⟨h1, h3, by simp [sp]⟩
  · have e1 : nd a = 2 * r + 1 - a.val := by simp [nd, h3]
    have e2 : sn a = false := by simp [sn, h3]
    rw [e1, e2]
    refine ⟨by omega, by omega, ?_⟩
    have := ZMod.natCast_self (2 * r + 1)
    simp only [sp, Bool.false_eq_true, ite_false, Option.some.injEq]
    rw [Nat.cast_sub h2.le, this, ZMod.natCast_zmod_val]; ring

theorem pt_cases (v : Pt r) : v = none ∨ v = some 0 ∨ ∃ x s, 1 ≤ x ∧ x ≤ r ∧ v = sp r x s := by
  match v with
  | none => exact Or.inl rfl
  | some a =>
    by_cases h : a = 0
    · exact Or.inr (Or.inl (by rw [h]))
    · obtain ⟨h1, h2, h3⟩ := sp_nd h
      exact Or.inr (Or.inr ⟨_, _, h1, h2, h3.symm⟩)

theorem sp_inj {x y : ℕ} {s t : Bool} (hx : 1 ≤ x) (hx' : x ≤ r) (hy : 1 ≤ y) (hy' : y ≤ r)
    (h : sp r x s = sp r y t) : x = y ∧ s = t := by
  have h := Option.some.inj h
  have h1 := congrArg nd h
  have h2 := congrArg sn h
  rw [nd_sp hx hx', nd_sp hy hy'] at h1
  rw [sn_sp hx hx', sn_sp hy hy'] at h2
  exact ⟨h1, h2⟩

theorem F_sp {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (s : Bool) : F (sp r x s) = sp r x (!s) := by
  have := sp_ne_zero h0 h s
  unfold sp F
  simp only [this, ite_false]
  cases s <;> simp

theorem A_sp {x : ℕ} (h : x < r) : A (sp r x false) = sp r (x + 1) true := by
  have h2 := two_hf (r := r)
  have h3 : -(x : ZMod (2 * r + 1)) ≠ hf r := fun h3 => by
    have h4 : ((r + 1 + x : ℕ) : ZMod (2 * r + 1)) = 0 := by
      push_cast; unfold hf at h3; linear_combination -h3
    have := congrArg ZMod.val h4
    rw [val_cast (by omega), ZMod.val_zero] at this
    omega
  simp only [sp, A, Bool.false_eq_true, ite_false, ite_true, h3, Option.some.injEq]
  push_cast; ring

theorem A_zero (h : 1 ≤ r) : A (some 0 : Pt r) = sp r 1 true := by
  have := A_sp (r := r) (x := 0) (by omega)
  simpa [sp] using this

theorem A_last : A (sp r r false) = none := by
  have h : -(r : ZMod (2 * r + 1)) = hf r := by
    have := two_hf (r := r)
    unfold hf at this ⊢; linear_combination -this
  simp [sp, A, h]

/-- The bit that says whether a number is odd. -/
def od (x : ℕ) : Bool := decide (x % 2 = 1)

theorem U_sp {x y : ℕ} {s t : Bool} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ r) (h : U (sp r x s) (sp r y t)) :
    t = od (y - x) := by
  have key : ∀ k : ℕ, k ≤ 2 * r → ((k : ZMod (2 * r + 1))).val = k := fun k hk => val_cast hk
  have m0 := ZMod.natCast_self (2 * r + 1)
  simp only [U, sp] at h
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · rw [show -(x : ZMod (2 * r + 1)) + -(y : ZMod (2 * r + 1)) = ((2 * r + 1 - (x + y) : ℕ) : ZMod (2 * r + 1)) by
      rw [Nat.cast_sub (by omega), m0]; push_cast; ring, key _ (by omega), Nat.odd_iff] at h
    simp only [od]; symm; rw [decide_eq_false_iff_not]; omega
  · rw [show -(x : ZMod (2 * r + 1)) + (y : ZMod (2 * r + 1)) = ((y - x : ℕ) : ZMod (2 * r + 1)) by
      rw [Nat.cast_sub (by omega)]; ring, key _ (by omega), Nat.odd_iff] at h
    simp only [od]; symm; rw [decide_eq_true_eq]; omega
  · rw [show (x : ZMod (2 * r + 1)) + -(y : ZMod (2 * r + 1)) = ((2 * r + 1 - (y - x) : ℕ) : ZMod (2 * r + 1)) by
      rw [Nat.cast_sub (by omega), m0, Nat.cast_sub (by omega)]; ring, key _ (by omega), Nat.odd_iff] at h
    simp only [od]; symm; rw [decide_eq_false_iff_not]; omega
  · rw [show (x : ZMod (2 * r + 1)) + (y : ZMod (2 * r + 1)) = ((x + y : ℕ) : ZMod (2 * r + 1)) by push_cast; ring,
      key _ (by omega), Nat.odd_iff] at h
    simp only [od]; symm; rw [decide_eq_true_eq]; omega

theorem U_zero {y : ℕ} {t : Bool} (hy : 1 ≤ y) (hy' : y ≤ r) (h : U (some 0) (sp r y t)) : t = od y := by
  simp only [U, sp, zero_add] at h
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · rw [val_neg hy (by omega), Nat.odd_iff] at h
    simp only [od]; symm; rw [decide_eq_false_iff_not]; omega
  · rw [val_cast (by omega), Nat.odd_iff] at h
    simp only [od]; symm; rw [decide_eq_true_eq]; omega

theorem U_none {y : ℕ} {t : Bool} (hy' : y ≤ r) (h : U none (sp r y t)) : t = false := by
  simp only [U, sp] at h
  cases t
  · rfl
  · simp only [ite_true] at h
    rw [show 2 * (y : ZMod (2 * r + 1)) = ((2 * y : ℕ) : ZMod (2 * r + 1)) by push_cast; ring, val_cast (by omega),
      Nat.odd_iff] at h
    omega

/-- The value of a type: an edge of type `t` between places `p` and `q` has colour `p + q - tv t`. -/
def tv (r : ℕ) (t : Bool) : ZMod r := if t then 1 else 0

/-- The sign at `x` of the edge of type `t` between `x` and `y`. Here `k x y` is the sign at the smaller end
of the edge of type `false`, and `z x` is the type of the edge from `x` to `0`. -/
def sg (k : ℕ → ℕ → Bool) (z : ℕ → Bool) (t : Bool) (x y : ℕ) : Bool :=
  if x = y then (if t = z x then od x else false)
  else if x < y then xor (k x y) t
  else od (x - y)

/-- A circular order of `1, ..., r` (number `x` is at place `pos x`) that gives a split of `U`. -/
structure Scheme (r : ℕ) where
  pos : ℕ → ZMod r
  lab : ZMod r → ℕ
  lab_pos_mem : ∀ q, 1 ≤ lab q
  lab_le : ∀ q, lab q ≤ r
  pos_lab : ∀ q, pos (lab q) = q
  lab_pos : ∀ x, 1 ≤ x → x ≤ r → lab (pos x) = x
  k : ℕ → ℕ → Bool
  z : ℕ → Bool
  loc : ∀ x y y', 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → 1 ≤ y' → y' ≤ r → pos y' = pos y + 1 →
    sg k z false x y ≠ sg k z true x y'
  /-- the partners of `0` and of infinity -/
  nz : ZMod r → ℕ
  ni : ZMod r → ℕ
  nz_mem : ∀ c, 1 ≤ nz c ∧ nz c ≤ r
  ni_mem : ∀ c, 1 ≤ ni c ∧ ni c ≤ r
  nz_eq : ∀ c, 2 * pos (nz c) - tv r (z (nz c)) = c
  ni_eq : ∀ c, 2 * pos (ni c) - tv r (!z (ni c)) = c
  nz_un : ∀ y, 1 ≤ y → y ≤ r → nz (2 * pos y - tv r (z y)) = y
  ni_un : ∀ y, 1 ≤ y → y ≤ r → ni (2 * pos y - tv r (!z y)) = y

namespace Scheme
variable (S : Scheme r)

/-- The other end of the edge of type `t` from `x` to the place of `y`. -/
def other (t : Bool) (x y : ℕ) : Pt r :=
  if y = x then (if t = S.z x then some 0 else none) else sp r y (sg S.k S.z t y x)

/-- The type of the edge of colour `c` at `x` with sign `s`. -/
def ty (c : ZMod r) (x : ℕ) (s : Bool) : Bool := s != sg S.k S.z false x (S.lab (c - S.pos x))

/-- The matching of colour `c`. -/
def C (c : ZMod r) (v : Pt r) : Pt r := match v with
  | none => sp r (S.ni c) false
  | some a => if a = 0 then sp r (S.nz c) (od (S.nz c)) else
      S.other (S.ty c (nd a) (sn a)) (nd a) (S.lab (c + tv r (S.ty c (nd a) (sn a)) - S.pos (nd a)))

theorem C_sp (c : ZMod r) {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (s : Bool) :
    S.C c (sp r x s) = S.other (S.ty c x s) x (S.lab (c + tv r (S.ty c x s) - S.pos x)) := by
  unfold C sp
  simp only [sp_ne_zero h0 h s, ite_false, nd_sp h0 h s, sn_sp h0 h s]

theorem mem (q : ZMod r) : 1 ≤ S.lab q ∧ S.lab q ≤ r := ⟨S.lab_pos_mem q, S.lab_le q⟩

/-- The sign is the one that belongs to the type. -/
theorem sg_ty (c : ZMod r) {x : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (s : Bool) :
    s = sg S.k S.z (S.ty c x s) x (S.lab (c + tv r (S.ty c x s) - S.pos x)) := by
  have hl := S.loc x (S.lab (c - S.pos x)) (S.lab (c + 1 - S.pos x)) h0 h (S.mem _).1 (S.mem _).2 (S.mem _).1
    (S.mem _).2 (by rw [S.pos_lab, S.pos_lab]; ring)
  by_cases hs : s = sg S.k S.z false x (S.lab (c - S.pos x))
  · have : S.ty c x s = false := by simp [ty, ← hs]
    rw [this]; simpa [tv] using hs
  · have : S.ty c x s = true := by simpa [ty] using hs
    rw [this]
    simp only [tv, ite_true]
    revert hl hs
    generalize sg S.k S.z false x _ = a
    generalize sg S.k S.z true x _ = b
    cases s <;> cases a <;> cases b <;> simp

/-- The edge of type `t` between `x` and `y`. -/
theorem edge {x y : ℕ} (h0 : 1 ≤ x) (h : x ≤ r) (h0' : 1 ≤ y) (h' : y ≤ r) (t : Bool) :
    S.C (S.pos x + S.pos y - tv r t) (sp r x (sg S.k S.z t x y)) = S.other t x y := by
  have hty : S.ty (S.pos x + S.pos y - tv r t) x (sg S.k S.z t x y) = t := by
    cases t
    · simp [ty, tv, S.lab_pos y h0' h']
    · have hl := S.loc x (S.lab (S.pos y - 1)) y h0 h (S.mem _).1 (S.mem _).2 h0' h' (by rw [S.pos_lab]; ring)
      simp only [ty, tv, ite_true]
      rw [show S.pos x + S.pos y - 1 - S.pos x = S.pos y - 1 by ring]
      simpa using hl.symm
  rw [C_sp S _ h0 h, hty, show S.pos x + S.pos y - tv r t + tv r t - S.pos x = S.pos y by ring, S.lab_pos y h0' h']

theorem edge' {x y : ℕ} (hxy : x ≠ y) (h0 : 1 ≤ x) (h : x ≤ r) (h0' : 1 ≤ y) (h' : y ≤ r) (t : Bool) {c : ZMod r}
    (hc : S.pos x + S.pos y - tv r t = c) :
    S.C c (sp r x (sg S.k S.z t x y)) = sp r y (sg S.k S.z t y x) := by
  rw [← hc, S.edge h0 h h0' h', other, if_neg hxy.symm]

theorem at_zero {y : ℕ} (h0 : 1 ≤ y) (h : y ≤ r) {c : ZMod r} (hc : 2 * S.pos y - tv r (S.z y) = c) :
    S.C c (some 0) = sp r y (od y) := by
  simp only [C, ite_true]
  rw [← hc, S.nz_un y h0 h]

theorem at_inf {y : ℕ} (h0 : 1 ≤ y) (h : y ≤ r) {c : ZMod r} (hc : 2 * S.pos y - tv r (!S.z y) = c) :
    S.C c none = sp r y false := by
  simp only [C]
  rw [← hc, S.ni_un y h0 h]

theorem to_zero {y : ℕ} (h0 : 1 ≤ y) (h : y ≤ r) {c : ZMod r} (hc : 2 * S.pos y - tv r (S.z y) = c) :
    S.C c (sp r y (od y)) = some 0 := by
  have := S.edge h0 h h0 h (S.z y)
  simp only [sg, other, ite_true] at this
  rw [← hc, two_mul]; exact this

theorem to_inf {y : ℕ} (h0 : 1 ≤ y) (h : y ≤ r) {c : ZMod r} (hc : 2 * S.pos y - tv r (!S.z y) = c) :
    S.C c (sp r y false) = none := by
  have := S.edge h0 h h0 h (!S.z y)
  simp only [sg, other, ite_true] at this
  rw [← hc, two_mul]; simpa using this

theorem inv (c : ZMod r) (v : Pt r) : S.C c (S.C c v) = v := by
  rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩
  · obtain ⟨h1, h2⟩ := S.ni_mem c
    rw [S.at_inf h1 h2 (S.ni_eq c), S.to_inf h1 h2 (S.ni_eq c)]
  · obtain ⟨h1, h2⟩ := S.nz_mem c
    rw [S.at_zero h1 h2 (S.nz_eq c), S.to_zero h1 h2 (S.nz_eq c)]
  · have hs := S.sg_ty c h0 h s
    rw [S.C_sp c h0 h]
    set t := S.ty c x s
    obtain ⟨h1, h2⟩ := S.mem (c + tv r t - S.pos x)
    have hp := S.pos_lab (c + tv r t - S.pos x)
    set y := S.lab (c + tv r t - S.pos x)
    by_cases hyx : y = x
    · rw [hyx] at hp hs
      by_cases ht : t = S.z x
      · have : S.other t x y = some 0 := by simp [other, hyx, ht]
        rw [this, S.at_zero h0 h (by rw [← ht]; linear_combination hp)]
        rw [hs]; simp [sg, ht]
      · have ht' : t = !S.z x := by revert ht; cases t <;> cases S.z x <;> simp
        have : S.other t x y = none := by simp [other, hyx, ht]
        rw [this, S.at_inf h0 h (by rw [← ht']; linear_combination hp)]
        rw [hs]; simp [sg, ht]
    · have : S.other t x y = sp r y (sg S.k S.z t y x) := by simp [other, hyx]
      rw [this, S.edge' hyx h1 h2 h0 h t (by rw [hp]; ring), ← hs]

theorem ne (c : ZMod r) (v : Pt r) : S.C c v ≠ v := by
  rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩
  · simp [C, sp]
  · obtain ⟨h1, h2⟩ := S.nz_mem c
    rw [S.at_zero h1 h2 (S.nz_eq c)]
    intro h3
    exact sp_ne_zero h1 h2 _ (Option.some.inj h3)
  · rw [S.C_sp c h0 h]
    set t := S.ty c x s
    obtain ⟨h1, h2⟩ := S.mem (c + tv r t - S.pos x)
    set y := S.lab (c + tv r t - S.pos x)
    unfold other
    split_ifs with h3 h4
    · intro h5; exact sp_ne_zero h0 h _ (Option.some.inj h5).symm
    · simp [sp]
    · intro h5; exact h3 (sp_inj h1 h2 h0 h h5).1

theorem disj (i j : ZMod r) (v : Pt r) (hv : S.C i v = S.C j v) : i = j := by
  rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩
  · obtain ⟨h1, h2⟩ := S.ni_mem i
    obtain ⟨h3, h4⟩ := S.ni_mem j
    rw [S.at_inf h1 h2 (S.ni_eq i), S.at_inf h3 h4 (S.ni_eq j)] at hv
    rw [← S.ni_eq i, ← S.ni_eq j, (sp_inj h1 h2 h3 h4 hv).1]
  · obtain ⟨h1, h2⟩ := S.nz_mem i
    obtain ⟨h3, h4⟩ := S.nz_mem j
    rw [S.at_zero h1 h2 (S.nz_eq i), S.at_zero h3 h4 (S.nz_eq j)] at hv
    rw [← S.nz_eq i, ← S.nz_eq j, (sp_inj h1 h2 h3 h4 hv).1]
  · have hs := S.sg_ty i h0 h s
    have hs' := S.sg_ty j h0 h s
    rw [S.C_sp i h0 h, S.C_sp j h0 h] at hv
    generalize S.ty i x s = t at *
    generalize S.ty j x s = t' at *
    obtain ⟨h1, h2⟩ := S.mem (i + tv r t - S.pos x)
    obtain ⟨h3, h4⟩ := S.mem (j + tv r t' - S.pos x)
    have hp := S.pos_lab (i + tv r t - S.pos x)
    have hp' := S.pos_lab (j + tv r t' - S.pos x)
    generalize S.lab (i + tv r t - S.pos x) = y at *
    generalize S.lab (j + tv r t' - S.pos x) = y' at *
    have key : y = y' ∧ t = t' := by
      unfold other at hv
      by_cases e : y = x <;> by_cases e' : y' = x <;> simp only [e, e', ite_true, ite_false] at hv
      · refine ⟨e.trans e'.symm, ?_⟩
        by_cases a : t = S.z x <;> by_cases b : t' = S.z x <;> simp only [a, b, ite_true, ite_false] at hv
        · exact a.trans b.symm
        · simp at hv
        · simp at hv
        · revert a b; cases t <;> cases t' <;> cases S.z x <;> simp
      · exfalso; split_ifs at hv
        · exact sp_ne_zero h3 h4 _ (Option.some.inj hv).symm
        · simp [sp] at hv
      · exfalso; split_ifs at hv
        · exact sp_ne_zero h1 h2 _ (Option.some.inj hv)
        · simp [sp] at hv
      · obtain ⟨a, b⟩ := sp_inj h1 h2 h3 h4 hv
        refine ⟨a, ?_⟩
        subst a
        have hxy : x ≠ y := fun h => e h.symm
        rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
        · simp only [sg, hxy, hlt, ite_true, ite_false] at hs hs'
          rw [hs'] at hs
          revert hs; cases t <;> cases t' <;> cases S.k x y <;> simp
        · simp only [sg, e, hlt, ite_true, ite_false] at b
          revert b; cases t <;> cases t' <;> cases S.k y x <;> simp
    obtain ⟨rfl, rfl⟩ := key
    have := hp.symm.trans hp'
    linear_combination this

theorem conn [NeZero r] (c : ZMod r) : Conn F (S.C c) := by
  intro R hR hF hC
  have fl : ∀ x, 1 ≤ x → x ≤ r → ∀ s t, R (sp r x s) (sp r x t) := by
    intro x h0 h s t
    have := hF (sp r x s)
    rw [F_sp h0 h] at this
    cases s <;> cases t
    · exact hR.refl _
    · exact this
    · exact this
    · exact hR.refl _
  have go : ∀ x y t, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → S.pos x + S.pos y - tv r t = c → R (sp r x true) (sp r y true) := by
    intro x y t h0 h h0' h' hc
    by_cases hxy : x = y
    · subst hxy; exact hR.refl _
    · have := hC (sp r x (sg S.k S.z t x y))
      rw [S.edge' hxy h0 h h0' h' t hc] at this
      exact hR.trans (fl x h0 h _ _) (hR.trans this (fl y h0' h' _ _))
  have step : ∀ q, R (sp r (S.lab q) true) (sp r (S.lab (q + 1)) true) := by
    intro q
    refine hR.trans (go (S.lab q) (S.lab (c - q)) false (S.mem _).1 (S.mem _).2 (S.mem _).1 (S.mem _).2 ?_)
      (go (S.lab (c - q)) (S.lab (q + 1)) true (S.mem _).1 (S.mem _).2 (S.mem _).1 (S.mem _).2 ?_)
    · rw [S.pos_lab, S.pos_lab]; simp [tv]
    · rw [S.pos_lab, S.pos_lab]; simp only [tv, ite_true]; ring
  have all : ∀ n : ℕ, R (sp r (S.lab 0) true) (sp r (S.lab (n : ZMod r)) true) := by
    intro n
    induction n with
    | zero => simpa using hR.refl _
    | succ n ih => push_cast; exact hR.trans ih (step _)
  have all' : ∀ x s, 1 ≤ x → x ≤ r → R (sp r (S.lab 0) true) (sp r x s) := by
    intro x s h0 h
    have := all (S.pos x).val
    rw [ZMod.natCast_zmod_val, S.lab_pos x h0 h] at this
    exact hR.trans this (fl x h0 h _ _)
  have all'' : ∀ v, R (sp r (S.lab 0) true) v := by
    intro v
    rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩
    · obtain ⟨h1, h2⟩ := S.ni_mem c
      have := hC none
      rw [S.at_inf h1 h2 (S.ni_eq c)] at this
      exact hR.trans (all' _ _ h1 h2) (hR.symm this)
    · obtain ⟨h1, h2⟩ := S.nz_mem c
      have := hC (some 0)
      rw [S.at_zero h1 h2 (S.nz_eq c)] at this
      exact hR.trans (all' _ _ h1 h2) (hR.symm this)
    · exact all' x s h0 h
  exact fun v w => hR.trans (hR.symm (all'' v)) (all'' w)

theorem cov (v w : Pt r) (hvw : v ≠ w) (hU : U v w) : ∃ c, S.C c v = w := by
  have main : ∀ x y s t, 1 ≤ x → x < y → y ≤ r → U (sp r x s) (sp r y t) → ∃ c, S.C c (sp r x s) = sp r y t := by
    intro x y s t h0 h h' hU
    have ht := U_sp h0 h h' hU
    let e : Bool := xor (S.k x y) s
    refine ⟨S.pos x + S.pos y - tv r e, ?_⟩
    have := S.edge' (x := x) (y := y) (by omega) h0 (by omega) (by omega) h' e rfl
    have e1 : sg S.k S.z e x y = s := by
      simp only [sg, show x ≠ y by omega, h, ite_true, ite_false, e]
      cases S.k x y <;> cases s <;> rfl
    have e2 : sg S.k S.z e y x = t := by
      simp only [sg, show y ≠ x by omega, show ¬ y < x by omega, ite_false, ht]
    rwa [e1, e2] at this
  have flip : ∀ c v w, S.C c v = w → S.C c w = v := fun c v w h => by rw [← h, S.inv]
  rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩ <;> rcases pt_cases w with rfl | rfl | ⟨y, t, h0', h', rfl⟩
  · exact absurd rfl hvw
  · simp [U] at hU
  · rw [U_none h' hU]
    exact ⟨_, S.at_inf h0' h' rfl⟩
  · simp [U] at hU
  · exact absurd rfl hvw
  · rw [U_zero h0' h' hU]
    exact ⟨_, S.at_zero h0' h' rfl⟩
  · rw [U_none h (U_symm hU)]
    exact ⟨_, S.to_inf h0 h rfl⟩
  · rw [U_zero h0 h (U_symm hU)]
    exact ⟨_, S.to_zero h0 h rfl⟩
  · rcases lt_trichotomy x y with hlt | rfl | hlt
    · exact main x y s t h0 hlt h' hU
    · exfalso
      have : t = !s := by
        cases s <;> cases t <;> first | rfl | exact absurd rfl hvw
      subst this
      simp only [U, sp] at hU
      cases s <;> simp at hU
    · obtain ⟨c, hc⟩ := main y x t s h0' hlt h (U_symm hU)
      exact ⟨c, flip _ _ _ hc⟩

/-- The split of `U` that belongs to the order. -/
def split [NeZero r] : Split r (ZMod r) where
  C := S.C
  inv := S.inv
  ne := S.ne
  conn := S.conn
  cov := S.cov

/-- The colour of the chain edge from `-x` to `x + 1`. -/
theorem chain {x : ℕ} (h0 : 1 ≤ x) (h : x < r) {c : ZMod r}
    (hc : S.pos x + S.pos (x + 1) - tv r (S.k x (x + 1)) = c) : S.C c (sp r x false) = A (sp r x false) := by
  have := S.edge' (x := x) (y := x + 1) (by omega) h0 (by omega) (by omega) (by omega) (S.k x (x + 1)) hc
  rw [A_sp h]
  have e1 : sg S.k S.z (S.k x (x + 1)) x (x + 1) = false := by simp [sg]
  have e2 : sg S.k S.z (S.k x (x + 1)) (x + 1) x = true := by simp [sg, od]
  rwa [e1, e2] at this

theorem chain_zero (h : 1 ≤ r) {c : ZMod r} (hc : 2 * S.pos 1 - tv r (S.z 1) = c) :
    S.C c (some 0) = A (some 0) := by
  rw [S.at_zero le_rfl h hc, A_zero h]; rfl

theorem chain_last (h : 1 ≤ r) {c : ZMod r} (hc : 2 * S.pos r - tv r (!S.z r) = c) :
    S.C c (sp r r false) = A (sp r r false) := by
  rw [S.to_inf h le_rfl hc, A_last]

end Scheme

end DudeneyRoundTable
