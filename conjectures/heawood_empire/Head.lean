import conjectures.heawood_empire.Cyclic

/-!
# The ladder and its head

`n = 12 t + r`.  The sides of one empire's triangles are those of a ladder of `2 N` triangles, `N` about
`2 t`, and those of a head, which is the same for every `t`: its steps are `z t + c` with small
fixed `z` and `c`.  The head is a table, and everything asked of it is checked by `decide`.
-/

open Function

namespace HeawoodEmpire

structure Head where
  r : ℕ
  /-- rungs from `2 t + C0` down, upper rail from `4 t + U0`, the two rails differ by `2 t + d0`,
  length `2 t + Na` -/
  C0 : ℤ
  U0 : ℤ
  d0 : ℤ
  lo : Bool
  Na : ℤ
  k : ℕ
  cur : List (ℤ × ℤ)
  gl : List ℕ
  twl : List Bool
  loo : List ℕ
  hc : ℕ
  kap : List ℕ
  par : List ℕ
  rk : List ℕ
  roots : List ℕ
  /-- a tree of the head's triangles: where the first corner of each is, through which side it hangs,
  how high; and how the closed walks add up to one -/
  pot : List (ℤ × ℤ)
  ent : List ℕ
  ht : List ℕ
  cmb : List (ℕ × ℤ × ℤ)
  cmn : ℤ × ℤ

/-- The step `z t + c`. -/
def val (n t : ℕ) (a : ℤ × ℤ) : ZMod n := ((a.1 * t + a.2 : ℤ) : ZMod n)

/-- Two steps that are equal for every `t`. -/
def eqv (r : ℕ) (a b : ℤ × ℤ) : Prop := (a.1 - b.1) % 12 = 0 ∧ 12 * (a.2 - b.2) = r * (a.1 - b.1)

instance (r a b) : Decidable (eqv r a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem val_eqv {r t : ℕ} {a b : ℤ × ℤ} (h : eqv r a b) : val (12 * t + r) t a = val (12 * t + r) t b := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨q, hq⟩ : (12 : ℤ) ∣ a.1 - b.1 := Int.dvd_of_emod_eq_zero h1
  have h3 : a.2 - b.2 = r * q := by rw [hq] at h2; linarith
  unfold val
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨-q, ?_⟩
  push_cast
  linear_combination -(t : ℤ) * hq - h3

theorem val_add (n t a b) : val n t (a + b) = val n t a + val n t b := by
  simp only [val, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem val_neg (n t a) : val n t (-a) = -val n t a := by
  simp only [val, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
theorem val_zero (n t) : val n t 0 = 0 := by simp [val]
theorem val_sub (n t a b) : val n t (a - b) = val n t a - val n t b := by
  rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

namespace Head
variable (H : Head)

/-! ### The ladder -/

/-- The rails: `u i` runs down from the top and up from the bottom, taking turns. -/
def u (t i : ℕ) : ℤ :=
  if xor (i % 2 = 0) H.lo then 4 * t + H.U0 - (i / 2 : ℕ) else 2 * t + H.U0 - H.C0 + (i / 2 : ℕ)

def d (t : ℕ) : ℤ := 2 * t + H.d0

/-- A side of the ladder: rung `i`, upper (`true`) or lower triangle, side `0, 1, 2`. -/
abbrev LS (N : ℕ) := Fin N × Bool × Fin 3

def lc (t : ℕ) {N : ℕ} : LS N → ℤ
  | (i, true, 0) => H.u t i
  | (i, true, 1) => H.u t (i + 1) - H.u t i
  | (i, true, 2) => -H.u t (i + 1)
  | (i, false, 0) => -(H.u t i + H.d t)
  | (i, false, 1) => H.u t (i + 1) + H.d t
  | (i, false, 2) => H.u t i - H.u t (i + 1)

/-- The turned triangles: the upper ones with `i = 1, 3, ..., 2 J - 1`. -/
def turned (J i : ℕ) : Bool := i % 2 = 1 && i < 2 * J

def lnx (J : ℕ) {N : ℕ} : LS N → LS N
  | (i, true, j) => (i, true, if turned J i then j + 2 else j + 1)
  | (i, false, j) => (i, false, j + 1)

def lpos (t J : ℕ) {N : ℕ} : LS N → ℤ
  | (_, true, 0) => 0
  | (i, true, 1) => if turned J i then H.u t i - H.u t (i + 1) else H.u t i
  | (i, true, 2) => if turned J i then H.u t i else H.u t (i + 1)
  | (_, false, 0) => 0
  | (i, false, 1) => -(H.u t i + H.d t)
  | (i, false, 2) => H.u t (i + 1) - H.u t i

/-- The other triangle at a side of the ladder, or one of the four loose sides. -/
def lg {N : ℕ} : LS N → LS N ⊕ Fin 4
  | (i, true, 0) => if i.1 = 0 then .inr 0 else .inl (⟨i.1 - 1, by omega⟩, true, 2)
  | (i, true, 1) => .inl (i, false, 2)
  | (i, true, 2) => if h : i.1 + 1 < N then .inl (⟨i.1 + 1, h⟩, true, 0) else .inr 1
  | (i, false, 0) => if i.1 = 0 then .inr 2 else .inl (⟨i.1 - 1, by omega⟩, false, 1)
  | (i, false, 1) => if h : i.1 + 1 < N then .inl (⟨i.1 + 1, h⟩, false, 0) else .inr 3
  | (i, false, 2) => .inl (i, true, 1)

def ll {N : ℕ} (hN : 0 < N) : Fin 4 → LS N :=
  ![(⟨0, hN⟩, true, 0), (⟨N - 1, by omega⟩, true, 2), (⟨0, hN⟩, false, 0),
    (⟨N - 1, by omega⟩, false, 1)]

theorem lnx3 (J : ℕ) {N : ℕ} (x : LS N) : lnx J (lnx J (lnx J x)) = x := by
  obtain ⟨i, b, j⟩ := x
  rcases h : turned J i <;> cases b <;> fin_cases j <;> simp [lnx, h] <;> rfl

theorem lnx_ne (J : ℕ) {N : ℕ} (x : LS N) : lnx J x ≠ x := by
  obtain ⟨i, b, j⟩ := x
  rcases h : turned J i <;> cases b <;> fin_cases j <;> simp [lnx, h]

theorem lsum (t J : ℕ) {N : ℕ} (x : LS N) :
    H.lc t x + H.lc t (lnx J x) + H.lc t (lnx J (lnx J x)) = 0 := by
  obtain ⟨i, b, j⟩ := x
  rcases h : turned J i <;> cases b <;> fin_cases j <;> simp [lnx, h, lc] <;> ring

theorem lpos_nx (t J : ℕ) {N : ℕ} (x : LS N) :
    H.lpos t J (lnx J x) = H.lpos t J x + H.lc t x := by
  obtain ⟨i, b, j⟩ := x
  rcases h : turned J i <;> cases b <;> fin_cases j <;> simp [lnx, h, lc, lpos] <;> ring

theorem lg_ll {N : ℕ} (hN : 0 < N) (j : Fin 4) : lg (ll hN j) = .inr j := by
  have : ¬ (N - 1 + 1 < N) := by omega
  fin_cases j <;> simp [ll, lg, this]

theorem lg_inr {N : ℕ} (hN : 0 < N) : ∀ {x : LS N} {j}, lg x = .inr j → x = ll hN j
  | (⟨i, hi⟩, true, 0), j, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inr.inj h; subst h0; rfl
  | (⟨i, hi⟩, true, 1), j, h => by simp [lg] at h
  | (⟨i, hi⟩, true, 2), j, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inr.inj h; simp [ll]; omega
  | (⟨i, hi⟩, false, 0), j, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inr.inj h; subst h0; rfl
  | (⟨i, hi⟩, false, 1), j, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inr.inj h; simp [ll]; omega
  | (⟨i, hi⟩, false, 2), j, h => by simp [lg] at h

/-- Everything about a glued pair of ladder sides can be checked on rungs that follow each other. -/
theorem lg_ind {N : ℕ} {P : LS N → LS N → Prop} (h1 : ∀ i, P (i, true, 1) (i, false, 2))
    (h1' : ∀ i, P (i, false, 2) (i, true, 1))
    (h2 : ∀ i (h : i + 1 < N), P (⟨i, by omega⟩, true, 2) (⟨i + 1, h⟩, true, 0))
    (h2' : ∀ i (h : i + 1 < N), P (⟨i + 1, h⟩, true, 0) (⟨i, by omega⟩, true, 2))
    (h3 : ∀ i (h : i + 1 < N), P (⟨i, by omega⟩, false, 1) (⟨i + 1, h⟩, false, 0))
    (h3' : ∀ i (h : i + 1 < N), P (⟨i + 1, h⟩, false, 0) (⟨i, by omega⟩, false, 1)) :
    ∀ {x y : LS N}, lg x = .inl y → P x y
  | (⟨i, hi⟩, true, 0), y, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inl.inj h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact h2' i hi
  | (i, true, 1), y, h => by obtain rfl := Sum.inl.inj h; exact h1 i
  | (⟨i, hi⟩, true, 2), y, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inl.inj h; exact h2 i h0
  | (⟨i, hi⟩, false, 0), y, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inl.inj h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact h3' i hi
  | (⟨i, hi⟩, false, 1), y, h => by
    simp only [lg] at h; split_ifs at h with h0
    obtain rfl := Sum.inl.inj h; exact h3 i h0
  | (i, false, 2), y, h => by obtain rfl := Sum.inl.inj h; exact h1' i

theorem lg_inl {N : ℕ} {x y : LS N} (h : lg x = .inl y) : lg y = .inl x :=
  lg_ind (P := fun x y => lg y = .inl x) (fun i => rfl) (fun i => rfl)
    (fun i h => by simp [lg]) (fun i h => by simp [lg, h]) (fun i h => by simp [lg])
    (fun i h => by simp [lg, h]) h

theorem lg_ne {N : ℕ} {x y : LS N} (h : lg x = .inl y) : y ≠ x :=
  lg_ind (P := fun x y => y ≠ x) (fun i => by simp) (fun i => by simp)
    (fun i h => by simp) (fun i h => by simp) (fun i h => by simp)
    (fun i h => by simp) h

theorem lg_cur (t : ℕ) {N : ℕ} {x y : LS N} (h : lg x = .inl y) : H.lc t y = -H.lc t x :=
  lg_ind (P := fun x y => H.lc t y = -H.lc t x) (fun i => by simp [lc]) (fun i => by simp [lc])
    (fun i h => by simp [lc]) (fun i h => by simp [lc]) (fun i h => by simp [lc])
    (fun i h => by simp [lc]) h

/-! ### The head -/

abbrev HS (k : ℕ) := Fin (3 * k)

def hnx {k : ℕ} (s : HS k) : HS k :=
  ⟨if s.1 % 3 = 2 then s.1 - 2 else s.1 + 1, by split_ifs <;> omega⟩

theorem hnx3 {k : ℕ} (s : HS k) : hnx (hnx (hnx s)) = s := by
  ext; simp only [hnx]; split_ifs <;> omega
theorem hnx_ne {k : ℕ} (s : HS k) : hnx s ≠ s := by
  intro h; have := congrArg Fin.val h; simp only [hnx] at this; split_ifs at this <;> omega

def cu (s : HS H.k) : ℤ × ℤ := H.cur.getD s 0
def tw (s : HS H.k) : Bool := H.twl.getD s false
def hpos (s : HS H.k) : ℤ × ℤ :=
  if s.1 % 3 = 0 then 0 else if s.1 % 3 = 1 then H.cur.getD (s - 1) 0
  else H.cur.getD (s - 2) 0 + H.cur.getD (s - 1) 0
def hg (s : HS H.k) : HS H.k ⊕ Fin 4 :=
  if h : H.gl.getD s 0 < 3 * H.k then .inl ⟨H.gl.getD s 0, h⟩
  else if h : H.gl.getD s 0 - 3 * H.k < 4 then .inr ⟨H.gl.getD s 0 - 3 * H.k, h⟩ else .inr 0
def hl (hk : 0 < H.k) (j : Fin 4) : HS H.k := ⟨H.loo.getD j 0 % (3 * H.k), Nat.mod_lt _ (by omega)⟩

/-- `u 0` and `u N` as steps. -/
def u0 : ℤ × ℤ := if H.lo then (2, H.U0 - H.C0) else (4, H.U0)
def uN : ℤ × ℤ := if xor (H.Na % 2 = 0) H.lo then (3, H.U0 - H.Na / 2) else (3, H.U0 - H.C0 + H.Na / 2)
/-- The steps of the four loose sides of the ladder. -/
def lcs : Fin 4 → ℤ × ℤ := ![H.u0, -H.uN, -(H.u0 + (2, H.d0)), H.uN + (2, H.d0)]

theorem u_zero (t : ℕ) : H.u t 0 = H.u0.1 * t + H.u0.2 := by
  rcases h : H.lo <;> simp [u, u0, h]
  ring

theorem u_N (t N : ℕ) (hN : (N : ℤ) = 2 * t + H.Na) : H.u t N = H.uN.1 * t + H.uN.2 := by
  have h2 : ((N / 2 : ℕ) : ℤ) = t + H.Na / 2 := by omega
  have h3 : (N % 2 = 0) ↔ H.Na % 2 = 0 := by omega
  rcases h : H.lo <;> by_cases h4 : H.Na % 2 = 0 <;> simp [u, uN, h, h3, h4, h2] <;> ring

theorem lcs_val (n t N : ℕ) (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N) (j : Fin 4) :
    val n t (H.lcs j) = ((H.lc t (ll h0 j) : ℤ) : ZMod n) := by
  have e1 := H.u_zero t
  have e2 := H.u_N t N hN
  have e3 : N - 1 + 1 = N := by omega
  unfold val
  congr 1
  fin_cases j <;> simp [lcs, ll, lc, e1, e2, e3, d] <;> ring

/-- The side `s` of the head and the side on its other side fit. -/
def Fit (hk : 0 < H.k) (s : HS H.k) : Prop :=
  match H.hg s with
  | .inl s' => H.hg s' = .inl s ∧ H.tw s' = H.tw s ∧
      eqv H.r (H.cu s') (if H.tw s then H.cu s else -H.cu s) ∧
      (s' = s → H.tw s = false ∧ (H.cu s).1 = 6 ∧ 2 * (H.cu s).2 = H.r)
  | .inr j => s = H.hl hk j

instance (hk s) : Decidable (H.Fit hk s) := by unfold Fit; split <;> infer_instance

/-- What makes the head a head. -/
structure Good : Prop where
  r0 : 0 < H.r
  k0 : 0 < H.k
  sum : ∀ s, eqv H.r (H.cu s + H.cu (hnx s) + H.cu (hnx (hnx s))) 0
  fit : ∀ s, H.Fit k0 s
  fit_l : ∀ j, H.hg (H.hl k0 j) = .inr j ∧
    eqv H.r (H.cu (H.hl k0 j)) (if H.tw (H.hl k0 j) then H.lcs j else -H.lcs j)

section cyc
variable {H} (G : H.Good) {t N : ℕ} (J : ℕ) (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N)

abbrev Side (H : Head) (N : ℕ) := LS N ⊕ HS H.k

def cc (t : ℕ) (x : Side H N) : ZMod (12 * t + H.r) :=
  Sum.elim (fun x => ((H.lc t x : ℤ) : ZMod _)) (fun s => val _ t (H.cu s)) x

def cg (h0 : 0 < N) : Side H N → Side H N
  | .inl x => match lg x with
    | .inl y => .inl y
    | .inr j => .inr (H.hl G.k0 j)
  | .inr s => match H.hg s with
    | .inl s' => .inr s'
    | .inr j => .inl (ll h0 j)

def ctw : Side H N → Bool
  | .inl x => match lg x with
    | .inl _ => false
    | .inr j => H.tw (H.hl G.k0 j)
  | .inr s => H.tw s

theorem cg_ll {x : LS N} {y} (h : lg x = .inl y) : cg G h0 (.inl x) = .inl y := by simp only [cg, h]
theorem cg_lr (j) : cg G h0 (.inl (ll h0 j)) = .inr (H.hl G.k0 j) := by simp only [cg, lg_ll]
theorem cg_rr {s s' : HS H.k} (h : H.hg s = .inl s') : cg G h0 (.inr s) = .inr s' := by
  simp only [cg, h]
theorem cg_rl (j) : cg G h0 (.inr (H.hl G.k0 j)) = .inl (ll h0 j) := by
  simp only [cg, (G.fit_l j).1]
theorem ctw_ll {x : LS N} {y} (h : lg x = .inl y) : ctw G (.inl x) = false := by simp only [ctw, h]
theorem ctw_lr (j) : ctw G (.inl (ll h0 j)) = H.tw (H.hl G.k0 j) := by simp only [ctw, lg_ll]

/-- Four kinds of glued sides. -/
theorem side_cases {P : Side H N → Prop} (h1 : ∀ x y, lg x = .inl y → P (.inl x))
    (h2 : ∀ j, P (.inl (ll h0 j))) (h3 : ∀ s s', H.hg s = .inl s' → P (.inr s))
    (h4 : ∀ j, P (.inr (H.hl G.k0 j))) : ∀ s, P s
  | .inl x => by
    rcases h : lg x with y | j
    · exact h1 x y h
    · rw [lg_inr h0 h]; exact h2 j
  | .inr s => by
    rcases h : H.hg s with s' | j
    · exact h3 s s' h
    · have := G.fit s
      rw [Fit, h] at this
      rw [show s = H.hl G.k0 j from this]; exact h4 j

include G in
theorem fit_inl {s s'} (h : H.hg s = .inl s') : H.hg s' = .inl s ∧ H.tw s' = H.tw s ∧
      eqv H.r (H.cu s') (if H.tw s then H.cu s else -H.cu s) ∧
      (s' = s → H.tw s = false ∧ (H.cu s).1 = 6 ∧ 2 * (H.cu s).2 = H.r) := by
  have := G.fit s
  rwa [Fit, h] at this

include hN in
theorem cc_g (s : Side H N) : cc t (cg G h0 s) = if ctw G s then cc t s else -cc t s := by
  refine side_cases G h0 (P := fun s => cc t (cg G h0 s) = if ctw G s then cc t s else -cc t s)
    (fun x y h => ?_) (fun j => ?_) (fun s s' h => ?_) (fun j => ?_) s
  · rw [cg_ll G h0 h, ctw_ll G h]
    simp only [cc, Sum.elim_inl, H.lg_cur t h]; push_cast; simp
  · rw [cg_lr G h0, ctw_lr G h0]
    simp only [cc, Sum.elim_inl, Sum.elim_inr, val_eqv (G.fit_l j).2, ← H.lcs_val _ t N hN h0 j]
    split_ifs <;> simp [val_neg]
  · rw [cg_rr G h0 h]
    have e : ctw G (.inr s : Side H N) = H.tw s := rfl
    rw [e]
    simp only [cc, Sum.elim_inr, val_eqv (fit_inl G h).2.2.1]
    split_ifs <;> simp [val_neg]
  · rw [cg_rl G h0]
    have := val_eqv (t := t) (G.fit_l j).2
    have e : ctw G (.inr (H.hl G.k0 j) : Side H N) = H.tw (H.hl G.k0 j) := rfl
    rw [e]
    simp only [cc, Sum.elim_inl, Sum.elim_inr, this, ← H.lcs_val _ t N hN h0 j]
    split_ifs <;> simp [val_neg]

include G in
theorem hpos_nx (s : HS H.k) : val (12 * t + H.r) t (H.hpos (hnx s)) =
    val _ t (H.hpos s) + val _ t (H.cu s) := by
  have hs : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2 := by omega
  rcases hs with hs | hs | hs
  · have e : (hnx s).1 = s.1 + 1 := by simp [hnx, hs]
    have e2 : (s.1 + 1) % 3 = 1 := by omega
    simp only [hpos, e, hs, e2, cu]; simp [val_zero]
  · have e : (hnx s).1 = s.1 + 1 := by simp [hnx, hs]
    have e2 : (s.1 + 1) % 3 = 2 := by omega
    simp only [hpos, e, hs, e2, cu, ← val_add]; simp
  · have e : (hnx s).1 = s.1 - 2 := by simp [hnx, hs]
    have e2 : (s.1 - 2) % 3 = 0 := by omega
    have e3 : (hnx (hnx s)).1 = s.1 - 1 := by
      rw [show hnx (hnx s) = ⟨s.1 - 2 + 1, by omega⟩ from ?_]
      · simp only; omega
      · ext; rw [hnx]; simp only [e, e2]; simp
    have := val_eqv (t := t) (G.sum s)
    rw [val_zero, val_add, val_add, cu, cu, cu, e3, e] at this
    simp only [hpos, hs, e, e2, cu]
    simp only [reduceIte, val_zero, val_add, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    linear_combination -this

/-- All sides of one empire's triangles. -/
def cyc : Cyc (12 * t + H.r) (Side H N) where
  c := cc t
  nx := Sum.map (lnx J) hnx
  nx3 := by rintro (x | s) <;> simp [lnx3, hnx3]
  nx_ne := by rintro (x | s) <;> simp [lnx_ne, hnx_ne]
  sum := by
    rintro (x | s)
    · have := congrArg (Int.cast : ℤ → ZMod (12 * t + H.r)) (H.lsum t J x)
      push_cast at this
      simpa [cc] using this
    · have := val_eqv (t := t) (G.sum s)
      rw [val_add, val_add, val_zero] at this
      simpa [cc] using this
  g := cg G h0
  g_g := side_cases G h0 (fun x y h => by rw [cg_ll G h0 h, cg_ll G h0 (lg_inl h)])
    (fun j => by rw [cg_lr, cg_rl])
    (fun s s' h => by rw [cg_rr G h0 h, cg_rr G h0 (fit_inl G h).1]) (fun j => by rw [cg_rl, cg_lr])
  tw := ctw G
  tw_g := side_cases G h0 (fun x y h => by rw [cg_ll G h0 h, ctw_ll G h, ctw_ll G (lg_inl h)])
    (fun j => by rw [cg_lr, ctw_lr]; rfl)
    (fun s s' h => by rw [cg_rr G h0 h]; exact (fit_inl G h).2.1)
    (fun j => by rw [cg_rl, ctw_lr]; rfl)
  c_g0 := fun s h => by rw [cc_g G hN h0, h]; simp
  c_g1 := fun s h => by rw [cc_g G hN h0, h]; simp
  g_ne := side_cases G h0 (fun x y h e => by
      rw [cg_ll G h0 h] at e; exact absurd (Sum.inl.inj e) (lg_ne h))
    (fun j e => by rw [cg_lr] at e; exact absurd e (by simp))
    (fun s s' h e => by
      rw [cg_rr G h0 h] at e
      obtain ⟨e1, e2, e3⟩ := (fit_inl G h).2.2.2 (Sum.inr.inj e)
      refine ⟨e1, ?_⟩
      simp only [cc, Sum.elim_inr, val]
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨q, hq⟩
      push_cast at hq
      rw [e2] at hq
      have h4 : (12 * t + H.r : ℤ) * (2 * q - 1) = 0 := by linear_combination -2 * hq + e3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · have := G.r0
        omega
      · omega)
    (fun j e => by rw [cg_rl] at e; exact absurd e (by simp))
  root := .inl (ll h0 0)
  pos := Sum.elim (fun x => ((H.lpos t J x : ℤ) : ZMod _)) (fun s => val _ t (H.hpos s))
  pos_nx := by
    rintro (x | s)
    · simp [cc, lpos_nx]
    · simpa [cc] using hpos_nx G s

end cyc

end Head
end HeawoodEmpire
