import conjectures.heawood_empire.Cover

/-! # The repair steps put back the joins that were left out

A family of stars stands on the places `o + mu j`, `j < q`.  The joins with one step `δ` are put back by
runs of such places, which follow each other round the circle. -/

open Function

namespace HeawoodEmpire

/-! ### Polynomials in `t` modulo `12 t + r` -/

def val2 (n t : ℕ) (p : ℤ × ℤ × ℤ) : ZMod n := ((p.1 * t ^ 2 + p.2.1 * t + p.2.2 : ℤ) : ZMod n)
def mulP (a b : ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 * b.1, a.1 * b.2 + a.2 * b.1, a.2 * b.2)
/-- `p` is a multiple of `12 t + r`. -/
def Z0 (r : ℕ) (p : ℤ × ℤ × ℤ) : Prop :=
  p.1 = 12 * (p.1 / 12) ∧ p.2.1 = 12 * ((p.2.1 - r * (p.1 / 12)) / 12) + r * (p.1 / 12) ∧
    p.2.2 = r * ((p.2.1 - r * (p.1 / 12)) / 12)

instance (r p) : Decidable (Z0 r p) := inferInstanceAs (Decidable (_ ∧ _))

theorem val2_Z0 {r t : ℕ} {p} (h : Z0 r p) : val2 (12 * t + r) t p = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  generalize p.1 / 12 = a at h1 h2 h3
  generalize (p.2.1 - r * a) / 12 = b at h2 h3
  unfold val2
  rw [h1, h2, h3, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨a * t + b, by push_cast; ring⟩

theorem val2_mul (n t a b) : val2 n t (mulP a b) = val n t a * val n t b := by
  simp only [val2, mulP, val]; push_cast; ring
theorem val2_sub (n t a b) : val2 n t (a - b) = val2 n t a - val2 n t b := by
  simp only [val2, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
theorem val2_lin (n t a) : val2 n t (0, a) = val n t a := by
  simp only [val2, val]; push_cast; ring

/-- Sizes `a t + b`. -/
def sz (t : ℕ) (a : ℕ × ℕ) : ℕ := a.1 * t + a.2

namespace Head
variable (H : Head)

def nb (s : HS H.k) : HS H.k := match H.hg s with | .inl s' => s' | .inr _ => s
def shi (s : HS H.k) : ℤ × ℤ := if H.tw s then 0 else H.cu s
/-- The ends of the three new joins of the star round the triangle of `s`. -/
def ja (s : HS H.k) : Fin 3 → ℤ × ℤ := ![-H.cu (hnx (hnx s)), 0, H.cu s]
def jb (s : HS H.k) : Fin 3 → ℤ × ℤ :=
  ![H.shi s - H.cu (hnx (hnx (H.nb s))),
    H.cu s + H.shi (hnx s) - H.cu (hnx (hnx (H.nb (hnx s)))),
    -H.cu (hnx (hnx s)) + H.shi (hnx (hnx s)) - H.cu (hnx (hnx (H.nb (hnx (hnx s)))))]
/-- The triangles of the star. -/
def cl (s : HS H.k) : List ℕ := [s.1 / 3, (H.nb s).1 / 3, (H.nb (hnx (hnx s))).1 / 3, (H.nb (hnx s)).1 / 3]

structure Fam (k : ℕ) where
  s : HS k
  o : ℤ × ℤ
  mu : ℤ × ℤ
  nu : ℤ × ℤ
  g : ℕ
  q : ℕ × ℕ
deriving DecidableEq

structure Run (k : ℕ) where
  f : Fam k
  j : Fin 3
  b : Bool
  a : ℕ × ℕ

structure Cls (k : ℕ) where
  e : ℤ × ℤ
  mu : ℤ × ℤ
  mu' : ℤ × ℤ
  nu : ℤ × ℤ
  M : ℕ × ℕ
  runs : List (Run k)

variable {H}
def Fam.Ok (H : Head) (f : Fam H.k) : Prop :=
  (H.hg f.s).isLeft ∧ (H.hg (hnx f.s)).isLeft ∧ (H.hg (hnx (hnx f.s))).isLeft ∧ (H.cl f.s).Nodup ∧
  Z0 H.r (mulP f.nu f.mu - (0, 0, (f.g : ℤ))) ∧ 0 < f.g ∧ f.g * f.q.1 ≤ 12 ∧ f.g * f.q.2 ≤ H.r

instance (f : Fam H.k) : Decidable (f.Ok H) := by unfold Fam.Ok; infer_instance

def Run.start (H : Head) (R : Run H.k) : ℤ × ℤ := if R.b then H.ja R.f.s R.j else H.jb R.f.s R.j
def Run.stop (H : Head) (R : Run H.k) : ℤ × ℤ := if R.b then H.jb R.f.s R.j else H.ja R.f.s R.j

def Run.Ok (H : Head) (fs : List (Fam H.k)) (δ : ℤ × ℤ) (c : Cls H.k) (R : Run H.k) : Prop :=
  R.f ∈ fs ∧ eqv H.r (R.stop H) (R.start H + δ) ∧ R.f.mu = c.mu ∧
  Z0 H.r ((0, R.start H + R.f.o - c.e) - mulP c.mu (R.a.1, R.a.2))

instance (fs δ) (c : Cls H.k) (R : Run H.k) : Decidable (R.Ok H fs δ c) := by unfold Run.Ok; infer_instance

/-- The runs cover everything from `p` to `M`. -/
def Chain {k : ℕ} (M : ℕ × ℕ) : ℕ × ℕ → List (Run k) → Prop
  | p, [] => M.1 ≤ p.1 ∧ M.2 ≤ p.2
  | p, R :: l => (R.a.1 ≤ p.1 ∧ R.a.2 ≤ p.2) ∧ Chain M (R.a.1 + R.f.q.1, R.a.2 + R.f.q.2) l

instance {k} (M) : ∀ p (l : List (Run k)), Decidable (Chain M p l)
  | _, [] => inferInstanceAs (Decidable (_ ∧ _))
  | _, _ :: l => @instDecidableAnd _ _ _ (instDecidableChain M _ l)

def Cls.Ok (H : Head) (fs : List (Fam H.k)) (δ : ℤ × ℤ) (g : ℕ) (c : Cls H.k) : Prop :=
  (∀ R ∈ c.runs, R.Ok H fs δ c) ∧ Chain c.M (0, 0) c.runs ∧ g * c.M.1 = 12 ∧ g * c.M.2 = H.r ∧
  Z0 H.r (mulP c.nu c.mu - (0, 0, (g : ℤ))) ∧ c.mu = ((g : ℤ) * c.mu'.1, (g : ℤ) * c.mu'.2)

instance (fs δ g) (c : Cls H.k) : Decidable (c.Ok H fs δ g) := by unfold Cls.Ok; infer_instance

/-- All joins with step `δ` are put back. -/
def Back (H : Head) (fs : List (Fam H.k)) (δ : ℤ × ℤ) (g : ℕ) (cs : List (Cls H.k)) : Prop :=
  0 < g ∧ (∀ c ∈ cs, c.Ok H fs δ g) ∧
    ∀ τ < g, ∀ ρ < g, ∃ c ∈ cs, ((ρ : ℤ) - (c.e.1 * τ + c.e.2)) % g = 0

instance (fs δ g) (cs : List (Cls H.k)) : Decidable (Back H fs δ g cs) := by
  unfold Back; infer_instance

section
variable (G : H.Good) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N)

theorem cg_nb {s : HS H.k} (h : (H.hg s).isLeft) :
    cg G h0 (.inr s) = (.inr (H.nb s) : Side H N) := by
  rcases h1 : H.hg s with s' | j
  · rw [cg_rr G h0 h1, nb, h1]
  · rw [h1] at h; cases h

theorem ja_val (s : HS H.k) (j) : (cyc G J hN h0).jA (.inr s) j = val (12 * t + H.r) t (H.ja s j) := by
  fin_cases j <;> simp [Cyc.jA, ja, cyc, cc, val_neg, val_zero]

theorem jb_val {f : Fam H.k} (hf : f.Ok H) (j) :
    (cyc G J hN h0).jB (.inr f.s) j = val (12 * t + H.r) t (H.jb f.s j) := by
  have sh : ∀ s : HS H.k, (cyc G J hN h0).sh (.inr s) = val (12 * t + H.r) t (H.shi s) := fun s => by
    have : (cyc G J hN h0).tw (.inr s) = H.tw s := rfl
    simp only [Cyc.sh, this, shi]
    split_ifs <;> simp [val_zero, cyc, cc]
  have g1 := cg_nb G (N := N) h0 hf.1
  have g2 := cg_nb G (N := N) h0 hf.2.1
  have g3 := cg_nb G (N := N) h0 hf.2.2.1
  have c1 : ∀ s : HS H.k, (cyc G J hN h0).c (.inr s) = val (12 * t + H.r) t (H.cu s) := fun s => rfl
  have n1 : ∀ s : HS H.k, (cyc G J hN h0).nx (.inr s) = .inr (hnx s) := fun s => rfl
  have g0 : ∀ s : Side H N, (cyc G J hN h0).g s = cg G h0 s := fun s => rfl
  fin_cases j <;> simp only [Cyc.jB, jb, n1, g0, g1, g2, g3, sh, c1, val_sub, val_add, val_neg] <;>
    simp [sh, c1, val_sub, val_add, val_neg]

/-- The places of a family. -/
def Fam.places (t : ℕ) (f : Fam H.k) : List (ZMod (12 * t + H.r) × Side H N) :=
  (List.range (sz t f.q)).map fun j : ℕ => (val (12 * t + H.r) t f.o + (j : ZMod (12 * t + H.r)) * val (12 * t + H.r) t f.mu, .inr f.s)

theorem mem_places {f : Fam H.k} {j : ℕ} (h : j < sz t f.q) :
    (val (12 * t + H.r) t f.o + j * val (12 * t + H.r) t f.mu, .inr f.s) ∈ f.places (N := N) t :=
  List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩

theorem chain_find {M : ℕ × ℕ} : ∀ (l : List (Run H.k)) (p : ℕ × ℕ), Chain M p l → ∀ j < sz t M,
    sz t p ≤ j → ∃ R ∈ l, sz t R.a ≤ j ∧ j < sz t R.a + sz t R.f.q
  | [], p, h, j, h1, h2 => by
    have : M.1 * t ≤ p.1 * t := Nat.mul_le_mul_right _ h.1
    have := h.2
    unfold sz at h1 h2; omega
  | R :: l, p, h, j, h1, h2 => by
    have : R.a.1 * t ≤ p.1 * t := Nat.mul_le_mul_right _ h.1.1
    have := h.1.2
    by_cases h3 : j < sz t R.a + sz t R.f.q
    · exact ⟨R, by simp, by unfold sz at *; omega, h3⟩
    · obtain ⟨R', h4, h5⟩ := chain_find l _ h.2 j h1 (by
        unfold sz at *; simp only [add_mul]; omega)
      exact ⟨R', List.mem_cons_of_mem _ h4, h5⟩

theorem back {fs : List (Fam H.k)} (hfs : ∀ f ∈ fs, f.Ok H) {δ g cs} (hb : Back H fs δ g cs)
    (hr : 0 < H.r) (y : ZMod (12 * t + H.r)) :
    ∃ a ∈ fs.flatMap (Fam.places (N := N) t), ∃ i,
      (a.1 + (cyc G J hN h0).jA a.2 i = y ∧
        a.1 + (cyc G J hN h0).jB a.2 i = y + val (12 * t + H.r) t δ) ∨
      (a.1 + (cyc G J hN h0).jB a.2 i = y ∧
        a.1 + (cyc G J hN h0).jA a.2 i = y + val (12 * t + H.r) t δ) := by
  haveI : NeZero (12 * t + H.r) := ⟨by omega⟩
  obtain ⟨g0, h1, h2⟩ := hb
  obtain ⟨c, hc, h3⟩ := h2 (t % g) (Nat.mod_lt _ g0) (y.val % g) (Nat.mod_lt _ g0)
  obtain ⟨hR, hch, m1, m2, hnu, hmu⟩ := h1 c hc
  have hn : g * sz t c.M = 12 * t + H.r := by rw [← m1, ← m2]; unfold sz; ring
  have hg : ((g : ℕ) : ℤ) ∣ (y.val : ℤ) - (c.e.1 * t + c.e.2) := by
    apply Int.dvd_of_emod_eq_zero
    rw [← h3]
    push_cast
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod]
  obtain ⟨z, hz⟩ := hg
  have hz' : y = val (12 * t + H.r) t c.e + g * (z : ZMod (12 * t + H.r)) := by
    have := congrArg (Int.cast : ℤ → ZMod (12 * t + H.r)) hz
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    unfold val; push_cast
    linear_combination this
  have hnu' : val (12 * t + H.r) t c.nu * val (12 * t + H.r) t c.mu = g := by
    have := val2_Z0 (t := t) hnu
    rw [val2_sub, val2_mul, sub_eq_zero] at this
    rw [this]; simp [val2]
  have hMpos : 0 < sz t c.M := by
    rcases Nat.eq_zero_or_pos (sz t c.M) with h | h
    · rw [h] at hn; omega
    · exact h
  let W := (val (12 * t + H.r) t c.nu * z).val
  have hJ : W % sz t c.M < sz t c.M := Nat.mod_lt _ hMpos
  obtain ⟨R, hRm, l1, l2⟩ := chain_find (t := t) c.runs _ hch _ hJ (by simp [sz])
  obtain ⟨r1, r2, r3, r4⟩ := hR R hRm
  have hf := hfs _ r1
  have hWm : (val (12 * t + H.r) t c.mu : ZMod (12 * t + H.r)) * ((W % sz t c.M : ℕ) : ZMod (12 * t + H.r)) =
      g * (z : ZMod (12 * t + H.r)) := by
    have e1 : ((W : ℕ) : ZMod (12 * t + H.r)) = val (12 * t + H.r) t c.nu * z := ZMod.natCast_zmod_val _
    have e2 : ((sz t c.M : ℕ) : ZMod (12 * t + H.r)) * (W / sz t c.M : ℕ) + (W % sz t c.M : ℕ) = W := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (12 * t + H.r)) (Nat.div_add_mod W (sz t c.M))
    have e3 : (val (12 * t + H.r) t c.mu : ZMod (12 * t + H.r)) * (sz t c.M : ℕ) = 0 := by
      have e4 : (g : ZMod (12 * t + H.r)) * (sz t c.M : ℕ) = 0 := by
        have := ZMod.natCast_self (12 * t + H.r)
        rw [← hn] at this; push_cast at this ⊢; rw [← hn]; exact this
      have e5 : (val (12 * t + H.r) t c.mu : ZMod (12 * t + H.r)) = g * val (12 * t + H.r) t c.mu' := by
        rw [hmu]; simp only [val]; push_cast; ring
      rw [e5]; linear_combination val (12 * t + H.r) t c.mu' * e4
    linear_combination val (12 * t + H.r) t c.mu * e2 - (W / sz t c.M : ℕ) * e3 + val (12 * t + H.r) t c.mu * e1 + z * hnu'
  have hst : val (12 * t + H.r) t (R.start H) + val (12 * t + H.r) t R.f.o =
      val (12 * t + H.r) t c.e + val (12 * t + H.r) t c.mu * (sz t R.a : ℕ) := by
    have := val2_Z0 (t := t) r4
    rw [val2_sub, val2_mul, val2_lin, val_sub, val_add] at this
    have e : (val (12 * t + H.r) t ((R.a.1 : ℤ), (R.a.2 : ℤ))) = (sz t R.a : ℕ) := by
      simp [val, sz]
    rw [e] at this
    linear_combination this
  have hj : W % sz t c.M - sz t R.a < sz t R.f.q := by omega
  have hcast : ((W % sz t c.M - sz t R.a : ℕ) : ZMod (12 * t + H.r)) =
      (W % sz t c.M : ℕ) - (sz t R.a : ℕ) := by rw [Nat.cast_sub l1]
  refine ⟨_, List.mem_flatMap.2 ⟨R.f, r1, mem_places hj⟩, R.j, ?_⟩
  have s1 : (val (12 * t + H.r) t R.f.o + ((W % sz t c.M - sz t R.a : ℕ) : ZMod (12 * t + H.r)) * val (12 * t + H.r) t R.f.mu) +
      val (12 * t + H.r) t (R.start H) = y := by
    rw [hz', hcast, r3]
    linear_combination hst + hWm
  have s2 : (val (12 * t + H.r) t R.f.o + ((W % sz t c.M - sz t R.a : ℕ) : ZMod (12 * t + H.r)) * val (12 * t + H.r) t R.f.mu) +
      val (12 * t + H.r) t (R.stop H) = y + val (12 * t + H.r) t δ := by
    rw [val_eqv r2, val_add]
    linear_combination s1
  simp only [ja_val, jb_val G hN h0 hf]
  unfold Run.start at s1
  unfold Run.stop at s2
  rcases hb : R.b with _ | _ <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] at s1 s2
  · exact .inr ⟨s1, s2⟩
  · exact .inl ⟨s1, s2⟩

/-- Which triangle a side belongs to. -/
def crn : Side H N → (Fin N × Bool) ⊕ ℕ := Sum.map (fun x => (x.1, x.2.1)) fun s => s.1 / 3

theorem crn_nx (s : Side H N) : crn (cnx J s) = crn s := by
  rcases s with ⟨i, b, j⟩ | s
  · cases b <;> rfl
  · have e : (hnx s).1 / 3 = s.1 / 3 := by simp only [hnx]; split_ifs <;> omega
    simp only [crn, cnx, Sum.map_inr, e]

theorem four_crn {f : Fam H.k} (hf : f.Ok H) :
    ((cyc G J hN h0).four (.inr f.s)).map crn = (H.cl f.s).map .inr := by
  have g1 := cg_nb G (N := N) h0 hf.1
  have g2 := cg_nb G (N := N) h0 hf.2.1
  have g3 := cg_nb G (N := N) h0 hf.2.2.1
  have n1 : ∀ s : HS H.k, (cyc G J hN h0).nx (.inr s) = .inr (hnx s) := fun s => rfl
  have g0 : ∀ s : Side H N, (cyc G J hN h0).g s = cg G h0 s := fun s => rfl
  simp only [Cyc.four, n1, g0, g1, g2, g3, cl, List.map_cons, List.map_nil, crn, Sum.map_inr]

theorem places_inj {f : Fam H.k} (hf : f.Ok H) (hr : 0 < H.r) {i j : ℕ} (hi : i < sz t f.q)
    (hj : j < sz t f.q) (hij : i < j)
    (h : val (12 * t + H.r) t f.o + (i : ZMod (12 * t + H.r)) * val (12 * t + H.r) t f.mu =
      val (12 * t + H.r) t f.o + (j : ZMod (12 * t + H.r)) * val (12 * t + H.r) t f.mu) : False := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := hf
  have h5 := val2_Z0 (t := t) h1
  rw [val2_sub, val2_mul, sub_eq_zero] at h5
  have h6 : val2 (12 * t + H.r) t (0, 0, (f.g : ℤ)) = (f.g : ZMod (12 * t + H.r)) := by simp [val2]
  rw [h6] at h5
  have h7 : ((f.g * (j - i) : ℕ) : ZMod (12 * t + H.r)) = 0 := by
    rw [Nat.cast_mul, Nat.cast_sub hij.le, ← h5]
    linear_combination -(val (12 * t + H.r) t f.nu) * h
  rw [ZMod.natCast_eq_zero_iff] at h7
  have h8 := Nat.le_of_dvd (Nat.mul_pos h2 (by omega)) h7
  have h9 : f.g * (j - i) < f.g * sz t f.q := Nat.mul_lt_mul_of_pos_left (by omega) h2
  have h10 : f.g * sz t f.q ≤ 12 * t + H.r := by
    unfold sz
    calc f.g * (f.q.1 * t + f.q.2) = f.g * f.q.1 * t + f.g * f.q.2 := by ring
      _ ≤ 12 * t + H.r := Nat.add_le_add (Nat.mul_le_mul_right _ h3) h4
  omega

/-- Number of stars. -/
def cnt (t : ℕ) (fs : List (Fam H.k)) : ℕ := (fs.map fun f => sz t f.q).sum

/-- **A head for every size.** -/
theorem possible (K : H.Counted) (W : H.Walked) {fs : List (Fam H.k)} (hfs : ∀ f ∈ fs, f.Ok H)
    (hfd : fs.Pairwise fun f f' => ∀ x ∈ H.cl f.s, ∀ y ∈ H.cl f'.s, x ≠ y)
    {D : List (ℤ × ℤ)} (hD : H.Covered D) (hb : ∀ δ ∈ D, ∃ g cs, Back H fs δ g cs)
    (hJ : 2 * J < N)
    (h3 : (∃ f ∈ fs, 0 < sz t f.q) ∨
      ∀ F, ¬ (cyc G J hN h0).Joined (cyc G J hN h0).tw F) :
    ∃ χ : ℤ, 12 * χ = 12 * ((H.hc + (N - 1 - 2 * J) : ℕ) * (12 * t + H.r : ℕ)) -
        (2 * ((12 * t + H.r : ℕ) * (6 * N + 3 * H.k)) + 12 * cnt t fs) ∧
      Possible false χ (H.hc + (N - 1 - 2 * J)) (12 * t + H.r) := by
  have hr := G.r0
  haveI : NeZero (12 * t + H.r) := ⟨by omega⟩
  have I := knum_inv G K h0 hJ
  obtain ⟨χ, h1, h2⟩ := (cyc G J hN h0).possible (m := H.hc + (N - 1 - 2 * J)) crn (fun s => crn_nx s)
    (fun F hF => F_const G hN h0 hJ hF W)
    (fun s => ⟨H.knum N J s, knum_lt K hJ s⟩) (fun s h => Fin.ext (I.r0 s h))
    (fun s h => Fin.ext (I.r1 s h)) (fun s h => Fin.ext (I.r2 s h))
    (fun c => by
      obtain ⟨s, h⟩ := knum_sur K h0 hJ c c.2
      exact ⟨s, Fin.ext h⟩)
    (fun φ a b c s s' h => Inv.sep G K h0 hJ (φ := φ) ⟨a, b, c⟩ s s' (congrArg Fin.val h))
    (fs.flatMap (Fam.places (N := N) t))
    (by
      intro a ha
      obtain ⟨f, hf, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      rw [four_crn G hN h0 (hfs f hf)]
      exact (hfs f hf).2.2.2.1.map Sum.inr_injective)
    (by
      rw [List.pairwise_flatMap]
      constructor
      · intro f hf
        rw [Fam.places, List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro i j hi hj hij
        exact .inl ⟨rfl, fun h => places_inj (hfs f hf) hr (List.mem_range.1 hi) (List.mem_range.1 hj) hij h⟩
      · refine hfd.imp_of_mem ?_
        intro f f' hf hf' h a ha b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨j', -, rfl⟩ := List.mem_map.1 hb
        refine .inr fun x hx y hy e => ?_
        have hx := List.mem_map_of_mem (f := crn) hx
        have hy := List.mem_map_of_mem (f := crn) hy
        rw [four_crn G hN h0 (hfs f hf)] at hx
        rw [four_crn G hN h0 (hfs f' hf')] at hy
        obtain ⟨u, hu, e1⟩ := List.mem_map.1 hx
        obtain ⟨v, hv, e2⟩ := List.mem_map.1 hy
        exact h u hu v hv (Sum.inr_injective (e1.trans (e.trans e2.symm))))
    (h3.imp (fun ⟨f, hf, h⟩ e => by
      have := List.mem_flatMap.2 ⟨f, hf, mem_places (N := N) h⟩
      rw [e] at this; cases this) id)
    (by
      intro x hx
      rcases cover (H := H) hN h0 hD hr x hx with h | h | ⟨δ, hδ, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr fun y => ?_)
        obtain ⟨g, cs, hc⟩ := hb δ hδ
        rcases h with h | h
        · obtain ⟨a, ha, i, hi⟩ := back G (J := J) hN h0 hfs hc hr y
          rw [h] at hi
          exact ⟨a, ha, i, hi⟩
        · obtain ⟨a, ha, i, hi⟩ := back G (J := J) hN h0 hfs hc hr (y + x)
          rw [h, add_neg_cancel_right] at hi
          exact ⟨a, ha, i, hi.symm.imp And.symm And.symm⟩)
  refine ⟨χ, ?_, h2⟩
  have hl : (fs.flatMap (Fam.places (N := N) t)).length = cnt t fs := by
    rw [List.length_flatMap, cnt]
    congr 1
    apply List.map_congr_left
    intro f _
    simp [Fam.places]
  have hs : Fintype.card (Side H N) = 6 * N + 3 * H.k := by simp [Side]; ring
  rw [h1, hl, hs]
  push_cast; ring

end

end Head
end HeawoodEmpire
