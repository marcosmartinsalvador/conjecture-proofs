import conjectures.dudeney_round_table.AnyOrder

/-! The repair for an order of `r` places, with every condition stated for natural numbers. -/

namespace DudeneyRoundTable

/-- Two places with sum `s`: the edge of type `t` between them has colour `c`. -/
def Col (r c t s : ℕ) : Prop := s = c + t ∨ s = c + t + r ∨ s + r = c + t

theorem Col.eq {r c t s : ℕ} (h : Col r c t s) : (s : ZMod r) = (c : ZMod r) + t := by
  have m : ((r : ℕ) : ZMod r) = 0 := ZMod.natCast_self r
  rcases h with h | h | h
  · rw [h]; push_cast; ring
  · rw [h]; push_cast; rw [m]; ring
  · have := congrArg (Nat.cast : ℕ → ZMod r) h
    push_cast at this; rw [m] at this; linear_combination this

theorem Col.of {r c t s : ℕ} (hr : 0 < r) (hs : s < 2 * r) (hc : c + t ≤ r) (h : (s : ZMod r) = (c : ZMod r) + t) :
    Col r c t s := Ex.cong hr hs hc (by rw [h]; push_cast; ring)

namespace Ex
variable {r : ℕ} (E : Ex r)

/-- The point with number `x` and sign `p` belongs to the part given by `wt` (plus) and `wf` (minus). -/
def In (wt wf : ℕ → Prop) (x : ℕ) (p : Prop) : Prop := (p ∧ wt x) ∨ (¬ p ∧ wf x)

/-- `0` and `y` are joined in colour `c`. -/
def Zer (c y : ℕ) : Prop := (E.Z y ∧ Col r c 1 (E.P y + E.P y)) ∨ (¬ E.Z y ∧ Col r c 0 (E.P y + E.P y))

/-- Infinity and `y` are joined in colour `c`. -/
def Inf (c y : ℕ) : Prop := (¬ E.Z y ∧ Col r c 1 (E.P y + E.P y)) ∨ (E.Z y ∧ Col r c 0 (E.P y + E.P y))

/-- The chain pair `-x`, `x + 1` has colour `c`. -/
def Cha (c x : ℕ) : Prop :=
  (E.K x (x + 1) ∧ Col r c 1 (E.P x + E.P (x + 1))) ∨ (¬ E.K x (x + 1) ∧ Col r c 0 (E.P x + E.P (x + 1)))

/-- `x` and `y` are joined after the exchange: colour `a` inside the part, colour `b` outside. -/
def Link (wt wf : ℕ → Prop) (a b x y : ℕ) : Prop :=
  (Col r a 0 (E.P x + E.P y) ∧ In wt wf x (SF E.K E.Z x y)) ∨ (Col r a 1 (E.P x + E.P y) ∧ In wt wf x (ST E.K E.Z x y)) ∨
  (Col r b 0 (E.P x + E.P y) ∧ ¬ In wt wf x (SF E.K E.Z x y)) ∨ (Col r b 1 (E.P x + E.P y) ∧ ¬ In wt wf x (ST E.K E.Z x y))

/-- After the exchange everything is joined. -/
def Round (wt wf : ℕ → Prop) (w0 wi : Prop) (a b : ℕ) : Prop :=
  ∀ (Y : Type) (g : ℕ → Y) (g0 : Y),
    (∀ x y, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → x ≠ y → E.Link wt wf a b x y → g x = g y) →
    (∀ y, 1 ≤ y → y ≤ r → ((w0 ∧ E.Zer a y) ∨ (¬ w0 ∧ E.Zer b y)) → g0 = g y) →
    (∀ y, 1 ≤ y → y ≤ r → ((wi ∧ E.Inf a y) ∨ (¬ wi ∧ E.Inf b y)) → g0 = g y) →
    ∀ x, 1 ≤ x → x ≤ r → g x = g0

/-- What is needed for the repair. -/
structure Rep where
  cP : ℕ
  cQ : ℕ
  hP : cP < r
  hQ : cQ < r
  hne : cP ≠ cQ
  wt : ℕ → Prop
  wf : ℕ → Prop
  w0 : Prop
  wi : Prop
  keep : ∀ c, c = cP ∨ c = cQ → ∀ x y, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → x ≠ y →
    (Col r c 0 (E.P x + E.P y) → In wt wf x (SF E.K E.Z x y) → In wt wf y (SF E.K E.Z y x)) ∧
    (Col r c 1 (E.P x + E.P y) → In wt wf x (ST E.K E.Z x y) → In wt wf y (ST E.K E.Z y x))
  keep0 : ∀ c, c = cP ∨ c = cQ → ∀ y, 1 ≤ y → y ≤ r → E.Zer c y → (w0 ↔ In wt wf y (y % 2 = 1))
  keepi : ∀ c, c = cP ∨ c = cQ → ∀ y, 1 ≤ y → y ≤ r → E.Inf c y → (wi ↔ wf y)
  hit : ∀ c, c < r → c ≠ cQ → (∃ x, 1 ≤ x ∧ x < r ∧ E.Cha c x) ∨ E.Zer c 1 ∨ E.Inf c r
  one : ∃ x, 1 ≤ x ∧ x < r ∧ E.Cha cP x ∧ wf x
  two : ∃ x, 1 ≤ x ∧ x < r ∧ E.Cha cP x ∧ ¬ wf x
  round1 : E.Round wt wf w0 wi cQ cP
  round2 : E.Round wt wf w0 wi cP cQ

variable {E} in
theorem keep_of {cP cQ : ℕ} {wt wf : ℕ → Prop} (H : ∀ c, c = cP ∨ c = cQ → ∀ x y, 1 ≤ x → x < y → y ≤ r →
      (Col r c 0 (E.P x + E.P y) → (In wt wf x (E.K x y) ↔ In wt wf y ((y - x) % 2 = 1))) ∧
      (Col r c 1 (E.P x + E.P y) → (In wt wf x (¬ E.K x y) ↔ In wt wf y ((y - x) % 2 = 1)))) :
    ∀ c, c = cP ∨ c = cQ → ∀ x y, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → x ≠ y →
    (Col r c 0 (E.P x + E.P y) → In wt wf x (SF E.K E.Z x y) → In wt wf y (SF E.K E.Z y x)) ∧
    (Col r c 1 (E.P x + E.P y) → In wt wf x (ST E.K E.Z x y) → In wt wf y (ST E.K E.Z y x)) := by
  intro c hc x y h1 h2 h3 h4 hn
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · rw [SF_lt h, SF_gt h, ST_lt h, ST_gt h]
    have := H c hc x y h1 h h4
    exact ⟨fun a => (this.1 a).1, fun a => (this.2 a).1⟩
  · rw [SF_lt h, SF_gt h, ST_lt h, ST_gt h, add_comm (E.P x)]
    have := H c hc y x h3 h h2
    exact ⟨fun a => (this.1 a).2, fun a => (this.2 a).2⟩

section
variable {E} {wt wf : ℕ → Prop} {a b x y : ℕ} {Y : Type} {g : ℕ → Y}

/-- The hypothesis on `g` that is used along a round. -/
def Glue (E : Ex r) (wt wf : ℕ → Prop) (a b : ℕ) (g : ℕ → Y) : Prop :=
  ∀ x y, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → x ≠ y → E.Link wt wf a b x y → g x = g y

theorem Glue.a0 (H : E.Glue wt wf a b g) (h1 : 1 ≤ x) (h : x < y) (h2 : y ≤ r) (h3 : Col r a 0 (E.P x + E.P y))
    (h4 : In wt wf x (E.K x y)) : g x = g y :=
  H x y h1 (by omega) (by omega) h2 (by omega) (Or.inl ⟨h3, by rwa [SF_lt h]⟩)
theorem Glue.a1 (H : E.Glue wt wf a b g) (h1 : 1 ≤ x) (h : x < y) (h2 : y ≤ r) (h3 : Col r a 1 (E.P x + E.P y))
    (h4 : In wt wf x (¬ E.K x y)) : g x = g y :=
  H x y h1 (by omega) (by omega) h2 (by omega) (Or.inr (Or.inl ⟨h3, by rwa [ST_lt h]⟩))
theorem Glue.b0 (H : E.Glue wt wf a b g) (h1 : 1 ≤ x) (h : x < y) (h2 : y ≤ r) (h3 : Col r b 0 (E.P x + E.P y))
    (h4 : ¬ In wt wf x (E.K x y)) : g x = g y :=
  H x y h1 (by omega) (by omega) h2 (by omega) (Or.inr (Or.inr (Or.inl ⟨h3, by rwa [SF_lt h]⟩)))
theorem Glue.b1 (H : E.Glue wt wf a b g) (h1 : 1 ≤ x) (h : x < y) (h2 : y ≤ r) (h3 : Col r b 1 (E.P x + E.P y))
    (h4 : ¬ In wt wf x (¬ E.K x y)) : g x = g y :=
  H x y h1 (by omega) (by omega) h2 (by omega) (Or.inr (Or.inr (Or.inr ⟨h3, by rwa [ST_lt h]⟩)))
end

open Classical

theorem zer_eq {c y : ℕ} (h : E.Zer c y) : 2 * E.scheme.pos y - tv r (E.scheme.z y) = (c : ZMod r) := by
  change 2 * ((E.P y : ℕ) : ZMod r) - tv r (E.z y) = c
  rcases h with ⟨h, h1⟩ | ⟨h, h1⟩ <;> have := h1.eq <;> push_cast at this <;> simp only [z, h, tv, decide_true, decide_false,
    ite_true, Bool.false_eq_true, ite_false] <;> linear_combination this

theorem inf_eq {c y : ℕ} (h : E.Inf c y) : 2 * E.scheme.pos y - tv r (!E.scheme.z y) = (c : ZMod r) := by
  change 2 * ((E.P y : ℕ) : ZMod r) - tv r (!E.z y) = c
  rcases h with ⟨h, h1⟩ | ⟨h, h1⟩ <;> have := h1.eq <;> push_cast at this <;> simp only [z, h, tv, decide_true, decide_false,
    ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] <;> linear_combination this

theorem eq_zer {c y : ℕ} (hc : c < r) (h1 : 1 ≤ y) (h2 : y ≤ r)
    (h : 2 * E.scheme.pos y - tv r (E.scheme.z y) = (c : ZMod r)) : E.Zer c y := by
  change 2 * ((E.P y : ℕ) : ZMod r) - tv r (E.z y) = c at h
  have := E.P_mem y h1 h2
  by_cases hz : E.Z y
  · refine Or.inl ⟨hz, Col.of E.hr (by omega) (by omega) ?_⟩
    simp only [z, hz, tv, decide_true, ite_true] at h; push_cast; linear_combination h
  · refine Or.inr ⟨hz, Col.of E.hr (by omega) (by omega) ?_⟩
    simp only [z, hz, tv, decide_false, Bool.false_eq_true, ite_false] at h; push_cast; linear_combination h

theorem eq_inf {c y : ℕ} (hc : c < r) (h1 : 1 ≤ y) (h2 : y ≤ r)
    (h : 2 * E.scheme.pos y - tv r (!E.scheme.z y) = (c : ZMod r)) : E.Inf c y := by
  change 2 * ((E.P y : ℕ) : ZMod r) - tv r (!E.z y) = c at h
  have := E.P_mem y h1 h2
  by_cases hz : E.Z y
  · refine Or.inr ⟨hz, Col.of E.hr (by omega) (by omega) ?_⟩
    simp only [z, hz, tv, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h; push_cast; linear_combination h
  · refine Or.inl ⟨hz, Col.of E.hr (by omega) (by omega) ?_⟩
    simp only [z, hz, tv, decide_false, Bool.not_false, ite_true] at h; push_cast; linear_combination h

theorem cha_eq {c x : ℕ} (h : E.Cha c x) (h1 : 1 ≤ x) (h2 : x < r) :
    E.scheme.C c (sp r x false) = A (sp r x false) := by
  refine E.scheme.chain h1 h2 ?_
  change ((E.P x : ℕ) : ZMod r) + ((E.P (x + 1) : ℕ) : ZMod r) - tv r (E.k x (x + 1)) = c
  rcases h with ⟨h, h1⟩ | ⟨h, h1⟩ <;> have := h1.eq <;> push_cast at this <;> simp only [k, h, tv, decide_true, decide_false,
    ite_true, Bool.false_eq_true, ite_false] <;> linear_combination this

/-- An edge between two numbers, by type. -/
theorem link_eq {c x y : ℕ} (t : Bool) (h1 : 1 ≤ x) (h2 : x ≤ r) (h3 : 1 ≤ y) (h4 : y ≤ r) (hn : x ≠ y)
    (h : Col r c (if t then 1 else 0) (E.P x + E.P y)) :
    E.scheme.C c (sp r x (sg E.k E.z t x y)) = sp r y (sg E.k E.z t y x) := by
  refine E.scheme.edge' hn h1 h2 h3 h4 t ?_
  change ((E.P x : ℕ) : ZMod r) + ((E.P y : ℕ) : ZMod r) - tv r t = c
  have := h.eq
  cases t <;> simp only [tv, ite_true, Bool.false_eq_true, ite_false] at this ⊢ <;> push_cast at this <;>
    linear_combination this

variable (R : E.Rep)

/-- The part that is exchanged. -/
def Rep.W : Set (Pt r) := {v | (v = none ∧ R.wi) ∨ (v = some 0 ∧ R.w0) ∨
  ∃ x s, 1 ≤ x ∧ x ≤ r ∧ v = sp r x s ∧ In R.wt R.wf x (s = true)}

theorem W_none : none ∈ Rep.W E R ↔ R.wi := by
  constructor
  · rintro (h | h | ⟨x, s, h1, h2, h3, h4⟩)
    · exact h.2
    · simp at h
    · simp [sp] at h3
  · exact fun h => Or.inl ⟨rfl, h⟩

theorem W_zero : some 0 ∈ Rep.W E R ↔ R.w0 := by
  constructor
  · rintro (h | h | ⟨x, s, h1, h2, h3, h4⟩)
    · simp at h
    · exact h.2
    · exact absurd (Option.some.inj h3).symm (sp_ne_zero h1 h2 s)
  · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)

theorem W_sp {x : ℕ} {s : Bool} (h1 : 1 ≤ x) (h2 : x ≤ r) : sp r x s ∈ Rep.W E R ↔ In R.wt R.wf x (s = true) := by
  constructor
  · rintro (h | h | ⟨y, t, h3, h4, h5, h6⟩)
    · simp [sp] at h
    · exact absurd (Option.some.inj h.1) (sp_ne_zero h1 h2 s)
    · obtain ⟨rfl, rfl⟩ := sp_inj h1 h2 h3 h4 h5; exact h6
  · exact fun h => Or.inr (Or.inr ⟨x, s, h1, h2, rfl, h⟩)

theorem keepW {c : ℕ} (hc : c = R.cP ∨ c = R.cQ) (v : Pt r) (hv : v ∈ Rep.W E R) : E.scheme.C c v ∈ Rep.W E R := by
  have hcr : c < r := by have := R.hP; have := R.hQ; omega
  rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩
  · obtain ⟨h1, h2⟩ := E.scheme.ni_mem c
    have h3 := E.eq_inf hcr h1 h2 (E.scheme.ni_eq c)
    rw [E.scheme.at_inf h1 h2 (E.scheme.ni_eq c), W_sp E R h1 h2]
    rw [W_none] at hv
    exact Or.inr ⟨by simp, (R.keepi c hc _ h1 h2 h3).1 hv⟩
  · obtain ⟨h1, h2⟩ := E.scheme.nz_mem c
    have h3 := E.eq_zer hcr h1 h2 (E.scheme.nz_eq c)
    rw [E.scheme.at_zero h1 h2 (E.scheme.nz_eq c), W_sp E R h1 h2]
    rw [W_zero] at hv
    simpa [od] using (R.keep0 c hc _ h1 h2 h3).1 hv
  · have hs := E.scheme.sg_ty c h0 h s
    rw [E.scheme.C_sp c h0 h]
    set t := E.scheme.ty c x s
    obtain ⟨h1, h2⟩ := E.scheme.mem (c + tv r t - E.scheme.pos x)
    have hp := E.scheme.pos_lab (c + tv r t - E.scheme.pos x)
    set y := E.scheme.lab (c + tv r t - E.scheme.pos x)
    have hx : sg E.scheme.k E.scheme.z t x y = decide (if t then ST E.K E.Z x y else SF E.K E.Z x y) := by
      cases t
      · simp only [Bool.false_eq_true, ite_false]; exact E.sgF x y
      · simp only [ite_true]; exact E.sgT x y
    have hy : sg E.scheme.k E.scheme.z t y x = decide (if t then ST E.K E.Z y x else SF E.K E.Z y x) := by
      cases t
      · simp only [Bool.false_eq_true, ite_false]; exact E.sgF y x
      · simp only [ite_true]; exact E.sgT y x
    by_cases hyx : y = x
    · rw [hyx] at hp hs
      by_cases ht : t = E.scheme.z x
      · have : E.scheme.other t x y = some 0 := by simp [Scheme.other, hyx, ht]
        rw [this, W_zero]
        have h3 := E.eq_zer (c := c) hcr h0 h (by rw [← ht]; linear_combination hp)
        rw [W_sp E R h0 h, hs] at hv
        refine (R.keep0 c hc _ h0 h h3).2 ?_
        simpa [sg, ht, od] using hv
      · have ht' : t = !E.scheme.z x := by revert ht; cases t <;> cases E.scheme.z x <;> simp
        have : E.scheme.other t x y = none := by simp [Scheme.other, hyx, ht]
        rw [this, W_none]
        have h3 := E.eq_inf (c := c) hcr h0 h (by rw [← ht']; linear_combination hp)
        rw [W_sp E R h0 h, hs] at hv
        refine (R.keepi c hc _ h0 h h3).2 ?_
        simpa [sg, ht, In] using hv
    · have : E.scheme.other t x y = sp r y (sg E.scheme.k E.scheme.z t y x) := by simp [Scheme.other, hyx]
      rw [this, W_sp E R h1 h2, hy]
      rw [W_sp E R h0 h, hs, hx] at hv
      have hP := E.P_mem x h0 h
      have hP' := E.P_mem y h1 h2
      have k := R.keep c hc x y h0 h h1 h2 (Ne.symm hyx)
      have hp' : ((E.P y : ℕ) : ZMod r) = c + tv r t - ((E.P x : ℕ) : ZMod r) := hp
      revert hv hp'
      cases t
      · intro hv hp'
        have := k.1 (Col.of E.hr (by omega) (by omega) (by simp only [tv, Bool.false_eq_true, ite_false] at hp'; push_cast; linear_combination hp'))
        simpa using this (by simpa using hv)
      · intro hv hp'
        have := k.2 (Col.of E.hr (by omega) (by omega) (by simp only [tv, ite_true] at hp'; push_cast; linear_combination hp'))
        simpa using this (by simpa using hv)

/-- After the exchange the matching is connected. -/
theorem round {a b : ℕ} (H : E.Round R.wt R.wf R.w0 R.wi a b) {M : Pt r → Pt r}
    (hi : ∀ v, v ∈ Rep.W E R → M v = E.scheme.C a v) (ho : ∀ v, v ∉ Rep.W E R → M v = E.scheme.C b v) : Conn F M := by
  refine conn_of_fun fun Y f h1 h2 => ?_
  have hF : ∀ x s t, 1 ≤ x → x ≤ r → f (sp r x s) = f (sp r x t) := by
    intro x s t h0 h
    have := h1 (sp r x s)
    rw [F_sp h0 h] at this
    cases s <;> cases t
    · rfl
    · exact this.symm
    · exact this.symm
    · rfl
  have h00 : f none = f (some 0) := by have := h1 (some 0); simpa [F] using this
  have key := H Y (fun x => f (sp r x true)) (f (some 0)) ?_ ?_ ?_
  · have all : ∀ v, f v = f (some 0) := by
      intro v
      rcases pt_cases v with rfl | rfl | ⟨x, s, h0, h, rfl⟩
      · exact h00
      · rfl
      · rw [hF x s true h0 h]; exact key x h0 h
    exact fun v w => (all v).trans (all w).symm
  · intro x y hx hx' hy hy' hn hl
    have go : ∀ c t, Col r c (if t then 1 else 0) (E.P x + E.P y) →
        M (sp r x (sg E.k E.z t x y)) = E.scheme.C c (sp r x (sg E.k E.z t x y)) → f (sp r x true) = f (sp r y true) := by
      intro c t hc hM
      rw [E.link_eq t hx hx' hy hy' hn hc] at hM
      have := h2 (sp r x (sg E.k E.z t x y))
      rw [hM] at this
      rw [hF x true _ hx hx', ← this, hF y _ true hy hy']
    rcases hl with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact go a false h3 (hi _ ((W_sp E R hx hx').2 (by rw [E.sgF]; simpa using h4)))
    · exact go a true h3 (hi _ ((W_sp E R hx hx').2 (by rw [E.sgT]; simpa using h4)))
    · exact go b false h3 (ho _ (fun h => h4 (by have := (W_sp E R hx hx').1 h; rw [E.sgF] at this; simpa using this)))
    · exact go b true h3 (ho _ (fun h => h4 (by have := (W_sp E R hx hx').1 h; rw [E.sgT] at this; simpa using this)))
  · rintro y hy hy' (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · have := h2 (some 0)
      rw [hi _ ((W_zero E R).2 h3), E.scheme.at_zero hy hy' (E.zer_eq h4), hF y _ true hy hy'] at this
      exact this.symm
    · have := h2 (some 0)
      rw [ho _ (fun h => h3 ((W_zero E R).1 h)), E.scheme.at_zero hy hy' (E.zer_eq h4), hF y _ true hy hy'] at this
      exact this.symm
  · rintro y hy hy' (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · have := h2 none
      rw [hi _ ((W_none E R).2 h3), E.scheme.at_inf hy hy' (E.inf_eq h4), hF y _ true hy hy', h00] at this
      exact this.symm
    · have := h2 none
      rw [ho _ (fun h => h3 ((W_none E R).1 h)), E.scheme.at_inf hy hy' (E.inf_eq h4), hF y _ true hy hy', h00] at this
      exact this.symm

include R in
/-- An order with a repair gives the round tables. -/
theorem covers : Covers (2 * r + 3) := by
  have hr := E.hr
  have : NeZero r := ⟨by omega⟩
  have hne : ((R.cP : ℕ) : ZMod r) ≠ ((R.cQ : ℕ) : ZMod r) := by
    intro h
    have := cong hr (by have := R.hP; omega) R.hQ.le h
    have := R.hP; have := R.hQ; have := R.hne; omega
  obtain ⟨x, h1, h2, h3, h4⟩ := R.one
  obtain ⟨y, h1', h2', h3', h4'⟩ := R.two
  refine E.scheme.split.repair (ZMod.card _) E.scheme.disj R.cP R.cQ hne ?_ (Rep.W E R)
    (E.keepW R (Or.inl rfl)) (E.keepW R (Or.inr rfl)) ⟨sp r x false, ?_, E.cha_eq h3 h1 h2⟩
    ⟨sp r y false, ?_, E.cha_eq h3' h1' h2'⟩ ?_ ?_
  · intro j hj
    have hj' := R.hit j.val (ZMod.val_lt j) (fun h => hj (by rw [← h, ZMod.natCast_zmod_val]))
    rcases hj' with ⟨x, h1, h2, h3⟩ | h3 | h3
    · have := E.cha_eq h3 h1 h2
      rw [ZMod.natCast_zmod_val] at this
      exact ⟨sp r x false, this⟩
    · have := E.zer_eq h3
      rw [ZMod.natCast_zmod_val] at this
      exact ⟨some 0, E.scheme.chain_zero hr this⟩
    · have := E.inf_eq h3
      rw [ZMod.natCast_zmod_val] at this
      exact ⟨sp r r false, E.scheme.chain_last hr this⟩
  · exact (W_sp E R h1 h2.le).2 (Or.inr ⟨by simp, h4⟩)
  · intro h
    rcases (W_sp E R h1' h2'.le).1 h with h | h
    · simp at h
    · exact h4' h.2
  · exact E.round R R.round1 (fun v hv => by simp only [swap, hv, Scheme.split, ite_true]) (fun v hv => by
      simp only [swap, hv, Scheme.split, ite_true, ite_false])
  · exact E.round R R.round2 (fun v hv => by simp only [swap, hv, Scheme.split, hne.symm, ite_true, ite_false]) (fun v hv => by
      simp only [swap, hv, Scheme.split, hne.symm, ite_true, ite_false])

include E in
/-- Any order gives the round tables for the even number `2r + 2`. -/
theorem covers_even : Covers (2 * r + 2) := by
  have : NeZero r := ⟨by have := E.hr; omega⟩
  exact E.scheme.split.even (ZMod.card _)

end Ex
end DudeneyRoundTable
