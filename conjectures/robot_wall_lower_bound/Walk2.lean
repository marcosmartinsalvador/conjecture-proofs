import conjectures.robot_wall_lower_bound.Info
import conjectures.robot_wall_lower_bound.Walk1

/-! Two levels: a copy of length `q * T` with its `T` slots, each with two sides. -/

namespace WallLower

open Finset

/-- strips: the coordinates from some level on -/
abbrev Str := ℕ → Bool

def cns (σ : Bool) (v : Str) : Str := fun j => Nat.casesOn j σ (fun j => v j)

/-- forget the lowest coordinate -/
def tl (p : ℕ → ℤ × Str) : ℕ → ℤ × Str := fun i => ((p i).1, fun j => (p i).2 (j + 1))

lemma eq_cns {a v : Str} {σ : Bool} : a = cns σ v ↔ a 0 = σ ∧ (fun j => a (j + 1)) = v := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext j; cases j <;> rfl

lemma cns_inj {v v' : Str} {σ σ' : Bool} : cns σ v = cns σ' v' ↔ σ = σ' ∧ v = v' := by
  rw [eq_cns]; exact Iff.rfl

section TwoLevel

variable {T : ℕ} (q : ℤ) (n : ℕ) (p : ℕ → ℤ × Str) (c : Str × ℤ)

/-- the copy in slot `t`, side `σ` -/
def sbc (c : Str × ℤ) (t : Fin T) (σ : Bool) : Str × ℤ := (cns σ c.1, c.2 * T + (t : ℕ))

/-- the small copy is opened at time `i`, while the big one is active -/
def opd (t : Fin T) (σ : Bool) (i : ℕ) : Prop :=
  opn1 q p (sbc c t σ) i ∧ act (q * T) (tl p) c i

/-- in the small copy at time `i`, while the big one is active -/
def ent (t : Fin T) (σ : Bool) (i : ℕ) : Prop :=
  inn q p (sbc c t σ) i ∧ act (q * T) (tl p) c i

open Classical in
/-- the side on which slot `t` is opened first -/
noncomputable def sdf (t : Fin T) : Bool :=
  if h : ∃ i, i ≤ n ∧ ∃ σ, opd q p c t σ i then (p (Nat.find h)).2 0 else false

open Classical in
/-- does the robot come into both sides of slot `t`? -/
noncomputable def opf (t : Fin T) : Bool := decide (∀ σ, ∃ i ≤ n, ent q p c t σ i)

open Classical in
/-- changes of side while the big copy is active -/
noncomputable def sch (T : ℕ) : ℕ :=
  #{i ∈ range n | act (q * T) (tl p) c i ∧ act (q * T) (tl p) c (i + 1) ∧ (p i).2 0 ≠ (p (i + 1)).2 0}

variable {q n p c}

lemma sbc_reg (hq : 0 < q) (t : Fin T) : c.2 * (q * T) ≤ (c.2 * T + (t : ℕ)) * q ∧
    (c.2 * T + (t : ℕ) + 1) * q ≤ (c.2 + 1) * (q * T) := by
  have h1 : ((t : ℕ) : ℤ) + 1 ≤ T := by exact_mod_cast t.2
  have h2 : (0 : ℤ) ≤ ((t : ℕ) : ℤ) := by positivity
  constructor
  · nlinarith [mul_nonneg h2 hq.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hq.le]

lemma sbc_inn (hq : 0 < q) {t : Fin T} {σ : Bool} {i : ℕ} (h : inn q p (sbc c t σ) i) :
    inn (q * T) (tl p) c i := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := sbc_reg (c := c) hq t
  exact ⟨(eq_cns.1 h1).2, h4.trans h2, h3.trans h5⟩

lemma opd.ent (hq : 0 < q) {t : Fin T} {σ : Bool} {i : ℕ} (h : opd q p c t σ i) :
    ent q p c t σ i := ⟨h.1.1.inn hq, h.2⟩

/-- the slots are opened in the order `ι` -/
def InOrder (q : ℤ) (p : ℕ → ℤ × Str) (c : Str × ℤ) (ι : Fin T → Fin T) : Prop :=
  ∀ u u' : Fin T, u ≤ u' → ∀ σ' i', ent q p c (ι u') σ' i' → ∃ i ≤ i', ∃ σ, opd q p c (ι u) σ i

lemma atE_side {t : Fin T} {i : ℕ} (hs : (tl p i).2 = c.1)
    (h : (p i).1 = (c.2 * T + (t : ℕ)) * q ∨ (p i).1 = (c.2 * T + (t : ℕ) + 1) * q) :
    atE q p (sbc c t ((p i).2 0)) i := ⟨eq_cns.2 ⟨rfl, hs⟩, h⟩

/-- coming from the left end, a slot is opened when its left end is reached -/
lemma first_left (gu : Good (q * T) (tl p)) (hq : 0 < q) {o : ℕ}
    (ho : opn1 (q * T) (tl p) c o) (hl : (p o).1 = c.2 * (q * T)) (u : Fin T) {i' : ℕ}
    (ha : act (q * T) (tl p) c i') (h4 : (c.2 * T + (u : ℕ)) * q ≤ (p i').1) :
    ∃ i ≤ i', ∃ σ, opd q p c u σ i := by
  classical
  have hoi : o ≤ i' := by obtain ⟨o', h5, h6, _⟩ := ha; rwa [opn1_unique gu.pos ho h6]
  have h1 := (sbc_reg (c := c) hq u).1
  have hex : ∃ j, o ≤ j ∧ (c.2 * T + (u : ℕ)) * q ≤ (p j).1 := ⟨i', hoi, h4⟩
  obtain ⟨h5, h6⟩ := Nat.find_spec hex
  have hle := Nat.find_min' hex ⟨hoi, h4⟩
  have hmin := fun j => Nat.find_min hex (m := j)
  set j := Nat.find hex
  clear_value j
  have h7 : (p j).1 = (c.2 * T + (u : ℕ)) * q := by
    rcases h5.eq_or_lt with h | h
    · subst h; rw [hl] at h6 ⊢; exact le_antisymm h1 h6
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h8 := hmin j' (by omega)
      have h9 := abs_le.1 (gu.step j')
      simp only [tl] at h9
      push_neg at h8
      have := h8 (by omega)
      omega
  have h8 := ha.mono gu.pos ho h5 hle
  refine ⟨j, hle, _, ⟨atE_side (t := u) h8.strip (Or.inl h7), fun k hk h9 => ?_⟩, h8⟩
  by_cases h10 : o ≤ k
  · exact hmin k hk ⟨h10, h9.2.1⟩
  · exact ho.2 k (by omega) (sbc_inn hq h9)

lemma first_right (gu : Good (q * T) (tl p)) (hq : 0 < q) {o : ℕ}
    (ho : opn1 (q * T) (tl p) c o) (hl : (p o).1 = (c.2 + 1) * (q * T)) (u : Fin T) {i' : ℕ}
    (ha : act (q * T) (tl p) c i') (h4 : (p i').1 ≤ (c.2 * T + (u : ℕ) + 1) * q) :
    ∃ i ≤ i', ∃ σ, opd q p c u σ i := by
  classical
  have hoi : o ≤ i' := by obtain ⟨o', h5, h6, _⟩ := ha; rwa [opn1_unique gu.pos ho h6]
  have h1 := (sbc_reg (c := c) hq u).2
  have hex : ∃ j, o ≤ j ∧ (p j).1 ≤ (c.2 * T + (u : ℕ) + 1) * q := ⟨i', hoi, h4⟩
  obtain ⟨h5, h6⟩ := Nat.find_spec hex
  have hle := Nat.find_min' hex ⟨hoi, h4⟩
  have hmin := fun j => Nat.find_min hex (m := j)
  set j := Nat.find hex
  clear_value j
  have h7 : (p j).1 = (c.2 * T + (u : ℕ) + 1) * q := by
    rcases h5.eq_or_lt with h | h
    · subst h; rw [hl] at h6 ⊢; exact le_antisymm h6 h1
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h8 := hmin j' (by omega)
      have h9 := abs_le.1 (gu.step j')
      simp only [tl] at h9
      push_neg at h8
      have := h8 (by omega)
      omega
  have h8 := ha.mono gu.pos ho h5 hle
  refine ⟨j, hle, _, ⟨atE_side (t := u) h8.strip (Or.inr h7), fun k hk h9 => ?_⟩, h8⟩
  by_cases h10 : o ≤ k
  · exact hmin k hk ⟨h10, h9.2.2⟩
  · exact ho.2 k (by omega) (sbc_inn hq h9)

lemma inOrder_left (gu : Good (q * T) (tl p)) (hq : 0 < q) {o : ℕ}
    (ho : opn1 (q * T) (tl p) c o) (hl : (p o).1 = c.2 * (q * T)) : InOrder (T := T) q p c id := by
  intro u u' huu σ' i' h
  have h2 : ((u : ℕ) : ℤ) ≤ ((u' : ℕ) : ℤ) := by exact_mod_cast huu
  refine first_left gu hq ho hl _ h.2 (le_trans ?_ h.1.2.1)
  simp only [sbc, id]; nlinarith

lemma inOrder_right (gu : Good (q * T) (tl p)) (hq : 0 < q) {o : ℕ}
    (ho : opn1 (q * T) (tl p) c o) (hl : (p o).1 = (c.2 + 1) * (q * T)) :
    InOrder (T := T) q p c Fin.rev := by
  intro u u' huu σ' i' h
  have h2 : ((Fin.rev u' : ℕ) : ℤ) ≤ ((Fin.rev u : ℕ) : ℤ) := by
    exact_mod_cast (Fin.rev_le_rev.2 huu)
  refine first_right gu hq ho hl _ h.2 (le_trans h.1.2.2 ?_)
  simp only [sbc]; nlinarith

/-- if the big copy is crossed, then every slot is opened -/
lemma opd_of_crs (gu : Good (q * T) (tl p)) (hq : 0 < q) (hc : crs (q * T) n (tl p) c) (t : Fin T) :
    ∃ i ≤ n, ∃ σ, opd q p c t σ i := by
  classical
  have hex : ∃ i, i ≤ n ∧ ∃ o, o ≤ i ∧ opn1 (q * T) (tl p) c o ∧
      (∀ j, o ≤ j → j ≤ i → (tl p j).2 = c.1) ∧ atE (q * T) (tl p) c i ∧ (tl p i).1 ≠ (tl p o).1 := by
    obtain ⟨o, i, h1, h2, h3, h4, h5, h6⟩ := hc
    exact ⟨i, h2, o, h1, h3, h4, h5, h6⟩
  obtain ⟨h2, o, h1, h3, h4, h5, h6⟩ := Nat.find_spec hex
  have hmin := fun j => Nat.find_min hex (m := j)
  set i := Nat.find hex
  have hact : ∀ j, o ≤ j → j < i → act (q * T) (tl p) c j := by
    intro j h7 h8
    refine ⟨o, h7, h3, fun j' h9 h10 => ⟨h4 j' h9 (by omega), fun h11 => ?_⟩⟩
    by_contra h12
    exact hmin j' (by omega) ⟨by omega, o, h9, h3, fun j'' h13 h14 => h4 j'' h13 (by omega), h11, h12⟩
  have hoi : o ≠ i := fun h => h6 (by rw [h])
  obtain ⟨r1, r2⟩ := sbc_reg (c := c) hq t
  have hQ := gu.pos
  have e : (c.2 + 1) * (q * T) = c.2 * (q * T) + q * T := by ring
  rcases h3.1.2 with h7 | h7
  · have h8 : (tl p i).1 = (c.2 + 1) * (q * T) := by
      rcases h5.2 with h | h
      · exact absurd (h.trans h7.symm) h6
      · exact h
    obtain ⟨j, h9, h10, h11⟩ := gu.ivt_up h1 (z := (c.2 * T + (t : ℕ)) * q)
      (by rw [h7]; exact r1) (by rw [h8]; nlinarith)
    have h12 : j ≠ i := by
      rintro rfl
      rw [h8] at h11; nlinarith
    obtain ⟨j', h13, h14⟩ := first_left gu hq h3 h7 t (hact j h9 (by omega)) h11.ge
    exact ⟨j', by omega, h14⟩
  · have h8 : (tl p i).1 = c.2 * (q * T) := by
      rcases h5.2 with h | h
      · exact h
      · exact absurd (h.trans h7.symm) h6
    obtain ⟨j, h9, h10, h11⟩ := gu.ivt_down h1 (z := (c.2 * T + (t : ℕ) + 1) * q)
      (by rw [h7]; exact r2) (by rw [h8]; nlinarith)
    have h12 : j ≠ i := by
      rintro rfl
      rw [h8] at h11; nlinarith
    obtain ⟨j', h13, h14⟩ := first_right gu hq h3 h7 t (hact j h9 (by omega)) h11.le
    exact ⟨j', by omega, h14⟩

open Classical in
/-- small copies into which the robot comes from the side and not at an end: each costs a change of side -/
lemma card_sp_le (gu : Good (q * T) (tl p)) (hq : 0 < q) :
    #{B : Fin T × Bool | (∃ i ≤ n, ent q p c B.1 B.2 i) ∧ ¬ ∃ i ≤ n, opd q p c B.1 B.2 i}
      ≤ sch q n p c T := by
  have key : ∀ B : Fin T × Bool, ((∃ i ≤ n, ent q p c B.1 B.2 i) ∧ ¬ ∃ i ≤ n, opd q p c B.1 B.2 i) →
      ∃ k < n, act (q * T) (tl p) c k ∧ act (q * T) (tl p) c (k + 1) ∧
        (p k).2 0 ≠ (p (k + 1)).2 0 ∧ inn q p (sbc c B.1 B.2) (k + 1) ∧
        ¬ atE q p (sbc c B.1 B.2) (k + 1) := by
    rintro ⟨t, σ⟩ ⟨⟨i, hi, h1, h2⟩, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have hex : ∃ i, inn q p (sbc c t σ) i := ⟨i, h1⟩
    have h4 := Nat.find_spec hex
    have hle := Nat.find_min' hex h1
    have hmin := fun j => Nat.find_min hex (m := j)
    set j := Nat.find hex
    clear_value j
    obtain ⟨o, ho, h5, _⟩ := id h2
    have hoj := h5.le_of_inn (sbc_inn hq h4)
    have h6 := h2.mono gu.pos h5 hoj hle
    have h7 : ¬ atE q p (sbc c t σ) j := fun h8 =>
      h3 ⟨j, hle.trans hi, ⟨h8, fun k hk => hmin k hk⟩, h6⟩
    have h8 : o ≠ j := by
      rintro rfl
      obtain ⟨r1, r2⟩ := sbc_reg (c := c) hq t
      have r3 := h4.2.1
      have r4 := h4.2.2
      simp only [sbc] at r3 r4
      rcases h5.1.2 with h9 | h9
      · simp only [tl] at h9
        exact h7 ⟨h4.1, Or.inl (by simp only [sbc]; omega)⟩
      · simp only [tl] at h9
        exact h7 ⟨h4.1, Or.inr (by simp only [sbc]; omega)⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h9 := h2.mono gu.pos h5 (by omega : o ≤ k) (by omega)
    refine ⟨k, by omega, h9, h6, fun h10 => hmin k (by omega) ?_, h4, h7⟩
    have h11 : (p k).2 = (p (k + 1)).2 := by
      have e1 := h9.strip
      have e2 := h6.strip
      simp only [tl] at e1 e2
      funext a
      cases a with
      | zero => exact h10
      | succ a => exact congrFun (e1.trans e2.symm) a
    have h12 := abs_le.1 (gu.step k)
    simp only [tl] at h12
    refine ⟨h11.trans h4.1, ?_, ?_⟩
    · by_contra h13
      exact h7 ⟨h4.1, Or.inl (by have := h4.2.1; omega)⟩
    · by_contra h13
      exact h7 ⟨h4.1, Or.inr (by have := h4.2.2; omega)⟩
  choose! f hf1 hf2 hf3 hf4 hf5 hf6 using key
  unfold sch
  refine card_le_card_of_injOn f ?_ ?_
  · intro B hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_range] at hB ⊢
    exact ⟨hf1 B hB, hf2 B hB, hf3 B hB, hf4 B hB⟩
  · rintro ⟨t, σ⟩ hB ⟨t', σ'⟩ hB' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hB hB'
    have a1 := hf5 (t, σ) hB
    have a2 := hf6 (t, σ) hB
    have b1 := hf5 (t', σ') hB'
    have b2 := hf6 (t', σ') hB'
    rw [h] at a1 a2
    have h1 : σ = σ' := (eq_cns.1 a1.1).1.symm.trans (eq_cns.1 b1.1).1
    refine Prod.ext ?_ h1
    have key2 : ∀ k k' z : ℤ, k * q ≤ z → z ≤ (k + 1) * q → k' * q ≤ z → z ≤ (k' + 1) * q →
        z ≠ k * q → z ≠ (k + 1) * q → k = k' := by
      intro k k' z e1 e2 e3 e4 e5 e6
      have e7 : k * q < (k' + 1) * q := by omega
      have e8 : k' * q < (k + 1) * q := by omega
      have := lt_of_mul_lt_mul_right e7 hq.le
      have := lt_of_mul_lt_mul_right e8 hq.le
      omega
    have h2 := key2 _ _ _ a1.2.1 a1.2.2 b1.2.1 b1.2.2 (fun h => a2 ⟨a1.1, Or.inl h⟩)
      (fun h => a2 ⟨a1.1, Or.inr h⟩)
    have h3 : c.2 * (T : ℤ) + ((t : ℕ) : ℤ) = c.2 * T + ((t' : ℕ) : ℤ) := h2
    change t = t'
    ext
    omega

end TwoLevel

end WallLower
