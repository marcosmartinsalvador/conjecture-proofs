import Mathlib

/-! Walks in a strip that is cut into copies of length `q`: opening, being active, crossing.
A path is a position (the number of the corridor) and the strip in which it is. -/

namespace WallLower

open Finset

section OneLevel

variable {X : Type*} (q : ℤ) (n : ℕ) (p : ℕ → ℤ × X)

/-- steps of length at most 1; the strip may change at any time -/
structure Good : Prop where
  pos : 0 < q
  step : ∀ i, |(p (i + 1)).1 - (p i).1| ≤ 1

/-- at one of the two ends of the copy `c`, in its strip -/
def atE (c : X × ℤ) (i : ℕ) : Prop :=
  (p i).2 = c.1 ∧ ((p i).1 = c.2 * q ∨ (p i).1 = (c.2 + 1) * q)

/-- in the copy or at its ends -/
def inn (c : X × ℤ) (i : ℕ) : Prop :=
  (p i).2 = c.1 ∧ c.2 * q ≤ (p i).1 ∧ (p i).1 ≤ (c.2 + 1) * q

/-- the copy is opened at time `i`: the first time in it, and this is at one of its ends -/
def opn1 (c : X × ℤ) (i : ℕ) : Prop := atE q p c i ∧ ∀ j < i, ¬ inn q p c j

/-- opened, and since then never at the other end and never out of the strip -/
def act (c : X × ℤ) (i : ℕ) : Prop :=
  ∃ o ≤ i, opn1 q p c o ∧ ∀ j, o ≤ j → j ≤ i → (p j).2 = c.1 ∧ (atE q p c j → (p j).1 = (p o).1)

/-- crossed by time `n` without leaving the strip -/
def crs (c : X × ℤ) : Prop :=
  ∃ o i, o ≤ i ∧ i ≤ n ∧ opn1 q p c o ∧ (∀ j, o ≤ j → j ≤ i → (p j).2 = c.1) ∧ atE q p c i ∧
    (p i).1 ≠ (p o).1

variable {q n p}

lemma atE.inn (hq : 0 < q) {c : X × ℤ} {i : ℕ} (h : atE q p c i) : inn q p c i := by
  obtain ⟨h1, h2⟩ := h
  have : (c.2 + 1) * q = c.2 * q + q := by ring
  rcases h2 with h2 | h2
  · exact ⟨h1, h2.ge, by linarith⟩
  · exact ⟨h1, by linarith, h2.le⟩

lemma opn1_unique (hq : 0 < q) {c : X × ℤ} {i j : ℕ} (hi : opn1 q p c i) (hj : opn1 q p c j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hi.1.inn hq) (hj.2 i h)
  · exact h
  · exact absurd (hj.1.inn hq) (hi.2 j h)

lemma opn1.le_of_inn {c : X × ℤ} {i o : ℕ} (ho : opn1 q p c o) (h : inn q p c i) : o ≤ i := by
  by_contra h1
  exact ho.2 i (not_le.1 h1) h

/-- discrete intermediate values -/
lemma Good.ivt_up (g : Good q p) {a b : ℕ} (hab : a ≤ b) {z : ℤ} (h1 : (p a).1 ≤ z)
    (h2 : z ≤ (p b).1) : ∃ j, a ≤ j ∧ j ≤ b ∧ (p j).1 = z := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ b hb ih =>
    by_cases h : z ≤ (p b).1
    · obtain ⟨j, h3, h4, h5⟩ := ih h
      exact ⟨j, h3, by omega, h5⟩
    · have := abs_le.1 (g.step b)
      exact ⟨b + 1, by omega, le_rfl, by omega⟩

lemma Good.ivt_down (g : Good q p) {a b : ℕ} (hab : a ≤ b) {z : ℤ} (h1 : z ≤ (p a).1)
    (h2 : (p b).1 ≤ z) : ∃ j, a ≤ j ∧ j ≤ b ∧ (p j).1 = z := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ b hb ih =>
    by_cases h : (p b).1 ≤ z
    · obtain ⟨j, h3, h4, h5⟩ := ih h
      exact ⟨j, h3, by omega, h5⟩
    · have := abs_le.1 (g.step b)
      exact ⟨b + 1, by omega, le_rfl, by omega⟩

lemma act.mono (hq : 0 < q) {c : X × ℤ} {i j o : ℕ} (h : act q p c i) (ho : opn1 q p c o) (h1 : o ≤ j)
    (h2 : j ≤ i) : act q p c j := by
  obtain ⟨o', _, h4, h5⟩ := h
  obtain rfl := opn1_unique hq ho h4
  exact ⟨o, h1, ho, fun j' h6 h7 => h5 j' h6 (h7.trans h2)⟩

lemma act.strip {c : X × ℤ} {i : ℕ} (h : act q p c i) : (p i).2 = c.1 := by
  obtain ⟨o, h1, _, h5⟩ := h
  exact (h5 i h1 le_rfl).1

/-- active until time `i`, opened on the left: the position is left of the right end -/
lemma act.lt_right (g : Good q p) {c : X × ℤ} {i o : ℕ} (h : act q p c i) (ho : opn1 q p c o)
    (hl : (p o).1 = c.2 * q) : (p i).1 < (c.2 + 1) * q := by
  obtain ⟨o', h3, h4, h5⟩ := h
  have hq := g.pos
  obtain rfl := opn1_unique hq ho h4
  by_contra h
  push_neg at h
  obtain ⟨j, h6, h7, h8⟩ := g.ivt_up h3 (by rw [hl]; nlinarith) h
  obtain ⟨h9, h10⟩ := h5 j h6 h7
  have := h10 ⟨h9, Or.inr h8⟩
  rw [h8, hl] at this; nlinarith

lemma act.gt_left (g : Good q p) {c : X × ℤ} {i o : ℕ} (h : act q p c i) (ho : opn1 q p c o)
    (hl : (p o).1 = (c.2 + 1) * q) : c.2 * q < (p i).1 := by
  obtain ⟨o', h3, h4, h5⟩ := h
  have hq := g.pos
  obtain rfl := opn1_unique hq ho h4
  by_contra h
  push_neg at h
  obtain ⟨j, h6, h7, h8⟩ := g.ivt_down h3 (by rw [hl]; nlinarith) h
  obtain ⟨h9, h10⟩ := h5 j h6 h7
  have := h10 ⟨h9, Or.inl h8⟩
  rw [h8, hl] at this; nlinarith

/-- two copies that are active at the same time and were opened from the left are equal -/
lemma left_unique (g : Good q p) {c d : X × ℤ} {i o u : ℕ} (hc : act q p c i) (hd : act q p d i)
    (ho : opn1 q p c o) (hu : opn1 q p d u) (h1 : (p o).1 = c.2 * q) (h2 : (p u).1 = d.2 * q) :
    ¬ c.2 < d.2 := by
  intro h
  have hq := g.pos
  have h3 : (c.2 + 1) * q ≤ d.2 * q := by nlinarith
  have h4 : (c.2 + 1) * q = c.2 * q + q := by ring
  have hv : c.1 = d.1 := hc.strip.symm.trans hd.strip
  have hoi : o ≤ i := by obtain ⟨o', h5, h6, _⟩ := hc; rwa [opn1_unique hq ho h6]
  have hui : u ≤ i := by obtain ⟨o', h5, h6, _⟩ := hd; rwa [opn1_unique hq hu h6]
  rcases le_or_gt o u with h5 | h5
  · have := (hc.mono hq ho h5 hui).lt_right g ho h1
    omega
  · obtain ⟨j, h6, h7, h8⟩ := g.ivt_down h5.le (z := (c.2 + 1) * q) (by omega) (by omega)
    have h9 : j ≠ o := by rintro rfl; omega
    exact ho.2 j (by omega) (atE.inn hq ⟨((hd.mono hq hu h6 (h7.trans hoi)).strip).trans hv.symm, Or.inr h8⟩)

lemma right_unique (g : Good q p) {c d : X × ℤ} {i o u : ℕ} (hc : act q p c i) (hd : act q p d i)
    (ho : opn1 q p c o) (hu : opn1 q p d u) (h1 : (p o).1 = (c.2 + 1) * q)
    (h2 : (p u).1 = (d.2 + 1) * q) : ¬ c.2 < d.2 := by
  intro h
  have hq := g.pos
  have h3 : (c.2 + 1) * q ≤ d.2 * q := by nlinarith
  have h4 : (d.2 + 1) * q = d.2 * q + q := by ring
  have hv : c.1 = d.1 := hc.strip.symm.trans hd.strip
  have hoi : o ≤ i := by obtain ⟨o', h5, h6, _⟩ := hc; rwa [opn1_unique hq ho h6]
  have hui : u ≤ i := by obtain ⟨o', h5, h6, _⟩ := hd; rwa [opn1_unique hq hu h6]
  rcases le_or_gt u o with h5 | h5
  · have := (hd.mono hq hu h5 hoi).gt_left g hu h2
    omega
  · obtain ⟨j, h6, h7, h8⟩ := g.ivt_up h5.le (z := d.2 * q) (by omega) (by omega)
    have h9 : j ≠ u := by rintro rfl; omega
    exact hu.2 j (by omega) (atE.inn hq ⟨((hc.mono hq ho h6 (h7.trans hui)).strip).trans hv, Or.inl h8⟩)

open Classical in
/-- at most two copies are active at any time -/
lemma card_act_le (g : Good q p) (F : Finset (X × ℤ)) (i : ℕ) : #{c ∈ F | act q p c i} ≤ 2 := by
  let L : Finset (X × ℤ) := {c ∈ F | act q p c i ∧ ∃ o, opn1 q p c o ∧ (p o).1 = c.2 * q}
  let R : Finset (X × ℤ) := {c ∈ F | act q p c i ∧ ∃ o, opn1 q p c o ∧ (p o).1 = (c.2 + 1) * q}
  have h1 : {c ∈ F | act q p c i} ⊆ L ∪ R := by
    intro c hc
    simp only [mem_filter] at hc
    obtain ⟨o, _, h2, _⟩ := hc.2
    simp only [L, R, mem_union, mem_filter]
    rcases h2.1.2 with h3 | h3
    · exact Or.inl ⟨hc.1, hc.2, o, h2, h3⟩
    · exact Or.inr ⟨hc.1, hc.2, o, h2, h3⟩
  have hL : #L ≤ 1 := by
    refine card_le_one.2 fun c hc d hd => ?_
    simp only [L, mem_filter] at hc hd
    obtain ⟨_, hc, o, ho, h2⟩ := hc
    obtain ⟨_, hd, u, hu, h3⟩ := hd
    have := left_unique g hc hd ho hu h2 h3
    have := left_unique g hd hc hu ho h3 h2
    exact Prod.ext (hc.strip.symm.trans hd.strip) (by omega)
  have hR : #R ≤ 1 := by
    refine card_le_one.2 fun c hc d hd => ?_
    simp only [R, mem_filter] at hc hd
    obtain ⟨_, hc, o, ho, h2⟩ := hc
    obtain ⟨_, hd, u, hu, h3⟩ := hd
    have := right_unique g hc hd ho hu h2 h3
    have := right_unique g hd hc hu ho h3 h2
    exact Prod.ext (hc.strip.symm.trans hd.strip) (by omega)
  have := (card_le_card h1).trans (card_union_le _ _)
  omega

section Congr

variable {p' : ℕ → ℤ × X}

lemma atE_congr {c : X × ℤ} {i : ℕ} (h : p i = p' i) : atE q p c i ↔ atE q p' c i := by
  unfold atE; rw [h]

lemma inn_congr {c : X × ℤ} {i : ℕ} (h : p i = p' i) : inn q p c i ↔ inn q p' c i := by
  unfold inn; rw [h]

lemma opn1_congr {c : X × ℤ} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) : opn1 q p c i ↔ opn1 q p' c i := by
  unfold opn1
  rw [atE_congr (h i le_rfl)]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => ?_)
  rw [inn_congr (h j hj.le)]

lemma act.congr {c : X × ℤ} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) (ha : act q p c i) : act q p' c i := by
  obtain ⟨o, h1, h2, h3⟩ := ha
  refine ⟨o, h1, (opn1_congr fun j hj => h j (hj.trans h1)).1 h2, fun j h4 h5 => ?_⟩
  rw [← h j h5, ← h o h1, ← atE_congr (h j h5)]
  exact h3 j h4 h5

lemma act_congr {c : X × ℤ} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) : act q p c i ↔ act q p' c i :=
  ⟨act.congr h, act.congr fun j hj => (h j hj).symm⟩

end Congr

end OneLevel

end WallLower
