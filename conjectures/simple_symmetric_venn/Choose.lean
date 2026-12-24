import conjectures.simple_symmetric_venn.Flip

/-! Picking an element in every set of residues without two neighbours, for a prime `n ≥ 11`. -/

open List

namespace SymmVenn

lemma Seg.last {d : ℕ → Prop} {x : ℕ} {l : List ℕ} (hx : d x) (h : Seg d x l) : d (x + l.sum) := by
  induction l generalizing x with
  | nil => simpa
  | cons a l ih => rw [sum_cons, ← add_assoc]; exact ih h.2.2.1 h.2.2.2

lemma Seg.split {d : ℕ → Prop} {x y : ℕ} {l : List ℕ} (h : Seg d x l) (hy : d y) (h1 : x ≤ y) (h2 : y < x + l.sum) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ y = x + l₁.sum ∧ l₂ ≠ [] := by
  induction l generalizing x with
  | nil => simp at h2; omega
  | cons a l ih =>
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨[], a :: l, rfl, by simp, by simp⟩
    · have h3 : x + a ≤ y := by
        by_contra h3
        exact h.2.1 y h1 (by omega) hy
      obtain ⟨l₁, l₂, rfl, h5, h6⟩ := ih h.2.2.2 h3 (by rw [sum_cons] at h2; omega)
      exact ⟨a :: l₁, l₂, rfl, by rw [sum_cons]; omega, h6⟩

section
variable {n : ℕ}

/-- `D` moved on by `j`. -/
def tr (j : ZMod n) (D : Set (ZMod n)) : Set (ZMod n) := {x | x - j ∈ D}

lemma mem_tr {j x : ZMod n} {D : Set (ZMod n)} : x ∈ tr j D ↔ x - j ∈ D := Iff.rfl

lemma tr_tr (i j : ZMod n) (D : Set (ZMod n)) : tr i (tr j D) = tr (j + i) D := by
  ext x; simp only [mem_tr]; rw [show x - i - j = x - (j + i) by ring]

lemma tr_zero (D : Set (ZMod n)) : tr 0 D = D := by ext x; simp [mem_tr]

/-- The gaps of `D`, read once round from `p`. -/
def Gaps (D : Set (ZMod n)) (p : ZMod n) (l : List ℕ) : Prop :=
  p ∈ D ∧ Seg (fun i : ℕ => p + (i : ZMod n) ∈ D) 0 l ∧ l.sum = n

lemma Gaps.exists {D : Set (ZMod n)} {p : ZMod n} (hp : p ∈ D) : ∃ l, Gaps D p l := by
  obtain ⟨l, h1, h2⟩ := Seg.exists (fun i : ℕ => p + (i : ZMod n) ∈ D) (Nat.zero_le n) (by simpa using hp)
  exact ⟨l, hp, h1, by omega⟩

lemma Gaps.unique {D : Set (ZMod n)} {p : ZMod n} {l l' : List ℕ} (h : Gaps D p l) (h' : Gaps D p l') : l = l' :=
  h.2.1.unique h'.2.1 (h.2.2.trans h'.2.2.symm)

lemma Gaps.tr {D : Set (ZMod n)} {p : ZMod n} {l : List ℕ} (h : Gaps D p l) (j : ZMod n) : Gaps (tr j D) (p + j) l := by
  refine ⟨by rw [mem_tr, add_sub_cancel_right]; exact h.1, h.2.1.congr fun i => ?_, h.2.2⟩
  rw [mem_tr, show p + j + ((0 + i : ℕ) : ZMod n) - j = p + ((0 + i : ℕ) : ZMod n) by ring]

lemma Gaps.rot {D : Set (ZMod n)} {p : ZMod n} {l₁ l₂ : List ℕ} (h : Gaps D p (l₁ ++ l₂)) :
    Gaps D (p + (l₁.sum : ℕ)) (l₂ ++ l₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Seg.append] at h2
  rw [sum_append] at h3
  refine ⟨?_, ?_, by rw [sum_append]; omega⟩
  · have := h2.1.last (by simpa using h1); simpa using this
  · rw [Seg.append]
    have h4 : ((l₁.sum + l₂.sum : ℕ) : ZMod n) = 0 := by rw [h3, ZMod.natCast_self]
    refine ⟨h2.2.congr fun i => ?_, h2.1.congr fun i => ?_⟩
    · generalize l₁.sum = a
      push_cast; rw [show p + (0 + (a : ZMod n) + i) = p + a + (0 + i) by ring]
    · generalize l₁.sum = a at *
      generalize l₂.sum = b at *
      push_cast at h4 ⊢
      rw [show p + (a : ZMod n) + (0 + b + i) = p + (0 + i) + (a + b) by ring, h4, add_zero]

lemma Gaps.mem [NeZero n] {D : Set (ZMod n)} {p q : ZMod n} {l : List ℕ} (h : Gaps D p l) (hq : q ∈ D) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ q = p + (l₁.sum : ℕ) ∧ l₂ ≠ [] := by
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := h.2.1.split (y := (q - p).val) (by simpa using hq) (Nat.zero_le _)
    (by rw [h.2.2, zero_add]; exact ZMod.val_lt _)
  refine ⟨l₁, l₂, h1, ?_, h3⟩
  rw [zero_add] at h2
  rw [← h2, ZMod.natCast_zmod_val]; ring

/-- A choice that commutes with shifts. -/
lemma exists_choice [Fact n.Prime] (Ok : Set (ZMod n) → Prop) (W : Set (ZMod n) → ZMod n → Prop)
    (hOk : ∀ D j, Ok D → Ok (tr j D)) (hne : ∀ D, Ok D → D.Nonempty ∧ D ≠ Set.univ)
    (hW : ∀ D p j, W D p → W (tr j D) (p + j)) (hex : ∀ D, Ok D → ∃ p, W D p) :
    ∃ g : Set (ZMod n) → ZMod n, ∀ D, Ok D → W D (g D) ∧ ∀ j, g (tr j D) = g D + j := by
  classical
  have hstab : ∀ D, Ok D → ∀ j, tr j D = D → j = 0 := by
    intro D hD j hj
    by_contra hj0
    obtain ⟨⟨a, ha⟩, h2⟩ := hne D hD
    apply h2
    have key : ∀ k : ℕ, a + k * j ∈ D := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        rw [← hj, mem_tr]; push_cast
        rwa [show a + ((k : ZMod n) + 1) * j - j = a + k * j by ring]
    rw [Set.eq_univ_iff_forall]
    intro x
    have := key ((x - a) / j).val
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hj0] at this
    simpa using this
  let s : Setoid (Set (ZMod n)) := ⟨fun D D' => ∃ j, D' = tr j D, ⟨fun D => ⟨0, (tr_zero D).symm⟩,
    fun {D D'} ⟨j, h⟩ => ⟨-j, by rw [h, tr_tr, add_neg_cancel, tr_zero]⟩,
    fun {D D' D''} ⟨j, h⟩ ⟨j', h'⟩ => ⟨j + j', by rw [h', h, tr_tr]⟩⟩⟩
  let rep : Set (ZMod n) → Set (ZMod n) := fun D => (Quotient.mk s D).out
  have hrep : ∀ D, ∃ t, D = tr t (rep D) := fun D => Quotient.exact (Quotient.out_eq (Quotient.mk s D))
  have hrep' : ∀ D j, rep (tr j D) = rep D := by
    intro D j
    have : Quotient.mk s (tr j D) = Quotient.mk s D := Quotient.sound ⟨-j, by rw [tr_tr, add_neg_cancel, tr_zero]⟩
    change (Quotient.mk s (tr j D)).out = _
    rw [this]
  choose t ht using hrep
  let w : Set (ZMod n) → ZMod n := fun D => if h : ∃ p, W D p then h.choose else 0
  have hOkr : ∀ D, Ok D → Ok (rep D) := by
    intro D hD
    have h1 := hOk D (-t D) hD
    have h2 : tr (-t D) D = rep D := by
      have h3 := congrArg (tr (-t D)) (ht D)
      rwa [tr_tr, add_neg_cancel, tr_zero] at h3
    rwa [h2] at h1
  refine ⟨fun D => w (rep D) + t D, fun D hD => ⟨?_, fun j => ?_⟩⟩
  · have h1 := hex _ (hOkr D hD)
    have h2 : W (rep D) (w (rep D)) := by
      change W (rep D) (if h : ∃ p, W (rep D) p then h.choose else 0)
      rw [dite_eq_left h1]; exact h1.choose_spec
    have h3 := hW _ _ (t D) h2
    rwa [← ht D] at h3
  · have h1 : t (tr j D) = t D + j := by
      have e1 := ht (tr j D)
      rw [hrep' D j] at e1
      have e2 : tr j D = tr (t D + j) (rep D) := by
        have h3 := congrArg (tr j) (ht D)
        rwa [tr_tr] at h3
      have e3 : tr (t (tr j D) - (t D + j)) (rep D) = rep D := by
        have : tr (-(t D + j)) (tr (t (tr j D)) (rep D)) = tr (-(t D + j)) (tr (t D + j) (rep D)) := by rw [← e1, ← e2]
        rw [tr_tr, tr_tr, add_neg_cancel, tr_zero, ← sub_eq_add_neg] at this
        exact this
      have := hstab _ (hOkr D hD) _ e3
      linear_combination this
    change w (rep (tr j D)) + t (tr j D) = _
    rw [hrep', h1, add_assoc]

/-- Block ends: never two neighbours, and there is one. -/
def Cut (C : Set (ZMod n)) : Prop := C.Nonempty ∧ ∀ p ∈ C, p + 1 ∉ C

lemma Cut.tr {C : Set (ZMod n)} (h : Cut C) (j : ZMod n) : Cut (tr j C) := by
  obtain ⟨⟨a, ha⟩, h2⟩ := h
  refine ⟨⟨a + j, by rw [mem_tr, add_sub_cancel_right]; exact ha⟩, fun p hp => ?_⟩
  rw [mem_tr, show p + 1 - j = p - j + 1 by ring]; exact h2 _ hp

/-- The elements of `C` left when neighbours at distance 2 are thinned out. -/
def ker (C : Set (ZMod n)) : Set (ZMod n) :=
  {p | ∃ k : ℕ, Odd k ∧ (∀ i : ℕ, i < k → p - 2 * i ∈ C) ∧ p - 2 * k ∉ C}

variable [Fact n.Prime] (hn : 11 ≤ n)

include hn in
lemma two_ne : (2 : ZMod n) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by omega) this; omega

include hn in
lemma Cut.exit {C : Set (ZMod n)} (h : Cut C) (p : ZMod n) : ∃ k : ℕ, p - 2 * k ∉ C := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨⟨a, ha⟩, h2⟩ := h
  refine ⟨((p - (a + 1)) / 2).val, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ (two_ne hn), sub_sub_cancel]
  exact h2 a ha

include hn in
lemma mem_ker {C : Set (ZMod n)} (h : Cut C) (p : ZMod n) : p ∈ ker C ↔ p ∈ C ∧ p - 2 ∉ ker C := by
  classical
  have e : ∀ i : ℕ, p - 2 - 2 * (i : ZMod n) = p - 2 * ((i + 1 : ℕ) : ZMod n) := fun i => by push_cast; ring
  constructor
  · rintro ⟨k, ⟨s, hs⟩, h1, h2⟩
    refine ⟨by simpa using h1 0 (by omega), ?_⟩
    rintro ⟨k', ⟨s', hs'⟩, h1', h2'⟩
    rw [e] at h2'
    have a1 : k ≤ k' + 1 := by
      by_contra hlt; exact h2' (h1 _ (by omega))
    have a2 : k' + 1 ≤ k := by
      by_contra hlt
      apply h2
      have := h1' (k - 1) (by omega)
      rwa [e, Nat.sub_add_cancel (by omega)] at this
    omega
  · rintro ⟨h1, h2⟩
    have hex := h.exit hn (p - 2)
    have f1 := Nat.find_spec hex
    have f2 : ∀ i < Nat.find hex, p - 2 - 2 * (i : ZMod n) ∈ C := fun i hi => not_not.1 (Nat.find_min hex hi)
    have f3 : ¬ Odd (Nat.find hex) := fun h3 => h2 ⟨_, h3, f2, f1⟩
    rw [Nat.not_odd_iff_even] at f3
    refine ⟨Nat.find hex + 1, f3.add_one, fun i hi => ?_, by rwa [← e]⟩
    rcases i with _ | i
    · simpa using h1
    · rw [← e]; exact f2 i (by omega)

include hn in
lemma ker_unique {C D : Set (ZMod n)} (h : Cut C) (hD : ∀ p, p ∈ D ↔ p ∈ C ∧ p - 2 ∉ D) : ker C = D := by
  have key : ∀ k : ℕ, ∀ p, p - 2 * (k : ZMod n) ∉ C → (p ∈ ker C ↔ p ∈ D) := by
    intro k
    induction k with
    | zero => intro p hp; rw [mem_ker hn h, hD]; simp at hp; tauto
    | succ k ih =>
      intro p hp
      rw [mem_ker hn h, hD p, ih (p - 2) (by
        push_cast at hp; rwa [show p - 2 - 2 * (k : ZMod n) = p - 2 * ((k : ZMod n) + 1) by ring])]
  ext p
  obtain ⟨k, hk⟩ := h.exit hn p
  exact key k p hk

/-- The rule for the choice in a thinned-out set. -/
def Pt (D : Set (ZMod n)) (p : ZMod n) : Prop := ∃ Y Q, Gaps D p (Q ++ [Y]) ∧ Win Y Q

def Far (D : Set (ZMod n)) : Prop := D.Nonempty ∧ ∀ p ∈ D, p + 1 ∉ D ∧ p + 2 ∉ D

include hn in
lemma Cut.far {C : Set (ZMod n)} (h : Cut C) : Far (ker C) := by
  constructor
  · obtain ⟨a, ha⟩ := h.1
    by_cases h2 : a - 2 ∈ ker C
    · exact ⟨_, h2⟩
    · exact ⟨a, (mem_ker hn h a).2 ⟨ha, h2⟩⟩
  · intro p hp
    refine ⟨fun h1 => h.2 p ((mem_ker hn h p).1 hp).1 ((mem_ker hn h _).1 h1).1, fun h1 => ?_⟩
    apply ((mem_ker hn h _).1 h1).2
    rwa [add_sub_cancel_right]

lemma Far.three {D : Set (ZMod n)} (h : Far D) {p : ZMod n} {l : List ℕ} (hl : Gaps D p l) : ∀ a ∈ l, 3 ≤ a := by
  refine hl.2.1.three (fun i hi => ?_) (by simpa using hl.1)
  have := h.2 _ hi
  push_cast
  rwa [add_assoc, add_assoc] at this

include hn in
lemma Far.four {l : List ℕ} (h : ∀ a ∈ l, 3 ≤ a) (hl : l.sum = n) : ∃ a ∈ l, 4 ≤ a := by
  by_contra hc
  push Not at hc
  have h3 : l = replicate l.length 3 := eq_replicate_iff.2 ⟨rfl, fun a ha => by have := h a ha; have := hc a ha; omega⟩
  have h4 : n = l.length * 3 := by rw [← hl]; conv_lhs => rw [h3]
                                   simp
  have hp : n.Prime := Fact.out
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 ⟨l.length, by omega⟩
  omega

include hn in
lemma Far.exists {D : Set (ZMod n)} (h : Far D) : ∃ p, Pt D p := by
  obtain ⟨p, hp⟩ := h.1
  obtain ⟨l, hl⟩ := Gaps.exists hp
  rcases eq_nil_or_concat' l with rfl | ⟨Q, Y, rfl⟩
  · have := hl.2.2; simp at this; omega
  · rcases exists_win (Far.four hn (h.three hl) hl.2.2) with h1 | ⟨A, Z, B, rfl, h1⟩
    · exact ⟨p, Y, Q, hl, h1⟩
    · have h2 : Gaps D p ((A ++ [Z]) ++ (B ++ [Y])) := by simpa using hl
      exact ⟨_, Z, _, by simpa using h2.rot, h1⟩

include hn in
/-- **The rule.** In every set without two neighbours one element is picked, in the same way in all shifts, so that
the choice does not see the place two further on, and stays when the picked element moves on by one. -/
theorem exists_end : ∃ φ : Set (ZMod n) → ZMod n, ∀ C, Cut C → φ C ∈ C ∧ (∀ j, φ (tr j C) = φ C + j) ∧
    (∀ C', Cut C' → (∀ q, q ≠ φ C + 2 → (q ∈ C ↔ q ∈ C')) → φ C' = φ C) ∧
    (∀ C', Cut C' → φ C + 2 ∉ C → φ C + 1 ∈ C' →
      (∀ q, q ≠ φ C → q ≠ φ C + 1 → q ≠ φ C + 2 → (q ∈ C ↔ q ∈ C')) → φ C' = φ C + 1) := by
  have : NeZero n := ⟨by omega⟩
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨g, hg⟩ := exists_choice (n := n) Far Pt
    (fun D j h => by
      obtain ⟨⟨a, ha⟩, h2⟩ := h
      refine ⟨⟨a + j, by rw [mem_tr, add_sub_cancel_right]; exact ha⟩, fun p hp => ?_⟩
      rw [mem_tr, mem_tr, show p + 1 - j = p - j + 1 by ring, show p + 2 - j = p - j + 2 by ring]
      exact h2 _ hp)
    (fun D h => ⟨h.1, fun h1 => by
      obtain ⟨a, ha⟩ := h.1
      exact (h.2 a ha).1 (h1 ▸ Set.mem_univ _)⟩)
    (fun D p j ⟨Y, Q, h1, h2⟩ => ⟨Y, Q, h1.tr j, h2⟩)
    (fun D h => h.exists hn)
  refine ⟨fun C => g (ker C), fun C hC => ?_⟩
  obtain ⟨hw, hsh⟩ := hg _ (hC.far hn)
  set p := g (ker C) with hp
  obtain ⟨Y, Q, hG, hWin⟩ := hw
  have hpC : p ∈ C := ((mem_ker hn hC p).1 hG.1).1
  refine ⟨hpC, fun j => ?_, fun C' hC' hag => ?_, fun C' hC' hp2 hp1 hag => ?_⟩
  · have : ker (tr j C) = tr j (ker C) := ker_unique hn (hC.tr j) fun q => by
      rw [mem_tr, mem_ker hn hC, mem_tr, mem_tr, show q - 2 - j = q - j - 2 by ring]
    change g (ker (tr j C)) = _
    rw [this, hsh]
  · change ∀ q, q ≠ p + 2 → (q ∈ C ↔ q ∈ C') at hag
    have : ker C' = ker C := ker_unique hn hC' fun q => by
      by_cases hq : q = p + 2
      · subst hq
        rw [mem_ker hn hC, add_sub_cancel_right]
        have := hG.1
        tauto
      · rw [mem_ker hn hC, hag q hq]
    change g (ker C') = _
    rw [this]
  · -- the point moves on by one
    change p + 2 ∉ C at hp2
    change p + 1 ∈ C' at hp1
    change ∀ q, q ≠ p → q ≠ p + 1 → q ≠ p + 2 → (q ∈ C ↔ q ∈ C') at hag
    have hcast : ∀ i : ℕ, 2 ≤ i → p + ((i - 2 : ℕ) : ZMod n) = p + (i : ZMod n) - 2 := fun i hi => by
      rw [Nat.cast_sub hi]; push_cast; ring
    have hne : ∀ i j : ℕ, i < n → j < n → i ≠ j → (i : ZMod n) ≠ j := by
      intro i j hi hj hij h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
      exact hij h
    have hpC' : p ∉ C' := fun h => hC'.2 p h hp1
    have hp0 : p - 1 ∉ C' := by
      rw [← hag (p - 1) (fun h => hne 1 0 (by omega) (by omega) (by omega) (by push_cast; linear_combination -h)) (fun h => two_ne hn (by linear_combination -h)) (fun h => ?_)]
      · intro h; have := hC.2 _ h; rw [sub_add_cancel] at this; exact this hpC
      · have : ((3 : ℕ) : ZMod n) = (0 : ℕ) := by push_cast; linear_combination -h
        exact hne 3 0 (by omega) (by omega) (by omega) this
    have hk1 : p + 1 ∈ ker C' := (mem_ker hn hC' _).2 ⟨hp1, fun h => hp0 (by
      have := ((mem_ker hn hC' _).1 h).1; rwa [show p + 1 - 2 = p - 1 by ring] at this)⟩
    obtain ⟨Y', Q', hM, hs', hsum'⟩ := seg_moves (n := n) (c := fun i : ℕ => p + (i : ZMod n) ∈ C)
      (c' := fun i : ℕ => p + (i : ZMod n) ∈ C') (d := fun i : ℕ => p + (i : ZMod n) ∈ ker C)
      (d' := fun i : ℕ => p + (i : ZMod n) ∈ ker C')
      (fun i hi => by simp only [hcast i hi]; exact mem_ker hn hC _)
      (fun i hi => by simp only [hcast i hi]; exact mem_ker hn hC' _)
      (fun i hi => by have := hC.2 _ hi; push_cast; rwa [add_assoc] at this)
      (fun i hi hin => (hag _ (fun h => hne i 0 hin (by omega) (by omega) (by push_cast; linear_combination h))
        (fun h => hne i 1 hin (by omega) (by omega) (by push_cast; linear_combination h))
        (fun h => hne i 2 hin (by omega) (by omega) (by push_cast; linear_combination h))).symm)
      (by simpa using hp2)
      (by have := hC'.2 _ hp1; push_cast; rwa [add_assoc, one_add_one_eq_two] at this)
      (by have := ((hC.far hn).2 p hG.1).1; simpa using this)
      (by simpa using hG.1)
      (by simpa using hk1)
      (by simp only [ZMod.natCast_self, add_zero]; exact fun h => hpC' ((mem_ker hn hC' _).1 h).1)
      (by push_cast; rw [ZMod.natCast_self, zero_add]; exact hk1)
      ((hC.far hn).three hG) hG.2.1 hG.2.2
    have hG' : Gaps (ker C') (p + 1) (Q' ++ [Y']) := ⟨hk1, hs'.congr fun i => by push_cast; rw [zero_add, add_assoc], hsum'⟩
    have hsum := hG.2.2
    simp only [sum_append, sum_cons, sum_nil, add_zero] at hsum hsum'
    have hgood : Sure Y' Q' := sure_of_moves (by rwa [show Y + Q.sum = n by omega]) (by omega)
      (Far.four hn ((hC.far hn).three hG) hG.2.2) hWin hM
    obtain ⟨⟨Y₂, Q₂, hG₂, hW₂⟩, -⟩ := hg _ (hC'.far hn)
    change g (ker C') = p + 1
    set q := g (ker C') with hq
    obtain ⟨l₁, l₂, e1, e2, e3⟩ := hG'.mem hG₂.1
    rcases eq_nil_or_concat' l₁ with rfl | ⟨A, Z, rfl⟩
    · simpa using e2
    · exfalso
      obtain ⟨B, Y'', rfl⟩ := (eq_nil_or_concat' l₂).resolve_left e3
      have e4 : Q' = A ++ Z :: B ∧ Y' = Y'' := by
        have : Q' ++ [Y'] = (A ++ Z :: B) ++ [Y''] := by rw [e1]; simp
        exact ⟨(append_inj' this rfl).1, by simpa using (append_inj' this rfl).2⟩
      obtain ⟨rfl, rfl⟩ := e4
      rw [e1] at hG'
      have h5 := hG'.rot
      rw [← e2] at h5
      have h6 : Q₂ ++ [Y₂] = (B ++ Y' :: A) ++ [Z] := by rw [hG₂.unique h5]; simp
      obtain rfl := (append_inj' h6 rfl).1
      obtain rfl : Y₂ = Z := by simpa using (append_inj' h6 rfl).2
      exact hgood.other (by rwa [show Y' + (A ++ Y₂ :: B).sum = n by omega]) hW₂

end
end SymmVenn
