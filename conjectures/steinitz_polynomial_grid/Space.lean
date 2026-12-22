import conjectures.steinitz_polynomial_grid.Statement
import conjectures.steinitz_polynomial_grid.Round

/-! Triangles in space with all other corners on one side; (8.5) of `PROOF.md`: they determine the faces. -/

namespace PolyhedraGrid

open Finset Classical Sphere

theorem posl {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra hb
  have := mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 hb); linarith

/-- directed triangles, two at every edge -/
structure Pre (V : Type) where
  T : V → V → V → Prop
  cyc : ∀ {x y z}, T x y z → T y z x
  uniq : ∀ {x y z z'}, T x y z → T x y z' → z = z'
  irr : ∀ {x y z}, T x y z → x ≠ y
  back : ∀ {x y z}, T x y z → ∃ w, w ≠ z ∧ T y x w

def Sphere.pre {V : Type} [Fintype V] (S : Sphere V) : Pre V := ⟨S.T, S.cyc, S.uniq, S.irr, S.back⟩

variable {V : Type}

namespace Pre

variable {P : Pre V}

theorem cyc' {x y z : V} (h : P.T x y z) : P.T z x y := P.cyc (P.cyc h)

theorem uniq' {x y y' z : V} (h : P.T x y z) (h' : P.T x y' z) : y = y' := P.uniq (cyc' h) (cyc' h')

theorem succ {x y z : V} (h : P.T x y z) : ∃ w, P.T x z w := by
  obtain ⟨w, -, h'⟩ := P.back (cyc' h); exact ⟨w, h'⟩

theorem pred {x y z : V} (h : P.T x y z) : ∃ w, P.T x w y := by
  obtain ⟨w, -, h'⟩ := P.back h; exact ⟨w, P.cyc h'⟩

theorem ne {x b b1 b2 : V} (h1 : P.T x b b1) (h2 : P.T x b2 b) : b1 ≠ b2 := by
  rintro rfl
  obtain ⟨w, hw, h⟩ := P.back h1
  exact hw (P.uniq h (cyc' h2))

end Pre

/-- a linear function on the vectors from the corner `x` -/
def af (u : Fin 3 → ℝ) (p : V → Fin 3 → ℝ) (x w : V) : ℝ :=
  u 0 * (p w 0 - p x 0) + u 1 * (p w 1 - p x 1) + u 2 * (p w 2 - p x 2)

theorem af_self (u : Fin 3 → ℝ) (p : V → Fin 3 → ℝ) (x : V) : af u p x x = 0 := by unfold af; ring

theorem af_lin (u u' : Fin 3 → ℝ) (s t : ℝ) (p : V → Fin 3 → ℝ) (x w : V) :
    af (fun k => s * u k + t * u' k) p x w = s * af u p x w + t * af u' p x w := by unfold af; ring

theorem af_dot (u : Fin 3 → ℝ) (p : V → Fin 3 → ℝ) (x w : V) : af u p x w = u ⬝ᵥ p w - u ⬝ᵥ p x := by
  simp only [dotProduct, Fin.sum_univ_three]; unfold af; ring

/-- the plane through three corners -/
def nrm (p : V → Fin 3 → ℝ) (x y z : V) : Fin 3 → ℝ := fun k =>
  if k = 0 then (p y 1 - p x 1) * (p z 2 - p x 2) - (p y 2 - p x 2) * (p z 1 - p x 1)
  else if k = 1 then (p y 2 - p x 2) * (p z 0 - p x 0) - (p y 0 - p x 0) * (p z 2 - p x 2)
  else (p y 0 - p x 0) * (p z 1 - p x 1) - (p y 1 - p x 1) * (p z 0 - p x 0)

theorem af_nrm (p : V → Fin 3 → ℝ) (x y z w : V) : af (nrm p x y z) p x w = vol p x y z w := by
  unfold af nrm vol; simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq]; ring

theorem vol_cyc (p : V → Fin 3 → ℝ) (x y z w : V) : vol p y z x w = vol p x y z w := by unfold vol; ring
theorem vol_swap (p : V → Fin 3 → ℝ) (x y z w : V) : vol p y x z w = -vol p x y z w := by unfold vol; ring
theorem vol_swap' (p : V → Fin 3 → ℝ) (x y z w : V) : vol p x y w z = -vol p x y z w := by unfold vol; ring
theorem vol_1 (p : V → Fin 3 → ℝ) (x y z : V) : vol p x y z x = 0 := by unfold vol; ring
theorem vol_2 (p : V → Fin 3 → ℝ) (x y z : V) : vol p x y z y = 0 := by unfold vol; ring
theorem vol_3 (p : V → Fin 3 → ℝ) (x y z : V) : vol p x y z z = 0 := by unfold vol; ring

/-- four vectors in space are dependent -/
theorem four (u : Fin 3 → ℝ) (p : V → Fin 3 → ℝ) (x a b c d : V) :
    vol p x b c d * af u p x a - vol p x a c d * af u p x b + vol p x a b d * af u p x c - vol p x a b c * af u p x d = 0 := by
  unfold vol af; ring

/-- a triangle with all other corners on its positive side -/
def Fac (p : V → Fin 3 → ℝ) (x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < vol p x y z w

theorem Fac.nonneg {p : V → Fin 3 → ℝ} {x y z : V} (h : Fac p x y z) (w : V) : 0 ≤ vol p x y z w := by
  by_cases h1 : w = x
  · rw [h1, vol_1]
  by_cases h2 : w = y
  · rw [h2, vol_2]
  by_cases h3 : w = z
  · rw [h3, vol_3]
  exact (h.2.2.2 w h1 h2 h3).le

/-- a linear function that is zero at an edge and not negative at the third corners of its two triangles -/
theorem edge {p : V → Fin 3 → ℝ} {x b b1 b2 : V} (h1 : Fac p x b b1) (h2 : Fac p x b2 b) (hne : b1 ≠ b2) {u : Fin 3 → ℝ}
    (hb : af u p x b = 0) (hb1 : 0 ≤ af u p x b1) (hb2 : 0 ≤ af u p x b2) :
    (∀ w, 0 ≤ af u p x w) ∧ (0 < af u p x b1 + af u p x b2 → ∀ w, w ≠ x → w ≠ b → w ≠ b1 → w ≠ b2 → 0 < af u p x w) := by
  have hpos : 0 < vol p x b b1 b2 := h1.2.2.2 b2 h2.1.symm h2.2.1 hne.symm
  have key : ∀ w, vol p x b b1 b2 * af u p x w = vol p x b b1 w * af u p x b2 + vol p x b2 b w * af u p x b1 := by
    intro w
    have := four u p x b b1 b2 w
    rw [hb] at this
    have e : vol p x b2 b w = -vol p x b b2 w := by unfold vol; ring
    rw [e]; linarith
  constructor
  · intro w
    refine nonneg_of_mul_nonneg_right ?_ hpos
    rw [key]; exact add_nonneg (mul_nonneg (h1.nonneg w) hb2) (mul_nonneg (h2.nonneg w) hb1)
  · intro hs w w1 w2 w3 w4
    refine posl (a := vol p x b b1 b2) ?_ hpos.le
    rw [key]
    have e1 := h1.2.2.2 w w1 w2 w3; have e2 := h2.2.2.2 w w1 w4 w2
    rcases hb1.lt_or_eq with h | h
    · have := mul_nonneg e1.le hb2; have := mul_pos e2 h; linarith
    · rw [← h] at hs ⊢; have := mul_pos e1 (by linarith : 0 < af u p x b2); linarith

/-- positive at the neighbours of a corner: positive everywhere -/
theorem cone [Fintype V] {P : Pre V} {p : V → Fin 3 → ℝ} (hP : ∀ {x y z}, P.T x y z → Fac p x y z) {x y0 z0 : V}
    (h0 : P.T x y0 z0) {u : Fin 3 → ℝ} (hu : ∀ y z, P.T x y z → 0 < af u p x y) (v : V) (hv : v ≠ x) : 0 < af u p x v := by
  by_cases hn : ∃ z, P.T x v z
  · obtain ⟨z, hz⟩ := hn; exact hu v z hz
  have v1 : v ≠ y0 := by rintro rfl; exact hn ⟨_, h0⟩
  have v2 : v ≠ z0 := by rintro rfl; exact hn (Pre.succ h0)
  have hN := (hP h0).2.2.2 v hv v1 v2
  obtain ⟨b, hb, hmax⟩ := exists_max_image ({b | ∃ z, P.T x b z} : Finset V) (fun b => vol p x y0 z0 b / af u p x b)
    ⟨y0, by simpa using ⟨z0, h0⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hb hmax
  obtain ⟨b1, hb1⟩ := hb
  obtain ⟨b2, hb2⟩ := Pre.pred hb1
  set μ := vol p x y0 z0 b / af u p x b with hμ
  have hgb := hu b b1 hb1
  have e : ∀ w, af (fun k => μ * u k + (-1) * nrm p x y0 z0 k) p x w = μ * af u p x w - vol p x y0 z0 w := fun w => by
    rw [af_lin, af_nrm]; ring
  have hnn : ∀ w, (∃ z, P.T x w z) → 0 ≤ af (fun k => μ * u k + (-1) * nrm p x y0 z0 k) p x w := by
    rintro w ⟨z, hz⟩
    rw [e]; have := (div_le_iff₀ (hu w z hz)).1 (hmax w ⟨z, hz⟩); linarith
  have := (edge (hP hb1) (hP hb2) (Pre.ne hb1 hb2) (u := fun k => μ * u k + (-1) * nrm p x y0 z0 k)
    (by rw [e, hμ, div_mul_cancel₀ _ hgb.ne', sub_self]) (hnn _ (Pre.succ hb1)) (hnn _ ⟨b, hb2⟩)).1 v
  rw [e] at this
  have hμ0 : 0 ≤ μ := by have := hmax y0 ⟨z0, h0⟩; rwa [vol_2, zero_div] at this
  exact posl (a := μ) (by linarith) hμ0

/-! ### The faces -/

section faces

variable {n : ℕ} {p : Fin n → Fin 3 → ℝ}

theorem isFace_of {u : Fin 3 → ℝ} {x : Fin n} {Q : Finset (Fin n)} (h1 : ∀ i ∈ Q, af u p x i = 0) (h2 : ∀ i ∉ Q, 0 < af u p x i) :
    IsFace p Q := by
  refine ⟨-u, -(u ⬝ᵥ p x), fun i hi => ?_, fun i hi => ?_⟩
  · have := h1 i hi; rw [af_dot] at this; rw [neg_dotProduct]; linarith
  · have := h2 i hi; rw [af_dot] at this; rw [neg_dotProduct]; linarith

theorem IsFace.af {Q : Finset (Fin n)} (h : IsFace p Q) {x : Fin n} (hx : x ∈ Q) :
    ∃ u : Fin 3 → ℝ, (∀ i ∈ Q, af u p x i = 0) ∧ ∀ i ∉ Q, 0 < af u p x i := by
  obtain ⟨u, c, h1, h2⟩ := h
  refine ⟨-u, fun i hi => ?_, fun i hi => ?_⟩
  · rw [af_dot, neg_dotProduct, neg_dotProduct, h1 i hi, h1 x hx]; ring
  · rw [af_dot, neg_dotProduct, neg_dotProduct, h1 x hx]; linarith [h2 i hi]

theorem IsFace.inter {Q R : Finset (Fin n)} (h : IsFace p Q) (h' : IsFace p R) : IsFace p (Q ∩ R) := by
  obtain ⟨u, c, h1, h2⟩ := h
  obtain ⟨u', c', h1', h2'⟩ := h'
  have hle : ∀ i, u ⬝ᵥ p i ≤ c := fun i => by by_cases hi : i ∈ Q; exacts [(h1 i hi).le, (h2 i hi).le]
  have hle' : ∀ i, u' ⬝ᵥ p i ≤ c' := fun i => by by_cases hi : i ∈ R; exacts [(h1' i hi).le, (h2' i hi).le]
  refine ⟨u + u', c + c', fun i hi => ?_, fun i hi => ?_⟩
  · rw [mem_inter] at hi; rw [add_dotProduct, h1 i hi.1, h1' i hi.2]
  · rw [mem_inter, not_and_or] at hi; rw [add_dotProduct]
    rcases hi with hi | hi
    · linarith [h2 i hi, hle' i]
    · linarith [h2' i hi, hle i]

theorem Fac.isFace {x y z : Fin n} (h : Fac p x y z) : IsFace p {x, y, z} := by
  refine isFace_of (u := nrm p x y z) (x := x) (fun i hi => ?_) (fun i hi => ?_)
  · rw [af_nrm]; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [vol_1 _ _ _ _, vol_2 _ _ _ _, vol_3 _ _ _ _]
  · rw [af_nrm]; simp only [mem_insert, mem_singleton, not_or] at hi
    exact h.2.2.2 i hi.1 hi.2.1 hi.2.2

/-- (8.5) -/
theorem faces_iff {S : Sphere (Fin n)} (hS : ∀ {x y z}, S.T x y z → Fac p x y z) (Q : Finset (Fin n)) :
    IsFace p Q ↔ Q = ∅ ∨ Q = univ ∨ ∃ x y z, S.T x y z ∧ Q ⊆ {x, y, z} := by
  have hP : ∀ {x y z}, S.pre.T x y z → Fac p x y z := fun h => hS h
  constructor
  · intro hQ
    rcases Q.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact Or.inl h0
    refine Or.inr ?_
    obtain ⟨u, u1, u2⟩ := hQ.af hx
    have unn : ∀ i, 0 ≤ PolyhedraGrid.af u p x i := fun i => by by_cases hi : i ∈ Q; exacts [(u1 i hi).ge, (u2 i hi).le]
    have hz : ∀ i, PolyhedraGrid.af u p x i = 0 → i ∈ Q := fun i hi => by
      by_contra h; exact absurd (u2 i h) (by rw [hi]; exact lt_irrefl _)
    by_cases hnb : ∃ y z, S.T x y z ∧ y ∈ Q
    · obtain ⟨y, z, hT, hy⟩ := hnb
      obtain ⟨w, hw⟩ := Pre.pred (P := S.pre) hT
      have hne := Pre.ne (P := S.pre) hT hw
      obtain ⟨e1, e2⟩ := edge (hS hT) (hS hw) hne (u1 y hy) (unn z) (unn w)
      by_cases hzQ : z ∈ Q
      · by_cases hwQ : w ∈ Q
        · refine Or.inl (eq_univ_iff_forall.2 fun i => hz i (le_antisymm ?_ (unn i)))
          have e3 : ∀ j, PolyhedraGrid.af (fun k => (-1) * u k + 0 * u k) p x j = -PolyhedraGrid.af u p x j := fun j => by rw [af_lin]; ring
          have := (edge (hS hT) (hS hw) hne (u := fun k => (-1) * u k + 0 * u k) (by rw [e3, u1 y hy, neg_zero])
            (by rw [e3, u1 z hzQ, neg_zero]) (by rw [e3, u1 w hwQ, neg_zero])).1 i
          rw [e3] at this; linarith
        · refine Or.inr ⟨x, y, z, hT, fun i hi => ?_⟩
          by_contra hcon
          simp only [mem_insert, mem_singleton, not_or] at hcon
          have := e2 (by have := u2 w hwQ; have := unn z; linarith) i hcon.1 hcon.2.1 hcon.2.2 (fun h => hwQ (h ▸ hi))
          rw [u1 i hi] at this; exact lt_irrefl _ this
      · refine Or.inr ⟨x, w, y, hw, fun i hi => ?_⟩
        by_contra hcon
        simp only [mem_insert, mem_singleton, not_or] at hcon
        have := e2 (by have := u2 z hzQ; have := unn w; linarith) i hcon.1 hcon.2.2 (fun h => hzQ (h ▸ hi)) hcon.2.1
        rw [u1 i hi] at this; exact lt_irrefl _ this
    · push Not at hnb
      obtain ⟨y, z, hT⟩ : ∃ y z, S.T x y z := by
        by_contra hcon
        push Not at hcon
        have hall := S.conn {t | t = x} ⟨x, rfl⟩ (fun p q r h hp => absurd (hp ▸ h) (hcon q r))
        have h1 : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.2 fun i j => (hall i).trans (hall j).symm
        have := S.count
        rw [Nat.card_eq_fintype_card (α := Fin n)] at this
        omega
      refine Or.inr ⟨x, y, z, hT, fun i hi => ?_⟩
      by_cases hix : i = x
      · simp [hix]
      · have := cone (P := S.pre) hP hT (u := u) (fun y z h => u2 y (hnb y z h)) i hix
        rw [u1 i hi] at this; exact absurd this (lt_irrefl _)
  · rintro (rfl | rfl | ⟨x, y, z, hT, hQ⟩)
    · exact ⟨0, 1, by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp⟩
    · have h2 : ∀ x y z, S.T x y z → IsFace p {x, y} := by
        intro x y z h
        obtain ⟨w, hw, h'⟩ := S.back h
        have : ({x, y} : Finset (Fin n)) = {x, y, z} ∩ {y, x, w} := by
          ext i; simp only [mem_insert, mem_singleton, mem_inter]
          constructor
          · rintro (rfl | rfl) <;> simp
          · rintro ⟨rfl | rfl | rfl, h1 | h1 | h1⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl h1 | exact Or.inr h1 | exact absurd h1.symm hw
        rw [this]; exact (hS h).isFace.inter (hS h').isFace
      have h1 : ∀ x y z, S.T x y z → IsFace p {x} := by
        intro x y z h
        obtain ⟨w, hw⟩ := Pre.pred (P := S.pre) h
        have n1 := S.irr h; have n2 := irr₃ h; have n3 := irr₂ h
        have : ({x} : Finset (Fin n)) = {x, y} ∩ {z, x} := by
          ext i; simp only [mem_insert, mem_singleton, mem_inter]
          constructor
          · rintro rfl; simp
          · rintro ⟨rfl | rfl, h1 | h1⟩ <;> first | rfl | exact h1 | exact absurd h1 n3
        rw [this]; exact (h2 x y z h).inter (h2 z x y (Sphere.cyc' h))
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q <;> by_cases hz : z ∈ Q
      · rw [show Q = {x, y, z} from subset_antisymm hQ (by intro i; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption)]
        exact (hS hT).isFace
      · rw [show Q = {x, y} from subset_antisymm (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h
          exacts [Or.inl h, Or.inr h, absurd (h ▸ hi) hz]) (by intro i; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption)]
        exact h2 _ _ _ hT
      · rw [show Q = {z, x} from subset_antisymm (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h
          exacts [Or.inr h, absurd (h ▸ hi) hy, Or.inl h]) (by intro i; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption)]
        exact h2 _ _ _ (Sphere.cyc' hT)
      · rw [show Q = {x} from subset_antisymm (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h
          exacts [h, absurd (h ▸ hi) hy, absurd (h ▸ hi) hz]) (by intro i; simp only [mem_singleton]; rintro rfl; assumption)]
        exact h1 _ _ _ hT
      · rw [show Q = {y, z} from subset_antisymm (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h
          exacts [absurd (h ▸ hi) hx, Or.inl h, Or.inr h]) (by intro i; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption)]
        exact h2 _ _ _ (S.cyc hT)
      · rw [show Q = {y} from subset_antisymm (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h
          exacts [absurd (h ▸ hi) hx, h, absurd (h ▸ hi) hz]) (by intro i; simp only [mem_singleton]; rintro rfl; assumption)]
        exact h1 _ _ _ (S.cyc hT)
      · rw [show Q = {z} from subset_antisymm (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h
          exacts [absurd (h ▸ hi) hx, absurd (h ▸ hi) hy, h]) (by intro i; simp only [mem_singleton]; rintro rfl; assumption)]
        exact h1 _ _ _ (Sphere.cyc' hT)
      · rw [show Q = ∅ from eq_empty_iff_forall_notMem.2 (fun i hi => by
          have := hQ hi; simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          exacts [absurd (h ▸ hi) hx, absurd (h ▸ hi) hy, absurd (h ▸ hi) hz])]
        exact ⟨0, 1, by simp, by simp⟩

end faces

end PolyhedraGrid
