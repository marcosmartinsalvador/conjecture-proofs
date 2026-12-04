import Mathlib

/-!
# Even multigraphs: a closed walk through three points

A finite multigraph is a finset `E` of edges with `ends : ε → V × V` (loops allowed; a loop
counts twice in the degree). If every degree is even and `A`, `B`, `C` lie in one component,
and the three are pairwise at distance at least `h` in a metric `d` in which every edge has
length at most `1`, then `|E| ≥ 3 h`. (`PROOF.md` uses a closed Euler trail. Here: for
`r < h` the ball of radius `r` about a cone point is crossed by an even, nonzero number of
edges; balls about different points at levels `r`, `s` share a crossing edge only if
`r + s ≥ h - 1`; count.)
-/

namespace Schwartz

variable {V ε : Type*} [DecidableEq V] [DecidableEq ε]

/-- Degree of `v`: the number of edge ends at `v`. -/
def mdeg (E : Finset ε) (ends : ε → V × V) (v : V) : ℕ :=
  (E.filter (fun e => (ends e).1 = v)).card + (E.filter (fun e => (ends e).2 = v)).card

/-- `u` and `v` are joined by a walk along edges of `E`. -/
def MReach (E : Finset ε) (ends : ε → V × V) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => ∃ e ∈ E, ends e = (u, v) ∨ ends e = (v, u))

/-- Weight of a level `r` below `h`. -/
def euler_k (h r : ℕ) : ℕ := if 2 * r + 2 ≤ h then 2 else if 2 * r + 1 = h then 1 else 0

/-- Weight of an edge whose ends are at distances `a`, `b` from a centre. -/
def euler_c (h a b : ℕ) : ℕ := if a ≠ b then euler_k h (min a b) else 0

theorem euler_ksum (h : ℕ) : ∀ n, ∑ r ∈ Finset.range n, euler_k h r = min (2 * n) h := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold euler_k
    split_ifs <;> omega

theorem euler_arith (h a1 b1 a2 b2 a3 b3 : ℕ)
    (l1 : a1 ≤ b1 + 1) (l1' : b1 ≤ a1 + 1) (l2 : a2 ≤ b2 + 1) (l2' : b2 ≤ a2 + 1)
    (l3 : a3 ≤ b3 + 1) (l3' : b3 ≤ a3 + 1)
    (p12 : h ≤ a1 + a2) (q12 : h ≤ b1 + b2) (_r12 : h ≤ a1 + 1 + b2) (s12 : h ≤ b1 + 1 + a2)
    (p23 : h ≤ a2 + a3) (q23 : h ≤ b2 + b3) (r23 : h ≤ a2 + 1 + b3) (s23 : h ≤ b2 + 1 + a3)
    (p31 : h ≤ a3 + a1) (q31 : h ≤ b3 + b1) (r31 : h ≤ a3 + 1 + b1) (s31 : h ≤ b3 + 1 + a1) :
    euler_c h a1 b1 + euler_c h a2 b2 + euler_c h a3 b3 ≤ 2 := by
  unfold euler_c euler_k
  split_ifs <;> omega

theorem euler_c_eq (h a b : ℕ) :
    ∑ r ∈ Finset.range h, euler_k h r * (if a ≠ b ∧ min a b = r then 1 else 0)
      = euler_c h a b := by
  unfold euler_c
  by_cases hab : a ≠ b
  · simp only [hab, true_and, ne_eq, not_false_eq_true, ite_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · simp only [Finset.mem_range, not_lt] at hm
      unfold euler_k
      split_ifs <;> omega
  · simp [hab]

theorem euler_parity (E : Finset ε) (ends : ε → V × V) (heven : ∀ v, Even (mdeg E ends v))
    (P : V → Prop) [DecidablePred P] :
    Even (E.filter (fun e => (P (ends e).1 ∧ ¬ P (ends e).2) ∨
      (P (ends e).2 ∧ ¬ P (ends e).1))).card := by
  set T : Finset V :=
    ((E.image (fun e => (ends e).1)) ∪ (E.image (fun e => (ends e).2))).filter P with hT
  have h1 : (E.filter (fun e => P (ends e).1)).card
      = ∑ v ∈ T, (E.filter (fun e => (ends e).1 = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => (ends e).1) (t := T)]
    · apply Finset.sum_congr rfl
      intro v hv
      have hPv : P v := (Finset.mem_filter.mp hv).2
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _⟩, hev⟩; exact ⟨he, hev⟩
      · rintro ⟨he, hev⟩; exact ⟨⟨he, hev ▸ hPv⟩, hev⟩
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      rw [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_union]
      exact ⟨Or.inl (Finset.mem_image_of_mem _ he'.1), he'.2⟩
  have h2 : (E.filter (fun e => P (ends e).2)).card
      = ∑ v ∈ T, (E.filter (fun e => (ends e).2 = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => (ends e).2) (t := T)]
    · apply Finset.sum_congr rfl
      intro v hv
      have hPv : P v := (Finset.mem_filter.mp hv).2
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _⟩, hev⟩; exact ⟨he, hev⟩
      · rintro ⟨he, hev⟩; exact ⟨⟨he, hev ▸ hPv⟩, hev⟩
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      rw [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_union]
      exact ⟨Or.inr (Finset.mem_image_of_mem _ he'.1), he'.2⟩
  have hsum : Even (∑ v ∈ T, mdeg E ends v) := Finset.even_sum _ (fun v _ => heven v)
  have h3 : (E.filter (fun e => P (ends e).1)).card + (E.filter (fun e => P (ends e).2)).card
      = 2 * (E.filter (fun e => P (ends e).1 ∧ P (ends e).2)).card
        + (E.filter (fun e => (P (ends e).1 ∧ ¬ P (ends e).2) ∨
            (P (ends e).2 ∧ ¬ P (ends e).1))).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ha : P (ends e).1 <;> by_cases hb : P (ends e).2 <;> simp [ha, hb]
  have h4 : Even ((E.filter (fun e => P (ends e).1)).card
      + (E.filter (fun e => P (ends e).2)).card) := by
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact hsum
  rw [h3] at h4
  exact (Nat.even_add.mp h4).mp (even_two_mul _)

theorem euler_reach_pres (E : Finset ε) (ends : ε → V × V) (P : V → Prop)
    (hno : ∀ e ∈ E, ¬((P (ends e).1 ∧ ¬ P (ends e).2) ∨ (P (ends e).2 ∧ ¬ P (ends e).1)))
    {u v : V} (huv : MReach E ends u v) (hu : P u) : P v := by
  induction huv with
  | refl => exact hu
  | tail _ hst ih =>
    rename_i b c _
    obtain ⟨e, he, hends⟩ := hst
    by_contra hc
    apply hno e he
    rcases hends with h | h <;> rw [h] <;> simp only <;> tauto

theorem euler_reach_symm (E : Finset ε) (ends : ε → V × V) {u v : V}
    (huv : MReach E ends u v) : MReach E ends v u := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, hends⟩ := hst
    exact Relation.ReflTransGen.head ⟨e, he, hends.symm⟩ ih

theorem euler_lip (E : Finset ε) (ends : ε → V × V) (d : V → V → ℕ)
    (dsymm : ∀ x y, d x y = d y x) (dtri : ∀ x y z, d x z ≤ d x y + d y z)
    (dedge : ∀ e ∈ E, d (ends e).1 (ends e).2 ≤ 1) (X : V) (e : ε) (he : e ∈ E) :
    d X (ends e).1 ≤ d X (ends e).2 + 1 ∧ d X (ends e).2 ≤ d X (ends e).1 + 1 := by
  have h1 := dtri X (ends e).2 (ends e).1
  have h2 := dtri X (ends e).1 (ends e).2
  have h3 := dsymm (ends e).2 (ends e).1
  have h4 := dedge e he
  omega

theorem euler_pair (E : Finset ε) (ends : ε → V × V) (d : V → V → ℕ)
    (dsymm : ∀ x y, d x y = d y x) (dtri : ∀ x y z, d x z ≤ d x y + d y z)
    (dedge : ∀ e ∈ E, d (ends e).1 (ends e).2 ≤ 1) (X Y : V) (h : ℕ) (hXY : h ≤ d X Y)
    (e : ε) (he : e ∈ E) :
    h ≤ d X (ends e).1 + d Y (ends e).1 ∧ h ≤ d X (ends e).2 + d Y (ends e).2 ∧
    h ≤ d X (ends e).1 + 1 + d Y (ends e).2 ∧ h ≤ d X (ends e).2 + 1 + d Y (ends e).1 := by
  have a1 := dtri X (ends e).1 Y
  have a2 := dtri X (ends e).2 Y
  have a3 := dtri (ends e).1 (ends e).2 Y
  have a4 := dtri (ends e).2 (ends e).1 Y
  have s1 := dsymm (ends e).1 Y
  have s2 := dsymm (ends e).2 Y
  have s3 := dsymm (ends e).2 (ends e).1
  have h4 := dedge e he
  omega

theorem euler_level (E : Finset ε) (ends : ε → V × V) (d : V → V → ℕ)
    (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
    (dtri : ∀ x y z, d x z ≤ d x y + d y z)
    (dedge : ∀ e ∈ E, d (ends e).1 (ends e).2 ≤ 1)
    (heven : ∀ v, Even (mdeg E ends v)) (X Y : V) (hXY : MReach E ends X Y)
    (r : ℕ) (hr : r < d X Y) :
    2 ≤ (E.filter (fun e => d X (ends e).1 ≠ d X (ends e).2 ∧
      min (d X (ends e).1) (d X (ends e).2) = r)).card := by
  have hpar := euler_parity E ends heven (fun v => d X v ≤ r)
  have heq : E.filter (fun e => (d X (ends e).1 ≤ r ∧ ¬ d X (ends e).2 ≤ r) ∨
      (d X (ends e).2 ≤ r ∧ ¬ d X (ends e).1 ≤ r))
      = E.filter (fun e => d X (ends e).1 ≠ d X (ends e).2 ∧
      min (d X (ends e).1) (d X (ends e).2) = r) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hx⟩
      have := euler_lip E ends d dsymm dtri dedge X e he
      exact ⟨he, by omega⟩
    · rintro ⟨he, hx⟩
      have := euler_lip E ends d dsymm dtri dedge X e he
      exact ⟨he, by omega⟩
  rw [heq] at hpar
  have hne : (E.filter (fun e => d X (ends e).1 ≠ d X (ends e).2 ∧
      min (d X (ends e).1) (d X (ends e).2) = r)).card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero] at h0
    have hY : d X Y ≤ r := by
      refine euler_reach_pres E ends (fun v => d X v ≤ r) ?_ hXY (by rw [dself]; omega)
      intro e he hx
      have := euler_lip E ends d dsymm dtri dedge X e he
      have hm : e ∈ E.filter (fun e => d X (ends e).1 ≠ d X (ends e).2 ∧
          min (d X (ends e).1) (d X (ends e).2) = r) :=
        Finset.mem_filter.mpr ⟨he, by omega⟩
      rw [h0] at hm
      exact Finset.notMem_empty _ hm
    omega
  obtain ⟨k, hk⟩ := hpar
  omega

theorem euler_centre (E : Finset ε) (ends : ε → V × V) (d : V → V → ℕ)
    (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
    (dtri : ∀ x y z, d x z ≤ d x y + d y z)
    (dedge : ∀ e ∈ E, d (ends e).1 (ends e).2 ≤ 1)
    (heven : ∀ v, Even (mdeg E ends v)) (X Y : V) (hXY : MReach E ends X Y)
    (h : ℕ) (hh : h ≤ d X Y) :
    2 * h ≤ ∑ e ∈ E, euler_c h (d X (ends e).1) (d X (ends e).2) := by
  have hpt : ∀ e ∈ E, euler_c h (d X (ends e).1) (d X (ends e).2)
      = ∑ r ∈ Finset.range h, euler_k h r *
        (if d X (ends e).1 ≠ d X (ends e).2 ∧ min (d X (ends e).1) (d X (ends e).2) = r
          then 1 else 0) := fun e _ => (euler_c_eq h _ _).symm
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hlev : ∀ r ∈ Finset.range h, euler_k h r * 2 ≤ ∑ e ∈ E, euler_k h r *
        (if d X (ends e).1 ≠ d X (ends e).2 ∧ min (d X (ends e).1) (d X (ends e).2) = r
          then 1 else 0) := by
    intro r hr
    rw [← Finset.mul_sum, ← Finset.card_filter]
    apply Nat.mul_le_mul_left
    exact euler_level E ends d dself dsymm dtri dedge heven X Y hXY r
      (by rw [Finset.mem_range] at hr; omega)
  refine le_trans ?_ (Finset.sum_le_sum hlev)
  rw [← Finset.sum_mul, euler_ksum]
  omega

theorem euler_bound (E : Finset ε) (ends : ε → V × V) (d : V → V → ℕ)
    (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
    (dtri : ∀ x y z, d x z ≤ d x y + d y z)
    (dedge : ∀ e ∈ E, d (ends e).1 (ends e).2 ≤ 1)
    (heven : ∀ v, Even (mdeg E ends v))
    (A B C : V) (hB : MReach E ends A B) (hC : MReach E ends A C)
    (h : ℕ) (hAB : h ≤ d A B) (hBC : h ≤ d B C) (hCA : h ≤ d C A) :
    3 * h ≤ E.card := by
  have hBA := euler_reach_symm E ends hB
  have hCA' := euler_reach_symm E ends hC
  have cA := euler_centre E ends d dself dsymm dtri dedge heven A B hB h hAB
  have cB := euler_centre E ends d dself dsymm dtri dedge heven B A hBA h
    (by rw [dsymm]; exact hAB)
  have cC := euler_centre E ends d dself dsymm dtri dedge heven C A hCA' h hCA
  have hpt : ∀ e ∈ E, euler_c h (d A (ends e).1) (d A (ends e).2)
      + euler_c h (d B (ends e).1) (d B (ends e).2)
      + euler_c h (d C (ends e).1) (d C (ends e).2) ≤ 2 := by
    intro e he
    obtain ⟨l1, l1'⟩ := euler_lip E ends d dsymm dtri dedge A e he
    obtain ⟨l2, l2'⟩ := euler_lip E ends d dsymm dtri dedge B e he
    obtain ⟨l3, l3'⟩ := euler_lip E ends d dsymm dtri dedge C e he
    obtain ⟨p12, q12, r12, s12⟩ := euler_pair E ends d dsymm dtri dedge A B h hAB e he
    obtain ⟨p23, q23, r23, s23⟩ := euler_pair E ends d dsymm dtri dedge B C h hBC e he
    obtain ⟨p31, q31, r31, s31⟩ := euler_pair E ends d dsymm dtri dedge C A h hCA e he
    exact euler_arith h _ _ _ _ _ _ l1 l1' l2 l2' l3 l3' p12 q12 r12 s12 p23 q23 r23 s23
      p31 q31 r31 s31
  have htot := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at htot
  omega

end Schwartz
