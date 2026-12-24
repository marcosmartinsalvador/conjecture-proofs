import conjectures.planar_layout_area.Track

/-! The ring lemma: in a ring around a region wires can change their order. -/

namespace PlanarLayout

open Reg

inductive Side
  | L | R | B | T
  deriving DecidableEq

instance : Fintype Side := ⟨{.L, .R, .B, .T}, fun s => by cases s <;> simp⟩

/-- A pin: a side and an integer coordinate. -/
abbrev Pin := Side × ℤ

/-- the coordinate of a lattice point along a side -/
def Side.coord : Side → ℤ × ℤ → ℤ
  | .L, p => p.2
  | .R, p => p.2
  | .B, p => p.1
  | .T, p => p.1

def Side.swap : Side → Side
  | .L => .B
  | .R => .T
  | .B => .L
  | .T => .R

namespace Reg

/-- the lattice point of a pin -/
noncomputable def pt (V : Reg) : Pin → ℤ × ℤ
  | (.L, c) => (⌊V.l c⌋ + 1, c)
  | (.R, c) => (⌊V.r c⌋, c)
  | (.B, c) => (c, ⌊V.b c⌋ + 1)
  | (.T, c) => (c, ⌊V.t c⌋)

/-- the pin has distance at least `D` from the corners -/
def Far (V : Reg) : Pin → ℝ → Prop
  | (.L, c), D => V.b (V.l c) + D ≤ c ∧ c ≤ V.t (V.l c) - D
  | (.R, c), D => V.b (V.r c) + D ≤ c ∧ c ≤ V.t (V.r c) - D
  | (.B, c), D => V.l (V.b c) + D ≤ c ∧ c ≤ V.r (V.b c) - D
  | (.T, c), D => V.l (V.t c) + D ≤ c ∧ c ≤ V.r (V.t c) - D

/-- the lattice points on the line of a pin, down to depth `d` -/
def run (V : Reg) : Pin → ℝ → Set (ℤ × ℤ)
  | (.L, c), d => {p | p.2 = c ∧ V.l c < p.1 ∧ p.1 ≤ V.l c + d}
  | (.R, c), d => {p | p.2 = c ∧ V.r c - d < p.1 ∧ p.1 ≤ V.r c}
  | (.B, c), d => {p | p.1 = c ∧ V.b c < p.2 ∧ p.2 ≤ V.b c + d}
  | (.T, c), d => {p | p.1 = c ∧ V.t c - d < p.2 ∧ p.2 ≤ V.t c}

theorem Far.mono {V : Reg} {q : Pin} {D D' : ℝ} (h : V.Far q D) (hD : D' ≤ D) : V.Far q D' := by
  obtain ⟨s, c⟩ := q
  cases s <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem far_swap {V : Reg} {s : Side} {c : ℤ} {D : ℝ} : V.swap.Far (s.swap, c) D ↔ V.Far (s, c) D := by
  cases s <;> exact Iff.rfl

theorem run_coord {V : Reg} {s : Side} {c : ℤ} {d : ℝ} {p : ℤ × ℤ} (h : p ∈ V.run (s, c) d) : s.coord p = c := by
  cases s <;> exact h.1

theorem pt_coord {V : Reg} {s : Side} {c : ℤ} : s.coord (V.pt (s, c)) = c := by
  cases s <;> rfl

theorem shrink_lat {V : Reg} {d d' : ℝ} (h : d ≤ d') : (V.shrink d').lat ⊆ (V.shrink d).lat := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [shrink] at *
  exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩

theorem shrink_zero {V : Reg} : V.shrink 0 = V := by simp [shrink]

theorem ann_disj {V : Reg} {m n : ℕ} {p : ℤ × ℤ} (h : p ∈ V.ann (3 * m)) (h' : p ∈ V.ann (3 * n)) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine h.2 (shrink_lat ?_ h'.1)
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    linarith
  · refine h'.2 (shrink_lat ?_ h.1)
    have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    linarith

variable {V : Reg} {lam x0 x1 y0 y1 η : ℝ}

theorem run_sub (hB : V.Box lam x0 x1 y0 y1 η) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 10) {q : Pin} {d : ℝ} (hd : 0 < d) (hq : V.Far q (d + 1))
    (hw : 2 * η + 2 * d + 20 ≤ x1 - x0) (hh : 2 * η + 2 * d + 20 ≤ y1 - y0) : V.run q d ⊆ V.lat := by
  have key : ∀ {W : Reg} {x0 x1 y0 y1 : ℝ}, W.Box lam x0 x1 y0 y1 η → 2 * η + 2 * d + 20 ≤ x1 - x0 → ∀ c : ℤ,
      (W.Far (.L, c) (d + 1) → W.run (.L, c) d ⊆ W.lat) ∧ (W.Far (.R, c) (d + 1) → W.run (.R, c) d ⊆ W.lat) := by
    intro W x0 x1 y0 y1 hB hw c
    have a1 := hB.hl c
    have a2 := hB.hr c
    constructor
    · rintro hF ⟨x, y⟩ ⟨rfl, h2, h3⟩
      simp only at h2 h3
      have k1 := hB.fb x (W.l y)
      have k2 := hB.ft x (W.l y)
      have e : lam * |(x : ℝ) - W.l y| ≤ d := by
        rw [abs_of_pos (by linarith)]; nlinarith
      rw [abs_le] at k1 k2
      exact ⟨⟨h2, by simp only; linarith⟩, by simp only; linarith [hF.1, k1.2], by simp only; linarith [hF.2, k2.1]⟩
    · rintro hF ⟨x, y⟩ ⟨rfl, h2, h3⟩
      simp only at h2 h3
      have k1 := hB.fb x (W.r y)
      have k2 := hB.ft x (W.r y)
      have e : lam * |(x : ℝ) - W.r y| ≤ d := by
        rw [abs_of_nonpos (by linarith)]; nlinarith
      rw [abs_le] at k1 k2
      exact ⟨⟨by simp only; linarith, h3⟩, by simp only; linarith [hF.1, k1.2], by simp only; linarith [hF.2, k2.1]⟩
  obtain ⟨s, c⟩ := q
  cases s
  · exact (key hB hw c).1 hq
  · exact (key hB hw c).2 hq
  · intro p hp
    have := (key hB.swap hh c).1 hq (show p.swap ∈ _ from hp)
    rw [mem_lat_swap] at this; simpa using this
  · intro p hp
    have := (key hB.swap hh c).2 hq (show p.swap ∈ _ from hp)
    rw [mem_lat_swap] at this; simpa using this

theorem run_out {q : Pin} {d : ℝ} {p : ℤ × ℤ} (h : p ∈ V.run q d) : p ∉ (V.shrink d).lat := by
  obtain ⟨s, c⟩ := q
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [shrink] at *
  cases s <;> obtain ⟨rfl, h5, h6⟩ := h <;> linarith

theorem run_mono {q : Pin} {d d' : ℝ} (h : d ≤ d') : V.run q d ⊆ V.run q d' := by
  obtain ⟨s, c⟩ := q
  intro p hp
  cases s <;> exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩

theorem pt_run {q : Pin} : V.pt q ∈ V.run q 1 := by
  obtain ⟨s, c⟩ := q
  cases s
  · refine ⟨rfl, ?_, ?_⟩ <;> simp only [pt] <;> push_cast <;> linarith [Int.lt_floor_add_one (V.l c), Int.floor_le (V.l c)]
  · refine ⟨rfl, ?_, ?_⟩ <;> simp only [pt] <;> linarith [Int.lt_floor_add_one (V.r c), Int.floor_le (V.r c)]
  · refine ⟨rfl, ?_, ?_⟩ <;> simp only [pt] <;> push_cast <;> linarith [Int.lt_floor_add_one (V.b c), Int.floor_le (V.b c)]
  · refine ⟨rfl, ?_, ?_⟩ <;> simp only [pt] <;> linarith [Int.lt_floor_add_one (V.t c), Int.floor_le (V.t c)]

/-- the pin of the shrunk region lies one step further in -/
theorem run_shrink {q : Pin} {d : ℝ} (hd : 0 ≤ d) {p : ℤ × ℤ} (h : p ∈ (V.shrink d).run q 1) : p ∈ V.run q (d + 1) := by
  obtain ⟨s, c⟩ := q
  cases s <;> obtain ⟨h1, h2, h3⟩ := h <;> simp only [shrink] at h2 h3 <;> exact ⟨h1, by linarith, by linarith⟩

theorem run_last {q : Pin} {d : ℝ} {p : ℤ × ℤ} (h : p ∈ V.run q (d + 1)) (h' : p ∈ (V.shrink d).lat) : p = (V.shrink d).pt q := by
  obtain ⟨s, c⟩ := q
  obtain ⟨x, y⟩ := p
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h'
  simp only [shrink] at k1 k2 k3 k4
  cases s <;> obtain ⟨h1, h2, h3⟩ := h <;> simp only at h1 h2 h3 <;> subst h1 <;> simp only [pt, shrink, Prod.mk.injEq, true_and, and_true]
  · have : ⌊V.l y + d⌋ = x - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  · exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
  · have : ⌊V.b x + d⌋ = y - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  · exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm

/-- The track together with the line of a pin. -/
theorem to_pin (hB : V.Box lam x0 x1 y0 y1 η) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 10) {t : ℝ} (ht : 0 ≤ t) (hw : 2 * η + 2 * t + 20 ≤ x1 - x0) (hh : 2 * η + 2 * t + 20 ≤ y1 - y0) :
    ∃ p0 : ℤ × ℤ, ∀ q : Pin, V.Far q (2 * t + 10) → ∀ d, t + 3 ≤ d → ∀ p ∈ V.run q d, Joined (V.ann t ∪ V.run q d) p0 p := by
  obtain ⟨p0, L, R, B, T⟩ := track hB h0 h1 ht hw hh
  refine ⟨p0, fun q hq d hd p hp => ?_⟩
  obtain ⟨s, c⟩ := q
  obtain ⟨x, y⟩ := p
  have btw : ∀ {a b z : ℤ} {u v : ℝ}, u < a → u < b → (a : ℝ) ≤ v → (b : ℝ) ≤ v → min a b ≤ z → z ≤ max a b → u < z ∧ (z : ℝ) ≤ v := by
    intro a b z u v h1 h2 h3 h4 h5 h6
    have h5' : ((min a b : ℤ) : ℝ) ≤ z := by exact_mod_cast h5
    have h6' : (z : ℝ) ≤ ((max a b : ℤ) : ℝ) := by exact_mod_cast h6
    push_cast at h5' h6'
    exact ⟨lt_of_lt_of_le (lt_min h1 h2) h5', h6'.trans (max_le h3 h4)⟩
  cases s <;> obtain ⟨h2, h3, h4⟩ := hp <;> simp only at h2 h3 h4 <;> subst h2
  · obtain ⟨n, hn⟩ := near (V.l y + t + 3 / 2)
    refine ((L n y (by linarith [hq.1]) (by linarith [hq.2]) (hn.trans (by norm_num))).mono Set.subset_union_left).trans (Joined.row fun z hz hz' => Or.inr ?_)
    rw [abs_le] at hn
    obtain ⟨a, b⟩ := btw (u := V.l y) (v := V.l y + d) (by linarith) h3 (by linarith) h4 hz hz'
    exact ⟨rfl, a, b⟩
  · obtain ⟨n, hn⟩ := near (V.r y - t - 3 / 2)
    refine ((R n y (by linarith [hq.1]) (by linarith [hq.2]) (hn.trans (by norm_num))).mono Set.subset_union_left).trans (Joined.row fun z hz hz' => Or.inr ?_)
    rw [abs_le] at hn
    obtain ⟨a, b⟩ := btw (u := V.r y - d) (v := V.r y) (by linarith) h3 (by linarith) h4 hz hz'
    exact ⟨rfl, a, b⟩
  · obtain ⟨n, hn⟩ := near (V.b x + t + 3 / 2)
    refine ((B x n (by linarith [hq.1]) (by linarith [hq.2]) (hn.trans (by norm_num))).mono Set.subset_union_left).trans (Joined.col fun z hz hz' => Or.inr ?_)
    rw [abs_le] at hn
    obtain ⟨a, b⟩ := btw (u := V.b x) (v := V.b x + d) (by linarith) h3 (by linarith) h4 hz hz'
    exact ⟨rfl, a, b⟩
  · obtain ⟨n, hn⟩ := near (V.t x - t - 3 / 2)
    refine ((T x n (by linarith [hq.1]) (by linarith [hq.2]) (hn.trans (by norm_num))).mono Set.subset_union_left).trans (Joined.col fun z hz hz' => Or.inr ?_)
    rw [abs_le] at hn
    obtain ⟨a, b⟩ := btw (u := V.t x - d) (v := V.t x) (by linarith) h3 (by linarith) h4 hz hz'
    exact ⟨rfl, a, b⟩

end Reg

/-- the ring sets -/
def ringSet {E : Type*} (V : Reg) (rho : ℝ) (T : E → ℕ) (O I : E → Pin → Prop) (e : E) : Set (ℤ × ℤ) :=
  V.ann (3 * T e) ∪ {p | ∃ q, O e q ∧ p ∈ V.run q (3 * T e + 3)} ∪ {p | ∃ q, I e q ∧ p ∈ V.run q (rho + 1)}

/-- Hypotheses of the ring lemma: the edges in `A` have different tracks, and the pins are far enough from the corners. -/
structure RingHyp {E : Type*} (V : Reg) (rho : ℝ) (A : Finset E) (T : E → ℕ) (O I : E → Pin → Prop) (lam x0 x1 y0 y1 η : ℝ) : Prop where
  hB : V.Box lam x0 x1 y0 y1 η
  h0 : 0 ≤ lam
  h1 : lam ≤ 1 / 10
  hw : 2 * η + 2 * rho + 30 ≤ x1 - x0
  hh : 2 * η + 2 * rho + 30 ≤ y1 - y0
  hT : ∀ e ∈ A, ∀ e' ∈ A, T e = T e' → e = e'
  hrho : ∀ e ∈ A, 3 * (T e : ℝ) + 3 ≤ rho
  hO : ∀ e ∈ A, ∀ q, O e q → V.Far q (6 * T e + 10)
  hI : ∀ e ∈ A, ∀ q, I e q → V.Far q (rho + 2) ∧ V.Far q (6 * T e + 10)

namespace RingHyp

variable {E : Type*} {V : Reg} {rho : ℝ} {A : Finset E} {T : E → ℕ} {O I : E → Pin → Prop} {lam x0 x1 y0 y1 η : ℝ}
  (H : RingHyp V rho A T O I lam x0 x1 y0 y1 η)

include H

theorem sub {e : E} (he : e ∈ A) : ringSet V rho T O I e ⊆ V.lat := by
  have hr := H.hrho e he
  have ht : (0 : ℝ) ≤ T e := Nat.cast_nonneg _
  rintro p ((hp | ⟨q, hq, hp⟩) | ⟨q, hq, hp⟩)
  · have := shrink_lat (V := V) (d := 0) (d' := 3 * T e) (by linarith) hp.1
    rwa [shrink_zero] at this
  · exact run_sub H.hB H.h0 H.h1 (by linarith) ((H.hO e he q hq).mono (by linarith)) (by linarith [H.hw]) (by linarith [H.hh]) hp
  · exact run_sub H.hB H.h0 H.h1 (by linarith) ((H.hI e he q hq).1.mono (by linarith)) (by linarith [H.hw]) (by linarith [H.hh]) hp

/-- The ring touches the inner region only in the inner pins. -/
theorem inner {e : E} (he : e ∈ A) {p : ℤ × ℤ} (hp : p ∈ ringSet V rho T O I e) (hp' : p ∈ (V.shrink rho).lat) : ∃ q, I e q ∧ p = (V.shrink rho).pt q := by
  have hr := H.hrho e he
  rcases hp with (hp | ⟨q, hq, hp⟩) | ⟨q, hq, hp⟩
  · exact absurd (shrink_lat hr hp') hp.2
  · exact absurd (shrink_lat hr hp') (run_out hp)
  · exact ⟨q, hq, run_last hp hp'⟩

theorem joined {e : E} (he : e ∈ A) : ∃ p0, (∀ q, O e q → Joined (ringSet V rho T O I e) p0 (V.pt q)) ∧ (∀ q, I e q → Joined (ringSet V rho T O I e) p0 ((V.shrink rho).pt q)) := by
  have hr := H.hrho e he
  have ht : (0 : ℝ) ≤ T e := Nat.cast_nonneg _
  obtain ⟨p0, h⟩ := to_pin H.hB H.h0 H.h1 (t := 3 * T e) (by linarith) (by linarith [H.hw]) (by linarith [H.hh])
  refine ⟨p0, fun q hq => ?_, fun q hq => ?_⟩
  · refine (h q ((H.hO e he q hq).mono (by linarith)) (3 * T e + 3) le_rfl _ (run_mono (by linarith) pt_run)).mono ?_
    rintro p (hp | hp)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr ⟨q, hq, hp⟩)
  · refine (h q ((H.hI e he q hq).2.mono (by linarith)) (rho + 1) (by linarith) _ (run_shrink (by linarith) pt_run)).mono ?_
    rintro p (hp | hp)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr ⟨q, hq, hp⟩

/-- The load of the ring. -/
theorem load {a b : ℕ} (hOa : ∀ q, {e | e ∈ A ∧ O e q}.ncard ≤ a) (hIb : ∀ q, {e | e ∈ A ∧ I e q}.ncard ≤ b) (p : ℤ × ℤ) :
    {e | e ∈ A ∧ p ∈ ringSet V rho T O I e}.ncard ≤ 1 + 4 * a + 4 * b := by
  classical
  have fin : ∀ P : E → Prop, {e | e ∈ A ∧ P e}.Finite := fun P => A.finite_toSet.subset fun e he => he.1
  have hsub : {e | e ∈ A ∧ p ∈ ringSet V rho T O I e} ⊆ {e | e ∈ A ∧ p ∈ V.ann (3 * T e)} ∪
      ((⋃ s ∈ (Finset.univ : Finset Side), {e | e ∈ A ∧ O e (s, s.coord p)}) ∪ (⋃ s ∈ (Finset.univ : Finset Side), {e | e ∈ A ∧ I e (s, s.coord p)})) := by
    rintro e ⟨he, (hp | ⟨⟨s, c⟩, hq, hp⟩) | ⟨⟨s, c⟩, hq, hp⟩⟩
    · exact Or.inl ⟨he, hp⟩
    · refine Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_univ s) ⟨he, ?_⟩))
      rw [run_coord hp]; exact hq
    · refine Or.inr (Or.inr (Set.mem_biUnion (Finset.mem_univ s) ⟨he, ?_⟩))
      rw [run_coord hp]; exact hq
  have c4 : (Finset.univ : Finset Side).card = 4 := rfl
  have h1 : {e | e ∈ A ∧ p ∈ V.ann (3 * T e)}.ncard ≤ 1 := by
    rw [Set.ncard_le_one (fin _)]
    rintro e ⟨he, hp⟩ e' ⟨he', hp'⟩
    exact H.hT e he e' he' (ann_disj hp hp')
  have h2 : ∀ (P : E → Pin → Prop) (k : ℕ), (∀ q, {e | e ∈ A ∧ P e q}.ncard ≤ k) → (⋃ s ∈ (Finset.univ : Finset Side), {e | e ∈ A ∧ P e (s, s.coord p)}).ncard ≤ 4 * k := by
    intro P k hk
    refine (Finset.set_ncard_biUnion_le _ _).trans ((Finset.sum_le_sum fun s _ => hk _).trans ?_)
    rw [Finset.sum_const, c4, smul_eq_mul]
  have fU : ∀ P : E → Pin → Prop, (⋃ s ∈ (Finset.univ : Finset Side), {e | e ∈ A ∧ P e (s, s.coord p)}).Finite := fun P => Set.Finite.biUnion (Finset.finite_toSet _) fun s _ => fin _
  calc _ ≤ _ := Set.ncard_le_ncard hsub ((fin _).union ((fU O).union (fU I)))
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ 1 + (4 * a + 4 * b) := add_le_add h1 ((Set.ncard_union_le _ _).trans (add_le_add (h2 O a hOa) (h2 I b hIb)))
    _ = _ := by ring

end RingHyp

end PlanarLayout
