import conjectures.kotzig_cubes.Basic
import conjectures.kotzig_cubes.Split
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Graphs on `W d × L` that are invariant under the translations of `W d`: `L` is a set of levels,
and `S p q u` says that the points `(v, p)` and `(v + u, q)` are joined, for every `v`. Such a graph
is split into cubes when its classes are arranged in independent sets of `d`. -/

namespace Kotzig

open Module Submodule

/-- The union of the cubes with directions `b 1, ..., b d`, one through each point. -/
theorem dec_cayley {d : ℕ} {E V : Type} [AddCommGroup E] [Module (ZMod 2) E] {b : Fin d → E}
    (hb : LinearIndependent (ZMod 2) b) {G : SimpleGraph V} {f : E → V} (hf : Function.Injective f)
    (hG : ∀ u v, G.Adj u v ↔ ∃ z i, f z = u ∧ f (z + b i) = v) : Dec d G := by
  let U := span (ZMod 2) (Set.range b)
  let B : W d → E := fun x => ∑ i, x i • b i
  have hBi : Function.Injective B := by
    intro x y hxy
    have h := Fintype.linearIndependent_iff.1 hb (x - y) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hxy)
    funext i; exact sub_eq_zero.1 (h i)
  have hBe : ∀ x i, B (x + e i) = B x + b i := by
    intro x i
    simp only [B, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i] <;> simp +contextual [e]
  have hBU : ∀ x, B x ∈ U := fun x =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hmk : ∀ (c : E ⧸ U) x, (Submodule.Quotient.mk (c.out + B x) : E ⧸ U) = c := by
    intro c x
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero U).2 (hBU x), add_zero]
    exact Quotient.out_eq' c
  refine ⟨E ⧸ U, fun c x => f (c.out + B x), ?_, ?_, ?_⟩
  · intro c x y h
    exact hBi (add_left_cancel (hf h))
  · intro c x i
    rw [hG]
    refine ⟨_, i, rfl, ?_⟩
    change f (c.out + B x + b i) = f (c.out + B (x + e i))
    rw [hBe, add_assoc]
  · intro u v huv
    rw [hG] at huv
    obtain ⟨z, i, rfl, rfl⟩ := huv
    refine ⟨Submodule.Quotient.mk z, ?_, ?_⟩
    · have h1 : (Submodule.Quotient.mk z : E ⧸ U).out - z ∈ U := by
        rw [← Submodule.Quotient.eq]; exact Quotient.out_eq' _
      have h2 : z - (Submodule.Quotient.mk z : E ⧸ U).out ∈ U := by
        rw [← neg_sub]; exact U.neg_mem h1
      obtain ⟨x, hx⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 h2
      have h3 : (Submodule.Quotient.mk z : E ⧸ U).out + B x = z := by
        change _ + ∑ i, x i • b i = z
        rw [hx]; abel
      refine ⟨x, i, congrArg f h3, ?_⟩
      change f ((Submodule.Quotient.mk z : E ⧸ U).out + B (x + e i)) = _
      rw [hBe, ← add_assoc, h3]
    · rintro c ⟨x, i', h, -⟩
      rw [← hmk c x, hf h]

variable {d : ℕ} {L : Type}

/-- The graph of a family of classes. -/
def gr (S : L → L → W d → Prop) : SimpleGraph (W d × L) where
  Adj a b := a ≠ b ∧ S a.2 b.2 (a.1 + b.1) ∧ S b.2 a.2 (a.1 + b.1)
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [add_comm]; exact h.2.2, by rw [add_comm]; exact h.2.1⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem gr_union {J : Type} (N : J → L → L → W d → Prop) (M : L → L → W d → Prop)
    (hN : ∀ j, Dec d (gr (N j))) (hsy : ∀ j p q u, N j p q u → N j q p u)
    (hle : ∀ j p q u, N j p q u → M p q u)
    (hu : ∀ p q u, (p = q → u ≠ 0) → M p q u → ∃! j, N j p q u) : Dec d (gr M) := by
  refine Dec.union _ hN ?_ ?_
  · rintro j a b ⟨h1, h2, h3⟩
    exact ⟨h1, hle _ _ _ _ h2, hle _ _ _ _ h3⟩
  · rintro a b ⟨h1, h2, h3⟩
    obtain ⟨j, hj, hj'⟩ := hu _ _ _ (fun h h0 => h1 (by
      have := eq_add_iff.1 h0
      rw [add_zero] at this
      exact Prod.ext this.symm h)) h2
    exact ⟨j, ⟨h1, hj, hsy _ _ _ _ hj⟩, fun k hk => hj' k hk.2.1⟩

/-- One orbit of cubes. `T` is the space of labels of the levels that it meets. -/
theorem dec_block {T : Type} [AddCommGroup T] [Module (ZMod 2) T] {lab : T → L}
    (hlab : Function.Injective lab) {b : Fin d → W d × T} (hb : LinearIndependent (ZMod 2) b)
    {S : L → L → W d → Prop}
    (hS : ∀ p q u, S p q u ↔ ∃ t i, lab t = p ∧ lab (t + (b i).2) = q ∧ (b i).1 = u) :
    Dec d (gr S) := by
  refine dec_cayley hb (f := fun z => (z.1, lab z.2)) ?_ ?_
  · rintro ⟨a, s⟩ ⟨a', s'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (hlab h.2)
  · rintro ⟨v, p⟩ ⟨w, q⟩
    constructor
    · rintro ⟨-, h, -⟩
      obtain ⟨t, i, h1, h2, h3⟩ := (hS _ _ _).1 h
      refine ⟨(v, t), i, Prod.ext rfl h1, Prod.ext ?_ h2⟩
      simp only [Prod.fst_add]
      exact (eq_add_iff.1 h3.symm).symm
    · rintro ⟨⟨a, t⟩, i, h1, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      have e1 : a + (((a, t) : W d × T) + b i).1 = (b i).1 := by
        simp only [Prod.fst_add]; rw [← add_assoc, add_self, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        simp only [Prod.mk.injEq] at h
        have h4 := hlab h.2
        have h3 := h.1
        simp only [Prod.fst_add, Prod.snd_add, left_eq_add] at h3 h4
        exact hb.ne_zero i (Prod.ext h3 h4)
      · rw [hS]; exact ⟨t, i, rfl, rfl, e1.symm⟩
      · rw [hS]
        refine ⟨t + (b i).2, i, rfl, ?_, e1.symm⟩
        change lab (t + (b i).2 + (b i).2) = lab t
        rw [add_add_self]

theorem ZMod2.fin (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Two levels: the directions in `A` are used inside both, the others between them. -/
theorem dec_two {p₀ q₀ : L} (hpq : p₀ ≠ q₀) {D : Fin d → W d}
    (hD : LinearIndependent (ZMod 2) D) (A : Fin d → Prop) {S : L → L → W d → Prop}
    (hS : ∀ p q u, S p q u ↔ ∃ a, D a = u ∧
      ((A a ∧ p = q ∧ (p = p₀ ∨ p = q₀)) ∨
        (¬ A a ∧ ((p = p₀ ∧ q = q₀) ∨ (p = q₀ ∧ q = p₀))))) : Dec d (gr S) := by
  classical
  let lab : ZMod 2 → L := fun t => if t = 0 then p₀ else q₀
  have l0 : lab 0 = p₀ := by simp [lab]
  have l1 : lab 1 = q₀ := by simp [lab]
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  let b : Fin d → W d × ZMod 2 := fun a => (D a, if A a then 0 else 1)
  have hb : LinearIndependent (ZMod 2) b :=
    LinearIndependent.of_comp (LinearMap.fst (ZMod 2) (W d) (ZMod 2)) hD
  refine dec_block (lab := lab) ?_ hb ?_
  · intro s t h
    rcases ZMod2.fin s with rfl | rfl <;> rcases ZMod2.fin t with rfl | rfl
    · rfl
    · rw [l0, l1] at h; exact absurd h hpq
    · rw [l0, l1] at h; exact absurd h.symm hpq
    · rfl
  · intro p q u
    rw [hS]
    constructor
    · rintro ⟨a, rfl, ⟨hA, rfl, rfl | rfl⟩ | ⟨hA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact ⟨0, a, l0, by simp [b, hA, l0], rfl⟩
      · exact ⟨1, a, l1, by simp [b, hA, l1], rfl⟩
      · exact ⟨0, a, l0, by simp [b, hA, l1], rfl⟩
      · exact ⟨1, a, l1, by simp [b, hA, e1, l0], rfl⟩
    · rintro ⟨t, a, rfl, rfl, rfl⟩
      refine ⟨a, rfl, ?_⟩
      by_cases hA : A a <;> rcases ZMod2.fin t with rfl | rfl <;> simp [b, hA, l0, l1, e1]

/-- Four levels: the directions in `A` go `p₀ q₀` and `p₁ q₁`, the others `p₀ p₁` and `q₀ q₁`. -/
theorem dec_four {p₀ q₀ p₁ q₁ : L} (h1 : p₀ ≠ q₀) (h2 : p₀ ≠ p₁) (h3 : p₀ ≠ q₁) (h4 : q₀ ≠ p₁)
    (h5 : q₀ ≠ q₁) (h6 : p₁ ≠ q₁) {D : Fin d → W d}
    (hD : LinearIndependent (ZMod 2) D) (A : Fin d → Prop) {S : L → L → W d → Prop}
    (hS : ∀ p q u, S p q u ↔ ∃ a, D a = u ∧
      ((A a ∧ ((p = p₀ ∧ q = q₀) ∨ (p = q₀ ∧ q = p₀) ∨ (p = p₁ ∧ q = q₁) ∨ (p = q₁ ∧ q = p₁))) ∨
        (¬ A a ∧ ((p = p₀ ∧ q = p₁) ∨ (p = p₁ ∧ q = p₀) ∨ (p = q₀ ∧ q = q₁) ∨
          (p = q₁ ∧ q = q₀))))) : Dec d (gr S) := by
  classical
  let lab : ZMod 2 × ZMod 2 → L := fun t =>
    if t.1 = 0 then (if t.2 = 0 then p₀ else q₀) else (if t.2 = 0 then p₁ else q₁)
  have l00 : lab (0, 0) = p₀ := by simp [lab]
  have l01 : lab (0, 1) = q₀ := by simp [lab]
  have l10 : lab (1, 0) = p₁ := by simp [lab]
  have l11 : lab (1, 1) = q₁ := by simp [lab]
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  let b : Fin d → W d × (ZMod 2 × ZMod 2) := fun a => (D a, if A a then (0, 1) else (1, 0))
  have hb : LinearIndependent (ZMod 2) b :=
    LinearIndependent.of_comp (LinearMap.fst (ZMod 2) (W d) (ZMod 2 × ZMod 2)) hD
  refine dec_block (lab := lab) ?_ hb ?_
  · rintro ⟨s, s'⟩ ⟨t, t'⟩ h
    rcases ZMod2.fin s with rfl | rfl <;> rcases ZMod2.fin t with rfl | rfl <;>
    rcases ZMod2.fin s' with rfl | rfl <;> rcases ZMod2.fin t' with rfl | rfl <;>
    simp only [l00, l01, l10, l11] at h <;> first | rfl | exact absurd h (by tauto)
  · intro p q u
    rw [hS]
    constructor
    · rintro ⟨a, rfl, ⟨hA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨hA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact ⟨(0, 0), a, l00, by simp [b, hA, l01], rfl⟩
      · exact ⟨(0, 1), a, l01, by simp [b, hA, e1, l00], rfl⟩
      · exact ⟨(1, 0), a, l10, by simp [b, hA, l11], rfl⟩
      · exact ⟨(1, 1), a, l11, by simp [b, hA, e1, l10], rfl⟩
      · exact ⟨(0, 0), a, l00, by simp [b, hA, l10], rfl⟩
      · exact ⟨(1, 0), a, l10, by simp [b, hA, e1, l00], rfl⟩
      · exact ⟨(0, 1), a, l01, by simp [b, hA, l11], rfl⟩
      · exact ⟨(1, 1), a, l11, by simp [b, hA, e1, l01], rfl⟩
    · rintro ⟨⟨t, t'⟩, a, rfl, rfl, rfl⟩
      refine ⟨a, rfl, ?_⟩
      by_cases hA : A a <;> rcases ZMod2.fin t with rfl | rfl <;>
        rcases ZMod2.fin t' with rfl | rfl <;> simp [b, hA, l00, l01, l10, l11, e1]

/-! ### Large families of classes -/

/-- `k` sets of `d` classes are enough for the splitting lemma. -/
def Large (d k : ℕ) : Prop := 1 ≤ d ∧ 2 ^ (d - 1) ≤ k * (d - 1) + 1

theorem split_large {k : ℕ} (hk : Large d k) (S : Finset (W d)) (h0 : 0 ∉ S)
    (hS : S.card = k * d) :
    ∃ D : Fin k → Fin d → W d, (∀ j, LinearIndependent (ZMod 2) (D j)) ∧ (∀ j i, D j i ∈ S) ∧
      ∀ u ∈ S, ∃! j, ∃ i, D j i = u := by
  obtain ⟨h1, h2⟩ := hk
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact split_bases S h0 hS h2

/-- A large set of classes inside one level. -/
theorem dec_pure {k : ℕ} (hk : Large d k) (R : Finset (W d)) (h0 : 0 ∉ R) (hR : R.card = k * d)
    (p₀ : L) {S : L → L → W d → Prop} (hS : ∀ p q u, S p q u ↔ p = p₀ ∧ q = p₀ ∧ u ∈ R) :
    Dec d (gr S) := by
  obtain ⟨D, h1, h2, h3⟩ := split_large hk R h0 hR
  refine gr_union (J := Fin k) (fun j p q u => p = p₀ ∧ q = p₀ ∧ ∃ i, D j i = u) S ?_ ?_ ?_ ?_
  · intro j
    refine dec_block (T := PUnit) (lab := fun _ => p₀) (fun _ _ _ => rfl)
      (b := fun i => (D j i, 0))
      (LinearIndependent.of_comp (LinearMap.fst (ZMod 2) (W d) PUnit) (h1 j)) ?_
    intro p q u
    constructor
    · rintro ⟨rfl, rfl, i, rfl⟩; exact ⟨0, i, rfl, rfl, rfl⟩
    · rintro ⟨-, i, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, i, rfl⟩
  · rintro j p q u ⟨a, b, c⟩; exact ⟨b, a, c⟩
  · rintro j p q u ⟨a, b, i, rfl⟩; rw [hS]; exact ⟨a, b, h2 j i⟩
  · intro p q u _ h
    rw [hS] at h
    obtain ⟨a, b, c⟩ := h
    obtain ⟨j, hj, hj'⟩ := h3 u c
    exact ⟨j, ⟨a, b, hj⟩, fun j' h' => hj' j' h'.2.2⟩

/-- A large set of classes between two levels, not all of them. -/
theorem dec_mixed {k : ℕ} (hk : Large d k) (R : Finset (W d)) {w : W d} (hw : w ∉ R)
    (hR : R.card = k * d) {p₀ q₀ : L} (hpq : p₀ ≠ q₀) {S : L → L → W d → Prop}
    (hS : ∀ p q u, S p q u ↔ ((p = p₀ ∧ q = q₀) ∨ (p = q₀ ∧ q = p₀)) ∧ u ∈ R) :
    Dec d (gr S) := by
  classical
  have hinj : Function.Injective (fun u : W d => u + w) := add_left_injective w
  obtain ⟨D, h1, h2, h3⟩ := split_large hk (R.image (· + w)) (by
      rw [Finset.mem_image]; rintro ⟨u, hu, h⟩
      have := eq_add_iff.1 h
      rw [add_zero] at this
      rw [this] at hw; exact hw hu) (by rw [Finset.card_image_of_injective _ hinj, hR])
  have hmem : ∀ u, u + w ∈ R.image (· + w) ↔ u ∈ R := fun u => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨v, hv, h⟩ => by rw [← hinj h]; exact hv, fun h => ⟨u, h, rfl⟩⟩
  have hsw : ∀ x u : W d, x + w = u ↔ x = u + w := fun x u => by
    constructor
    · rintro rfl; rw [add_add_self]
    · rintro rfl; rw [add_add_self]
  let lab : ZMod 2 → L := fun t => if t = 0 then p₀ else q₀
  have l0 : lab 0 = p₀ := by simp [lab]
  have l1 : lab 1 = q₀ := by simp [lab]
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  refine gr_union (J := Fin k)
    (fun j p q u => ((p = p₀ ∧ q = q₀) ∨ (p = q₀ ∧ q = p₀)) ∧ ∃ i, D j i = u + w) S ?_ ?_ ?_ ?_
  · intro j
    have hb : LinearIndependent (ZMod 2) (fun i => ((D j i + w, 1) : W d × ZMod 2)) := by
      refine LinearIndependent.of_comp
        (LinearMap.coprod LinearMap.id (LinearMap.toSpanSingleton (ZMod 2) (W d) w)) ?_
      convert h1 j using 1
      funext i
      simp [add_add_self]
    refine dec_block (lab := lab) ?_ hb ?_
    · intro s t h
      rcases ZMod2.fin s with rfl | rfl <;> rcases ZMod2.fin t with rfl | rfl
      · rfl
      · rw [l0, l1] at h; exact absurd h hpq
      · rw [l0, l1] at h; exact absurd h.symm hpq
      · rfl
    · intro p q u
      constructor
      · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, i, hi⟩
        · exact ⟨0, i, l0, by rw [zero_add, l1], (hsw _ _).2 hi⟩
        · exact ⟨1, i, l1, by rw [e1, l0], (hsw _ _).2 hi⟩
      · rintro ⟨t, i, rfl, rfl, hi⟩
        refine ⟨?_, i, (hsw _ _).1 hi⟩
        rcases ZMod2.fin t with rfl | rfl
        · left; exact ⟨l0, by rw [zero_add, l1]⟩
        · right; exact ⟨l1, by rw [e1, l0]⟩
  · rintro j p q u ⟨a, b⟩; exact ⟨a.symm.imp And.symm And.symm, b⟩
  · rintro j p q u ⟨a, i, hi⟩
    rw [hS, ← hmem, ← hi]; exact ⟨a, h2 j i⟩
  · intro p q u _ h
    rw [hS, ← hmem] at h
    obtain ⟨a, c⟩ := h
    obtain ⟨j, hj, hj'⟩ := h3 _ c
    exact ⟨j, ⟨a, hj⟩, fun j' h' => hj' j' h'.2⟩

/-- All classes on the allowed pairs of levels. -/
def full (H : L → L → Prop) (p q : L) (u : W d) : Prop := H p q ∧ (p = q → u ≠ 0)

/-- **Completion.** Blocks `N j` use the classes `D x`, `x ∈ U p q`, once each. If what they leave
on every allowed pair of levels is a large multiple of `d`, the whole graph splits into cubes. -/
theorem complete {J X : Type} [DecidableEq X] {H : L → L → Prop} (hH : ∀ p q, H p q → H q p)
    {D : X → W d} (hD : Function.Injective D) (hD0 : ∀ x, D x ≠ 0)
    (I : J → L → L → X → Prop) (hI : ∀ j, Dec d (gr fun p q u => ∃ x, D x = u ∧ I j p q x))
    (hsy : ∀ j p q x, I j p q x → I j q p x) (hle : ∀ j p q x, I j p q x → H p q)
    (h1 : ∀ p q x j j', I j p q x → I j' p q x → j = j')
    (U : L → L → Finset X) (hU : ∀ p q x, x ∈ U p q ↔ ∃ j, I j p q x)
    (hpure : ∀ p, H p p → ∃ k, Large d k ∧ (U p p).card + 1 + k * d = 2 ^ d)
    (hmix : ∀ p q, p ≠ q → H p q → ∃ k, Large d k ∧ 1 ≤ (U p q).card ∧
      (U p q).card + k * d = 2 ^ d) : Dec d (gr (d := d) (full H)) := by
  classical
  let Rest : L → L → W d → Prop := fun p q u => full H p q u ∧ ¬ ∃ j x, D x = u ∧ I j p q x
  have hUs : ∀ p q, U p q = U q p := fun p q => by
    ext x; rw [hU, hU]; exact exists_congr fun j => ⟨hsy _ _ _ _, hsy _ _ _ _⟩
  have hRs : ∀ p q u, Rest p q u → Rest q p u := by
    rintro p q u ⟨⟨a, b⟩, c⟩
    refine ⟨⟨hH _ _ a, fun h => b h.symm⟩, ?_⟩
    rintro ⟨j, x, h2, h3⟩
    exact c ⟨j, x, h2, hsy _ _ _ _ h3⟩
  have hused : ∀ p q u, (∃ j x, D x = u ∧ I j p q x) ↔ u ∈ (U p q).image D := by
    intro p q u
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, x, a, b⟩; exact ⟨x, (hU _ _ _).2 ⟨j, b⟩, a⟩
    · rintro ⟨x, a, b⟩
      obtain ⟨j, hj⟩ := (hU _ _ _).1 a
      exact ⟨j, x, b, hj⟩
  have hcW : Fintype.card (W d) = 2 ^ d := by simp
  have hRest : Dec d (gr Rest) := by
    refine gr_union (J := Sym2 L) (fun s p q u => Rest p q u ∧ s(p, q) = s) Rest ?_ ?_ ?_ ?_
    · intro s
      induction s using Sym2.ind with
      | _ p₀ q₀ =>
        by_cases hH0 : H p₀ q₀
        · by_cases hpq : p₀ = q₀
          · subst hpq
            obtain ⟨k, hk, hc⟩ := hpure p₀ hH0
            refine dec_pure hk ((insert 0 ((U p₀ p₀).image D))ᶜ) (by simp) ?_ p₀ ?_
            · rw [Finset.card_compl, hcW, Finset.card_insert_of_notMem,
                Finset.card_image_of_injective _ hD]
              · omega
              · rw [Finset.mem_image]; rintro ⟨x, -, hx⟩; exact hD0 x hx
            · intro p q u
              rw [Finset.mem_compl, Finset.mem_insert, ← hused, not_or]
              constructor
              · rintro ⟨⟨⟨a, b⟩, c⟩, h⟩
                rw [Sym2.eq_iff] at h
                obtain ⟨rfl, rfl⟩ : p = p₀ ∧ q = p₀ := by tauto
                exact ⟨rfl, rfl, b rfl, c⟩
              · rintro ⟨rfl, rfl, b, c⟩
                exact ⟨⟨⟨hH0, fun _ => b⟩, c⟩, rfl⟩
          · obtain ⟨k, hk, h1', hc⟩ := hmix p₀ q₀ hpq hH0
            obtain ⟨x, hx⟩ := Finset.card_pos.1 h1'
            refine dec_mixed hk (((U p₀ q₀).image D)ᶜ) (w := D x) ?_ ?_ hpq ?_
            · rw [Finset.mem_compl, not_not]; exact Finset.mem_image_of_mem _ hx
            · rw [Finset.card_compl, hcW, Finset.card_image_of_injective _ hD]
              omega
            · intro p q u
              rw [Finset.mem_compl]
              constructor
              · rintro ⟨⟨⟨a, b⟩, c⟩, h⟩
                rw [Sym2.eq_iff] at h
                refine ⟨h, ?_⟩
                rw [hused] at c
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact c
                · rw [hUs]; exact c
              · rintro ⟨h, c⟩
                refine ⟨?_, Sym2.eq_iff.2 h⟩
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨⟨hH0, fun h => absurd h hpq⟩, by rw [hused]; exact c⟩
                · exact ⟨⟨hH _ _ hH0, fun h => absurd h.symm hpq⟩, by
                    rw [hused, hUs]; exact c⟩
        · refine ⟨Empty, fun j => j.elim, fun j => j.elim, fun j => j.elim, ?_⟩
          rintro a b ⟨-, ⟨⟨h, -⟩, h'⟩, -⟩
          exfalso
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3] at h; exact hH0 h.1
          · rw [h2, h3] at h; exact hH0 (hH _ _ h.1)
    · rintro s p q u ⟨a, b⟩; exact ⟨hRs _ _ _ a, by rw [Sym2.eq_swap]; exact b⟩
    · rintro s p q u ⟨a, b⟩; exact a
    · intro p q u _ h
      exact ⟨s(p, q), ⟨h, rfl⟩, fun s' h' => h'.2.symm⟩
  refine gr_union (J := Option J)
    (fun j => match j with
      | none => Rest
      | some j => fun p q u => ∃ x, D x = u ∧ I j p q x) (full H) ?_ ?_ ?_ ?_
  · rintro (_ | j)
    · exact hRest
    · exact hI j
  · rintro (_ | j) p q u h
    · exact hRs _ _ _ h
    · obtain ⟨x, a, b⟩ := h; exact ⟨x, a, hsy _ _ _ _ b⟩
  · rintro (_ | j) p q u h
    · exact h.1
    · obtain ⟨x, rfl, b⟩ := h; exact ⟨hle _ _ _ _ b, fun _ => hD0 x⟩
  · intro p q u _ h
    by_cases hc : ∃ j x, D x = u ∧ I j p q x
    · obtain ⟨j, x, a, b⟩ := hc
      refine ⟨some j, ⟨x, a, b⟩, ?_⟩
      rintro (_ | j') h'
      · exact absurd ⟨j, x, a, b⟩ h'.2
      · obtain ⟨x', a', b'⟩ := h'
        have : x' = x := hD (a'.trans a.symm)
        subst this
        rw [h1 _ _ _ _ _ b' b]
    · refine ⟨none, ⟨h, hc⟩, ?_⟩
      rintro (_ | j') h'
      · rfl
      · exact absurd ⟨j', h'⟩ hc

end Kotzig
