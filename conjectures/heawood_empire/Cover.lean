import conjectures.heawood_empire.Walk

/-! # Every two countries touch: the steps of the ladder and of its head -/

open Function

namespace HeawoodEmpire
namespace Head
variable (H : Head)

def ta : ℤ := if H.lo then (H.Na - 1) / 2 else H.Na / 2
def ba : ℤ := if H.lo then H.Na / 2 else (H.Na - 1) / 2

/-- The steps the ladder does not make: `z t + c` with `a ≤ c ≤ b`. -/
def gaps : List (ℤ × ℤ × ℤ) :=
  [(0, 1, H.C0 - H.Na), (2, H.C0 + 1, H.U0 - H.C0 - 1), (3, H.U0 - H.C0 + H.ba + 1, H.U0 - H.ta - 1),
    (4, H.U0 + 1, H.U0 - H.C0 + H.d0 - 1),
    (5, H.U0 - H.C0 + H.ba + H.d0 + 1, H.U0 - H.ta + H.d0 - 1), (6, H.U0 + H.d0 + 1, H.r / 2)]

/-- The head makes all of them but those in `D`. -/
def Covered (D : List (ℤ × ℤ)) : Prop :=
  ∀ g ∈ H.gaps, ∀ j < (g.2.2 + 1 - g.2.1).toNat,
    (∃ s, eqv H.r (H.cu s) (g.1, g.2.1 + j) ∨ eqv H.r (H.cu s) (-(g.1, g.2.1 + j))) ∨
    ∃ δ ∈ D, eqv H.r δ (g.1, g.2.1 + j) ∨ eqv H.r δ (-(g.1, g.2.1 + j))

instance (D) : Decidable (H.Covered D) := by unfold Covered; infer_instance

variable {H} {t N : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N)

include hN h0 in
theorem top_step (j : ℕ) (hj : (j : ℤ) ≤ t + H.ta) : ∃ i ≤ N, H.u t i = 4 * t + H.U0 - j := by
  unfold ta at hj
  rcases h : H.lo <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at hj
  · exact ⟨2 * j, by omega, by simp [u, h]⟩
  · refine ⟨2 * j + 1, by omega, ?_⟩
    have : (2 * j + 1) / 2 = j := by omega
    simp [u, h, this]

include hN h0 in
theorem bot_step (j : ℕ) (hj : (j : ℤ) ≤ t + H.ba) :
    ∃ i ≤ N, H.u t i = 2 * t + H.U0 - H.C0 + j := by
  unfold ba at hj
  rcases h : H.lo <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at hj
  · refine ⟨2 * j + 1, by omega, ?_⟩
    have : (2 * j + 1) / 2 = j := by omega
    simp [u, h, this]
  · exact ⟨2 * j, by omega, by simp [u, h]⟩

theorem rung_step (i : ℕ) : H.u t (i + 1) - H.u t i = 2 * t + H.C0 - i ∨
    H.u t (i + 1) - H.u t i = -(2 * t + H.C0 - i) := by
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have e : (2 * j + 1) / 2 = j := by omega
    rcases h : H.lo <;> simp [u, h, e]
    · right; ring
    · left; ring
  · have e : (2 * j + 1) / 2 = j := by omega
    have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e3 : (2 * j + 1 + 1) % 2 = 0 := by omega
    rcases h : H.lo <;> simp [u, h, e, e2, e3]
    · left; ring
    · right; ring

theorem u_mem (i : ℕ) (hi : i ≤ N) (h0 : 0 < N) : ∃ s : Side H N,
    cc t s = (H.u t i : ℤ) ∨ cc t s = -((H.u t i : ℤ) : ZMod (12 * t + H.r)) := by
  by_cases h : i < N
  · exact ⟨.inl (⟨i, h⟩, true, 0), .inl rfl⟩
  · obtain rfl : i = N := by omega
    refine ⟨.inl (⟨i - 1, by omega⟩, true, 2), .inr ?_⟩
    have : i - 1 + 1 = i := by omega
    simp [cc, lc, this]

theorem ud_mem (i : ℕ) (hi : i ≤ N) (h0 : 0 < N) : ∃ s : Side H N,
    cc t s = (H.u t i + H.d t : ℤ) ∨ cc t s = -((H.u t i + H.d t : ℤ) : ZMod (12 * t + H.r)) := by
  by_cases h : i < N
  · exact ⟨.inl (⟨i, h⟩, false, 0), .inr (by simp [cc, lc])⟩
  · obtain rfl : i = N := by omega
    refine ⟨.inl (⟨i - 1, by omega⟩, false, 1), .inl ?_⟩
    have : i - 1 + 1 = i := by omega
    simp [cc, lc, this]

theorem eqv_or {s : HS H.k} {a : ℤ × ℤ} (h : eqv H.r (H.cu s) a ∨ eqv H.r (H.cu s) (-a)) :
    val (12 * t + H.r) t (H.cu s) = val _ t a ∨ val (12 * t + H.r) t (H.cu s) = -val _ t a :=
  h.imp val_eqv fun h => by rw [val_eqv h, val_neg]

include hN h0 in
theorem cover_pos {D} (hD : H.Covered D) (y : ℤ) (h1 : 0 < y) (h2 : 2 * y ≤ 12 * t + H.r) :
    (∃ s : Side H N, cc t s = (y : ZMod (12 * t + H.r)) ∨ cc t s = -(y : ZMod _)) ∨
    ∃ δ ∈ D, val (12 * t + H.r) t δ = y ∨ val (12 * t + H.r) t δ = -(y : ZMod _) := by
  have gap : ∀ g ∈ H.gaps, g.1 * t + g.2.1 ≤ y → y ≤ g.1 * t + g.2.2 →
      (∃ s : Side H N, cc t s = (y : ZMod (12 * t + H.r)) ∨ cc t s = -(y : ZMod _)) ∨
      ∃ δ ∈ D, val (12 * t + H.r) t δ = y ∨ val (12 * t + H.r) t δ = -(y : ZMod _) := by
    intro g hg h3 h4
    have e1 : ((y - (g.1 * t + g.2.1)).toNat : ℤ) = y - (g.1 * t + g.2.1) := by omega
    have e : val (12 * t + H.r) t (g.1, g.2.1 + (y - (g.1 * t + g.2.1)).toNat) = y := by
      unfold val; congr 1; simp only; rw [e1]; ring
    rcases hD g hg (y - (g.1 * t + g.2.1)).toNat (by omega) with ⟨s, h⟩ | ⟨δ, hδ, h⟩
    · refine .inl ⟨.inr s, ?_⟩
      have := eqv_or (t := t) h
      rwa [e] at this
    · refine .inr ⟨δ, hδ, ?_⟩
      rw [← e, ← val_neg]
      exact h.imp val_eqv val_eqv
  by_cases a0 : y ≤ H.C0 - H.Na
  · exact gap _ (by simp [gaps]; left; rfl) (by simp; omega) (by simpa using a0)
  by_cases a1 : y ≤ 2 * t + H.C0
  · refine .inl ?_
    have hi : (2 * t + H.C0 - y).toNat < N := by omega
    have := rung_step (H := H) (t := t) (2 * t + H.C0 - y).toNat
    have e : 2 * (t : ℤ) + H.C0 - ((2 * t + H.C0 - y).toNat : ℤ) = y := by omega
    rw [e] at this
    refine ⟨.inl (⟨_, hi⟩, true, 1), ?_⟩
    simp only [cc, Sum.elim_inl, lc]
    rcases this with h | h
    · left; rw [h]
    · right; rw [h]; push_cast; rfl
  by_cases a2 : y ≤ 2 * t + H.U0 - H.C0 - 1
  · exact gap (2, H.C0 + 1, H.U0 - H.C0 - 1) (by simp [gaps]) (by simp; omega) (by simp; omega)
  by_cases a3 : y ≤ 3 * t + H.U0 - H.C0 + H.ba
  · obtain ⟨i, hi, e⟩ := bot_step hN h0 (y - (2 * t + H.U0 - H.C0)).toNat (by omega)
    have := u_mem (H := H) (t := t) i hi h0
    rw [show H.u t i = y by omega] at this
    exact .inl this
  by_cases a4 : y ≤ 3 * t + H.U0 - H.ta - 1
  · exact gap (3, H.U0 - H.C0 + H.ba + 1, H.U0 - H.ta - 1) (by simp [gaps]) (by simp; omega)
      (by simp; omega)
  by_cases a5 : y ≤ 4 * t + H.U0
  · obtain ⟨i, hi, e⟩ := top_step hN h0 (4 * t + H.U0 - y).toNat (by omega)
    have := u_mem (H := H) (t := t) i hi h0
    rw [show H.u t i = y by omega] at this
    exact .inl this
  by_cases a6 : y ≤ 4 * t + H.U0 - H.C0 + H.d0 - 1
  · exact gap (4, H.U0 + 1, H.U0 - H.C0 + H.d0 - 1) (by simp [gaps]) (by simp; omega) (by simp; omega)
  by_cases a7 : y ≤ 5 * t + H.U0 - H.C0 + H.ba + H.d0
  · obtain ⟨i, hi, e⟩ := bot_step hN h0 (y - (4 * t + H.U0 - H.C0 + H.d0)).toNat (by omega)
    have := ud_mem (H := H) (t := t) i hi h0
    rw [show H.u t i + H.d t = y by unfold d; omega] at this
    exact .inl this
  by_cases a8 : y ≤ 5 * t + H.U0 - H.ta + H.d0 - 1
  · exact gap (5, H.U0 - H.C0 + H.ba + H.d0 + 1, H.U0 - H.ta + H.d0 - 1) (by simp [gaps])
      (by simp; omega) (by simp; omega)
  by_cases a9 : y ≤ 6 * t + H.U0 + H.d0
  · obtain ⟨i, hi, e⟩ := top_step hN h0 (6 * t + H.U0 + H.d0 - y).toNat (by omega)
    have := ud_mem (H := H) (t := t) i hi h0
    rw [show H.u t i + H.d t = y by unfold d; omega] at this
    exact .inl this
  · exact gap (6, H.U0 + H.d0 + 1, H.r / 2) (by simp [gaps]) (by simp; omega) (by simp; omega)

include hN h0 in
/-- Every step is made by the ladder, by the head, or left out. -/
theorem cover {D} (hD : H.Covered D) (hr : 0 < H.r) (x : ZMod (12 * t + H.r)) (hx : x ≠ 0) :
    (∃ s : Side H N, cc t s = x) ∨ (∃ s : Side H N, cc t s = -x) ∨
    ∃ δ ∈ D, val (12 * t + H.r) t δ = x ∨ val (12 * t + H.r) t δ = -x := by
  haveI : NeZero (12 * t + H.r) := ⟨by omega⟩
  have e := ZMod.coe_valMinAbs x
  have h := ZMod.natAbs_valMinAbs_le x
  have h3 : x.valMinAbs ≠ 0 := fun h => hx ((ZMod.valMinAbs_eq_zero x).1 h)
  have key : ∀ y : ZMod (12 * t + H.r), (y = x ∨ y = -x) → ((∃ s : Side H N, cc t s = y ∨ cc t s = -y) ∨
      ∃ δ ∈ D, val (12 * t + H.r) t δ = y ∨ val (12 * t + H.r) t δ = -y) →
      (∃ s : Side H N, cc t s = x) ∨ (∃ s : Side H N, cc t s = -x) ∨
      ∃ δ ∈ D, val (12 * t + H.r) t δ = x ∨ val (12 * t + H.r) t δ = -x := by
    rintro y (rfl | rfl) (⟨s, h | h⟩ | ⟨δ, hδ, h⟩)
    · exact .inl ⟨s, h⟩
    · exact .inr (.inl ⟨s, h⟩)
    · exact .inr (.inr ⟨δ, hδ, h⟩)
    · exact .inr (.inl ⟨s, h⟩)
    · exact .inl ⟨s, by rw [h, neg_neg]⟩
    · exact .inr (.inr ⟨δ, hδ, by rw [neg_neg] at h; exact h.symm⟩)
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · refine key (-x) (.inr rfl) ?_
    have := cover_pos hN h0 hD (-x.valMinAbs) (by omega) (by omega)
    rw [Int.cast_neg, e] at this
    exact this
  · refine key x (.inl rfl) ?_
    have := cover_pos hN h0 hD x.valMinAbs (by omega) (by omega)
    rw [e] at this
    exact this

end Head
end HeawoodEmpire
