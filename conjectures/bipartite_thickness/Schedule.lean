import conjectures.bipartite_thickness.Cuts
import Mathlib.Order.Interval.Finset.Nat

namespace BT
open Finset

def home (k b q : ℕ) :=
  if q < k then q else if b%2 = 0 then q-k else if q+1 = 2*k then 0 else q+1-k

theorem home_lt {k b q : ℕ} (h : q < 2*k) : home k b q < k := by
  unfold home
  split_ifs <;> omega

theorem home_side {k b q z : ℕ} (hz : z < 2*k) (hlt : q < z)
    (he : home k b q = home k b z) :
    q < k ∧ k ≤ z ∧ q+k ≤ z + b%2 := by
  unfold home at he
  split_ifs at he <;> omega

def Cut.active (w : Cut) (q : ℕ) := w.f ≤ q ∧ q ≤ w.last

def Cut.busy (k b : ℕ) (w : Cut) := (Icc w.f w.last).image (home k b)

variable {k a b d s N x q z : ℕ} {w : Cut}

theorem Cut.mem_busy : z ∈ w.busy k b ↔ ∃ q, w.active q ∧ home k b q = z := by
  simp [Cut.busy, Cut.active]

theorem Row.injective (h : Row a b d s x w) (H : Params k a b d s N)
    (ha : 2 ≤ a) (hx : x < a) (hq : w.active q) (hz : w.active z)
    (he : home k b q = home k b z) : q = z := by
  have count := h.count H ha
  have odd : b%2 = 1 → w.t+4 ≤ k := h.odd_count H
  have last := h.last_le H hx
  unfold Cut.active at hq hz
  have h1 := fun (lt : q < z) => home_side (lt_of_le_of_lt hz.2 last) lt he
  have h2 := fun (lt : z < q) => home_side (lt_of_le_of_lt hq.2 last) lt he.symm
  unfold Cut.last at *
  rcases Nat.lt_trichotomy q z with l|l|l
  · have := h1 l
    omega
  · exact l
  · have := h2 l
    omega

theorem Row.free (h : Row a b d s x w) (H : Params k a b d s N)
    (ha : 2 ≤ a) (hx : x < a) :
    (range k \ w.busy k b).card = k-(w.t+2) := by
  have sub : w.busy k b ⊆ range k := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Cut.mem_busy.mp hi
    exact mem_range.mpr (home_lt (lt_of_le_of_lt hj.2 (h.last_le H hx)))
  have inj : Set.InjOn (home k b) ↑(Icc w.f w.last) := by
    intro i hi j hj
    exact h.injective H ha hx (mem_Icc.mp hi) (mem_Icc.mp hj)
  rw [card_sdiff_of_subset sub, card_range, Cut.busy, card_image_iff.mpr inj, Nat.card_Icc]
  unfold Cut.last
  omega

theorem Row.zero (h : Row a b d s x w) (H : Params k a b d s N)
    (hx : x < a) (ho : b%2 = 1) (hq : w.active q) (hz : home k b q = 0) :
    (x = 0 ∧ q = w.f ∧ w.p = d) ∨ (x+1 = a ∧ q = w.last ∧ w.r = d) := by
  have hb := H.hb
  have hk := H.hk
  have hd := H.hd
  have hf := h.last_le H hx
  unfold Cut.active at hq
  have e : q = 0 ∨ q+1 = 2*k := by
    unfold home at hz
    split_ifs at hz <;> omega
  rcases e with eq|eq
  · have ef : w.f = 0 := by omega
    have ep := Fits.start h
    rw [ef, zero_add, one_mul] at ep
    have ex : x = 0 := by
      by_contra! hne
      have := Nat.mul_le_mul_right b (show 1 ≤ x by omega)
      omega
    left
    rw [ex, zero_mul] at ep
    omega
  · have el : w.last+1 = 2*k := by omega
    have ex : x+1 = a := by
      by_contra! hn
      have en := Fits.stop h
      unfold stop at en
      rw [ite_eq_right hn, add_zero] at en
      have cap := H.cap
      rw [← el, Nat.add_mul, one_mul] at cap
      have hm := Nat.mul_le_mul_right b (show x+1+1 ≤ a by omega)
      rw [Nat.add_mul (x+1), one_mul] at hm
      omega
    exact Or.inr ⟨ex, by omega, (h.final H ex).2⟩

end BT
