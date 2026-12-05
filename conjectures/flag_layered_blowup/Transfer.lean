import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.Transport
import conjectures.flag_layered_blowup.BlowupFin

namespace FlagBlow

open Finset

/-! Corollary 6 of `PROOF.md`. -/

/-- The ground set of a 1-layered family of `q`-sets with at least one layer, `q ≥ 1`,
is nonempty. -/
lemma one_le_ground {q n t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) {L : Fin t → Set (Finset (Fin n))}
    (hL : IsOneLayered q L) : 1 ≤ n := by
  obtain ⟨F, hF⟩ := hL.1 ⟨0, ht⟩
  have hFc := hL.2.1 _ F hF
  have := Finset.card_le_univ F
  simp only [Fintype.card_fin] at this
  omega

/-- The arithmetic of `transfer` for `m ≥ n + f`, with `s = a + 1`, `t = b + 1`. -/
lemma transfer_arith (n f m a b q : ℕ) (hm : m ≤ n * (a + 1) + n + f) :
    (b + q) * m ≤ n * ((a + 1) * b + q * a + 1) + ((b + q) * (n + f) + n * q) := by
  have h := Nat.mul_le_mul_left (b + q) hm
  nlinarith [h]

/-- Corollary 6. For `m ≥ n + f` take `s = (m - f) / n` in `blowup` and `pad` to `Fin m`;
for smaller `m` use `empty_family`; `C = (t + q - 1) (n + f) + n q` is enough, with
`f = (⋃ τ, L τ).ncard`. (`n ≥ 1` because the first layer has a member with `q ≥ 1`
elements.) -/
theorem transfer : TransferClaim := by
  intro q n t hq ht L hL
  have hn : 1 ≤ n := one_le_ground hq ht hL
  obtain ⟨f, hf⟩ : ∃ f, (⋃ τ, L τ).ncard = f := ⟨_, rfl⟩
  refine ⟨(t + q - 1) * (n + f) + n * q, fun m => ?_⟩
  by_cases hm : m < n + f
  · obtain ⟨L0, h1, h2⟩ := empty_family (q + 1) m
    refine ⟨0, L0, h1, h2, ?_⟩
    have := Nat.mul_le_mul_left (t + q - 1) hm.le
    omega
  · push Not at hm
    obtain ⟨s, hs_def⟩ : ∃ s, (m - f) / n = s := ⟨_, rfl⟩
    have hs : 1 ≤ s := by
      rw [← hs_def, Nat.le_div_iff_mul_le hn]; omega
    have hns : n * s ≤ m - f := hs_def ▸ Nat.mul_div_le (m - f) n
    have hlt : m - f < n * (s + 1) := by
      rw [← hs_def]; exact Nat.lt_mul_div_succ (m - f) hn
    obtain ⟨L', h1, h2⟩ := blowup q n t s hq ht hs L hL
    obtain ⟨L'', h1', h2'⟩ :=
      pad (m' := m) (by rw [hf]; omega) (by omega : 1 ≤ q + 1) h1 h2
    refine ⟨_, L'', h1', h2', ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    have hk : b + 1 + q - 1 = b + q := by omega
    have ht1 : b + 1 - 1 = b := by omega
    have hs1 : a + 1 - 1 = a := by omega
    rw [hk, ht1, hs1]
    have hmul : n * (a + 1 + 1) = n * (a + 1) + n := by ring
    exact transfer_arith n f m a b q (by omega)

/-- The arithmetic of `unbounded_iff`, with `t = b + 1`, `s = A f + 1`, `q = p + 1`. -/
lemma unbounded_arith (A n f b p : ℕ) (hb : (A + 1) * n ≤ b) :
    A * (n * (A * f + 1) + f) < (A * f + 1) * b + (p + 1) * (A * f) + 1 := by
  have h := Nat.mul_le_mul_left (A * f + 1) hb
  have h0 : 0 ≤ p * (A * f) := Nat.zero_le _
  have h1 : 0 ≤ A * f * n := Nat.zero_le _
  nlinarith [h, h0, h1]

/-- `→`: given a bound `A`, a base with `(A + 1) n < t` blown up with `s > A f` beats it.
`←`: a flag family with `N > A m` is itself a 1-layered family with ratio above `A`. -/
theorem unbounded_iff : UnboundedRatio ↔ NoUniformLinearBound := by
  constructor
  · intro hU ⟨A, hA⟩
    obtain ⟨q, n, t, L, hq, hL, hlt⟩ := hU (A + 1)
    have ht : 1 ≤ t := by omega
    obtain ⟨f, hf⟩ : ∃ f, (⋃ τ, L τ).ncard = f := ⟨_, rfl⟩
    obtain ⟨L', h1, h2⟩ := blowup q n t (A * f + 1) hq ht (by omega) L hL
    have hbd := hA (q + 1) _ _ L' (by omega) h1 h2
    rw [hf] at hbd
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have ht1 : b + 1 - 1 = b := by omega
    have hs1 : A * f + 1 - 1 = A * f := by omega
    rw [ht1, hs1] at hbd
    have := unbounded_arith A n f b p (by omega)
    omega
  · intro hN A
    by_contra h
    push Not at h
    exact hN ⟨A, fun r m N L hr h1 _ => h r m N L hr h1⟩

end FlagBlow
