import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BT

/-- After enlarging the column set to N, the total excess over degree two
in the k layers is ab+s. Here a counts the extra rows and d is the number
of neighbours missed by each hub in its own layer. -/
structure Params (k a b d s N : ℕ) : Prop where
  hk : 2 ≤ k
  ha : 1 ≤ a
  hd : d+2 = 2*k
  ad : a ≤ d
  hb : 2*k ≤ b
  cap : a*b+s = 2*k*d
  slack : s < a
  cols : N = 2*k+b

theorem enlarge {m n k : ℕ} (hmn : m ≤ n) (hm : 2*k < m)
    (bound : m*n ≤ k*(2*(m+n-2))) (hn : 3 ≤ m+n) :
    ∃ a b d s N, m = 2*k+a ∧ n ≤ N ∧ Params k a b d s N := by
  let a := m-2*k
  let d := 2*k-2
  have ha : 1 ≤ a := by unfold a; omega
  have em : m = 2*k+a := by unfold a; omega
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this, zero_mul] at bound
    exact (Nat.not_lt_of_le bound) (Nat.mul_pos (by omega) (by omega))
  have hd : d+2 = 2*k := by unfold d; omega
  have cap : a*(n-2*k) ≤ 2*k*d := by
    have h1 : m+n-2+2 = m+n := by omega
    have h2 : n-2*k+2*k = n := by omega
    have t1 := congrArg (fun z => 2*k*z) h1
    have t2 := congrArg (fun z => a*z) h2
    have t3 := congrArg (fun z => 2*k*z) hd
    have t4 := congrArg (fun z => z*n) em
    have t5 := congrArg (fun z => 2*k*z) em
    linarith only [bound, t1, t2, t3, t4, t5]
  have ad : a ≤ d := by
    by_contra! h
    have : (d+1)*(d+1) ≤ a*(n-2*k) := Nat.mul_le_mul h (by omega)
    rw [← hd] at cap this
    nlinarith
  refine ⟨a, 2*k*d/a, d, 2*k*d%a, 2*k+2*k*d/a, em, ?_,
    ⟨by omega, ha, hd, ad, ?_, Nat.div_add_mod _ _, Nat.mod_lt _ ha, rfl⟩⟩
  · have := (Nat.le_div_iff_mul_le ha).2 (show (n-2*k)*a ≤ 2*k*d by
      rwa [Nat.mul_comm])
    omega
  · exact (Nat.le_div_iff_mul_le ha).2 (Nat.mul_le_mul_left _ ad)

variable {k a b d s N : ℕ}

theorem Params.size (H : Params k a b d s N) : 4*k ≤ N := by
  have := H.cols
  have := H.hb
  omega

theorem Params.odd (H : Params k a b d s N) (ho : b%2 = 1) :
    5 ≤ a ∧ 4 ≤ k := by
  have hd := H.hd
  have ha := H.ha
  have ad := H.ad
  have cap := H.cap
  have hs := H.slack
  have even : 2*k*d = 4*(k*(k-1)) := by
    have hk := H.hk
    have ht : d = 2*(k-1) := by omega
    rw [ht]
    ring
  rw [even] at cap
  have ke : k*(k-1)%2 = 0 := by
    rw [Nat.mul_mod]
    have hk := H.hk
    by_cases h : k%2 = 0
    · simp [h]
    · simp [show (k-1)%2 = 0 by omega]
  have h5 : 5 ≤ a := by
    by_contra! h
    rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with h|h|h|h <;> rw [h] at cap hs <;> try omega
    have rem : k*(k-1)%3 = 0 ∨ k*(k-1)%3 = 2 := by
      rw [Nat.mul_mod]
      have hk := H.hk
      rcases (show k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 by omega) with h0|h1|h2
      · simp [h0]
      · simp [show (k-1)%3 = 0 by omega]
      · simp [h2, show (k-1)%3 = 1 by omega]
    omega
  omega

end BT
