import conjectures.dudeney_round_table.TwoDone

/-! `r = 2h` with `h = 2t + 3`, `h` not a multiple of 3: the natural order `1, 2, ..., r` works. -/

namespace DudeneyRoundTable.Two03

def order (t : ℕ) : Ord2 (2 * t + 3) where
  u j := j - 1
  v b := b + 1
  u_mem j h1 h2 := by omega
  v_mem b h2 := by omega
  vu j h1 h2 := by omega
  uv b h2 := by omega
  u_one := rfl
  odd := by omega
  h3 := by omega

def good (t : ℕ) (ht : t % 3 ≠ 0) : (order t).Good where
  H b := if b ≤ t + 1 then 2 else 0
  st i := (i + 1) % 3
  u_last := by show 2 * t + 3 - 1 = _; omega
  step b b' h2 h2' hs hv := by
    change b + 1 < b' + 1 at hv
    have h1 : b ≤ t + 1 := by omega
    have h3 : ¬ b' ≤ t + 1 := by omega
    simp [h1, h3]
  H0 := by simp
  Hz := by
    have : (2 * t + 3 - 1) / 2 ≤ t + 1 := by omega
    simp [this]
  st0 := rfl
  st_step i h1 := by
    have e : (2 * t + 3 - 1) / 2 - i ≤ t + 1 := by omega
    have e' : ¬ (2 * t + 3 + 1) / 2 + i ≤ t + 1 := by omega
    right
    simp only [e, e', ite_true, ite_false]
    refine ⟨by decide, by decide, by omega⟩
  st_last := by omega
  sums s h1 h2 := by
    rcases Nat.mod_two_eq_zero_or_one s with p | p
    · exact ⟨(s + (2 * t + 3) + 1) / 2, by omega, by omega, by
        show _ - 1 + (_ + 1 - 1) = s ∨ _ - 1 + (_ + 1 - 1) = _; omega⟩
    · exact ⟨(s + 1) / 2, by omega, by omega, by
        show _ - 1 + (_ + 1 - 1) = s ∨ _ - 1 + (_ + 1 - 1) = _; omega⟩

theorem covers (t : ℕ) (ht : t % 3 ≠ 0) : Covers (4 * (2 * t + 3) + 3) := (order t).covers (good t ht)

end DudeneyRoundTable.Two03
