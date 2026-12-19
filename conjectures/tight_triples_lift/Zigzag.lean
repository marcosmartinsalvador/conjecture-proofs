import conjectures.tight_triples_lift.Cover

/-!
# The zigzag ring of groups

The groups are `0, …, q-1` (read modulo `q`) and `q` (called infinity). The ring with shift
`s` is the cyclic sequence `∞, x_0 + s, x_1 + s, …, x_{q-1} + s` with
`x_{2i} = i`, `x_{2i+1} = -1-i`: the finite entries alternate from the two ends of
`0, …, q-1`.
-/

namespace TightLift

/-- `x_j`: `j/2` for even `j`, `q - 1 - (j-1)/2` for odd `j`. -/
def zig (q j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else q - 1 - j / 2

/-- The group at position `σ` of the ring with shift `s` (period `q + 1`). -/
def ringSeq (q s σ : ℕ) : Fin (q + 1) :=
  ⟨(if σ % (q + 1) = 0 then q else (zig q (σ % (q + 1) - 1) + s) % q) % (q + 1),
    Nat.mod_lt _ (Nat.succ_pos q)⟩

theorem zig_lt (q j : ℕ) (hj : j < q) : zig q j < q := by
  unfold zig; split_ifs <;> omega

theorem zig_inj (q i j : ℕ) (hi : i < q) (hj : j < q) (h : zig q i = zig q j) : i = j := by
  unfold zig at h; split_ifs at h <;> omega

theorem ringSeq_zero (q s : ℕ) : (ringSeq q s 0).val = q := by
  simp [ringSeq]

theorem ringSeq_succ (q s j : ℕ) (hj : j < q) :
    (ringSeq q s (j + 1)).val = (zig q j + s) % q := by
  have h1 : (j + 1) % (q + 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (zig q j + s) % q < q := Nat.mod_lt _ (by omega)
  simp only [ringSeq, h1, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
  exact Nat.mod_eq_of_lt (by omega)

theorem ringSeq_ham (q s : ℕ) (hq : 1 ≤ q) : IsHam (q + 1) (ringSeq q s) := by
  refine ⟨fun j => ?_, fun i hi j hj h => ?_⟩
  · simp only [ringSeq, Nat.add_mod_right]
  · have key : ∀ i < q + 1, (ringSeq q s i).val = q ↔ i = 0 := by
      intro i hi
      rcases i with _ | i
      · simp [ringSeq_zero]
      · rw [ringSeq_succ q s i (by omega)]
        have := Nat.mod_lt (zig q i + s) (by omega : q > 0)
        omega
    have hv := congrArg Fin.val h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · have := (key (j+1) hj).1 (by rw [← hv, ringSeq_zero]); omega
    · have := (key (i+1) hi).1 (by rw [hv, ringSeq_zero]); omega
    · rw [ringSeq_succ q s i (by omega), ringSeq_succ q s j (by omega)] at hv
      have hzi := zig_lt q i (by omega)
      have hzj := zig_lt q j (by omega)
      have : zig q i = zig q j := by
        have := Nat.ModEq.add_right_cancel' s (hv : (zig q i + s) ≡ (zig q j + s) [MOD q])
        unfold Nat.ModEq at this
        rwa [Nat.mod_eq_of_lt hzi, Nat.mod_eq_of_lt hzj] at this
      have := zig_inj q i j (by omega) (by omega) this
      omega
end TightLift
