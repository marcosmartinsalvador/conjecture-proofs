import conjectures.online_chains.Local
import conjectures.online_chains.Online
import conjectures.online_chains.Checks

/-! The two halves put together. -/

namespace OnlineChains

theorem claim : Claim := by
  refine ⟨17340, 24, fun w => ?_⟩
  obtain ⟨A, hA⟩ := online_of_local (fun n => 17340 * n ^ 21) local_strategy w
  refine ⟨A, fun n P hP => ⟨fun i => lt_of_lt_of_le ((hA n P hP).1 i) ?_, (hA n P hP).2⟩⟩
  calc ∑ i ∈ Finset.Icc 1 w, i * i * (17340 * i ^ 21)
      ≤ ∑ _i ∈ Finset.Icc 1 w, 17340 * w ^ 23 := Finset.sum_le_sum fun i hi => by
        have h := Nat.pow_le_pow_left (Finset.mem_Icc.1 hi).2 23
        calc i * i * (17340 * i ^ 21) = 17340 * i ^ 23 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = 17340 * w ^ 24 := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        simp only [Nat.add_sub_cancel]
        ring

end OnlineChains

theorem result : Claim := OnlineChains.claim
