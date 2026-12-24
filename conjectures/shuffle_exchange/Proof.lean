import conjectures.shuffle_exchange.TwoWay
import conjectures.shuffle_exchange.BigSwitches

/-! Both parts of the claim, from the two explicit permutations. -/

theorem result : Claim := by
  refine ⟨fun n hn h => ?_, fun k n hk hn h => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := ShuffleExchange.stages_univ _ _ _ h
    exact ShuffleExchange.order_not_routable m (this ▸ Set.mem_univ _)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := ShuffleExchange.stages_univ _ _ _ h
    exact ShuffleExchange.orderK_not_routable j m (this ▸ Set.mem_univ _)
