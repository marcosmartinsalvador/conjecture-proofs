import conjectures.infinite_chess_undecidable.FastBits

namespace InfiniteChess
namespace Rays

/-! ### Looking along a ray -/

theorem sees_eq (L : Lines) (st : St) (D : Dir) (i : ℕ) :
    seen L st true D i = sees L st.w st.a st.b (4 * walk st.w D 32 i) D := by
  unfold seen sees
  simp only [fc, nb_eq, lnF_eq, beq_eq, bi_eq]
  generalize cell st.w (walk st.w D 32 i) = c
  generalize lineOf L (walk st.w D 32 i) D = n
  by_cases h1 : c = 13
  · simp [h1]
  · by_cases h2 : c = 8
    · by_cases h3 : n = 0
      · simp [h2, h3]
      · by_cases h4 : n = st.a <;> simp [h2, h3, h4]
    · simp [h1, h2]

/-- Where a queen can be seen, there is a bit. -/
theorem sees_bit {L : Lines} {st : St} (hw : Full st.w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i)
    (h : seen L st true D i = true) : ∃ j, (ray (occ st.w) (4 * i) D).testBit (4 * j) = true ∧ (high8 st.w).testBit (4 * j) = true ∧
      sees L st.w st.a st.b (4 * j) D = true := by
  obtain ⟨m, h1, h2, -⟩ := walk_way hw hD hi
  refine ⟨_, (ray_iff hD hi.lt).2 ⟨m, h1⟩, ?_, by rw [← sees_eq]; exact h⟩
  rw [t_high8, decide_eq_true_eq]
  refine ⟨h2, ?_⟩
  unfold seen at h
  rw [decide_eq_true_eq] at h
  rcases h with h | h <;> omega

theorem look1_of {L : Lines} {st : St} (hw : Full st.w) {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i)
    (h : seen L st true D i = true) : look1 L st.w (occ st.w) (high8 st.w) st.a st.b (4 * i) D = true := by
  obtain ⟨j, h1, h2, h3⟩ := sees_bit hw hD hi h
  unfold look1
  simp only [fc]
  have h4 : (Nat.land (ray (occ st.w) (4 * i) D) (high8 st.w)).testBit (4 * j) = true := by rw [t_and, h1, h2]; rfl
  have h5 : Nat.land (ray (occ st.w) (4 * i) D) (high8 st.w) ≠ 0 := by intro h5; rw [h5] at h4; simp at h4
  rw [bi_eq, bi_eq, beq_eq, decide_eq_false h5]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h6
  · rw [pow_bit h6 h4]; exact h3
  · rfl

/-! ### Jumps -/

theorem HB_spec (q : ℕ) : HB.testBit (4 * q) = decide (q ∈ [130, 0, 128, 2, 99, 31, 95, 35]) := by
  by_cases h : q < 300
  · have h1 : allB (fun q => Bool.not (Bool.xor (bt HB (Nat.mul 4 q)) (decide (q ∈ [130, 0, 128, 2, 99, 31, 95, 35])))) 300 = true := by
      decide +kernel
    have h2 := allB_spec h1 q h
    rw [bt_eq] at h2
    simpa using h2
  · have h1 : HB < 2 ^ 1024 := by decide +kernel
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    symm; apply decide_eq_false
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem hop_iff {i t : ℕ} (hi : Inner 2 i) :
    (Nat.shiftRight (Nat.shiftLeft HB (4 * i)) 260).testBit (4 * t) = true ↔ ∃ D ∈ hops, stp D i = t := by
  unfold Inner at hi
  rw [t_shr, t_shl, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [show 260 + 4 * t - 4 * i = 4 * (65 + t - i) by omega, HB_spec, decide_eq_true_eq] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact ⟨(65, 0), by decide, by simp only [stp]; omega⟩
    · exact ⟨(0, 65), by decide, by simp only [stp]; omega⟩
    · exact ⟨(63, 0), by decide, by simp only [stp]; omega⟩
    · exact ⟨(0, 63), by decide, by simp only [stp]; omega⟩
    · exact ⟨(34, 0), by decide, by simp only [stp]; omega⟩
    · exact ⟨(0, 34), by decide, by simp only [stp]; omega⟩
    · exact ⟨(30, 0), by decide, by simp only [stp]; omega⟩
    · exact ⟨(0, 30), by decide, by simp only [stp]; omega⟩
  · rintro ⟨D, hD, rfl⟩
    simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hD
    have key : ∀ c, c ∈ [130, 0, 128, 2, 99, 31, 95, 35] → ∀ t, t + 65 = i + c →
        4 * i ≤ 260 + 4 * t ∧ HB.testBit (260 + 4 * t - 4 * i) = true := by
      intro c hc t ht
      refine ⟨by omega, ?_⟩
      rw [show 260 + 4 * t - 4 * i = 4 * c by omega, HB_spec]; exact decide_eq_true hc
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key 130 (by decide) _ (by simp only [stp]; omega)
    · exact key 0 (by decide) _ (by simp only [stp]; omega)
    · exact key 128 (by decide) _ (by simp only [stp]; omega)
    · exact key 2 (by decide) _ (by simp only [stp]; omega)
    · exact key 99 (by decide) _ (by simp only [stp]; omega)
    · exact key 31 (by decide) _ (by simp only [stp]; omega)
    · exact key 95 (by decide) _ (by simp only [stp]; omega)
    · exact key 35 (by decide) _ (by simp only [stp]; omega)

theorem KB_spec (q : ℕ) : KB.testBit (4 * q) = decide (q ∈ [34, 32, 65, 1, 66, 0, 64, 2]) := by
  by_cases h : q < 300
  · have h1 : allB (fun q => Bool.not (Bool.xor (bt KB (Nat.mul 4 q)) (decide (q ∈ [34, 32, 65, 1, 66, 0, 64, 2])))) 300 = true := by
      decide +kernel
    have h2 := allB_spec h1 q h
    rw [bt_eq] at h2
    simpa using h2
  · have h1 : KB < 2 ^ 1024 := by decide +kernel
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    symm; apply decide_eq_false
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem king_of {i t : ℕ} (hi : Inner 2 i)
    (h : (Nat.shiftRight (Nat.shiftLeft KB (4 * i)) 132).testBit (4 * t) = true) : ∃ D ∈ dirs, stp D i = t := by
  unfold Inner at hi
  rw [t_shr, t_shl, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [show 132 + 4 * t - 4 * i = 4 * (33 + t - i) by omega, KB_spec, decide_eq_true_eq] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
  · exact ⟨(1, 0), by decide, by simp only [stp]; omega⟩
  · exact ⟨(0, 1), by decide, by simp only [stp]; omega⟩
  · exact ⟨(32, 0), by decide, by simp only [stp]; omega⟩
  · exact ⟨(0, 32), by decide, by simp only [stp]; omega⟩
  · exact ⟨(33, 0), by decide, by simp only [stp]; omega⟩
  · exact ⟨(0, 33), by decide, by simp only [stp]; omega⟩
  · exact ⟨(31, 0), by decide, by simp only [stp]; omega⟩
  · exact ⟨(0, 31), by decide, by simp only [stp]; omega⟩

theorem two_hop {i : ℕ} (hi : Inner 5 i) {D E : Dir} (hD : D ∈ hops) (hE : E ∈ hops) :
    (Nat.shiftRight (Nat.shiftLeft TB (4 * i)) 520).testBit (4 * stp E (stp D i)) = true := by
  unfold Inner at hi
  have h1 : ∀ D ∈ hops, ∀ E ∈ hops, bt TB (4 * (130 + D.1 + E.1 - D.2 - E.2)) = true := by decide +kernel
  have h2 := h1 D hD E hE
  rw [bt_eq] at h2
  rw [t_shr, t_shl, Bool.and_eq_true, decide_eq_true_eq]
  have h3 : ∀ D ∈ hops, D.1 ≤ 65 ∧ D.2 ≤ 65 := by decide
  have h4 := h3 D hD
  have h5 := h3 E hE
  unfold stp
  refine ⟨by omega, ?_⟩
  rw [show 520 + 4 * (i + D.1 - D.2 + E.1 - E.2) - 4 * i = 4 * (130 + D.1 + E.1 - D.2 - E.2) by omega]
  exact h2

/-! ### Writing -/

theorem putF_eq (w t c : ℕ) : putF w (4 * t) c = put w t c := by unfold putF put; rw [nb_eq]; rfl

theorem liftF_eq (w a : ℕ) : liftF w a = lift w a := by
  unfold liftF lift
  rw [bi_eq, ble_eq]
  simp only [decide_eq_true_eq, fc]
  split_ifs
  · rw [show Nat.mul 4 (Nat.sub a 100) = 4 * (a - 100) from rfl, nb_eq]
    unfold put; rw [Nat.xor_zero]; rfl
  · rfl

/-- Pawn moves happen only when a white pawn stands two rows below the king. -/
theorem pawnF_mem {w k a b u : ℕ} (hk : Inner 5 k) (r : List St) :
    r ⊆ pawnF w k a b u (4 * k) r ∧ pawnM ⟨w, k, a, b, u⟩ ⊆ pawnF w k a b u (4 * k) r := by
  unfold pawnF
  rw [bi_eq, beq_eq]
  split_ifs with h
  · refine ⟨List.Subset.refl _, fun x hx => ?_⟩
    exfalso
    rw [decide_eq_true_eq] at h
    simp only [fc] at h
    have h1 : ∀ z, z ≤ 4 → cell w (k - 66 + z) ≠ 9 := by
      intro z hz h9
      have h0 : (Nat.land (Nat.land (Nat.shiftRight w (Nat.sub (4 * k) 264)) (Nat.shiftRight (Nat.shiftRight w (Nat.sub (4 * k) 264)) 3)) 69905).testBit (4 * z) = false := by
        rw [h]; simp
      have h3 : ∀ z ≤ 4, Nat.testBit 69905 (4 * z) = true := by decide
      unfold Inner at hk
      rw [t_and, t_and, t_shr, t_shr, t_shr, h3 z hz, show Nat.sub (4 * k) 264 + 4 * z = 4 * (k - 66 + z) by change 4 * k - 264 + 4 * z = _; omega,
        show Nat.sub (4 * k) 264 + (3 + 4 * z) = 3 + 4 * (k - 66 + z) by change 4 * k - 264 + (3 + 4 * z) = _; omega, t_cell0,
        t_cell' _ _ (by norm_num : 3 < 4), h9] at h0
      exact absurd h0 (by decide)
    unfold Inner at hk
    unfold pawnM at hx
    simp only [low, List.flatMap_cons, List.flatMap_nil, List.append_nil, stp] at hx
    have a1 := h1 0 (by omega)
    have a2 := h1 1 (by omega)
    have a3 := h1 2 (by omega)
    have a4 := h1 3 (by omega)
    have a5 := h1 4 (by omega)
    simp only [show k + 0 - 33 + 0 - 32 = k - 66 + 1 by omega, show k + 0 - 31 + 0 - 32 = k - 66 + 3 by omega,
      show k + 0 - 33 + 0 - 33 = k - 66 + 0 by omega, show k + 0 - 33 + 0 - 31 = k - 66 + 2 by omega,
      show k + 0 - 31 + 0 - 33 = k - 66 + 2 by omega, show k + 0 - 31 + 0 - 31 = k - 66 + 4 by omega, a1, a2, a3, a4, a5, if_false, ite_self,
      List.append_nil, List.not_mem_nil] at hx
  · exact ⟨List.subset_append_right _ _, List.subset_append_left _ _⟩

end Rays
end InfiniteChess
