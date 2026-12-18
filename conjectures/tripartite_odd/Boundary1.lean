import conjectures.tripartite_odd.Cover

/-!
# One end of the boundary: the sizes `r, (2k-1) r, (2k-1) r` (PROOF.md, section 9)
-/

namespace TripartiteOdd

/-- The cycles of the construction. -/
def bl_w (k d r : ℕ) (x : ZMod d × ZMod r × ZMod r) (p : ℕ) :
    ZMod r ⊕ (ZMod d × ZMod r) ⊕ (ZMod d × ZMod r) :=
  if p % (2 * k + 1) = 0 then Sum.inl x.2.1
  else if p % (2 * k + 1) % 2 = 1 then
    Sum.inr (Sum.inl (x.1 + (((p % (2 * k + 1) - 1) / 2 : ℕ) : ZMod d), x.2.2))
  else Sum.inr (Sum.inr (x.1 - (((p % (2 * k + 1) - 2) / 2 : ℕ) : ZMod d), x.2.1 + x.2.2))

lemma bl_w_zero (k d r : ℕ) (x : ZMod d × ZMod r × ZMod r) (p : ℕ)
    (h : p % (2 * k + 1) = 0) : bl_w k d r x p = Sum.inl x.2.1 := by
  simp [bl_w, h]

lemma bl_w_odd (k d r : ℕ) (x : ZMod d × ZMod r × ZMod r) (p j : ℕ)
    (h : p % (2 * k + 1) = 2 * j + 1) :
    bl_w k d r x p = Sum.inr (Sum.inl (x.1 + (j : ZMod d), x.2.2)) := by
  unfold bl_w
  rw [h, if_neg (by omega), if_pos (by omega), show (2 * j + 1 - 1) / 2 = j by omega]

lemma bl_w_even (k d r : ℕ) (x : ZMod d × ZMod r × ZMod r) (p j : ℕ)
    (h : p % (2 * k + 1) = 2 * j + 2) :
    bl_w k d r x p = Sum.inr (Sum.inr (x.1 - (j : ZMod d), x.2.1 + x.2.2)) := by
  unfold bl_w
  rw [h, if_neg (by omega), if_neg (by omega), show (2 * j + 2 - 2) / 2 = j by omega]

lemma bl_prt (k d r : ℕ) (x : ZMod d × ZMod r × ZMod r) (p : ℕ) :
    prt (bl_w k d r x p) =
      if p % (2 * k + 1) = 0 then 0 else if p % (2 * k + 1) % 2 = 1 then 1 else 2 := by
  unfold bl_w
  split_ifs <;> rfl

lemma bl_succ_mod (p L : ℕ) (hL : 1 < L) :
    (p + 1) % L = if p % L + 1 = L then 0 else p % L + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hL]
  have := Nat.mod_lt p (by omega : 0 < L)
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma bl_cast_inj (d a b : ℕ) (ha : a < d) (hb : b < d) (h : (a : ZMod d) = (b : ZMod d)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem boundary_large (k r : ℕ) (hk : 4 ≤ k) (hr : 0 < r) :
    HasCycleDecomposition (2 * k + 1) r ((2 * k - 1) * r) ((2 * k - 1) * r) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * k - 1 = d := ⟨_, rfl⟩
  rw [hd]
  have : NeZero r := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have hL : 1 < 2 * k + 1 := by omega
  have key := decomp_of_cover (ι := ZMod d × ZMod r × ZMod r) (2 * k + 1) (bl_w k d r)
    (by
      intro x p
      unfold bl_w
      rw [Nat.add_mod_right])
    (by
      intro x i j hi hj hij
      unfold bl_w at hij
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
      split_ifs at hij <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hij
      all_goals first
        | omega
        | (have := bl_cast_inj d _ _ (by omega) (by omega) (add_left_cancel hij.1); omega)
        | (have := bl_cast_inj d _ _ (by omega) (by omega) (sub_right_inj.mp hij.1); omega))
    (by
      intro x p
      rw [bl_prt, bl_prt, bl_succ_mod p _ hL]
      have := Nat.mod_lt p (by omega : 0 < 2 * k + 1)
      split_ifs <;> simp_all <;> omega)
    (by
      simp only [Fintype.card_prod, ZMod.card]
      have : 2 * k + 1 = d + 2 := by omega
      rw [this]; ring)
    (by
      have hAB : ∀ (a : ZMod r) (y : ZMod d × ZMod r), ∃ c p,
          bl_w k d r c p = Sum.inl a ∧ bl_w k d r c (p + 1) = Sum.inr (Sum.inl y) := by
        intro a y
        refine ⟨(y.1, a, y.2), 0, bl_w_zero _ _ _ _ _ (by simp), ?_⟩
        rw [bl_w_odd k d r _ 1 0 (by rw [Nat.mod_eq_of_lt hL])]
        simp
      have hAC : ∀ (a : ZMod r) (y : ZMod d × ZMod r), ∃ c p,
          bl_w k d r c p = Sum.inr (Sum.inr y) ∧ bl_w k d r c (p + 1) = Sum.inl a := by
        intro a y
        refine ⟨(y.1 + ((k - 1 : ℕ) : ZMod d), a, y.2 - a), 2 * k, ?_,
          bl_w_zero _ _ _ _ _ (by simp)⟩
        rw [bl_w_even k d r _ (2 * k) (k - 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        simp
      have hBC : ∀ (y z : ZMod d × ZMod r), ∃ c p,
          (bl_w k d r c p = Sum.inr (Sum.inl y) ∧ bl_w k d r c (p + 1) = Sum.inr (Sum.inr z)) ∨
          (bl_w k d r c p = Sum.inr (Sum.inr z) ∧ bl_w k d r c (p + 1) = Sum.inr (Sum.inl y)) := by
        intro y z
        have he : (((y.1 - z.1).val : ℕ) : ZMod d) = y.1 - z.1 := ZMod.natCast_zmod_val _
        have hlt : (y.1 - z.1).val < d := ZMod.val_lt _
        obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (y.1 - z.1).val
        · refine ⟨(y.1 - (j : ZMod d), z.2 - y.2, y.2), 2 * j + 1, Or.inl ⟨?_, ?_⟩⟩
          · rw [bl_w_odd k d r _ _ j (Nat.mod_eq_of_lt (by omega))]
            simp
          · rw [bl_w_even k d r _ _ j (Nat.mod_eq_of_lt (by omega))]
            rw [hj] at he
            push_cast at he
            simp only [sub_add_cancel, Sum.inr.injEq]
            ext
            · simp only; linear_combination -he
            · rfl
        · refine ⟨(y.1 - ((j + 1 : ℕ) : ZMod d), z.2 - y.2, y.2), 2 * j + 2, Or.inr ⟨?_, ?_⟩⟩
          · rw [bl_w_even k d r _ _ j (Nat.mod_eq_of_lt (by omega))]
            rw [hj] at he
            push_cast at he ⊢
            simp only [sub_add_cancel, Sum.inr.injEq]
            ext
            · simp only; linear_combination -he
            · rfl
          · rw [bl_w_odd k d r _ (2 * j + 2 + 1) (j + 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
            simp
      intro u v huv
      rcases u with a | y | y <;> rcases v with a' | z | z <;> simp [prt] at huv
      · obtain ⟨c, p, h⟩ := hAB a z; exact ⟨c, p, Or.inl h⟩
      · obtain ⟨c, p, h⟩ := hAC a z; exact ⟨c, p, Or.inr h⟩
      · obtain ⟨c, p, h⟩ := hAB a' y; exact ⟨c, p, Or.inr h⟩
      · exact hBC y z
      · obtain ⟨c, p, h⟩ := hAC a' y; exact ⟨c, p, Or.inl h⟩
      · obtain ⟨c, p, h⟩ := hBC z y; exact ⟨c, p, h.symm⟩)
  simpa [Fintype.card_prod, ZMod.card] using key

end TripartiteOdd
