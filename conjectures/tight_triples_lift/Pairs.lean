import conjectures.tight_triples_lift.Zigzag

/-!
# Doubling: the triples with a full pair and one more vertex

Each group has two vertices `(g, 0)`, `(g, 1)`. For each shift `s < q` take the ring
`ringSeq q s` and replace each group by its two vertices: infinity in the order `0, 1`, the
finite group in slot `j` in the order `b_j, 1 - b_j`, where `b_j = 0` for even `q` and
`b_j = j mod 2` for odd `q`.
-/

namespace TightLift

/-- The doubled ring with shift `s`: position `p` is in slot `p / 2`, half `p % 2`. -/
def pairOrder (q s p : ℕ) : Fin (q + 1) × ZMod 2 :=
  (ringSeq q s (p / 2),
    if (p / 2) % (q + 1) = 0 then ((p % 2 : ℕ) : ZMod 2)
    else (((if q % 2 = 1 then ((p / 2) % (q + 1) - 1) % 2 else 0) + p % 2 : ℕ) : ZMod 2))

private theorem pairs_po_fin (q s j e p : ℕ) (G : Fin (q + 1)) (a : ZMod 2) (hj : j < q)
    (he : e < 2) (hp : p = 2 * (j + 1) + e) (hG : (zig q j + s) % q = G.val)
    (ha : (((if q % 2 = 1 then j % 2 else 0) + e : ℕ) : ZMod 2) = a) :
    pairOrder q s p = (G, a) := by
  have h1 : p / 2 = j + 1 := by omega
  have h2 : p % 2 = e := by omega
  have h3 : (j + 1) % (q + 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
  unfold pairOrder
  rw [h1, h2, h3, if_neg (by omega), Nat.add_sub_cancel]
  exact Prod.ext (Fin.ext (by rw [ringSeq_succ q s j hj]; exact hG)) ha

private theorem pairs_po_inf (q s k e p : ℕ) (a : ZMod 2) (hk : k = 0 ∨ k = q + 1)
    (he : e < 2) (hp : p = 2 * k + e) (ha : ((e : ℕ) : ZMod 2) = a) :
    pairOrder q s p = (Fin.last q, a) := by
  have h1 : p / 2 = k := by omega
  have h2 : p % 2 = e := by omega
  have h3 : k % (q + 1) = 0 := by
    rcases hk with rfl | rfl
    · simp
    · simp
  unfold pairOrder
  rw [h1, h2, h3, if_pos rfl]
  refine Prod.ext (Fin.ext ?_) ha
  simp [ringSeq, h3]

private theorem pairs_mod (q x : ℕ) (_hq : 0 < q) (hx : x < 2 * q) :
    (x % q = x ∧ x < q) ∨ x % q + q = x := by
  by_cases h : x < q
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pairs_modv (q x y : ℕ) (hy : y < q) (hx : x = y ∨ x = y + q ∨ x = y + 2 * q) :
    x % q = y := by
  rcases hx with rfl | rfl | rfl
  · exact Nat.mod_eq_of_lt hy
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

private theorem pairs_zig_step (q j : ℕ) (hj : j + 1 < q) :
    (j % 2 = 0 → zig q (j + 1) + (j + 1) = zig q j + q) ∧
    (j % 2 = 1 → zig q (j + 1) + q = zig q j + (j + 1)) := by
  unfold zig
  constructor <;> intro h <;> split_ifs <;> omega

private theorem pairs_cast (n : ℕ) : (n % 2 = 0 → ((n : ℕ) : ZMod 2) = 0) ∧
    (n % 2 = 1 → ((n : ℕ) : ZMod 2) = 1) := by
  constructor <;> intro h <;> rw [← ZMod.natCast_mod, h] <;> simp


private theorem pairs_z2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem pairOrder_ham (q s : ℕ) (hq : 1 ≤ q) : IsHam (2 * (q + 1)) (pairOrder q s) := by
  refine ⟨fun p => ?_, fun i hi j hj hij => ?_⟩
  · unfold pairOrder
    have h1 : (p + 2 * (q + 1)) / 2 = p / 2 + (q + 1) := by omega
    have h2 : (p + 2 * (q + 1)) % 2 = p % 2 := by omega
    rw [h1, h2, Nat.add_mod_right, (ringSeq_ham q s hq).1]
  · unfold pairOrder at hij
    have hs : i / 2 = j / 2 :=
      (ringSeq_ham q s hq).2 _ (by omega) _ (by omega) (Prod.ext_iff.1 hij).1
    have h2 := (Prod.ext_iff.1 hij).2
    simp only [hs] at h2
    have he : ((i % 2 : ℕ) : ZMod 2) = ((j % 2 : ℕ) : ZMod 2) := by
      split_ifs at h2 <;>
        first | exact h2 | simpa using h2
    rw [ZMod.natCast_eq_natCast_iff'] at he
    omega

private theorem pairs_typeA (q j : ℕ) (P S : Fin (q + 1)) (β : ZMod 2) (hq : 0 < q)
    (hj : j + 1 < q) (hP : P.val < q) (hS : S.val < q)
    (hrel : zig q (j + 1) + P.val = S.val + zig q j ∨ zig q (j + 1) + P.val + q = S.val + zig q j ∨
      zig q (j + 1) + P.val = S.val + zig q j + q)
    (hβ : (((if q % 2 = 1 then (j + 1) % 2 else 0) + 0 : ℕ) : ZMod 2) = β) :
    ∃ s < q, ∃ p, win (pairOrder q s) p = {(P, 0), (P, 1), (S, β)} := by
  have z0 := zig_lt q j (by omega)
  have z1 := zig_lt q (j + 1) hj
  have hs := pairs_mod q (P.val + q - zig q j) hq (by omega)
  refine ⟨(P.val + q - zig q j) % q, Nat.mod_lt _ hq, 2 * (j + 1), ?_⟩
  set a : ZMod 2 := (((if q % 2 = 1 then j % 2 else 0) : ℕ) : ZMod 2) with ha
  unfold win
  rw [pairs_po_fin q _ j 0 (2 * (j + 1)) P a (by omega) (by norm_num) (by omega)
      (pairs_modv _ _ _ hP (by omega)) (by simp [ha]),
    pairs_po_fin q _ j 1 (2 * (j + 1) + 1) P (a + 1) (by omega) (by norm_num) (by omega)
      (pairs_modv _ _ _ hP (by omega)) (by push_cast [ha]; rfl),
    pairs_po_fin q _ (j + 1) 0 (2 * (j + 1) + 2) S β hj (by norm_num) (by omega)
      (pairs_modv _ _ _ hS (by omega)) hβ]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have : a = 0 ∨ a = 1 := pairs_z2 a
  rcases this with h | h <;> rw [h] <;> ext x <;> simp [h11] <;> tauto


private theorem pairs_typeB (q j : ℕ) (P S : Fin (q + 1)) (β : ZMod 2) (hq : 0 < q)
    (hj : j + 1 < q) (hP : P.val < q) (hS : S.val < q)
    (hrel : zig q j + P.val = S.val + zig q (j + 1) ∨ zig q j + P.val + q = S.val + zig q (j + 1) ∨
      zig q j + P.val = S.val + zig q (j + 1) + q)
    (hβ : (((if q % 2 = 1 then j % 2 else 0) + 1 : ℕ) : ZMod 2) = β) :
    ∃ s < q, ∃ p, win (pairOrder q s) p = {(P, 0), (P, 1), (S, β)} := by
  have z0 := zig_lt q j (by omega)
  have z1 := zig_lt q (j + 1) hj
  have hs := pairs_mod q (P.val + q - zig q (j + 1)) hq (by omega)
  refine ⟨(P.val + q - zig q (j + 1)) % q, Nat.mod_lt _ hq, 2 * (j + 1) + 1, ?_⟩
  set a : ZMod 2 := (((if q % 2 = 1 then (j + 1) % 2 else 0) : ℕ) : ZMod 2) with ha
  unfold win
  rw [pairs_po_fin q _ j 1 (2 * (j + 1) + 1) S β (by omega) (by norm_num) (by omega)
      (pairs_modv _ _ _ hS (by omega)) hβ,
    pairs_po_fin q _ (j + 1) 0 (2 * (j + 1) + 1 + 1) P a hj (by norm_num) (by omega)
      (pairs_modv _ _ _ hP (by omega)) (by simp [ha]),
    pairs_po_fin q _ (j + 1) 1 (2 * (j + 1) + 1 + 2) P (a + 1) hj (by norm_num) (by omega)
      (pairs_modv _ _ _ hP (by omega)) (by push_cast [ha]; rfl)]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have : a = 0 ∨ a = 1 := pairs_z2 a
  rcases this with h | h <;> rw [h] <;> ext x <;> simp [h11] <;> tauto

/-- Every triple made of the two vertices of a group `P` and one vertex of another group `S`
is a window of one of the `q` doubled rings. -/
theorem pair_cover (q : ℕ) (hq : 2 ≤ q) (P S : Fin (q + 1)) (hPS : P ≠ S) (β : ZMod 2) :
    ∃ s < q, ∃ p, win (pairOrder q s) p = {(P, 0), (P, 1), (S, β)} := by
  have hq0 : 0 < q := by omega
  have hPv := P.isLt
  have hSv := S.isLt
  have hne : P.val ≠ S.val := fun h => hPS (Fin.ext h)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have zl := zig_lt q (q - 1) (by omega)
  have hlq : ((if q % 2 = 1 then (q - 1) % 2 else 0) : ℕ) = 0 := by split_ifs <;> omega
  by_cases hPq : P.val = q
  · have hPl : P = Fin.last q := Fin.ext hPq
    subst hPl
    have hS : S.val < q := by simp at hne; omega
    rcases pairs_z2 β with rfl | rfl
    · refine ⟨S.val, hS, 0, ?_⟩
      unfold win
      rw [pairs_po_inf q _ 0 0 0 0 (Or.inl rfl) (by norm_num) rfl (by simp),
        pairs_po_inf q _ 0 1 (0 + 1) 1 (Or.inl rfl) (by norm_num) rfl (by simp),
        pairs_po_fin q _ 0 0 (0 + 2) S 0 hq0 (by norm_num) rfl
          (by simp [zig, Nat.mod_eq_of_lt hS]) (by split_ifs <;> simp)]
    · have hs := pairs_mod q (S.val + q - zig q (q - 1)) hq0 (by omega)
      refine ⟨(S.val + q - zig q (q - 1)) % q, Nat.mod_lt _ hq0, 2 * q + 1, ?_⟩
      unfold win
      rw [pairs_po_fin q _ (q - 1) 1 (2 * q + 1) S 1 (by omega) (by norm_num) (by omega)
          (pairs_modv _ _ _ hS (by omega)) (by rw [hlq]; simp),
        pairs_po_inf q _ (q + 1) 0 (2 * q + 1 + 1) 0 (Or.inr rfl) (by norm_num) (by omega)
          (by simp),
        pairs_po_inf q _ (q + 1) 1 (2 * q + 1 + 2) 1 (Or.inr rfl) (by norm_num) (by omega)
          (by simp)]
      ext x; simp; tauto
  have hP : P.val < q := by omega
  by_cases hSq : S.val = q
  · have hSl : S = Fin.last q := Fin.ext hSq
    subst hSl
    rcases pairs_z2 β with rfl | rfl
    · have hs := pairs_mod q (P.val + q - zig q (q - 1)) hq0 (by omega)
      refine ⟨(P.val + q - zig q (q - 1)) % q, Nat.mod_lt _ hq0, 2 * q, ?_⟩
      unfold win
      rw [pairs_po_fin q _ (q - 1) 0 (2 * q) P 0 (by omega) (by norm_num) (by omega)
          (pairs_modv _ _ _ hP (by omega)) (by rw [hlq]; simp),
        pairs_po_fin q _ (q - 1) 1 (2 * q + 1) P 1 (by omega) (by norm_num) (by omega)
          (pairs_modv _ _ _ hP (by omega)) (by rw [hlq]; simp),
        pairs_po_inf q _ (q + 1) 0 (2 * q + 2) 0 (Or.inr rfl) (by norm_num) (by omega)
          (by simp)]
    · refine ⟨P.val, hP, 1, ?_⟩
      unfold win
      rw [pairs_po_inf q _ 0 1 1 1 (Or.inl rfl) (by norm_num) rfl (by simp),
        pairs_po_fin q _ 0 0 (1 + 1) P 0 hq0 (by norm_num) rfl
          (by simp [zig, Nat.mod_eq_of_lt hP]) (by split_ifs <;> simp),
        pairs_po_fin q _ 0 1 (1 + 2) P 1 hq0 (by norm_num) rfl
          (by simp [zig, Nat.mod_eq_of_lt hP]) (by split_ifs <;> simp)]
      ext x; simp; tauto
  have hS : S.val < q := by omega
  have hDf := pairs_mod q (S.val + q - P.val) hq0 (by omega)
  generalize (S.val + q - P.val) % q = D at hDf
  have hD1 : 1 ≤ D := by omega
  have hD2 : D < q := by omega
  rcases pairs_z2 β with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2 <;>
    rcases Nat.mod_two_eq_zero_or_one D with hd | hd
  -- β = 0, q even, D even: type A, j = D - 1
  · exact pairs_typeA q (D - 1) P S 0 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (D - 1) (by omega)).2 (by omega); omega)
      ((pairs_cast _).1 (by split_ifs <;> omega))
  -- β = 0, q even, D odd: type A, j = q - D - 1
  · exact pairs_typeA q (q - D - 1) P S 0 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (q - D - 1) (by omega)).1 (by omega); omega)
      ((pairs_cast _).1 (by split_ifs <;> omega))
  -- β = 0, q odd, D even: type A, j = D - 1
  · exact pairs_typeA q (D - 1) P S 0 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (D - 1) (by omega)).2 (by omega); omega)
      ((pairs_cast _).1 (by split_ifs <;> omega))
  -- β = 0, q odd, D odd: type B, j = q - D - 1
  · exact pairs_typeB q (q - D - 1) P S 0 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (q - D - 1) (by omega)).2 (by omega); omega)
      ((pairs_cast _).1 (by split_ifs <;> omega))
  -- β = 1, q even, D even: type B, j = q - D - 1
  · exact pairs_typeB q (q - D - 1) P S 1 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (q - D - 1) (by omega)).2 (by omega); omega)
      ((pairs_cast _).2 (by split_ifs <;> omega))
  -- β = 1, q even, D odd: type B, j = D - 1
  · exact pairs_typeB q (D - 1) P S 1 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (D - 1) (by omega)).1 (by omega); omega)
      ((pairs_cast _).2 (by split_ifs <;> omega))
  -- β = 1, q odd, D even: type A, j = q - D - 1
  · exact pairs_typeA q (q - D - 1) P S 1 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (q - D - 1) (by omega)).1 (by omega); omega)
      ((pairs_cast _).2 (by split_ifs <;> omega))
  -- β = 1, q odd, D odd: type B, j = D - 1
  · exact pairs_typeB q (D - 1) P S 1 hq0 (by omega) hP hS
      (by have := (pairs_zig_step q (D - 1) (by omega)).1 (by omega); omega)
      ((pairs_cast _).2 (by split_ifs <;> omega))

end TightLift
