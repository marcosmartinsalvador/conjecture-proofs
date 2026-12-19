import conjectures.tight_triples_lift.Zigzag

/-!
# Walecki's rings

For an odd number `2k + 1` of groups, the `k` rings `ringSeq (2k) b`, `b < k`, together
contain every pair of groups as neighbours.
-/

namespace TightLift

/-- Every group is on every ring. -/
theorem ring_vertex (q b : ℕ) (hq : 1 ≤ q) (P : Fin (q + 1)) : ∃ I, ringSeq q b I = P := by
  have hinj : Function.Injective (fun i : Fin (q + 1) => ringSeq q b i.val) := by
    intro i j h
    exact Fin.ext ((ringSeq_ham q b hq).2 i.val i.isLt j.val j.isLt h)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) P
  exact ⟨i.val, hi⟩

private lemma walecki_mod_small (a q : ℕ) (h : a < 2 * q) :
    a % q = if a < q then a else a - q := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma walecki_posA (k b i I : ℕ) (hi : i < k) (hI : I = 2 * i + 1) :
    (ringSeq (2 * k) b I).val = (i + b) % (2 * k) := by
  subst hI
  rw [ringSeq_succ _ _ _ (by omega)]
  congr 1
  unfold zig; split_ifs <;> omega

private lemma walecki_posB (k b i I : ℕ) (hi : i < k) (hI : I = 2 * i + 2) :
    (ringSeq (2 * k) b I).val = (2 * k - 1 - i + b) % (2 * k) := by
  subst hI
  rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, ringSeq_succ _ _ _ (by omega)]
  congr 1
  unfold zig; split_ifs <;> omega

private lemma walecki_posC (k b i I : ℕ) (hi : i + 1 < k) (hI : I = 2 * i + 3) :
    (ringSeq (2 * k) b I).val = (i + 1 + b) % (2 * k) := by
  subst hI
  rw [show 2 * i + 3 = (2 * i + 2) + 1 by omega, ringSeq_succ _ _ _ (by omega)]
  congr 1
  unfold zig; split_ifs <;> omega

private lemma walecki_edge_nat (k : ℕ) (hk : 1 ≤ k) (x y : ℕ) (hx : x < 2 * k + 1)
    (hy : y < 2 * k + 1) (hxy : x ≠ y) :
    ∃ b < k, ∃ I : ℕ,
      ((ringSeq (2 * k) b I).val = x ∧ (ringSeq (2 * k) b (I + 1)).val = y) ∨
      ((ringSeq (2 * k) b I).val = y ∧ (ringSeq (2 * k) b (I + 1)).val = x) := by
  wlog hlt : x < y generalizing x y
  · obtain ⟨b, hb, I, h⟩ := this y x hy hx (Ne.symm hxy) (by omega)
    exact ⟨b, hb, I, h.symm⟩
  have hq : 1 ≤ 2 * k := by omega
  have hper : ∀ b, ringSeq (2 * k) b (2 * k + 1) = ringSeq (2 * k) b 0 := by
    intro b
    have := (ringSeq_ham (2 * k) b hq).1 0
    rwa [Nat.zero_add] at this
  by_cases hyinf : y = 2 * k
  · subst hyinf
    by_cases hxk : x < k
    · refine ⟨x, hxk, 0, Or.inr ⟨ringSeq_zero _ _, ?_⟩⟩
      rw [walecki_posA k x 0 1 (by omega) rfl, walecki_mod_small _ _ (by omega)]
      split_ifs <;> omega
    · refine ⟨x - k, by omega, 2 * k, Or.inl ⟨?_, ?_⟩⟩
      · rw [walecki_posB k (x - k) (k - 1) (2 * k) (by omega) (by omega),
          walecki_mod_small _ _ (by omega)]
        split_ifs <;> omega
      · rw [hper, ringSeq_zero]
  · have hy' : y < 2 * k := by omega
    have hdm := Nat.div_add_mod ((x + y + 1) / 2) k
    set t := (x + y + 1) / 2 with ht
    set b := t % k with hbdef
    set c := t / k with hcdef
    have hb : b < k := Nat.mod_lt _ (by omega)
    have hc : c ≤ 1 := by
      by_contra hc
      have : k * 2 ≤ k * c := Nat.mul_le_mul_left k (by omega)
      omega
    have hrel : t = b + c * k := by rw [Nat.mul_comm]; omega
    clear_value t b c
    have hc' : c * k = 0 ∨ c * k = k := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> subst h <;> simp
    refine ⟨b, hb, ?_⟩
    rcases Nat.even_or_odd (x + y) with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- even sum: pairs at positions 2i+2, 2i+3
      by_cases h1 : b < x ∧ x < b + k
      · refine ⟨2 * (x - b - 1) + 2, Or.inr ⟨?_, ?_⟩⟩
        · rw [walecki_posB k b (x - b - 1) _ (by omega) rfl, walecki_mod_small _ _ (by omega)]
          split_ifs <;> omega
        · rw [walecki_posC k b (x - b - 1) _ (by omega) (by omega),
            walecki_mod_small _ _ (by omega)]
          split_ifs <;> omega
      · by_cases h2 : x < b
        · refine ⟨2 * (b - 1 - x) + 2, Or.inl ⟨?_, ?_⟩⟩
          · rw [walecki_posB k b (b - 1 - x) _ (by omega) rfl, walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
          · rw [walecki_posC k b (b - 1 - x) _ (by omega) (by omega),
              walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
        · refine ⟨2 * (b + 2 * k - 1 - x) + 2, Or.inl ⟨?_, ?_⟩⟩
          · rw [walecki_posB k b (b + 2 * k - 1 - x) _ (by omega) rfl,
              walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
          · rw [walecki_posC k b (b + 2 * k - 1 - x) _ (by omega) (by omega),
              walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
    · -- odd sum: pairs at positions 2i+1, 2i+2
      by_cases h1 : b ≤ x ∧ x < b + k
      · refine ⟨2 * (x - b) + 1, Or.inl ⟨?_, ?_⟩⟩
        · rw [walecki_posA k b (x - b) _ (by omega) rfl, walecki_mod_small _ _ (by omega)]
          split_ifs <;> omega
        · rw [walecki_posB k b (x - b) _ (by omega) (by omega),
            walecki_mod_small _ _ (by omega)]
          split_ifs <;> omega
      · by_cases h2 : x < b
        · refine ⟨2 * (b - 1 - x) + 1, Or.inr ⟨?_, ?_⟩⟩
          · rw [walecki_posA k b (b - 1 - x) _ (by omega) rfl, walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
          · rw [walecki_posB k b (b - 1 - x) _ (by omega) (by omega),
              walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
        · refine ⟨2 * (b + 2 * k - 1 - x) + 1, Or.inr ⟨?_, ?_⟩⟩
          · rw [walecki_posA k b (b + 2 * k - 1 - x) _ (by omega) rfl,
              walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega
          · rw [walecki_posB k b (b + 2 * k - 1 - x) _ (by omega) (by omega),
              walecki_mod_small _ _ (by omega)]
            split_ifs <;> omega

/-- Any two different groups are neighbours on one of the rings `b < k`. -/
theorem ring_edge (k : ℕ) (hk : 1 ≤ k) (P S : Fin (2 * k + 1)) (hPS : P ≠ S) :
    ∃ b < k, ∃ I : ℕ,
      (ringSeq (2 * k) b I = P ∧ ringSeq (2 * k) b (I + 1) = S) ∨
      (ringSeq (2 * k) b I = S ∧ ringSeq (2 * k) b (I + 1) = P) := by
  obtain ⟨b, hb, I, h⟩ := walecki_edge_nat k hk P.val S.val P.isLt S.isLt
    (fun h => hPS (Fin.ext h))
  refine ⟨b, hb, I, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

end TightLift
