import conjectures.tripartite_odd.BlockData

/-!
# The second finite lemma (PROOF.md, section 8), from the checked tables
-/

namespace TripartiteOdd

/-- The shared sign array. -/
def sig0 : Ty → Ty → Bool := sgOf sgn0

/-- The shared squares. -/
def Sq0 : Fin 3 → Fin 4 → ℕ → Ty := sqOf sq0

private theorem bk_find (p q u : ℕ) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hs : p + q + u = 9 ∨ p + q + u = 11) :
    ∃ B : BlockRec, blockOK B = true ∧ B.p = p ∧ B.q = q ∧ B.u = u ∧
      ((q = 1 ∨ u = 1) → B.sgn = sgn0 ∧ B.sq = sq0) := by
  have hp10 : p < 10 := by omega
  have hq10 : q < 10 := by omega
  have hu10 : u < 10 := by omega
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 findBlock_ok p
    (List.mem_range.2 hp10)) q (List.mem_range.2 hq10)) u (List.mem_range.2 hu10)
  have hc : (decide (0 < p) && decide (0 < q) && decide (0 < u) &&
      (p + q + u == 9 || p + q + u == 11)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hp, hq⟩, hu⟩, hs⟩
  rw [hc, Bool.not_true, Bool.false_or] at h
  cases hf : findBlock p q u with
  | none => rw [hf] at h; exact absurd h Bool.false_ne_true
  | some B =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmem : B ∈ allBlocks := List.mem_of_find?_eq_some hf
    refine ⟨B, allBlocks_ok B hmem, h1, h2, h3, ?_⟩
    intro h14
    rcases h4 with h4 | h4
    · exfalso
      rcases h14 with h14 | h14
      · exact absurd h14 (by simpa using h4.1)
      · exact absurd h14 (by simpa using h4.2)
    · exact h4

theorem sq0_ok : SqOK sig0 Sq0 := by
  obtain ⟨B, hB, -, -, -, h⟩ := bk_find 1 1 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨h1, h2⟩ := h (Or.inl rfl)
  have := (blockOK_sound B hB).1
  rw [h1, h2] at this
  exact this

/-- Every positive profile of sum 9 or 11 with `q = 1` or `u = 1` has a table on the shared
sign array and squares; no type is visited more than once (sum 9) or twice (sum 11). -/
theorem blocks_shared (p q u : ℕ) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hs : p + q + u = 9 ∨ p + q + u = 11) (h1 : q = 1 ∨ u = 1) :
    ∃ (W : Fin 16 → ℕ → Ty) (mk : Fin 16 → Fin 3 → Fin 4),
      Fam sig0 Sq0 (p + q + u) (if p + q + u = 9 then 1 else 2) ![p, q, u] W mk := by
  obtain ⟨B, hB, rfl, rfl, rfl, h⟩ := bk_find p q u hp hq hu hs
  obtain ⟨h1, h2⟩ := h h1
  have := (blockOK_sound B hB).2
  rw [h1, h2] at this
  exact ⟨wOf B, mkOf B, this⟩

/-- Every positive profile of sum 9 or 11 has a table, on some sign array and squares. -/
theorem blocks_any (p q u : ℕ) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hs : p + q + u = 9 ∨ p + q + u = 11) :
    ∃ (σ : Ty → Ty → Bool) (S : Fin 3 → Fin 4 → ℕ → Ty) (W : Fin 16 → ℕ → Ty)
      (mk : Fin 16 → Fin 3 → Fin 4),
      SqOK σ S ∧ Fam σ S (p + q + u) (if p + q + u = 9 then 1 else 2) ![p, q, u] W mk := by
  obtain ⟨B, hB, rfl, rfl, rfl, -⟩ := bk_find p q u hp hq hu hs
  exact ⟨sgOf B.sgn, sqOf B.sq, wOf B, mkOf B, blockOK_sound B hB⟩

end TripartiteOdd
