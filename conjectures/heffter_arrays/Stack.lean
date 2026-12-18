import conjectures.heffter_arrays.Defs

/-!
# Stacking: `p` blocks of height four under each block of height `h`
-/

namespace Heffter

theorem stk_colSum_append (B B' : Block) (j : ℕ) :
    colSum (B ++ B') j = colSum B j + colSum B' j := by
  simp [colSum, List.sum_append]

theorem stk_isBlock_append {a a' k : ℕ} {B B' : Block} (h : IsBlock a k B)
    (h' : IsBlock a' k B') : IsBlock (a + a') k (B ++ B') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨by simp [h1, h1'], ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h2 r hr
    · exact h2' r hr
  · intro j hj
    rw [stk_colSum_append, h3 j hj, h3' j hj, add_zero]

theorem stk_isBlock_nil (k : ℕ) : IsBlock 0 k ([] : Block) := by
  refine ⟨rfl, by simp, ?_⟩
  intro j _
  simp [colSum]

theorem stk_isBlock_flatten {k : ℕ} (fs : List Block) (hf : ∀ B ∈ fs, IsBlock 4 k B) :
    IsBlock (4 * fs.length) k fs.flatten := by
  induction fs with
  | nil => simpa using stk_isBlock_nil k
  | cons f fs ih =>
    have h1 := hf f (by simp)
    have h2 := ih (fun B hB => hf B (by simp [hB]))
    have := stk_isBlock_append h1 h2
    simp only [List.flatten_cons, List.length_cons]
    convert this using 1
    ring

theorem stk_labelsOf_append (B B' : Block) :
    labelsOf (B ++ B') = labelsOf B + labelsOf B' := by
  simp [labelsOf]

theorem stk_labels_append (l1 l2 : List Block) :
    labels (l1 ++ l2) = labels l1 + labels l2 := by
  simp [labels]

theorem stk_labelsOf_flatten (fs : List Block) : labelsOf fs.flatten = labels fs := by
  induction fs with
  | nil => simp [labelsOf, labels]
  | cons f fs ih =>
    rw [List.flatten_cons, stk_labelsOf_append, ih]
    simp [labels]

/-- From `c` blocks of height `h` and `p c` blocks of height four, make `c` blocks of height
`h + 4p` with the same labels: put `p` of the short blocks under each tall one. -/
theorem stackBlocks (k h p c : ℕ) (M : Multiset ℕ) (hP : Pieces k h c (p * c) M) :
    ∃ Bs : List Block, Bs.length = c ∧ (∀ B ∈ Bs, IsBlock (h + 4 * p) k B) ∧ labels Bs = M := by
  obtain ⟨talls, fours, hlt, hlf, ht, hf, hM⟩ := hP
  induction talls generalizing c M fours with
  | nil =>
    subst hlt
    simp only [List.length_nil, mul_zero, List.length_eq_zero_iff] at hlf
    subst hlf
    exact ⟨[], rfl, by simp, by simpa [labels] using hM⟩
  | cons t ts ih =>
    subst hlt
    simp only [List.length_cons] at hlf
    have hd : (fours.drop p).length = p * ts.length := by
      simp [hlf]; ring_nf; omega
    have htk : (fours.take p).length = p := by
      simp [hlf]; nlinarith
    obtain ⟨Bs, hBl, hBb, hBm⟩ := ih (fours := fours.drop p) (c := ts.length) (M := _) rfl hd
      (fun B hB => ht B (by simp [hB])) (fun B hB => hf B (List.mem_of_mem_drop hB)) rfl
    refine ⟨(t ++ (fours.take p).flatten) :: Bs, by simp [hBl], ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · have := stk_isBlock_append (ht t (by simp))
          (stk_isBlock_flatten (fours.take p) (fun B hB => hf B (List.mem_of_mem_take hB)))
        rwa [htk] at this
      · exact hBb B hB
    · rw [← hM]
      have e1 : labels ((t ++ (fours.take p).flatten) :: Bs) =
          labelsOf t + labels (fours.take p) + labels Bs := by
        simp [labels, stk_labelsOf_append, stk_labelsOf_flatten]
      have e2 : labels (t :: ts) = labelsOf t + labels ts := by simp [labels]
      conv_rhs => rw [← List.take_append_drop p fours]
      rw [e1, e2, stk_labels_append, hBm]
      abel

end Heffter
