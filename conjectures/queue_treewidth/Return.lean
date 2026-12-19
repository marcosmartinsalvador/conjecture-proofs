import conjectures.queue_treewidth.Statement

namespace QueueTreewidth

/-- Try the first t new vertices. If they do not precede the first
old vertex, drop that old vertex and those t new ones, then recurse. -/
private theorem gap (r t : ℕ) (old fresh : ℕ → ℕ)
    (_ht : 0 < t) (ho : Increasing old r) (hf : Increasing fresh ((r+1)*t))
    (sep : ∀ i < r, ∀ j < (r+1)*t, old i ≠ fresh j) :
    ∃ g p : ℕ, g ≤ r ∧ p+t ≤ (r+1)*t ∧
      (∀ i < g, ∀ j < t, old i < fresh (p+j)) ∧
      (∀ i, g ≤ i → i < r → ∀ j < t, fresh (p+j) < old i) := by
  induction r generalizing old fresh with
  | zero =>
    refine ⟨0, 0, by decide, by simp, ?_, ?_⟩
    · intro i hi; omega
    · intro i _ hi; omega
  | succ r ih =>
    have len : (r+1+1)*t = (r+1)*t+t := Nat.succ_mul _ _
    by_cases first : ∀ j < t, fresh j < old 0
    · refine ⟨0, 0, by omega, by omega, ?_, ?_⟩
      · intro i hi; omega
      · intro i _ hi j hj
        have h := first j hj
        rw [Nat.zero_add]
        by_cases he : i = 0
        · exact he.symm ▸ h
        · exact lt_trans h (ho 0 i (by omega) hi)
    have after : ∀ j < (r+1)*t, old 0 < fresh (t+j) := by
      intro j hj
      apply Classical.byContradiction
      intro bad
      apply first
      intro i hi
      have := hf i (t+j) (by omega) (by omega)
      omega
    obtain ⟨g,p,hg,hp,left,right⟩ := ih (fun i => old (i+1)) (fun j => fresh (t+j))
      (fun i j h h' => ho (i+1) (j+1) (by omega) (by omega))
      (fun i j h h' => hf (t+i) (t+j) (by omega) (by omega))
      (fun i h j h' => sep (i+1) (by omega) (t+j) (by omega))
    refine ⟨g+1,t+p,by omega,by omega,?_,?_⟩
    · intro i hi j hj
      rw [Nat.add_assoc]
      cases i with
      | zero => exact after (p+j) (by omega)
      | succ i => exact left i (by omega) j hj
    · intro i hi hi' j hj
      rw [Nat.add_assoc]
      cases i with
      | zero => omega
      | succ i => exact right i (by omega) (by omega) j hj

/-- Insert the batch into the gap and read the opposite layer backwards
starting g places above its middle group. -/
theorem returnBound : ReturnBound := by
  intro E r t old fresh b ht ho hf hb sep reserve middle
  obtain ⟨g,p,hg,hp,left,right⟩ := gap r t old fresh ht ho hf sep
  let x (i : ℕ) := if i < g then old i else
    if i < g+t then fresh (p+(i-g)) else old (i-t)
  let y (i : ℕ) := b (r+t+g-1-i)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro i j hij hj
    unfold x
    split_ifs
    all_goals first
      | exact ho _ _ (by omega) (by omega)
      | exact hf _ _ (by omega) (by omega)
      | exact left _ (by omega) _ (by omega)
      | exact right _ (by omega) (by omega) _ (by omega)
  · intro i j hij hj
    exact hb (r+t+g-1-j) (r+t+g-1-i) (by omega) (by omega)
  · intro i hi
    unfold x y
    split_ifs
    · exact reserve _ (by omega) _ (by omega) (by omega)
    · rw [show r+t+g-1-i = r+(t+g-1-i) by omega]
      exact middle _ (by omega) _ (by omega)
    · exact reserve _ (by omega) _ (by omega) (by omega)

end QueueTreewidth
