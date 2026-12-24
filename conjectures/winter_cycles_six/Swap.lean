import Mathlib

/-!
# The swap step

Two cycles `z` (length `n1`) and `u` (length `n2`), given as sequences of vertices, start at the
same vertex `z 0 = u 0` and end with the same stretch of `a` edges. If the lengths are right, two
different paths of length `k` with the same ends can be cut out of them.
-/

namespace WinterSix

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The walk through `f 0, f 1, ..., f n`. -/
def ofFn (f : ℕ → V) : (n : ℕ) → (∀ i < n, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f n)
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, h => (ofFn f n (fun i hi => h i (by omega))).concat (h n (by omega))

theorem support_ofFn (f : ℕ → V) : ∀ (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))),
    (ofFn f n h).support = (List.range (n + 1)).map f
  | 0, _ => by simp [ofFn]
  | n + 1, h => by
      rw [ofFn, SimpleGraph.Walk.support_concat, support_ofFn f n]
      simp [List.range_succ]

theorem length_ofFn (f : ℕ → V) : ∀ (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))),
    (ofFn f n h).length = n
  | 0, _ => by simp [ofFn]
  | n + 1, h => by
      rw [ofFn, SimpleGraph.Walk.length_concat, length_ofFn f n]

theorem isPath_ofFn (f : ℕ → V) (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1)))
    (hi : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) : (ofFn f n h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_ofFn]
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro x hx y hy hxy
  simp only [List.mem_range] at hx hy
  exact hi x (by omega) y (by omega) hxy

/-- **Swap step.** -/
theorem swap_step (z u : ℕ → V) (n1 n2 a f k : ℕ)
    (hz : ∀ i < n1, G.Adj (z i) (z (i + 1)))
    (hzi : ∀ i < n1, ∀ j < n1, z i = z j → i = j)
    (hu : ∀ i < n2, G.Adj (u i) (u (i + 1)))
    (hui : ∀ i < n2, ∀ j < n2, u i = u j → i = j)
    (h0 : z 0 = u 0)
    (htail : ∀ t ≤ a, z (n1 - t) = u (n2 - t))
    (hF : ∀ i, 1 ≤ i → i < f → ∀ j < n2, z i ≠ u j)
    (h1 : z 1 ≠ u 1)
    (hk : 1 ≤ k) (hle : n2 ≤ n1) (hpar : (n1 + n2) % 2 = 0)
    (hM1 : 2 * (k + 1) ≤ n1 + n2) (hM2 : n1 + n2 ≤ 2 * (k + a))
    (hd : n1 - n2 < 2 * f) (ha : a < n2) (hf : f ≤ n1) :
    ∃ (x y : V) (p q : G.Walk x y), p.IsPath ∧ q.IsPath ∧ p.length = k ∧ q.length = k ∧ p ≠ q := by
  obtain ⟨d, rfl⟩ : ∃ d, n1 = n2 + 2 * d := ⟨(n1 - n2) / 2, by omega⟩
  -- the cut point is `t0` edges before the common start, inside the common stretch
  set t0 := n2 + d - k with ht0
  have hkd : d < k := by omega
  let g1 : ℕ → V := fun i => z (d + i)
  let g2 : ℕ → V := fun i => if i ≤ d then z (d - i) else u (i - d)
  have hg1 : ∀ i < k, G.Adj (g1 i) (g1 (i + 1)) := by
    intro i hi
    simpa [g1, Nat.add_assoc] using hz (d + i) (by omega)
  have hg2 : ∀ i < k, G.Adj (g2 i) (g2 (i + 1)) := by
    intro i hi
    simp only [g2]
    by_cases h : i + 1 ≤ d
    · rw [ite_eq_left (by omega), ite_eq_left h]
      have := hz (d - i - 1) (by omega)
      rw [show d - i - 1 + 1 = d - i by omega] at this
      rw [show d - (i + 1) = d - i - 1 by omega]
      exact this.symm
    · by_cases h' : i = d
      · subst h'
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), Nat.sub_self, h0, show i + 1 - i = 0 + 1 by omega]
        exact hu 0 (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - d = i - d + 1 by omega]
        exact hu (i - d) (by omega)
  have hi1 : ∀ i ≤ k, ∀ j ≤ k, g1 i = g1 j → i = j := by
    intro i hi j hj h
    have := hzi (d + i) (by omega) (d + j) (by omega) h
    omega
  have hi2 : ∀ i ≤ k, ∀ j ≤ k, g2 i = g2 j → i = j := by
    have key : ∀ i ≤ k, ∀ j ≤ k, i ≤ d → d < j → z (d - i) ≠ u (j - d) := by
      intro i hi j hj hid hdj h
      by_cases hi0 : d - i = 0
      · rw [hi0, h0] at h
        have := hui 0 (by omega) (j - d) (by omega) h
        omega
      · exact hF (d - i) (by omega) (by omega) (j - d) (by omega) h
    intro i hi j hj h
    simp only [g2] at h
    split_ifs at h with h₁ h₂ h₂
    · have := hzi (d - i) (by omega) (d - j) (by omega) h
      omega
    · exact absurd h (key i hi j hj h₁ (by omega))
    · exact absurd h.symm (key j hj i hi h₂ (by omega))
    · have := hui (i - d) (by omega) (j - d) (by omega) h
      omega
  have e1 : g1 k = z (n2 + 2 * d - t0) := by simp only [g1]; congr 1; omega
  have e2 : g2 k = z (n2 + 2 * d - t0) := by
    simp only [g2]
    rw [ite_eq_right (by omega), htail t0 (by omega)]
    congr 1; omega
  have e0 : g2 0 = g1 0 := by simp [g1, g2]
  refine ⟨g1 0, z (n2 + 2 * d - t0), (ofFn g1 k hg1).copy rfl e1,
    (ofFn g2 k hg2).copy e0 e2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy]; exact isPath_ofFn g1 k hg1 hi1
  · rw [SimpleGraph.Walk.isPath_copy]; exact isPath_ofFn g2 k hg2 hi2
  · rw [SimpleGraph.Walk.length_copy, length_ofFn]
  · rw [SimpleGraph.Walk.length_copy, length_ofFn]
  · intro h
    have hs := congrArg (fun p : G.Walk _ _ => p.support[1]?) h
    simp only [SimpleGraph.Walk.support_copy, support_ofFn] at hs
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)] at hs
    simp only [Option.map_some, Option.some.injEq, g1, g2] at hs
    split_ifs at hs with hd1
    · have := hzi (d + 1) (by omega) (d - 1) (by omega) hs
      omega
    · rw [show d = 0 by omega] at hs
      exact h1 (by simpa using hs)

end WinterSix
