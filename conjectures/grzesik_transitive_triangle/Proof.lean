import conjectures.grzesik_transitive_triangle.Main
import conjectures.grzesik_transitive_triangle.Walks

namespace GrzesikOne

open Finset Classical

theorem W_mono {V : Type} {A B : V → V → Prop} (h : ∀ x y, B x y → A x y) :
    ∀ {n : ℕ} {x y : V}, W B n x y → W A n x y
  | 0, _, _, h' => h'
  | _ + 1, _, _, ⟨z, hz, h'⟩ => ⟨z, h _ _ hz, W_mono h h'⟩

/-- The theorem for a digraph in which every point has at least `d ≥ 1` arcs going out. -/
theorem bound {V : Type} [Fintype V] [Nonempty V] (D : Digraph V) (l d : ℕ) (hd : 1 ≤ d)
    (ho : D.IsOrientedGraph) (ht : ¬ D.HasTransitiveTriangle)
    (hc : ∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m) (hdeg : ∀ x, d ≤ D.outDegree x) :
    (l + 1) * d ≤ Fintype.card V := by
  -- keep exactly `d` arcs out of every point
  have hch : ∀ x, ∃ s : Finset V, (∀ y ∈ s, D.Adj x y) ∧ s.card = d := by
    intro x
    have hx := hdeg x
    rw [Digraph.outDegree, Set.ncard_eq_toFinset_card'] at hx
    obtain ⟨s, h1, h2⟩ := Finset.exists_subset_card_eq hx
    exact ⟨s, fun y hy => by simpa using h1 hy, h2⟩
  choose s hsA hsc using hch
  let A : V → V → Prop := fun x y => y ∈ s x
  have hA : ∀ x y, A x y → D.Adj x y := fun x y h => hsA x y h
  have tri : ∀ x y z, A x y → A y z → ¬ A x z := fun x y z h1 h2 h3 =>
    ht ⟨x, y, z, hA _ _ h1, hA _ _ h2, hA _ _ h3⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hout : ∀ x, ∑ y, ind (A x y) = (d : ℝ) := by
    intro x
    have h1 : ∀ y ∈ s x, ind (A x y) = 1 := fun y hy => ite_eq_left hy
    have h2 : ∀ y ∈ (univ : Finset V), y ∉ s x → ind (A x y) = 0 := fun y _ hy => ite_eq_right hy
    rw [← sum_subset (subset_univ (s x)) h2, sum_congr rfl h1, ← hsc x]
    simp
  obtain ⟨p, hp, hpp, hst⟩ := exists_stationary (fun x y => ind (A x y)) (d : ℝ)
    (fun x y => by unfold ind; split_ifs <;> norm_num) hout
  by_cases hl : 3 ≤ l
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
    have hcl : ∀ m, 1 ≤ m → m < k + 3 → ∀ x, ¬ W A m x x := fun m h1 h2 x h =>
      no_closed_walk D hc m h1 (by omega) x (W_mono hA h)
    have G : Good A (dist A (k + 3)) k :=
      { pos := fun x y => (dist_mem (by omega) x y).1
        one := fun x y => dist_eq_one (by omega)
        left := fun x x' y h => dist_left (by omega) h
        right := fun x y y' h => dist_right (by omega) h
        closed := fun x y h => by
          have := dist_closed (N := k + 3) (by omega) hcl h
          omega
        tri := tri }
    have h := count hpp hst (G.main (by omega) hdR hp hout hst)
    have h' : (((k + 2 + 1) * d : ℕ) : ℝ) ≤ (Fintype.card V : ℕ) := by push_cast; linarith
    exact_mod_cast h'
  · have h := count hpp hst (three_events hdR hp
      (fun x y h1 h2 => ho _ _ (hA _ _ h1) (hA _ _ h2)) tri hout hst)
    have h' : ((3 * d : ℕ) : ℝ) ≤ (Fintype.card V : ℕ) := by push_cast; linarith
    have h'' : 3 * d ≤ Fintype.card V := by exact_mod_cast h'
    calc (l + 1) * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
      _ ≤ _ := h''

end GrzesikOne

theorem result : Claim := by
  intro V _ _ D l ho ht hc
  obtain ⟨x, hx⟩ := Finite.exists_min D.outDegree
  refine ⟨x, ?_⟩
  rcases Nat.eq_zero_or_pos (D.outDegree x) with h | h
  · rw [h]; simp
  · exact GrzesikOne.bound D l _ h ho ht hc hx
