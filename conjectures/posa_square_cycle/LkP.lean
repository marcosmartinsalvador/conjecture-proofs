import conjectures.posa_square_cycle.F1

/-!
Paths for a link. An end `E` of the path starts with `x, y`; the points that miss too many others are
dropped from the rest; the rest is dense, so the two ends are joined through all of it.
-/

namespace Posa

open Finset Classical

/-- a square path in `H` that starts with `x, y` and ends with `a, b` -/
structure Tip {V : Type} (G : SimpleGraph V) (H : Finset V) (x y : V) (E : List V) (a b : V) : Prop where
  start : ∃ M, E = x :: y :: M
  fin : ∃ A, E = A ++ [a, b]
  path : SqP G E
  nodup : E.Nodup
  mem : ∀ v ∈ E, v ∈ H

namespace Tip

variable {V : Type} {G : SimpleGraph V} {H : Finset V} {x y a b z : V} {E : List V}

theorem two (hx : x ∈ H) (hy : y ∈ H) (xy : G.Adj x y) : Tip G H x y [x, y] x y :=
  ⟨⟨[], rfl⟩, ⟨[], rfl⟩, xy, by simp [xy.ne], by simp [hx, hy]⟩

theorem snoc (t : Tip G H x y E a b) (hz : z ∈ H) (hzE : z ∉ E) (az : G.Adj a z) (bz : G.Adj b z) :
    Tip G H x y (E ++ [z]) b z := by
  obtain ⟨⟨M, h1⟩, ⟨A, h2⟩, h3, h4, h5⟩ := t
  refine ⟨⟨M ++ [z], by rw [h1]; rfl⟩, ⟨A ++ [a], by rw [h2]; simp⟩, ?_, ?_, ?_⟩
  · rw [h2] at h3 ⊢
    have := sqP_snoc h3 az bz
    simpa using this
  · rw [List.nodup_append]
    exact ⟨h4, by simp, fun p hp q hq => by simp at hq; subst hq; rintro rfl; exact hzE hp⟩
  · intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    exacts [h5 v hv, hz]

theorem mem_a (t : Tip G H x y E a b) : a ∈ E := by obtain ⟨A, h⟩ := t.fin; rw [h]; simp
theorem mem_b (t : Tip G H x y E a b) : b ∈ E := by obtain ⟨A, h⟩ := t.fin; rw [h]; simp
theorem mem_x (t : Tip G H x y E a b) : x ∈ E := by obtain ⟨A, h⟩ := t.start; rw [h]; simp
theorem mem_y (t : Tip G H x y E a b) : y ∈ E := by obtain ⟨A, h⟩ := t.start; rw [h]; simp

theorem ne (t : Tip G H x y E a b) : a ≠ b := by
  obtain ⟨A, h⟩ := t.fin
  have := t.nodup
  rw [h, List.nodup_append] at this
  have := this.2.1
  simpa using this

theorem adj (t : Tip G H x y E a b) : G.Adj a b := by
  obtain ⟨A, h⟩ := t.fin
  have h1 := t.path
  rw [h] at h1
  simpa using sqP_right A h1

end Tip

/-- drop the points with too many misses, at most `J` -/
theorem drop_aux {V : Type} {G : SimpleGraph V} {r F : ℕ} {S0 : Finset V}
    (hadj : ∀ v ∈ S0, ∀ w ∈ S0, G.Adj v w → mu G S0 v + mu G S0 w ≤ r) (hF : r ≤ (#S0 + 1) / 3 + (F - 2) / 3) (hF2 : 2 ≤ F)
    (J : ℕ) : ∀ (i : ℕ) (S : Finset V), S ⊆ S0 → #S + i = #S0 → F + J ≤ #S →
    (∀ v ∈ S, 3 * mu G S v + 2 ≤ #S + 2 * J) →
    (∀ v ∈ S, 3 * mu G S0 v + 2 ≤ F ∨ mu G S v + i ≤ mu G S0 v) →
    ∃ S' ⊆ S, F ≤ #S' ∧ ∀ v ∈ S', 3 * mu G S' v + 2 ≤ #S' := by
  induction J with
  | zero => exact fun i S _ _ h1 h2 _ => ⟨S, subset_rfl, by simpa using h1, by simpa using h2⟩
  | succ J ih =>
    intro i S hS hi hS1 h1 h2
    by_cases hd : ∀ v ∈ S, 3 * mu G S v + 2 ≤ #S
    · exact ⟨S, subset_rfl, by omega, hd⟩
    push Not at hd
    obtain ⟨v, hv, hd⟩ := hd
    have hsub : S.erase v ⊆ S := erase_subset _ _
    have hcard := card_erase_add_one hv
    have hv0 := mu_mono (G := G) hS v
    have hvi : mu G S v + i ≤ mu G S0 v := by
      rcases h2 v hv with h | h
      · omega
      · exact h
    have key : ∀ w ∈ S.erase v, (3 * mu G S0 w + 2 ≤ F) ∨ mu G (S.erase v) w + 1 ≤ mu G S w := by
      intro w hw
      have hwS := hsub hw
      have hwv := ne_of_mem_erase hw
      by_cases hvw : G.Adj v w
      · left
        have := hadj v (hS hv) w (hS hwS) hvw
        omega
      · right
        unfold mu
        rw [← card_insert_of_notMem (s := filter _ (S.erase v)) (a := v) (by simp)]
        refine card_le_card ?_
        intro z hz
        simp only [mem_insert, mem_filter, mem_erase] at hz ⊢
        rcases hz with rfl | hz
        · exact ⟨hv, hwv.symm, fun h => hvw h.symm⟩
        · exact ⟨hz.1.2, hz.2⟩
    obtain ⟨S', g1, g2, g3⟩ := ih (i + 1) (S.erase v) (hsub.trans hS) (by omega) (by omega)
      (fun w hw => by
        have := h1 w (hsub hw)
        have := mu_mono (G := G) (hsub.trans hS) w
        rcases key w hw with h | h <;> omega)
      (fun w hw => by
        have := h2 w (hsub hw)
        rcases key w hw with h | h <;> omega)
    exact ⟨S', g1.trans hsub, g2, g3⟩

theorem drop_bad {V : Type} {G : SimpleGraph V} {r J : ℕ} {S : Finset V}
    (h1 : ∀ v ∈ S, 3 * mu G S v + 2 ≤ #S + 2 * J)
    (h2 : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → mu G S v + mu G S w ≤ r) 
    (h3 : J = 0 ∨ J + 2 ≤ #S ∧ r ≤ (#S + 1) / 3 + (#S - J - 2) / 3) :
    ∃ S' ⊆ S, #S ≤ #S' + J ∧ ∀ v ∈ S', 3 * mu G S' v + 2 ≤ #S' := by
  rcases h3 with rfl | h3
  · exact ⟨S, subset_rfl, by simp, by simpa using h1⟩
  · obtain ⟨S', g1, g2, g3⟩ := drop_aux (F := #S - J) h2 (by omega) (by omega) J 0 S subset_rfl (by simp)
      (by omega) h1 (fun v _ => Or.inr (by simp))
    exact ⟨S', g1, by omega, g3⟩

end Posa
