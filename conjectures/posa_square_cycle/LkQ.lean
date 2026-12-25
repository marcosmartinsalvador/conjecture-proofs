import conjectures.posa_square_cycle.LkP
import conjectures.posa_square_cycle.LkA

/-!
Paths for a link: from the two ends and the arithmetic to the path.
-/

namespace Posa

open Finset Classical

theorem see_of {V : Type} {G : SimpleGraph V} {H : Finset V} {r : ℕ} {v a : V}
    (h : G.Adj v a → mu G H v + mu G H a ≤ r) : Lk.See r (mu G H v) (mu G H a) (non G v a) := by
  unfold Lk.See non
  by_cases g : G.Adj v a
  · right; simpa [g] using h g
  · left; simp [g]

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' a b a' b' : V} {E E' : List V} {Dr : Finset V} {s r : ℕ}

theorem fin_path (h : Side G k u c f H) (t : Tip G H x y E a b) (t' : Tip G H x' y' E' a' b')
    (hd : ∀ v ∈ E, v ∉ E') (hDr : Dr ⊆ H) (hD1 : ∀ v ∈ Dr, v ∉ E ∧ v ∉ E') (hs : s + 1 = u)
    (hr : ∀ v ∈ H, ∀ w ∈ H, v ∉ E → v ∉ E' → v ∉ Dr → w ∉ E → w ∉ E' → w ∉ Dr → G.Adj v w →
      mu G H v + mu G H w ≤ r)
    (key : ∀ q J, q + E.length + E'.length + #Dr = #H → (J = 0 ∨ ∃ v ∈ H, v ∉ E ∧ v ∉ E' ∧ v ∉ Dr ∧
      ∃ m0, 2 * J + q ≤ 3 * m0 + 3 ∧
        m0 + non G v a + non G v b + non G v a' + non G v b' ≤ mu G H v) →
      Lk.Fits s r (mu G H a) (mu G H b) (mu G H a') (mu G H b') #Dr q J) :
    ∃ P, Path G f x y y' x' P ∧ c ≤ 2 * P.length + 1 := by
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = H \ (E.toFinset ∪ E'.toFinset ∪ Dr) := ⟨_, rfl⟩
  have mS : ∀ v, v ∈ S0 ↔ v ∈ H ∧ v ∉ E ∧ v ∉ E' ∧ v ∉ Dr := by
    intro v; rw [hS0]; simp only [mem_sdiff, mem_union, List.mem_toFinset, not_or]; tauto
  have hsub : S0 ⊆ H := fun v hv => ((mS v).1 hv).1
  have hcard : #S0 + E.length + E'.length + #Dr = #H := by
    have h1 : E.toFinset ∪ E'.toFinset ∪ Dr ⊆ H := by
      intro v hv
      simp only [mem_union, List.mem_toFinset] at hv
      rcases hv with (hv | hv) | hv
      exacts [t.mem v hv, t'.mem v hv, hDr hv]
    have h2 := card_sdiff_add_card_eq_card h1
    have h3 : Disjoint (E.toFinset ∪ E'.toFinset) Dr := by
      rw [disjoint_right]; intro v hv; simp only [mem_union, List.mem_toFinset, not_or]; exact hD1 v hv
    have h4 : Disjoint E.toFinset E'.toFinset := by
      rw [disjoint_left]; intro v hv; simp only [List.mem_toFinset] at hv ⊢; exact hd v hv
    rw [card_union_of_disjoint h3, card_union_of_disjoint h4, List.toFinset_card_of_nodup t.nodup,
      List.toFinset_card_of_nodup t'.nodup, ← hS0] at h2
    omega
  -- the least number of points to drop
  have hex : ∃ J, ∀ v ∈ S0, 3 * mu G S0 v + 2 ≤ #S0 + 2 * J :=
    ⟨3 * #H + 2, fun v _ => by
      have : mu G S0 v ≤ #S0 := card_le_card (filter_subset _ _)
      have := card_le_card hsub
      omega⟩
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J, (∀ v ∈ S0, 3 * mu G S0 v + 2 ≤ #S0 + 2 * J) ∧
      (J = 0 ∨ ∃ v ∈ S0, 2 * J + #S0 ≤ 3 * mu G S0 v + 3) := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · exact Or.inl h0
    · right
      have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      push Not at this
      obtain ⟨v, hv, h1⟩ := this
      exact ⟨v, hv, by omega⟩
  have hab := t.ne
  have hab' := t'.ne
  have nd : [a, b, a', b'].Nodup := by
    have n1 : a ≠ a' := fun e => hd _ t.mem_a (e ▸ t'.mem_a)
    have n2 : a ≠ b' := fun e => hd _ t.mem_a (e ▸ t'.mem_b)
    have n3 : b ≠ a' := fun e => hd _ t.mem_b (e ▸ t'.mem_a)
    have n4 : b ≠ b' := fun e => hd _ t.mem_b (e ▸ t'.mem_b)
    simp [hab, hab', n1, n2, n3, n4]
  have hW : ({a, b, a', b'} : Finset V) ⊆ H := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [t.mem _ t.mem_a, t.mem _ t.mem_b, t'.mem _ t'.mem_a, t'.mem _ t'.mem_b]
  obtain ⟨f1, f2, f3, f4⟩ := key #S0 J (by omega) (by
    rcases hJ2 with h0 | ⟨v, hv, h1⟩
    · exact Or.inl h0
    · right
      obtain ⟨v0, v1, v2, v3⟩ := (mS v).1 hv
      refine ⟨v, v0, v1, v2, v3, _, h1, ?_⟩
      have w1 : v ≠ a := fun e => v1 (e ▸ t.mem_a)
      have w2 : v ≠ b := fun e => v1 (e ▸ t.mem_b)
      have w3 : v ≠ a' := fun e => v2 (e ▸ t'.mem_a)
      have w4 : v ≠ b' := fun e => v2 (e ▸ t'.mem_b)
      have e1 := mu_four (G := G) nd hW v0 w1 w2 w3 w4
      have e2 : S0 ⊆ H \ {a, b, a', b'} := by
        intro w hw
        obtain ⟨g0, g1, g2, g3⟩ := (mS w).1 hw
        rw [mem_sdiff]
        refine ⟨g0, ?_⟩
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e => g1 (e ▸ t.mem_a), fun e => g1 (e ▸ t.mem_b), fun e => g2 (e ▸ t'.mem_a),
          fun e => g2 (e ▸ t'.mem_b)⟩
      have := mu_mono (G := G) e2 v
      omega)
  obtain ⟨S, g1, g2, g3⟩ : ∃ S ⊆ S0, #S0 ≤ #S + J ∧ ∀ v ∈ S, 3 * mu G S v + 2 ≤ #S := by
    rcases f4 with rfl | f4
    · exact ⟨S0, subset_rfl, by omega, by simpa using hJ1⟩
    · refine drop_bad (r := r) hJ1 (fun v hv w hw hvw => ?_) (Or.inr ⟨by omega, f4⟩)
      obtain ⟨v0, v1, v2, v3⟩ := (mS v).1 hv
      obtain ⟨w0, w1, w2, w3⟩ := (mS w).1 hw
      have := hr v v0 w w0 v1 v2 v3 w1 w2 w3 hvw
      have := mu_mono (G := G) hsub v
      have := mu_mono (G := G) hsub w
      omega
  have mk : ∀ {x y a b : V} {E : List V}, Tip G H x y E a b → (∀ v ∈ E, v ∉ S) →
      End G H S x y (mu G H a + 2 * mu G H b) E := by
    intro x y a b E t hE
    obtain ⟨A, hA⟩ := t.fin
    refine ⟨t.start, ⟨A, a, b, hA, ?_⟩, t.path, t.nodup, fun v hv => ⟨t.mem v hv, hE v hv⟩⟩
    have := mu_mono (G := G) (g1.trans hsub) a
    have := mu_mono (G := G) (g1.trans hsub) b
    omega
  obtain ⟨P, hP, hL, -⟩ := h.path_ends (g1.trans hsub)
    (mk t fun v hv hv' => ((mS v).1 (g1 hv')).2.1 hv) (mk t' fun v hv hv' => ((mS v).1 (g1 hv')).2.2.1 hv)
    hd (e := (2 * #S + 1 - (mu G H a + 2 * mu G H b + (mu G H a' + 2 * mu G H b'))) / 2)
    (Or.inr ⟨g3, by omega, by omega, by omega⟩)
  refine ⟨P, hP, ?_⟩
  have := h.cardH
  have := h.cu
  omega

end Side

end Posa
