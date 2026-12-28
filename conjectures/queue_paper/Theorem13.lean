import conjectures.queue_paper.Theorem23
import conjectures.queue_paper.Theorem15

/-! Theorem 2.3, Theorem 1.3 and inequality (1). -/

namespace QueuePaper

open SimpleGraph

/-- A bipartite graph given by its two sides is bipartite. -/
theorem bipartiteGraph_isBipartite {X Y : Type} (E : X → Y → Prop) :
    (bipartiteGraph E).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => 0) fun _ => 1) ?_⟩
  rintro (x | y) (x' | y') h
  · exact h.elim
  · simp
  · simp
  · exact h.elim

theorem treewidth_GD_le (D : ℕ) : treewidth (GD D) ≤ 3 * D ^ 4 := by
  obtain ⟨T, hT⟩ := lemma_2_4 D
  exact treewidth_le T hT

/-- **Theorem 2.3**, the bound on the number of colours. -/
theorem theorem_2_3 {D : ℕ} (hD : 1 ≤ D) [LinearOrder (Left D)] [LinearOrder (Right D)]
    {κ : Type} (φ : Left D → Right D → κ) (mono : IsMonotone (Edge D) φ) :
    2 ^ (D - 1) ≤ (usedColours (Edge D) φ).ncard := by
  classical
  let U := usedColours (Edge D) φ
  have fin : U.Finite := by
    refine (Set.finite_range fun p : Left D × Right D => φ p.1 p.2).subset ?_
    rintro c ⟨x, y, _, rfl⟩
    exact ⟨(x, y), rfl⟩
  let _ : Fintype U := fin.fintype
  let _ : LinearOrder U := LinearOrder.lift' (Fintype.equivFin U) (Fintype.equivFin U).injective
  -- there is an edge, so some colour is used
  have hL : 1 ≤ L D := by unfold L; exact Nat.one_le_two_pow
  have hk : 1 ≤ k₀ D := by unfold k₀; exact Nat.mul_pos hD (N_pos hD)
  have hM : 0 < M D := by unfold M; positivity
  let p : P D := childP (D := D) (p := .root) trivial hL (K := ∅) (by simp) (by simpa using hk)
    ⟨0, hM⟩
  have : Nonempty U := ⟨⟨φ ⟨p⟩ ⟨p⟩, ⟨p⟩, ⟨p⟩, edge_self p, rfl⟩⟩
  -- the same colouring with the used colours only
  let ψ : Left D → Right D → U := fun x y =>
    if h : Edge D x y then ⟨φ x y, x, y, h, rfl⟩ else Classical.arbitrary U
  have hψ : ∀ x y, Edge D x y → (ψ x y : κ) = φ x y := by
    intro x y h
    simp only [ψ, dite_eq_left h]
  have mono' : IsMonotone (Edge D) ψ := by
    intro x y x' y' h h' hc
    exact mono x y x' y' h h' (by rw [← hψ x y h, ← hψ x' y' h', hc])
  have key := colours_ge hD mono'
  have card : Fintype.card U = U.ncard := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq U
  rw [card] at key
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  change 2 ^ d ≤ U.ncard
  unfold L at key
  rw [pow_succ] at key
  omega

/-- **Theorem 1.3**, the lower bound on the queue-number. -/
theorem queueNumber_GD_ge {D : ℕ} (hD : 1 ≤ D) :
    (2 : ℝ) ^ ((D : ℤ) - 2) ≤ queueNumber (GD D) := by
  obtain ⟨hq, layout⟩ := queueNumber_spec (GD D)
  generalize queueNumber (GD D) = q at hq layout ⊢
  obtain ⟨_, _, φ, mono⟩ := lemma_2_1 layout
  have h1 := theorem_2_3 hD φ mono
  have h2 : (usedColours (Edge D) φ).ncard ≤ q * 2 := by
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have h3 : ((2 ^ (D - 1) : ℕ) : ℝ) ≤ (q * 2 : ℕ) := by exact_mod_cast h1.trans h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have e : (2 : ℝ) ^ (((d + 1 : ℕ) : ℤ) - 2) = 2 ^ d / 2 := by
    rw [show ((d + 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num),
      zpow_natCast, zpow_one]
  rw [e]
  push_cast [Nat.add_sub_cancel] at h3
  linarith

/-- **Theorem 1.3.** -/
theorem theorem_1_3 {D : ℕ} (hD : 1 ≤ D) : (GD D).IsBipartite ∧ treewidth (GD D) ≤ 3 * D ^ 4 ∧
    (2 : ℝ) ^ ((D : ℤ) - 2) ≤ queueNumber (GD D) :=
  ⟨bipartiteGraph_isBipartite _, treewidth_GD_le D, queueNumber_GD_ge hD⟩

/-- `Q(k)` is at least the queue-number of every graph of treewidth at most `k`. -/
theorem le_Q {V : Type} [Finite V] (G : SimpleGraph V) {k : ℕ} (h : treewidth G ≤ k) :
    (queueNumber G : ℕ∞) ≤ Q k :=
  le_iSup_of_le V (le_iSup_of_le ‹_› (le_iSup_of_le G (le_iSup_of_le h le_rfl)))

open scoped ENNReal NNReal

/-- **Inequality (1).** -/
theorem inequality_1 {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ≥0∞) ^ ((⌊((k : ℝ) / 3) ^ (1 / 4 : ℝ)⌋₊ : ℤ) - 2) ≤ (Q k : ℝ≥0∞) := by
  set D := ⌊((k : ℝ) / 3) ^ (1 / 4 : ℝ)⌋₊ with hD
  have h1 : (1 : ℝ) ≤ (k : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 3 ≤ k)
  have hD1 : 1 ≤ D := Nat.le_floor (by exact_mod_cast Real.one_le_rpow h1 (by norm_num))
  have hD2 : (D : ℝ) ≤ ((k : ℝ) / 3) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hD3 : 3 * D ^ 4 ≤ k := by
    have h2 : (D : ℝ) ^ 4 ≤ (k : ℝ) / 3 := by
      calc (D : ℝ) ^ 4 ≤ (((k : ℝ) / 3) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
        _ = (k : ℝ) / 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : (3 * D ^ 4 : ℝ) ≤ k := by linarith
    exact_mod_cast h3
  have h4 := le_Q (GD D) ((treewidth_GD_le D).trans hD3)
  have h5 := queueNumber_GD_ge hD1
  have h6 : (2 : ℝ≥0∞) ^ ((D : ℤ) - 2) ≤ (queueNumber (GD D) : ℝ≥0∞) := by
    have h7 : (2 : ℝ≥0) ^ ((D : ℤ) - 2) ≤ (queueNumber (GD D) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact h5
    have h8 := ENNReal.coe_le_coe.mpr h7
    rwa [ENNReal.coe_zpow (by norm_num), ENNReal.coe_natCast, ENNReal.coe_ofNat] at h8
  exact h6.trans (by exact_mod_cast h4)

/-- No polynomial is an upper bound for `Q(k)`. -/
theorem not_polynomial : ¬ ∃ C d : ℕ, ∀ k : ℕ, 1 ≤ k → Q k ≤ ((C * k ^ d : ℕ) : ℕ∞) := by
  rintro ⟨C, d, h⟩
  -- take `k = 3 D^4` for a large `D`
  have key : ∀ D : ℕ, 1 ≤ D → (2 : ℝ) ^ D ≤ 4 * C * 3 ^ d * (D : ℝ) ^ (4 * d) := by
    intro D hD
    have h1 := (le_Q (GD D) (treewidth_GD_le D)).trans
      (h (3 * D ^ 4) (Nat.mul_pos (by norm_num) (by positivity)))
    have h2 : queueNumber (GD D) ≤ C * (3 * D ^ 4) ^ d := by exact_mod_cast h1
    have h3 : (queueNumber (GD D) : ℝ) ≤ C * (3 * D ^ 4) ^ d := by exact_mod_cast h2
    have h4 := (queueNumber_GD_ge hD).trans h3
    rw [zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ (by norm_num)] at h4
    calc (2 : ℝ) ^ D ≤ _ := h4
      _ = _ := by rw [mul_pow, ← pow_mul]; norm_num; ring
  have lim := tendsto_pow_const_div_const_pow_of_one_lt (4 * d) (r := (2 : ℝ)) (by norm_num)
  have pos : (0 : ℝ) < 1 / (4 * C * 3 ^ d + 1) := by positivity
  obtain ⟨D, h1, h2⟩ := ((lim.eventually_lt_const pos).and (Filter.eventually_ge_atTop 1)).exists
  have h3 := key D h2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have h4 : (0 : ℝ) < (D : ℝ) ^ (4 * d) := by positivity
  nlinarith

end QueuePaper
