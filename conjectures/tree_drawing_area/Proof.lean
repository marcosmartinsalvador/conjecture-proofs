import conjectures.tree_drawing_area.Checks
import conjectures.tree_drawing_area.Graph
import conjectures.tree_drawing_area.Main

/-! Every tree with `n` vertices has a planar straight-line grid drawing of area at most `C n`. -/

open TreeDrawingArea

theorem result : Claim := by
  obtain ⟨C0, hC, hmain⟩ := main
  refine ⟨2 * ⌈2 * C0⌉₊ + 2312, ?_⟩
  intro n G hG
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_tr hG
  rw [Fintype.card_fin] at h2
  have hn : 1 ≤ n := by have := wT_pos t; omega
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈2 * C0⌉₊ * n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.sqrt M + 33 := ⟨_, rfl⟩
  have hs1 : M ≤ L * L := by
    have := Nat.lt_succ_sqrt M
    rw [hL]; simp only [Nat.succ_eq_add_one] at this; nlinarith
  have hs2 : (L + 1) * (L + 1) ≤ (2 * ⌈2 * C0⌉₊ + 2312) * n := by
    have h5 := Nat.sqrt_le M
    have h6 : (L + 1) * (L + 1) ≤ 2 * (Nat.sqrt M * Nat.sqrt M) + 2312 := by
      rw [hL]
      generalize Nat.sqrt M = s
      have h7 : ((s : ℤ) + 33 + 1) * ((s : ℤ) + 33 + 1) ≤ 2 * ((s : ℤ) * s) + 2312 := by
        linarith [mul_self_nonneg ((s : ℤ) - 34)]
      exact_mod_cast h7
    calc (L + 1) * (L + 1) ≤ 2 * M + 2312 := by omega
      _ ≤ 2 * M + 2312 * n := by omega
      _ = (2 * ⌈2 * C0⌉₊ + 2312) * n := by rw [hM]; ring
  have hvt : vsT t = t.root :: vsF t.kids := by conv_lhs => rw [← t.eta]; simp
  have hit : itT t = star t.root t.kids := by conv_lhs => rw [← t.eta]; simp
  have hnd : (t.root :: vsF t.kids).Nodup := hvt ▸ h1
  have hbox : BoxOK t.root t.kids L L := by
    refine (hmain (Fin n) (L * L + 1)).1 _ _ L L hnd (by omega) le_rfl ?_ (by push_cast; linarith) ?_
    · calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    · rw [mass_kids, mass, h2]
      have hn0 : (0 : ℝ) ≤ n := by positivity
      refine (gm_le (by positivity)).trans ?_
      have h5 : (M : ℝ) ≤ L * L := by exact_mod_cast hs1
      have h6 : 2 * C0 ≤ ⌈2 * C0⌉₊ := Nat.le_ceil _
      have h7 := mul_le_mul_of_nonneg_right h6 hn0
      have h8 : (M : ℝ) = ⌈2 * C0⌉₊ * n := by rw [hM]; push_cast; ring
      linarith
  obtain ⟨f, k1, k2, k3⟩ := hbox
  rw [← hit] at k3
  have pl := k3.map 1 0 0 1 1 1 (by norm_num)
  refine ⟨L + 1, L + 1, fun u => aff 1 0 0 1 1 1 (f u), hs2, ?_, ?_, ?_⟩
  · -- distinct vertices are apart
    intro u v huv
    by_contra hne
    obtain ⟨w, a, b, _⟩ := pl (u, u) (diag_mem _ t le_rfl u (h3 u)) (v, v)
      (diag_mem _ t le_rfl v (h3 v)) (by simp [hne]) _ (left_mem_sg _) (by
        have := left_mem_sg (f := fun u => aff 1 0 0 1 1 1 (f u)) (v, v)
        simp only at this huv ⊢
        rw [huv]; exact this)
    have a' : w = u := by rcases a with h | h <;> exact h
    have b' : w = v := by rcases b with h | h <;> exact h
    exact hne (a'.symm.trans b')
  · intro u
    have hu := h3 u
    rw [hvt] at hu
    push_cast
    rcases List.mem_cons.1 hu with rfl | hu
    · simp only [aff, k1]; refine ⟨by omega, by omega, by omega, by omega⟩
    · have := k2 u hu
      simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩
  · -- edges, in the direction in which they are items
    have ori : ∀ u v, G.Adj u v → ∃ e ∈ itT t, s(u, v) = s(e.1, e.2) ∧
        segment ℝ (toPlane (aff 1 0 0 1 1 1 (f u))) (toPlane (aff 1 0 0 1 1 1 (f v))) =
          sg (fun u => aff 1 0 0 1 1 1 (f u)) e := by
      intro u v huv
      rcases h4 u v huv with h | h
      · exact ⟨_, h, rfl, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap, segment_symm _ _ _⟩
    intro u v x y huv hxy hne z hz
    obtain ⟨e, he, e1, e2⟩ := ori u v huv
    obtain ⟨e', he', e1', e2'⟩ := ori x y hxy
    rw [e1, e1'] at hne ⊢
    rw [e2, e2'] at hz
    obtain ⟨w, a, b, c⟩ := pl e he e' he' (fun h => hne (by rw [h])) z hz.1 hz.2
    exact ⟨w, Sym2.mem_iff.2 a, Sym2.mem_iff.2 b, c⟩
