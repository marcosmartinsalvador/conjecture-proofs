import conjectures.schwartz_eisenstein_isoperimetric.Ring
import conjectures.schwartz_eisenstein_isoperimetric.Rays
import conjectures.schwartz_eisenstein_isoperimetric.Mult
import conjectures.schwartz_eisenstein_isoperimetric.Count
import conjectures.schwartz_eisenstein_isoperimetric.Statement

/-!
# Theorem 2 of `PROOF.md`: `2f ≥ 9n + 3` (`9n + 4` for even `n`) on `𝒯(1 + nα)`

Assembly: the abstract count `count_main` applied to `K = foldSet` and the rings
`R X r = ringCls (bN n) (coneLift n X) r`. The three bridge lemmas below pass from the plane
ring lemma (`Ring.lean`) to classes, using `embed_ring_inj`; `theorem2_claim` is proved from
them.
-/

namespace Schwartz

attribute [local instance] Classical.propDecidable

/-- For `r ≤ n - 1` the folds of the ring `R(X, r)` are the classes of the window edges with
index in `ringJ`. -/
theorem thm2_inter_eq {n : ℕ} (c : Cell (bN n) → Bool) (X : Fin 3) (r : ℕ) :
    foldSet (bN n) c ∩ ringCls (bN n) (coneLift n X) r =
      (ringJ (bN n) c (coneLift n X) r).image
        (fun j => cls (bN n) (edgeSet (ringEdge (coneLift n X) r j))) := by
  have hβ : bN n ≠ 0 := bN_ne_zero n
  ext q
  rw [Finset.mem_inter, mem_foldSet hβ, isFold_iff, mem_ringCls, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, hf⟩, ⟨j, hj, hjq⟩⟩
    refine ⟨j, (mem_ringJ _ _ _ _ _).2 ⟨hj, ?_⟩, hjq⟩
    exact (foldE_of_cls_eq c (he.trans hjq.symm)).1 hf
  · rintro ⟨j, hj, hjq⟩
    rw [mem_ringJ] at hj
    exact ⟨⟨_, hjq, hj.2⟩, ⟨j, hj.1, hjq⟩⟩

/-- For `r ≤ n - 1` the folds of the ring `R(X, r)` correspond to the fold indices `ringJ`
(`embed_ring_inj`, `foldE_of_cls_eq`, `mem_foldSet`, `isFold_iff`). -/
theorem thm2_inter_card {n : ℕ} (hn : 1 ≤ n) (c : Cell (bN n) → Bool) (X : Fin 3) {r : ℕ}
    (hr : r < n) :
    (foldSet (bN n) c ∩ ringCls (bN n) (coneLift n X) r).card =
      (ringJ (bN n) c (coneLift n X) r).card := by
  rw [thm2_inter_eq c X r]
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  have hi' := ((mem_ringJ _ _ _ _ _).1 (Finset.mem_coe.1 hi)).1
  have hj' := ((mem_ringJ _ _ _ _ _).1 (Finset.mem_coe.1 hj)).1
  exact embed_ring_inj hn (isCone_coneLift n X) hr (by omega) (by omega) hij

/-- A clean ring: its folds are its two ray-edge classes (`ring_two`). -/
theorem thm2_clean {n : ℕ} (hn : 1 ≤ n) {c : Cell (bN n) → Bool} (hc : Good (bN n) c)
    (X : Fin 3) {r : ℕ} (hr : r < n)
    (h2 : (foldSet (bN n) c ∩ ringCls (bN n) (coneLift n X) r).card = 2) :
    foldSet (bN n) c ∩ ringCls (bN n) (coneLift n X) r =
      {cls (bN n) (edgeSet (ringEdge (coneLift n X) r 0)),
        cls (bN n) (edgeSet (ringEdge (coneLift n X) r (2 * r + 1)))} := by
  rw [thm2_inter_card hn c X hr] at h2
  rw [thm2_inter_eq c X r,
    ring_two (bN_ne_zero n) hc (isCone_coneLift n X) r h2, Finset.image_insert,
    Finset.image_singleton]

/-- The two edges at a cone point are folds (`cone_folds`; `ringEdge p 0 0 = edgeAround p 0`,
`ringEdge p 0 1 = edgeAround p 1`). -/
theorem thm2_cone_sub {n : ℕ} (hn : 1 ≤ n) {c : Cell (bN n) → Bool} (hc : Good (bN n) c)
    (X : Fin 3) : ringCls (bN n) (coneLift n X) 0 ⊆ foldSet (bN n) c := by
  have hβ : bN n ≠ 0 := bN_ne_zero n
  have hp := isCone_coneLift n X
  intro q hq
  rw [mem_ringCls] at hq
  obtain ⟨j, hj, hjq⟩ := hq
  rw [mem_foldSet hβ, isFold_iff]
  refine ⟨_, hjq, ?_⟩
  have h0 : ringEdge (coneLift n X) 0 0 = edgeAround (coneLift n X) 0 := by
    simp [ringEdge, edgeAround]
  have h1 : ringEdge (coneLift n X) 0 1 = edgeAround (coneLift n X) 1 := by
    simp [ringEdge, edgeAround]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [h0]; exact cone_folds hβ hc hp 0
  · rw [h1]; exact cone_folds hβ hc hp 1

theorem thm2_main (n : ℕ) (hn : 1 ≤ n) (c : Cell (bN n) → Bool) (hc : Good (bN n) c) :
    9 * n + 3 ≤ 2 * foldCount (bN n) c ∧ (Even n → 9 * n + 4 ≤ 2 * foldCount (bN n) c) := by
  have hβ : bN n ≠ 0 := bN_ne_zero n
  rw [foldCount_eq hβ]
  apply count_main n hn (foldSet (bN n) c) (fun X r => ringCls (bN n) (coneLift n X) r)
  · intro X r hr
    rw [thm2_inter_card hn c X hr]
    exact ring_even hβ hc (isCone_coneLift n X) r
  · intro X r hr
    rw [thm2_inter_card hn c X hr]
    have h1 := ring_even hβ hc (isCone_coneLift n X) r
    have h2 := ring_ne_zero hβ hc (isCone_coneLift n X) r
    obtain ⟨k, hk⟩ := h1
    omega
  · intro x _
    have h := mult_le_two hn x
    unfold ringMult at h
    convert h
  · intro X
    exact ⟨thm2_cone_sub hn hc X, embed_ringCls_card hn (isCone_coneLift n X) (by omega)⟩
  · intro X x hx
    have h := mult_cone hn X x hx
    unfold ringMult at h
    convert h
  · intro X Y hXY r h1 hr ⟨hX, hY⟩
    obtain ⟨j, hj, hmem, hne0, hne1⟩ := ray_toward hn X Y hXY r h1 hr
    have hcX := thm2_clean hn hc X hr hX
    have hcY := thm2_clean hn hc Y (r := n - r) (by omega) hY
    have hq : cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ∈
        foldSet (bN n) c ∩ ringCls (bN n) (coneLift n X) r := by
      rw [hcX]
      rcases hj with rfl | rfl <;> simp
    have hq' : cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ∈
        foldSet (bN n) c ∩ ringCls (bN n) (coneLift n Y) (n - r) :=
      Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1, hmem⟩
    rw [hcY, Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with h | h
    · exact hne0 h
    · exact hne1 h

theorem theorem2_claim : Theorem2Claim := fun n hn c hc => thm2_main n hn c hc

end Schwartz
