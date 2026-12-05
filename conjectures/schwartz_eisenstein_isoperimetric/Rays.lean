import conjectures.schwartz_eisenstein_isoperimetric.Embed

/-!
# The rays of the cone points of `𝒯(1 + nα)` (PROOF.md Lemma B (iii), (iv))

For `X ≠ Y` and `1 ≤ r ≤ n - 1`, one of the two ray edges of the window of `X` at radius
`r` (index `0`: direction `1`; index `2r + 1`: direction `α`) "points to `Y`": its class lies
in `R(Y, n - r)` and is neither of the two ray-edge classes of `Y` at radius `n - r`.
Tested by program for `n ≤ 4` (for every `X ≠ Y`, `r`: exactly one of the two indices works).

Proof sketch: six cases `(X, Y)`; in each, the ray edge is (by `ring_hnorm`, `embed_dX`,
`ring_radial_mem`, applied about a suitable lift of `Y`, which may be `ω^k β` or
`-ω^k β` rather than `coneLift n Y`) a radial edge of the band of radius `n - r` about a lift
of `Y`; for the second part, if it had the class of a ray edge of `Y`, both lifts would lie
in the embedded ball of radius `n` about a lift of `X` (`embed_ball`), so would differ by a
rotation about that lift, which maps a lattice line through the lift to a line through it,
while the line of the other edge misses it (PROOF.md B (iv)).
-/

namespace Schwartz

theorem rays_edge_odd (p : Pt) (m : ℕ) :
    ringEdge p (m + 1) (2 * m + 1) = (p.1 + 1, p.2 + m, 1) := by
  have h1 : 2 * m + 1 ≤ 2 * (m + 1) := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  simp only [ringEdge, h1, h2, h3, ite_true, one_ne_zero, ite_false]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring

theorem rays_edge_last (p : Pt) (m : ℕ) :
    ringEdge p (m + 1) (4 * m + 4) = (p.1 - m - 1, p.2 + m + 1, 2) := by
  have h1 : ¬ (4 * m + 4 ≤ 2 * (m + 1)) := by omega
  have h2 : (4 * m + 4 - (2 * (m + 1) + 1)) % 2 = 1 := by omega
  have h3 : (4 * m + 4 - (2 * (m + 1) + 1)) / 2 = m := by omega
  simp only [ringEdge, h1, h2, h3, ite_false, one_ne_zero]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring

/-- If an element of `G_β` carries an edge onto a window edge of `Y` of radius `s < n` which
is not a ray edge, the class of the edge lies in the ring of `Y` and differs from the two
ray-edge classes. -/
theorem rays_of_gE {n : ℕ} (hn : 1 ≤ n) (X Y : Fin 3) (r s j j' : ℕ) (hs : s < n)
    (g : GE) (hg : InG (bN n) g)
    (he : gE g (ringEdge (coneLift n X) r j) = ringEdge (coneLift n Y) s j')
    (hj' : j' ≤ 4 * s + 1) (h0 : j' ≠ 0) (h1 : j' ≠ 2 * s + 1) :
    cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ∈ ringCls (bN n) (coneLift n Y) s ∧
      cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ≠
        cls (bN n) (edgeSet (ringEdge (coneLift n Y) s 0)) ∧
      cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ≠
        cls (bN n) (edgeSet (ringEdge (coneLift n Y) s (2 * s + 1))) := by
  have hc : cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) =
      cls (bN n) (edgeSet (ringEdge (coneLift n Y) s j')) := by
    rw [← he, cls_edgeSet_gE hg]
  rw [hc]
  refine ⟨(mem_ringCls _ _ _ _).2 ⟨j', by omega, rfl⟩, ?_, ?_⟩
  · intro h
    exact h0 (embed_ring_inj hn (isCone_coneLift n Y) hs hj' (by omega) h)
  · intro h
    exact h1 (embed_ring_inj hn (isCone_coneLift n Y) hs hj' (by omega) h)

theorem rays_case01 (r m : ℕ) :
    gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) (0, 1))
      (ringEdge (coneLift (r + (m + 1)) 0) r (2 * r + 1)) =
      ringEdge (coneLift (r + (m + 1)) 1) (m + 1) (4 * m + 4) := by
  rw [ringEdge_ray, rays_edge_last]
  simp only [group_gE_2, rotE1, emul, bN, coneLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp <;> ring
  · simp <;> ring
  · simp <;> decide

theorem rays_case02 (r m : ℕ) :
    gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) (0, 0))
      (ringEdge (coneLift (r + (m + 1)) 0) r (0)) =
      ringEdge (coneLift (r + (m + 1)) 2) (m + 1) (2 * m + 1) := by
  rw [ringEdge_zero, rays_edge_odd]
  simp only [group_gE_2, rotE1, emul, bN, coneLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp <;> ring
  · simp <;> ring
  · simp <;> decide

theorem rays_case10 (r m : ℕ) :
    gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) (0, 1))
      (ringEdge (coneLift (r + (m + 1)) 1) r (0)) =
      ringEdge (coneLift (r + (m + 1)) 0) (m + 1) (2 * m + 1) := by
  rw [ringEdge_zero, rays_edge_odd]
  simp only [group_gE_2, rotE1, emul, bN, coneLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp <;> ring
  · simp <;> ring
  · simp <;> decide

theorem rays_case12 (r m : ℕ) :
    gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) (-1, 1))
      (ringEdge (coneLift (r + (m + 1)) 1) r (2 * r + 1)) =
      ringEdge (coneLift (r + (m + 1)) 2) (m + 1) (4 * m + 4) := by
  rw [ringEdge_ray, rays_edge_last]
  simp only [group_gE_2, rotE1, emul, bN, coneLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp <;> ring
  · simp <;> ring
  · simp <;> decide

theorem rays_case20 (r m : ℕ) :
    gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) (0, 0))
      (ringEdge (coneLift (r + (m + 1)) 2) r (2 * r + 1)) =
      ringEdge (coneLift (r + (m + 1)) 0) (m + 1) (4 * m + 4) := by
  rw [ringEdge_ray, rays_edge_last]
  simp only [group_gE_2, rotE1, emul, bN, coneLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp <;> ring
  · simp <;> ring
  · simp <;> decide

theorem rays_case21 (r m : ℕ) :
    gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) (1, 0))
      (ringEdge (coneLift (r + (m + 1)) 2) r (0)) =
      ringEdge (coneLift (r + (m + 1)) 1) (m + 1) (2 * m + 1) := by
  rw [ringEdge_zero, rays_edge_odd]
  simp only [group_gE_2, rotE1, emul, bN, coneLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp <;> ring
  · simp <;> ring
  · simp <;> decide

theorem ray_toward {n : ℕ} (hn : 1 ≤ n) (X Y : Fin 3) (hXY : X ≠ Y) (r : ℕ) (h1 : 1 ≤ r)
    (hr : r < n) :
    ∃ j, (j = 0 ∨ j = 2 * r + 1) ∧
      cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ∈
        ringCls (bN n) (coneLift n Y) (n - r) ∧
      cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ≠
        cls (bN n) (edgeSet (ringEdge (coneLift n Y) (n - r) 0)) ∧
      cls (bN n) (edgeSet (ringEdge (coneLift n X) r j)) ≠
        cls (bN n) (edgeSet (ringEdge (coneLift n Y) (n - r) (2 * (n - r) + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = r + (m + 1) := ⟨n - r - 1, by omega⟩
  have hs : r + (m + 1) - r = m + 1 := by omega
  rw [hs]
  have hsn : m + 1 < r + (m + 1) := by omega
  have hray : ∀ (X Y : Fin 3) (j j' : ℕ) (v : Pt), (j = 0 ∨ j = 2 * r + 1) →
      gE (2, emul (emul (2, -1) (bN (r + (m + 1)))) v) (ringEdge (coneLift (r + (m + 1)) X) r j)
        = ringEdge (coneLift (r + (m + 1)) Y) (m + 1) j' →
      (j' = 2 * m + 1 ∨ j' = 4 * m + 4) →
      ∃ j, (j = 0 ∨ j = 2 * r + 1) ∧
        cls (bN (r + (m + 1))) (edgeSet (ringEdge (coneLift (r + (m + 1)) X) r j)) ∈
          ringCls (bN (r + (m + 1))) (coneLift (r + (m + 1)) Y) (m + 1) ∧
        cls (bN (r + (m + 1))) (edgeSet (ringEdge (coneLift (r + (m + 1)) X) r j)) ≠
          cls (bN (r + (m + 1))) (edgeSet (ringEdge (coneLift (r + (m + 1)) Y) (m + 1) 0)) ∧
        cls (bN (r + (m + 1))) (edgeSet (ringEdge (coneLift (r + (m + 1)) X) r j)) ≠
          cls (bN (r + (m + 1)))
            (edgeSet (ringEdge (coneLift (r + (m + 1)) Y) (m + 1) (2 * (m + 1) + 1))) := by
    intro X Y j j' v hj he hj'
    exact ⟨j, hj, rays_of_gE hn X Y r (m + 1) j j' hsn _ ⟨v, rfl⟩ he (by omega) (by omega)
      (by omega)⟩
  fin_cases X <;> fin_cases Y
  · exact absurd rfl hXY
  · exact hray _ _ _ _ _ (Or.inr rfl) (rays_case01 r m) (Or.inr rfl)
  · exact hray _ _ _ _ _ (Or.inl rfl) (rays_case02 r m) (Or.inl rfl)
  · exact hray _ _ _ _ _ (Or.inl rfl) (rays_case10 r m) (Or.inl rfl)
  · exact absurd rfl hXY
  · exact hray _ _ _ _ _ (Or.inr rfl) (rays_case12 r m) (Or.inr rfl)
  · exact hray _ _ _ _ _ (Or.inr rfl) (rays_case20 r m) (Or.inr rfl)
  · exact hray _ _ _ _ _ (Or.inl rfl) (rays_case21 r m) (Or.inl rfl)
  · exact absurd rfl hXY

end Schwartz
