import conjectures.torus_grid_crossing.Upper

/-!
# The crossing number of `C_m □ C_n` is `(m - 2) n` for all `3 ≤ m ≤ n`

* Lower bound (`torus_lower`, in `Link.lean`): in the torus grid, take all translates and
  reflections of a family of subdivisions of `K_{3,3}`. Each has two edges on paths without a
  common end that meet (`Kuratowski.lean`, `CopyIneq.lean`), and every pair of edges is used at
  most `4 m (n - 2)` times (`Weights.lean`), so there are at least `(m - 2) n` pairs that meet.
* Upper bound (`good`, in `Upper.lean`): concentric circles, vertical paths, and `n` flat arcs.
-/

namespace TorusGridCrossing

open SimpleGraph

/-- Every edge of the torus grid is one of the edges `eR v`, `eB v`. -/
lemma family_surj {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {G : SimpleGraph (ZMod m × ZMod n)}
    (hG : ∀ v w, G.Adj v w → (w = v + (1, 0) ∨ v = w + (1, 0)) ∨ (w = v + (0, 1) ∨ v = w + (0, 1)))
    (hR : ∀ v, G.Adj v (v + (1, 0))) (hB : ∀ v, G.Adj v (v + (0, 1))) :
    Function.Surjective (Sum.elim (eR hR) (eB hB)) := by
  rintro ⟨e, he⟩
  induction e with
  | _ v w =>
    rcases hG v w he with (h | h) | (h | h)
    · exact ⟨.inl v, Subtype.ext (by simp only [Sum.elim_inl, eR, h])⟩
    · exact ⟨.inl w, Subtype.ext (by simp only [Sum.elim_inl, eR, h]; exact Sym2.eq_swap)⟩
    · exact ⟨.inr v, Subtype.ext (by simp only [Sum.elim_inr, eB, h])⟩
    · exact ⟨.inr w, Subtype.ext (by simp only [Sum.elim_inr, eB, h]; exact Sym2.eq_swap)⟩

lemma exists_good {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {G : SimpleGraph (ZMod m × ZMod n)}
    (hG : ∀ v w, G.Adj v w → (w = v + (1, 0) ∨ v = w + (1, 0)) ∨ (w = v + (0, 1) ∨ v = w + (0, 1)))
    (hR : ∀ v, G.Adj v (v + (1, 0))) (hB : ∀ v, G.Adj v (v + (0, 1))) :
    ∃ D : AdmissibleDrawing G, crossingCount D = (m - 2) * n := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  exact ⟨_, good_count hm hn hR hB (Equiv.ofBijective _
    ⟨family_inj hm hn hR hB, family_surj hm hn hG hR hB⟩) fun _ => rfl⟩

/-- Neighbours in a cycle differ by `1`. -/
lemma cycle_adj {K : ℕ} (hK : 3 ≤ K + 1) (a b : ZMod (K + 1))
    (h : (cycleGraph (K + 1)).Adj a b) : b = a + 1 ∨ a = b + 1 := by
  have h' : (a - b).val = 1 ∨ (b - a).val = 1 := (cycleGraph_adj' (n := K + 1) (u := a) (v := b)).1 h
  have key : ∀ c : ZMod (K + 1), c.val = 1 → c = 1 := fun c hc =>
    ZMod.val_injective _ (by rw [hc, val_one' hK])
  rcases h' with h | h
  · right; linear_combination key _ h
  · left; linear_combination key _ h

theorem torus_upper {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ D : AdmissibleDrawing (cycleGraph m □ cycleGraph n), crossingCount D = (m - 2) * n := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  refine exists_good (m := M + 1) (n := N + 1) (G := cycleGraph (M + 1) □ cycleGraph (N + 1))
    hm hn ?_ (torus_adj hm hn).1 (torus_adj hm hn).2
  rintro v w (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · refine Or.inl ((cycle_adj hm _ _ h1).imp (fun h => ?_) (fun h => ?_))
    · exact Prod.ext h (h2.symm.trans (add_zero v.2).symm)
    · exact Prod.ext h (h2.trans (add_zero w.2).symm)
  · refine Or.inr ((cycle_adj hn _ _ h1).imp (fun h => ?_) (fun h => ?_))
    · exact Prod.ext (h2.symm.trans (add_zero v.1).symm) h
    · exact Prod.ext (h2.trans (add_zero w.1).symm) h

end TorusGridCrossing

/-- **The conjecture of Harary, Kainen and Schwenk (1973) holds.** -/
theorem result : Claim := by
  intro m n hm hmn
  constructor
  · obtain ⟨D, hD⟩ := TorusGridCrossing.torus_upper hm (hm.trans hmn)
    exact ⟨D, hD⟩
  · rintro _ ⟨D, rfl⟩
    exact TorusGridCrossing.torus_lower hm hmn D
