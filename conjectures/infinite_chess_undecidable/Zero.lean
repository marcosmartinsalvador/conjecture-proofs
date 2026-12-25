import conjectures.infinite_chess_undecidable.Box

/-!
# Long ways of a queen
-/

namespace InfiniteChess

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}

/-- A queen's way that is neither upright nor level is a diagonal. -/
theorem QM.diag {p q : Square} (h : QM W o p q) (h1 : q.1 ≠ p.1) (h2 : q.2 ≠ p.2) :
    |q.1 - p.1| = |q.2 - p.2| := by
  obtain ⟨d, hd, n, hn, rfl, -⟩ := h
  simp only [straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
    simp_all [abs_neg]

/-- On her diagonal nothing stands between the two squares, outside the window. -/
theorem QM.clear {p q : Square} (h : QM W o p q) {d : Square} (hd : d ∈ kdirs) {n m : ℕ} (hq : q = p + n • d)
    (h0 : 0 < m) (hm : m < n) (hw : ∀ i < 1024, pos o i ≠ p + m • d) : W.β (p + m • d) = none := by
  obtain ⟨d', hd', n', hn', rfl, hf⟩ := h
  have h1 : n' • d' = n • d := add_left_cancel hq
  have h2 : d' = d ∧ n' = n := by
    have hn : 0 < n := by omega
    simp only [straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd'
    simp only [kdirs, straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd' with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
      rcases hd with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
      simp only [Prod.smul_mk, Prod.mk.injEq, nsmul_eq_mul, mul_zero, mul_one, mul_neg] at h1 ⊢ <;>
      first | omega | (refine ⟨by norm_num, by omega⟩)
  obtain ⟨rfl, rfl⟩ := h2
  exact hf m h0 hm hw

theorem Safe.mono {P P' : Board → Prop} (h : ∀ b, P b → P' b) {b : Board} (hs : Safe P b) : Safe P' b := by
  induction hs with
  | mk b u v h1 h2 ih =>
    refine .intro b fun s t hst => ⟨_, _, h1 s t hst, ?_⟩
    by_cases hP : P (move (move b s t) (u s t) (v s t))
    · exact Or.inl (h _ hP)
    · exact Or.inr (ih s t hst hP)

end InfiniteChess
