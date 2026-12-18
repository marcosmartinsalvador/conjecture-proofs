import conjectures.white_genus.Orbits

/-!
# Exchanging the first two parts

`K_{l,m,n}` and `K_{m,l,n}` are the same graph. The vertex bijection
`φ : V l m n ≃ V m l n` (`inl a ↦ inr (inl a)`, `inr (inl b) ↦ inl b`, `inr (inr c) ↦
inr (inr c)`) sends vertices in different parts to vertices in different parts. A rotation
system `R` of `K_{l,m,n}` is transported to `R' : Rot m l n`, `R'.rot v u = φ (R.rot (φ⁻¹ v)
(φ⁻¹ u))`; face tracing is conjugated by the induced bijection of the darts, so the number of
faces is the same (`faces_eq`, `norb_conj` in `Orbits.lean`).
-/

open Function

namespace WhiteGenus

/-- The vertex bijection exchanging the first two parts. -/
def swap_φ {l m n : ℕ} : V l m n → V m l n
  | Sum.inl a => Sum.inr (Sum.inl a)
  | Sum.inr (Sum.inl b) => Sum.inl b
  | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr c)

theorem swap_φ_φ {l m n : ℕ} (x : V l m n) : swap_φ (swap_φ x) = x := by
  rcases x with a | b | c <;> rfl

theorem swap_part_ne {l m n : ℕ} (u v : V l m n) :
    part (swap_φ u) ≠ part (swap_φ v) ↔ part u ≠ part v := by
  rcases u with a | b | c <;> rcases v with a' | b' | c' <;> simp [swap_φ, part]

theorem swap_iter {l m n : ℕ} (f : V l m n → V l m n) (g : V m l n → V m l n)
    (hg : ∀ x, g x = swap_φ (f (swap_φ x))) (i : ℕ) (x : V m l n) :
    g^[i] x = swap_φ (f^[i] (swap_φ x)) := by
  induction i generalizing x with
  | zero => simp [swap_φ_φ]
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hg, swap_φ_φ]

/-- The transported rotation system. -/
def swap_rot {l m n : ℕ} (R : Rot l m n) : Rot m l n where
  rot v u := swap_φ (R.rot (swap_φ v) (swap_φ u))
  nbr v u h := by
    have h1 := R.nbr (swap_φ v) (swap_φ u) ((swap_part_ne u v).2 h)
    rw [← swap_part_ne, swap_φ_φ]
    exact h1
  cyc v u w hu hw := by
    obtain ⟨i, hi⟩ := R.cyc (swap_φ v) (swap_φ u) (swap_φ w) ((swap_part_ne u v).2 hu)
      ((swap_part_ne w v).2 hw)
    refine ⟨i, ?_⟩
    rw [swap_iter (R.rot (swap_φ v)) _ (fun x => rfl), hi, swap_φ_φ]

/-- The induced bijection of the darts. -/
def swap_dart {l m n : ℕ} : Dart l m n ≃ Dart m l n where
  toFun d := ⟨(swap_φ d.1.1, swap_φ d.1.2), (swap_part_ne _ _).2 d.2⟩
  invFun d := ⟨(swap_φ d.1.1, swap_φ d.1.2), (swap_part_ne _ _).2 d.2⟩
  left_inv d := by ext <;> simp [swap_φ_φ]
  right_inv d := by ext <;> simp [swap_φ_φ]

/-- A rotation system of `K_{l,m,n}` is also one of `K_{m,l,n}`, with the same faces. -/
theorem Rot.swap {l m n : ℕ} (R : Rot l m n) : ∃ R' : Rot m l n, R'.faces = R.faces := by
  refine ⟨swap_rot R, ?_⟩
  rw [faces_eq, faces_eq]
  apply norb_conj swap_dart
  intro d
  apply Subtype.ext
  simp [Rot.next, swap_dart, swap_rot, swap_φ_φ]

end WhiteGenus
