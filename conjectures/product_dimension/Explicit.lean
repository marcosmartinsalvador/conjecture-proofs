import conjectures.product_dimension.LowerQ
import conjectures.product_dimension.PairsP
import conjectures.product_dimension.Code

/-! The explicit statement, for every `u ≥ 1`, and the choice of numbers. -/

namespace ProductDimension

/-- With `s = 2u + 2`: `dim (P × Q) ≤ s²`, `dim Q > s² - s`, and
`dim P ≥ 4u² - (8u + 5) log₂ (4u² + 1)`. -/
theorem explicit (u : ℕ) (hu : 1 ≤ u) :
    ∃ (P Q : Type) (_ : Fintype P) (_ : Fintype Q) (_ : PartialOrder P) (_ : PartialOrder Q),
      dimension (P × Q) ≤ (2 * u + 2) ^ 2 ∧
      (2 * u + 2) ^ 2 < dimension Q + (2 * u + 2) ∧
      2 ^ (4 * u ^ 2) ≤ 2 ^ dimension P * (4 * u ^ 2 + 1) ^ (8 * u + 5) := by
  classical
  have hh : 1 ≤ 2 * u ^ 2 := by nlinarith
  obtain ⟨l, c, hl, hc⟩ := exists_patterns (2 * u ^ 2) (4 * u + 2) hh (by omega)
  have hcard : Fintype.card (Coord (2 * u ^ 2) (4 * u + 2)) = (2 * u + 2) ^ 2 := by
    rw [card_coord]; ring
  let e : Fin ((2 * u + 2) ^ 2) ≃ Coord (2 * u ^ 2) (4 * u + 2) := (Fintype.equivFinOfCardEq hcard).symm
  let P := PointsPairs (Fin l → Bool)
  let Q := PointsSets ((2 * u + 2) ^ 2) (4 * u + 2)
  have hpos : 0 < (2 * u + 2) ^ 2 := by positivity
  have hprod0 : Realizes (Fintype.card (Coord (2 * u ^ 2) (4 * u + 2))) (P × Q) := by
    refine realizes_prod (fun q : Q => q.1.map e.toEmbedding) ?_ (height c) (height_mono c) ?_
    · intro q q'
      rw [Finset.map_subset_map]
      exact Iff.rfl
    · intro q q' hq p p' hp
      refine height_rev hc p p' hp _ ?_
      rw [← Finset.map_sdiff, Finset.card_map]
      have h0 : q.1 ⊆ q'.1 := hq
      rw [Finset.card_sdiff_of_subset h0]
      have h1 := q.2
      have h2 := q'.2
      omega
  have hprod : Realizes ((2 * u + 2) ^ 2) (P × Q) := by rwa [hcard] at hprod0
  have : Nonempty P := ⟨⟨{fun _ => true}, Or.inl (Finset.card_singleton _)⟩⟩
  have : Nonempty Q := ⟨⟨{⟨0, hpos⟩}, Or.inl (Finset.card_singleton _)⟩⟩
  obtain ⟨-, hP⟩ := realizes_dimension hpos hprod.fst
  obtain ⟨-, hQ⟩ := realizes_dimension hpos hprod.snd
  refine ⟨P, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    dimension_le hpos hprod, ?_, ?_⟩
  · by_contra hcon
    refine lower_Q (j := 2 * u + 2) (by omega) (not_lt.1 hcon) ?_ (by nlinarith) hQ
    have h1 : dimension Q ≤ (2 * u + 2) * (2 * u + 1) := by nlinarith
    have h2 : dimension Q / (2 * u + 2) ≤ 2 * u + 1 := Nat.div_le_of_le_mul h1
    omega
  · have h1 := lower_P hP
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    have h2 : l ≤ 2 ^ dimension P := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
    calc 2 ^ (4 * u ^ 2) = 4 ^ (2 * u ^ 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      _ ≤ l * (2 * (2 * u ^ 2) + 1) ^ (2 * (4 * u + 2) + 1) := hl
      _ ≤ 2 ^ dimension P * (2 * (2 * u ^ 2) + 1) ^ (2 * (4 * u + 2) + 1) :=
          Nat.mul_le_mul_right _ h2
      _ = _ := by
          rw [show 2 * (2 * u ^ 2) + 1 = 4 * u ^ 2 + 1 by ring,
            show 2 * (4 * u + 2) + 1 = 8 * u + 5 by ring]

/-- For `u = 2 ^ r`: the product has dimension at most `m + 26 (r + 2) u`, `m` the smaller of the
two dimensions, and `m + 26 (r + 2) u ≥ 4 u²`. -/
theorem explicit_pow (r : ℕ) :
    ∃ (P Q : Type) (_ : Fintype P) (_ : Fintype Q) (_ : PartialOrder P) (_ : PartialOrder Q),
      dimension (P × Q) ≤ min (dimension P) (dimension Q) + 26 * (r + 2) * 2 ^ r ∧
      4 * (2 ^ r) ^ 2 ≤ min (dimension P) (dimension Q) + 26 * (r + 2) * 2 ^ r := by
  have hu : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  obtain ⟨P, Q, iP, iQ, oP, oQ, h1, h2, h3⟩ := explicit (2 ^ r) hu
  refine ⟨P, Q, iP, iQ, oP, oQ, ?_⟩
  have h4 : 4 * (2 ^ r) ^ 2 + 1 ≤ 2 ^ (2 * r + 3) := by
    have : 2 ^ (2 * r + 3) = 8 * (2 ^ r) ^ 2 := by rw [pow_add, pow_mul']; ring
    rw [this]; nlinarith
  have h5 : 4 * (2 ^ r) ^ 2 ≤ dimension P + (2 * r + 3) * (8 * 2 ^ r + 5) := by
    refine (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 ?_
    rw [pow_add, pow_mul 2 (2 * r + 3)]
    exact h3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _))
  generalize dimension P = a at *
  generalize dimension Q = b at *
  generalize dimension (P × Q) = d at *
  generalize 2 ^ r = u at *
  have h6 : (2 * r + 3) * (8 * u + 5) + 8 * u + 4 ≤ 26 * (r + 2) * u := by nlinarith
  have h7 : 2 * u + 2 ≤ 26 * (r + 2) * u := by nlinarith
  have h8 : (2 * u + 2) ^ 2 = 4 * u ^ 2 + 8 * u + 4 := by ring
  constructor
  · rcases min_choice a b with h | h <;> rw [h] <;> omega
  · rcases min_choice a b with h | h <;> rw [h] <;> omega

end ProductDimension
