import conjectures.white_genus.GapCert
import conjectures.white_genus.Repair
import conjectures.white_genus.Extend
import conjectures.white_genus.Seeds

/-!
# The case `m = n + 2`, `n ≥ 3` odd (PROOF.md, sections 3 and 5)

Here `m + n = 2 n + 2` is divisible by `4`.

`n ≥ 9` (`m = 2 h + 3`, `h ≥ 4`, `n = 2 h + 1`): `gap_system` gives a split system `S` (the
rows around the residue `2` form two cycles, one through the row `0` and one through the row
`1`), exactly as `ok_system` in `OddK.lean`, and the two steps are the same as there:

* `l = m` (`gap_base`): `diagonals1` with `r₁ = 0` and `r₂ = 7`;
  `(m - 2) (m + n - 2) ≡ 2 (mod 4)`, `isMin_of_tight1`.
* `l = m + 1` (`gap_plus`): `Sys.repair` with `X = 0`, `Y = 1`, `x₀ = inl 0` (the card of the
  symbols is `4 h + 4`, divisible by `4` and at least `12`), then `diagonals`;
  `(m - 1) (m + n - 2) ≡ 0 (mod 4)`, `isMin_of_tight`.

`n = 3, 5, 7`: the six explicit rotation systems of `Seeds.lean`.

Then `isMin_extend_many` (two more rows at a time) gives every `l ≥ m`.
-/

open Function

namespace WhiteGenus

/-- In a cyclic list of all the elements of a finite type, the element before `x` is reached
from `x` in `card - 1` steps. -/
private theorem gapf_pred {σ : Type} [Fintype σ] (f : σ → σ)
    (hf : ∀ u v : σ, ∃ i : ℕ, f^[i] u = v) (x z : σ) (hz : f z = x) :
    f^[Fintype.card σ - 1] x = z := by
  have hper : minimalPeriod f z = Fintype.card σ := by
    obtain ⟨j, hj⟩ := hf (f z) z
    have hper : IsPeriodicPt f (j + 1) z := by
      show f^[j+1] z = z
      rw [iterate_succ_apply]; exact hj
    have hpos := hper.minimalPeriod_pos (Nat.succ_pos j)
    set p := minimalPeriod f z with hp
    let φ : Fin p → σ := fun i => f^[i.val] z
    have hinj : Injective φ := by
      intro a b hab
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := z) a.isLt b.isLt hab)
    have hsurj : Surjective φ := by
      intro u
      obtain ⟨i, hi⟩ := hf z u
      refine ⟨⟨i % p, Nat.mod_lt _ hpos⟩, ?_⟩
      simp only [φ, hp]
      rw [iterate_mod_minimalPeriod_eq]; exact hi
    have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simpa using this
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [← hz, ← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, ← hper,
    iterate_minimalPeriod]

/-- Section 3, `l = m`: a rotation system of `K_{m,m,m-2}` with one octagon. -/
theorem gap_base (h : ℕ) (hh : 4 ≤ h) :
    ∃ R : Rot (2 * h + 3) (2 * h + 3) (2 * h + 1),
      2 * R.faces + 2 = (2 * h + 3) * ((2 * h + 3) + (2 * h + 1)) +
        2 * ((2 * h + 3) * (2 * h + 1)) := by
  obtain ⟨S, hS, hreach, hdiag, -, hw1, hw2⟩ := gap_system h hh
  let e0 : ZMod (2 * h + 3) ≃ Fin (2 * h + 3) := Fintype.equivFinOfCardEq (ZMod.card _)
  let e : ZMod (2 * h + 3) ⊕ Fin (2 * h + 1) ≃
      Fin (2 * h + 3) ⊕ Fin (2 * h + 1) := Equiv.sumCongr e0 (Equiv.refl _)
  choose D hD using hdiag
  refine diagonals1 (by omega) (by omega) (by omega) (ZMod.card _) S (Sum.inl 2) 0 1 hS e
    (fun b c => D (e0.symm b) c) ?_ 0 7 ⟨0, rfl⟩ hreach ⟨e0 2, rfl⟩ ?_ ?_
  · intro b c
    exact hD _ _
  · obtain ⟨b, hb⟩ := hw1
    exact ⟨e0 b, by rw [hb]; rfl⟩
  · obtain ⟨b, hb⟩ := hw2
    exact ⟨e0 b, by rw [hb]; rfl⟩

/-- Section 3, `l = m + 1`: a rotation system of `K_{m+1,m,m-2}` with all faces triangles
and quadrangles. -/
theorem gap_plus (h : ℕ) (hh : 4 ≤ h) :
    ∃ R : Rot (2 * h + 3 + 1) (2 * h + 3) (2 * h + 1),
      2 * R.faces = (2 * h + 3 + 1) * ((2 * h + 3) + (2 * h + 1)) +
        2 * ((2 * h + 3) * (2 * h + 1)) := by
  obtain ⟨S, hS, -, hdiag, ⟨z, c₀, p1, p2, p3, p4, q1, q2, q3⟩, -, -⟩ := gap_system h hh
  have hcard : Fintype.card (ZMod (2 * h + 3) ⊕ Fin (2 * h + 1)) =
      (2 * h + 3) + (2 * h + 1) := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  have i2 : (S.a 0)^[2] (Sum.inl 0) = Sum.inl 1 := by
    show S.a 0 (S.a 0 (Sum.inl 0)) = Sum.inl 1
    rw [p2, p3]
  have i3 : (S.a 0)^[3] (Sum.inl 0) = Sum.inl 2 := by
    show S.a 0 (S.a 0 (S.a 0 (Sum.inl 0))) = Sum.inl 2
    rw [p2, p3, p4]
  have iz : (S.a 0)^[Fintype.card (ZMod (2 * h + 3) ⊕ Fin (2 * h + 1)) - 1]
      (Sum.inl 0) = z := gapf_pred (S.a 0) (hS.acyc 0) _ z p1
  obtain ⟨S', hS', hsurv⟩ := Sys.repair S 0 1 (Sum.inl 0) (by rw [i3]; exact hS)
    (by rw [hcard]; omega) (by rw [hcard]; omega) (by rw [iz, i2]; exact q1)
    (by rw [i2, p2]; exact q2) (by rw [i3, p2]; exact q3)
  have hd' : ∀ (b : ZMod (2 * h + 3)) (c : Fin (2 * h + 1)),
      ∃ r' : Option (ZMod (2 * h + 3)), S'.a r' (Sum.inl b) = Sum.inr c := by
    intro b c
    obtain ⟨r, hr⟩ := hdiag b c
    obtain ⟨r', hr'⟩ := hsurv r (Sum.inl b)
    exact ⟨r', by rw [hr', hr]⟩
  let e0 : ZMod (2 * h + 3) ≃ Fin (2 * h + 3) := Fintype.equivFinOfCardEq (ZMod.card _)
  let e : ZMod (2 * h + 3) ⊕ Fin (2 * h + 1) ≃
      Fin (2 * h + 3) ⊕ Fin (2 * h + 1) := Equiv.sumCongr e0 (Equiv.refl _)
  choose D hD using hd'
  refine diagonals (by omega) (by omega) (by omega)
    (by rw [Fintype.card_option, ZMod.card]) S' hS' e (fun b c => D (e0.symm b) c) ?_
  intro b c
  exact hD _ _

/-- From `l = m` and `l = m + 1` to every `l ≥ m`. -/
private theorem gapf_all {l m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l)
    (hs : (m + n) % 2 = 0) (hb : ∃ R : Rot m m n, IsMin R)
    (hp : ∃ R : Rot (m + 1) m n, IsMin R) : ∃ R : Rot l m n, IsMin R := by
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (l - m)
  · obtain rfl : l = m + 2 * j := by omega
    obtain ⟨R, hR⟩ := hb
    exact isMin_extend_many hn hnm le_rfl hs R hR j
  · obtain rfl : l = m + 1 + 2 * j := by omega
    obtain ⟨R, hR⟩ := hp
    exact isMin_extend_many hn hnm (by omega) hs R hR j

/-- White's value is reached for `l ≥ m = n + 2`, `n ≥ 3` odd. -/
theorem isMin_gap (l m n : ℕ) (hn : 3 ≤ n) (hml : m ≤ l) (hn2 : n % 2 = 1)
    (hmn : m = n + 2) : ∃ R : Rot l m n, IsMin R := by
  subst hmn
  refine gapf_all (by omega) (by omega) hml (by omega) ?_ ?_
  · by_cases h3 : n = 3
    · subst h3
      obtain ⟨R, hR⟩ := seed_5_5
      exact ⟨R, isMin_of_tight1 (by omega) (by omega) le_rfl R (by norm_num) hR⟩
    by_cases h5 : n = 5
    · subst h5
      obtain ⟨R, hR⟩ := seed_7_7
      exact ⟨R, isMin_of_tight1 (by omega) (by omega) le_rfl R (by norm_num) hR⟩
    by_cases h7 : n = 7
    · subst h7
      obtain ⟨R, hR⟩ := seed_9_9
      exact ⟨R, isMin_of_tight1 (by omega) (by omega) le_rfl R (by norm_num) hR⟩
    obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h + 1 := ⟨n / 2, by omega⟩
    have hh : 4 ≤ h := by omega
    obtain ⟨R, hR⟩ := gap_base h hh
    rw [show 2 * h + 1 + 2 = 2 * h + 3 by omega]
    refine ⟨R, isMin_of_tight1 (by omega) (by omega) le_rfl R ?_ hR⟩
    rw [show (2 * h + 3 - 2) * (2 * h + 3 + (2 * h + 1) - 2) =
      4 * (2 * h * h + 2 * h) + 2 by
        rw [show 2 * h + 3 - 2 = 2 * h + 1 by omega,
          show 2 * h + 3 + (2 * h + 1) - 2 = 4 * h + 2 by omega]; ring]
    omega
  · by_cases h3 : n = 3
    · subst h3
      obtain ⟨R, hR⟩ := seed_6_5
      exact ⟨R, isMin_of_tight (by omega) (by omega) (by omega) R (by norm_num) hR⟩
    by_cases h5 : n = 5
    · subst h5
      obtain ⟨R, hR⟩ := seed_8_7
      exact ⟨R, isMin_of_tight (by omega) (by omega) (by omega) R (by norm_num) hR⟩
    by_cases h7 : n = 7
    · subst h7
      obtain ⟨R, hR⟩ := seed_10_9
      exact ⟨R, isMin_of_tight (by omega) (by omega) (by omega) R (by norm_num) hR⟩
    obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h + 1 := ⟨n / 2, by omega⟩
    have hh : 4 ≤ h := by omega
    obtain ⟨R, hR⟩ := gap_plus h hh
    rw [show 2 * h + 1 + 2 = 2 * h + 3 by omega]
    refine ⟨R, isMin_of_tight (by omega) (by omega) (by omega) R ?_ hR⟩
    rw [show (2 * h + 3 + 1 - 2) * (2 * h + 3 + (2 * h + 1) - 2) =
      4 * (2 * h * h + 3 * h + 1) by
        rw [show 2 * h + 3 + 1 - 2 = 2 * h + 2 by omega,
          show 2 * h + 3 + (2 * h + 1) - 2 = 4 * h + 2 by omega]; ring]
    omega

end WhiteGenus
