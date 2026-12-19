import conjectures.white_genus.OddKCert
import conjectures.white_genus.Repair
import conjectures.white_genus.Extend

/-!
# The case `m`, `n` odd, `n ≥ 3`, `m ≥ n + 6`, `4 ∣ m + n` (PROOF.md, section 2 with `k` odd)

`m = 2 h + 1`, `n = m - 2 k`, `k` odd, `3 ≤ k ≤ h - 1`. `ok_system` gives the switched
translated system `S`: a split system (the rows around the residue `2` form two cycles, one
through the row `0` and one through the row `1`).

* `l = m` (`sec2_odd_base`): `diagonals1` with `r₁ = 0` and `r₂ = -1` gives a rotation system
  of `K_{m,m,n}` whose faces are triangles and quadrangles of the right kinds and one octagon;
  `(m - 2) (m + n - 2) ≡ 2 (mod 4)`, so this is White's value (`isMin_of_tight1`).
* `l = m + 1` (`sec2_odd_plus`): rows `0` and `1` have the pattern that `Sys.repair` needs
  (`x₀ = 0`, `x₁ = c₀`, `x₂ = 1`, `x₃ = 2`, and `z` just before `x₀`); the repaired system has
  `m + 1` rows, is good, and keeps every step of `S`, so `diagonals` applies;
  `(m - 1) (m + n - 2) ≡ 0 (mod 4)` (`isMin_of_tight`).
* `isMin_extend_many` (two more rows at a time) gives every `l ≥ m`.
-/

open Function

namespace WhiteGenus

/-- In a cyclic list of all the elements of a finite type, the element before `x` is reached
from `x` in `card - 1` steps. -/
private theorem okf_pred {σ : Type} [Fintype σ] (f : σ → σ)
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

/-- Section 2, `k` odd, `l = m`: a rotation system of `K_{m,m,n}` with one octagon. -/
theorem sec2_odd_base (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) :
    ∃ R : Rot (2 * h + 1) (2 * h + 1) (2 * h + 1 - 2 * k),
      2 * R.faces + 2 = (2 * h + 1) * ((2 * h + 1) + (2 * h + 1 - 2 * k)) +
        2 * ((2 * h + 1) * (2 * h + 1 - 2 * k)) := by
  obtain ⟨S, hS, hreach, hdiag, -, hw1, hw2⟩ := ok_system h k hk hk3 hko
  let e0 : ZMod (2 * h + 1) ≃ Fin (2 * h + 1) := Fintype.equivFinOfCardEq (ZMod.card _)
  let e : ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k) ≃
      Fin (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k) := Equiv.sumCongr e0 (Equiv.refl _)
  choose D hD using hdiag
  refine diagonals1 (by omega) (by omega) (by omega) (ZMod.card _) S (Sum.inl 2) 0 1 hS e
    (fun b c => D (e0.symm b) c) ?_ 0 (-1) ⟨0, rfl⟩ hreach ⟨e0 2, rfl⟩ ?_ ?_
  · intro b c
    exact hD _ _
  · obtain ⟨b, hb⟩ := hw1
    exact ⟨e0 b, by rw [hb]; rfl⟩
  · obtain ⟨b, hb⟩ := hw2
    exact ⟨e0 b, by rw [hb]; rfl⟩

/-- Section 2, `k` odd, `l = m + 1`: a rotation system of `K_{m+1,m,n}` with all faces
triangles and quadrangles. -/
theorem sec2_odd_plus (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) :
    ∃ R : Rot (2 * h + 1 + 1) (2 * h + 1) (2 * h + 1 - 2 * k),
      2 * R.faces = (2 * h + 1 + 1) * ((2 * h + 1) + (2 * h + 1 - 2 * k)) +
        2 * ((2 * h + 1) * (2 * h + 1 - 2 * k)) := by
  obtain ⟨S, hS, -, hdiag, ⟨z, c₀, p1, p2, p3, p4, q1, q2, q3⟩, -, -⟩ :=
    ok_system h k hk hk3 hko
  have hcard : Fintype.card (ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k)) =
      (2 * h + 1) + (2 * h + 1 - 2 * k) := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  have i2 : (S.a 0)^[2] (Sum.inl 0) = Sum.inl 1 := by
    show S.a 0 (S.a 0 (Sum.inl 0)) = Sum.inl 1
    rw [p2, p3]
  have i3 : (S.a 0)^[3] (Sum.inl 0) = Sum.inl 2 := by
    show S.a 0 (S.a 0 (S.a 0 (Sum.inl 0))) = Sum.inl 2
    rw [p2, p3, p4]
  have iz : (S.a 0)^[Fintype.card (ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k)) - 1]
      (Sum.inl 0) = z := okf_pred (S.a 0) (hS.acyc 0) _ z p1
  obtain ⟨S', hS', hsurv⟩ := Sys.repair S 0 1 (Sum.inl 0) (by rw [i3]; exact hS)
    (by rw [hcard]; omega) (by rw [hcard]; omega) (by rw [iz, i2]; exact q1)
    (by rw [i2, p2]; exact q2) (by rw [i3, p2]; exact q3)
  have hd' : ∀ (b : ZMod (2 * h + 1)) (c : Fin (2 * h + 1 - 2 * k)),
      ∃ r' : Option (ZMod (2 * h + 1)), S'.a r' (Sum.inl b) = Sum.inr c := by
    intro b c
    obtain ⟨r, hr⟩ := hdiag b c
    obtain ⟨r', hr'⟩ := hsurv r (Sum.inl b)
    exact ⟨r', by rw [hr', hr]⟩
  let e0 : ZMod (2 * h + 1) ≃ Fin (2 * h + 1) := Fintype.equivFinOfCardEq (ZMod.card _)
  let e : ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k) ≃
      Fin (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k) := Equiv.sumCongr e0 (Equiv.refl _)
  choose D hD using hd'
  refine diagonals (by omega) (by omega) (by omega)
    (by rw [Fintype.card_option, ZMod.card]) S' hS' e (fun b c => D (e0.symm b) c) ?_
  intro b c
  exact hD _ _

/-- White's value is reached for `l ≥ m ≥ n + 6`, `n ≥ 3`, `m` and `n` odd, `4 ∣ m + n`. -/
theorem isMin_odd_k (l m n : ℕ) (hn : 3 ≤ n) (hml : m ≤ l) (hm2 : m % 2 = 1)
    (hn2 : n % 2 = 1) (h4 : (m + n) % 4 = 0) (hk : n + 6 ≤ m) :
    ∃ R : Rot l m n, IsMin R := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h + 1 := ⟨m / 2, by omega⟩
  obtain ⟨k, hkn⟩ : ∃ k, n = 2 * h + 1 - 2 * k := ⟨(2 * h + 1 - n) / 2, by omega⟩
  have hk1 : k + 1 ≤ h := by omega
  have hk3 : 3 ≤ k := by omega
  have hko : k % 2 = 1 := by omega
  subst hkn
  obtain ⟨a, ha⟩ : ∃ a, (2 * h + 1) + (2 * h + 1 - 2 * k) - 2 = 4 * a + 2 :=
    ⟨((2 * h + 1) + (2 * h + 1 - 2 * k) - 2) / 4, by omega⟩
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (l - (2 * h + 1))
  · obtain rfl : l = 2 * h + 1 + 2 * j := by omega
    obtain ⟨R, hR⟩ := sec2_odd_base h k hk1 hk3 hko
    have h42 : ((2 * h + 1 - 2) * ((2 * h + 1) + (2 * h + 1 - 2 * k) - 2)) % 4 = 2 := by
      obtain ⟨c, hc⟩ : ∃ c, 2 * h + 1 - 2 = 2 * c + 1 := ⟨h - 1, by omega⟩
      rw [ha, hc, show (2 * c + 1) * (4 * a + 2) = 4 * (2 * a * c + c + a) + 2 by ring,
        Nat.mul_add_mod]
    have hmin : IsMin R := isMin_of_tight1 (by omega) (by omega) le_rfl R h42 hR
    exact isMin_extend_many (by omega) (by omega) le_rfl (by omega) R hmin j
  · obtain rfl : l = 2 * h + 1 + 1 + 2 * j := by omega
    obtain ⟨R, hR⟩ := sec2_odd_plus h k hk1 hk3 hko
    have h40 : ((2 * h + 1 + 1 - 2) * ((2 * h + 1) + (2 * h + 1 - 2 * k) - 2)) % 4 = 0 := by
      rw [ha, show 2 * h + 1 + 1 - 2 = 2 * h by omega,
        show 2 * h * (4 * a + 2) = 4 * (h * (2 * a + 1)) by ring, Nat.mul_mod_right]
    have hmin : IsMin R := isMin_of_tight (by omega) (by omega) (by omega) R h40 hR
    exact isMin_extend_many (by omega) (by omega) (by omega) (by omega) R hmin j

end WhiteGenus
