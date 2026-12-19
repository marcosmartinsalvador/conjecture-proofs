import conjectures.white_genus.Sec8
import conjectures.white_genus.SplitC
import conjectures.white_genus.DiagHex
import conjectures.white_genus.Repair3

/-!
# The case `4 ∣ m`, `n` odd, `n ≥ 3`: the values `l = m` and `l = m + 1` (PROOF.md, section 8)

`Sec8.lean` gives White's value for `l ≥ m + 2` from a split list on `ZMod m` (`HasSplit m n`)
repaired with two more rows. The same lists give the two remaining values of `l`.

* `l = m` (`HasSplit.tightC`): the split list itself, joined at the closing mark by
  `diagonals1C` (`SplitC.lean`). One face is a hexagon, so `2 F + 2 = m (m + n) + 2 m n`, which
  is White's value because `(m - 2)(m + n - 2) ≡ 2 (mod 4)`.
* `l = m + 1`, `n ≡ 1 (mod 4)`: the diamond sum of the system for `l = m` with a map of
  `K_{3, m+n}` (`isMin_dsum`): the defects `2` and `1` add up to the allowed `3`.
* `l = m + 1`, `n ≡ 3 (mod 4)` (`HasSplit.tight3`): the repair with one more row and one
  hexagonal face (`Sys.repair3`, `Repair3.lean`) and `diagonalsHex` (`DiagHex.lean`):
  `2 F + 1 = (m + 1)(m + n) + 2 m n`, the allowed defect `1`.

Together with `isMin_sec8_high` this is section 8 in full: `isMin_sec8`.
-/

namespace WhiteGenus

namespace NatTrans0

variable {M n : ℕ} [NeZero M]

/-- A list with the conditions `IsSplit`: a rotation system of `K_{M,M,n}` with one hexagon
and triangles and quadrangles otherwise. -/
theorem tightC (D : NatTrans0 M n) (H : D.IsSplit) (hn : 1 ≤ n) :
    ∃ R : Rot M M n, 2 * R.faces + 2 = M * (M + n) + 2 * (M * n) := by
  classical
  have h4 := H.four
  let e0 : ZMod M ≃ Fin M := Fintype.equivFinOfCardEq (ZMod.card M)
  let e : ZMod M ⊕ Fin n ≃ Fin M ⊕ Fin n := Equiv.sumCongr e0 (Equiv.refl _)
  let Dd : Fin M → Fin n → ZMod M :=
    fun b c => e0.symm b - D.toTransData0.P (D.toTransData0.mpos c)
  have hD : ∀ (b : Fin M) (c : Fin n),
      D.toTransData0.sys.a (Dd b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c) := by
    intro b c
    show D.toTransData0.sys.a (e0.symm b - D.toTransData0.P (D.toTransData0.mpos c))
      (Sum.inl (e0.symm b)) = Sum.inr c
    exact D.toTransData0.diag _ _
  have hl : Fintype.card (ZMod M) = M := ZMod.card M
  refine diagonals1C hn (by omega) (by omega) hl D.toTransData0.sys (Sum.inr (c0 D H)) 0 1
    (split_sys D H) e Dd hD (c0 D H) rfl (e0 2) (e0 3) ⟨0, ?_⟩ ⟨0, ?_⟩
  · show (0 : ZMod M) = e0.symm (e0 2) - D.toTransData0.P (D.toTransData0.mpos (c0 D H))
    rw [Equiv.symm_apply_apply, P_c0 D H]; ring
  · show (1 : ZMod M) = e0.symm (e0 3) - D.toTransData0.P (D.toTransData0.mpos (c0 D H))
    rw [Equiv.symm_apply_apply, P_c0 D H]; ring

/-- A list with the conditions `IsSplit` and `M + n ≡ 3 (mod 4)`: a rotation system of
`K_{M+1,M,n}` with one hexagon of weight three and triangles and quadrangles otherwise. -/
theorem tight3 (D : NatTrans0 M n) (H : D.IsSplit) (hs : (M + n) % 4 = 3) (hn3 : 3 ≤ n) :
    ∃ R : Rot (M + 1) M n, 2 * R.faces + 1 = (M + 1) * (M + n) + 2 * (M * n) := by
  classical
  have h4 := H.four
  obtain ⟨e1, e4, e3, f1, f2, f3⟩ := pattern_sys D H
  have hcard : Fintype.card (ZMod M ⊕ Fin n) = M + n := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  obtain ⟨S', hac, hmc, hx1, hx2, hx3, hq, hsurv⟩ :=
    Sys.repair3 D.toTransData0.sys 0 1 (Sum.inl 2)
      (by rw [e1]; exact split_sys D H)
      (by rw [hcard]; exact hs) (by rw [hcard]; omega)
      (by rw [e1, e4]; exact f1) (by rw [e4, e3]; exact f2) (by rw [e3]; exact f3)
  let e0 : ZMod M ≃ Fin M := Fintype.equivFinOfCardEq (ZMod.card M)
  let e : ZMod M ⊕ Fin n ≃ Fin M ⊕ Fin n := Equiv.sumCongr e0 (Equiv.refl _)
  have hD : ∀ (b : Fin M) (c : Fin n), ∃ r' : Option (ZMod M),
      S'.a r' (e.symm (Sum.inl b)) = e.symm (Sum.inr c) ∧
        d1_Q S' r' (e.symm (Sum.inr c)) := by
    intro b c
    obtain ⟨r', hr', hq'⟩ := hsurv (e0.symm b - D.toTransData0.P (D.toTransData0.mpos c))
      (Sum.inl (e0.symm b))
    have hdiag : D.toTransData0.sys.a (e0.symm b - D.toTransData0.P (D.toTransData0.mpos c))
        (Sum.inl (e0.symm b)) = Sum.inr c := D.toTransData0.diag _ _
    rw [hdiag] at hr' hq'
    exact ⟨r', hr', hq'⟩
  choose Dd hDd using hD
  have hl : Fintype.card (Option (ZMod M)) = M + 1 := by
    rw [Fintype.card_option, ZMod.card]
  have h01 : (0 : ZMod M) ≠ 1 := (split_sys D H).sep 0
  exact diagonalsHex (by omega) (by omega) (by omega) hl S' hac hmc (some 1) (some 0) none
    (D.toTransData0.sys.a 0 (Sum.inl 2)) ((D.toTransData0.sys.a 0)^[4] (Sum.inl 2))
    ((D.toTransData0.sys.a 0)^[5] (Sum.inl 2))
    (fun h => h01 (Option.some.inj h).symm) (by simp) (by simp) hx1 hx2 hx3 hq e Dd
    (fun b c => (hDd b c).1) (fun b c => (hDd b c).2)

end NatTrans0

theorem HasSplit.tightC {M n : ℕ} (h : HasSplit M n) (hn : 1 ≤ n) :
    ∃ R : Rot M M n, 2 * R.faces + 2 = M * (M + n) + 2 * (M * n) := by
  obtain ⟨_, D, H⟩ := h
  exact NatTrans0.tightC D H hn

theorem HasSplit.tight3 {M n : ℕ} (h : HasSplit M n) (hs : (M + n) % 4 = 3) (hn3 : 3 ≤ n) :
    ∃ R : Rot (M + 1) M n, 2 * R.faces + 1 = (M + 1) * (M + n) + 2 * (M * n) := by
  obtain ⟨_, D, H⟩ := h
  exact NatTrans0.tight3 D H hs hn3

/-- White's value is reached for `l = m`, `m ≥ n ≥ 3`, `4 ∣ m`, `n` odd. -/
theorem isMin_sec8_m (m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hm : m % 4 = 0)
    (hn2 : n % 2 = 1) : ∃ R : Rot m m n, IsMin R := by
  obtain ⟨R, hR⟩ := (sec8_split m n hm hn2 hn hnm).tightC (by omega)
  refine ⟨R, isMin_of_tight1 (by omega) hnm le_rfl R ?_ hR⟩
  have h1 : (m - 2) % 4 = 2 := by omega
  have h2 : (m + n - 2) % 4 = 1 ∨ (m + n - 2) % 4 = 3 := by omega
  rw [Nat.mul_mod, h1]
  rcases h2 with h2 | h2 <;> rw [h2]

/-- White's value is reached for `l = m + 1`, `m ≥ n ≥ 3`, `4 ∣ m`, `n` odd. -/
theorem isMin_sec8_m1 (m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hm : m % 4 = 0)
    (hn2 : n % 2 = 1) : ∃ R : Rot (m + 1) m n, IsMin R := by
  have hsp := sec8_split m n hm hn2 hn hnm
  rcases Nat.lt_or_ge (n % 4) 2 with h1 | h1
  · -- `n ≡ 1 (mod 4)`: diamond sum of the system for `l = m` with a map of `K_{3, m+n}`
    obtain ⟨R, hR⟩ := hsp.tightC (by omega)
    apply isMin_dsum (by omega) hnm le_rfl (by omega) (by omega) R 2 (by omega) 1 le_rfl
    rw [dmin_mod, dmin_mod]
    have a1 : (1 + 2 - 2) % 4 = 1 := by norm_num
    have a2 : (m + n - 2) % 4 = 3 := by omega
    have a3 : (m + 1 - 2) % 4 = 3 := by omega
    rw [a1, a2, a3]
  · -- `n ≡ 3 (mod 4)`: one more row and one hexagonal face
    obtain ⟨R, hR⟩ := hsp.tight3 (by omega) hn
    refine ⟨R, isMin_of_defect (by omega) hnm (by omega) R ?_⟩
    have hd : dmin (m + 1) (m + n) = 1 := by
      rw [dmin_mod]
      have a2 : (m + n - 2) % 4 = 1 := by omega
      have a3 : (m + 1 - 2) % 4 = 3 := by omega
      rw [a2, a3]
    rw [hd]
    omega

/-- Section 8 in full: White's value is reached for `l ≥ m ≥ n ≥ 3`, `4 ∣ m`, `n` odd. -/
theorem isMin_sec8 (l m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hml : m ≤ l)
    (hm : m % 4 = 0) (hn2 : n % 2 = 1) : ∃ R : Rot l m n, IsMin R := by
  rcases Nat.lt_or_ge l (m + 2) with h | h
  · rcases Nat.eq_or_lt_of_le hml with rfl | h'
    · exact isMin_sec8_m m n hn hnm hm hn2
    · obtain rfl : l = m + 1 := by omega
      exact isMin_sec8_m1 m n hn hnm hm hn2
  · exact isMin_sec8_high l m n hn hnm h hm hn2

end WhiteGenus
