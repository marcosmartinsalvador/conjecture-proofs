import conjectures.white_genus.Ringel
import conjectures.white_genus.QuadThree
import conjectures.white_genus.QuadOne
import conjectures.white_genus.QuadTop

/-!
# The case `4 ∣ m`, `n` odd, `n ≥ 3`, `l ≥ m + 2` (PROOF.md, section 8)

For `4 ∣ m` the number `m (m + n - 2)` is divisible by four, so a rotation system of
`K_{m+2,m,n}` with `(m + 2) (m + n) / 2 + m n` faces (every face a triangle or a quadrangle, a
"tight" system) has White's genus, and by `isMin_from_tight` (the diamond sum with the maps of
complete bipartite graphs, `Ringel.lean`) it gives White's value for every `l ≥ m + 2`.

The tight systems of `K_{m+2,m,n}` come from a split list on `ZMod m` and the repair that adds
two rows (`NatSplit.lean`, `Repair2.lean`):

* `n ≡ 3 (mod 4)`: `quad_three` (`QuadThree.lean`);
* `n ≡ 1 (mod 4)`, `n ≤ m - 7`: `quad_one` (`QuadOne.lean`);
* `n = m - 3`: `quad_top` (`QuadTop.lean`).

The two remaining values `l = m` and `l = m + 1` of section 8 are in `Sec8Low.lean`.
-/

namespace WhiteGenus

/-- A list with the conditions of section 8 for `4 ∣ m` and odd `n` with `3 ≤ n ≤ m`. -/
theorem sec8_split (m n : ℕ) (hm : m % 4 = 0) (hn2 : n % 2 = 1) (hn : 3 ≤ n) (hnm : n ≤ m) :
    HasSplit m n := by
  rcases Nat.lt_or_ge (n % 4) 2 with h1 | h1
  · have hn4 : n % 4 = 1 := by omega
    rcases Nat.lt_or_ge (n + 3) m with h3 | h3
    · exact quad_one_split m n hm hn4 (by omega) (by omega)
    · exact quad_top_split m n hm (by omega) (by omega)
  · exact quad_three_split m n hm (by omega) hnm

/-- A tight rotation system of `K_{m+2,m,n}` for `4 ∣ m` and odd `n` with `3 ≤ n ≤ m`. -/
theorem sec8_tight (m n : ℕ) (hm : m % 4 = 0) (hn2 : n % 2 = 1) (hn : 3 ≤ n) (hnm : n ≤ m) :
    ∃ R : Rot (m + 2) m n, 2 * R.faces = (m + 2) * (m + n) + 2 * (m * n) :=
  (sec8_split m n hm hn2 hn hnm).tight2 hn2 hn

/-- White's value is reached for `l ≥ m + 2`, `m ≥ n ≥ 3`, `4 ∣ m`, `n` odd. -/
theorem isMin_sec8_high (l m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hml : m + 2 ≤ l)
    (hm : m % 4 = 0) (hn2 : n % 2 = 1) : ∃ R : Rot l m n, IsMin R := by
  obtain ⟨R, hR⟩ := sec8_tight m n hm hn2 hn hnm
  have h4 : ((m + 2 - 2) * (m + n - 2)) % 4 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, m = 4 * a := ⟨m / 4, by omega⟩
    rw [Nat.add_sub_cancel, ha, Nat.mul_assoc, Nat.mul_mod_right]
  exact isMin_from_tight (by omega) hnm (by omega) (by omega) (by omega) R hR h4 l hml

end WhiteGenus
