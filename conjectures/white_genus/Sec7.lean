import conjectures.white_genus.Ringel
import conjectures.white_genus.HalfOne
import conjectures.white_genus.HalfThree

/-!
# The case `m ≡ 2 (mod 4)`, `n` odd, `n ≥ 3` (PROOF.md, section 7)

For `m ≡ 2 (mod 4)` the number `(m - 2) (m + n - 2)` is divisible by four, so a rotation system
of `K_{m,m,n}` with `m (m + n) / 2 + m n` faces (every face a triangle or a quadrangle, a
"tight" system) has White's genus, and by `isMin_from_tight` (the diamond sum with the maps of
complete bipartite graphs, `Ringel.lean`) it gives White's value for every `l ≥ m`.

The tight systems:

* `n ≡ 3 (mod 4)`: `half_three` (`HalfThree.lean`);
* `n ≡ 1 (mod 4)`, `m ≥ 10`: `half_one` (`HalfOne.lean`);
* `m = 6`, `n = 5`: the explicit map below (the output of `rotations.py` for `6, 6, 5`;
  `63` faces: `60` triangles and `3` quadrangles), checked by `decide +kernel` with the tool
  of `Seeds.lean`.
-/

namespace WhiteGenus

def seedL6_6_5 : List (List ℕ) :=
  [[6,15,9,16,7,13,8,14,11,10,12],[6,13,7,15,12,10,14,9,11,8,16],[6,16,13,10,15,8,12,9,14,7,11],[6,11,14,10,13,9,12,7,16,8,15],[6,14,8,11,7,12,15,10,16,9,13],[6,12,8,13,16,10,11,9,15,7,14],[0,12,5,14,4,13,1,16,2,11,3,15],[0,16,3,12,4,11,2,14,5,15,1,13],[0,13,5,12,2,15,3,16,1,11,4,14],[0,15,5,11,1,14,2,12,3,13,4,16],[0,11,5,16,4,15,2,13,3,14,1,12],[0,3,6,2,7,4,8,1,9,5,10],[1,4,7,3,9,2,8,5,6,0,10],[2,5,8,0,7,1,6,4,9,3,10],[3,0,8,4,6,5,7,2,9,1,10],[4,1,7,5,9,0,6,3,8,2,10],[5,2,6,1,8,3,7,0,9,4,10]]

/-- A rotation system of `K_{6,6,5}`. -/
def seedR6_6_5 : Rot 6 6 5 :=
  seedMk 6 6 5 (by norm_num) seedL6_6_5 (by decide +kernel) (by decide +kernel)

theorem seedR6_6_5_faces : seedR6_6_5.faces = 63 :=
  seed_faces seedR6_6_5 63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seed_6_6_5 : ∃ R : Rot 6 6 5, 2 * R.faces = 6 * (6 + 5) + 2 * (6 * 5) :=
  ⟨seedR6_6_5, by rw [seedR6_6_5_faces]⟩

/-- A tight rotation system of `K_{m,m,n}` for `m ≡ 2 (mod 4)` and odd `n` with `3 ≤ n ≤ m`. -/
theorem sec7_tight (m n : ℕ) (hm : m % 4 = 2) (hn2 : n % 2 = 1) (hn : 3 ≤ n) (hnm : n ≤ m) :
    ∃ R : Rot m m n, 2 * R.faces = m * (m + n) + 2 * (m * n) := by
  rcases Nat.lt_or_ge (n % 4) 2 with h1 | h1
  · have hn4 : n % 4 = 1 := by omega
    rcases Nat.lt_or_ge m 10 with h10 | h10
    · obtain rfl : m = 6 := by omega
      obtain rfl : n = 5 := by omega
      exact seed_6_6_5
    · exact half_one m n hm h10 hn4 (by omega) hnm
  · exact half_three m n hm (by omega) hnm

/-- White's value is reached for `l ≥ m ≥ n ≥ 3`, `m ≡ 2 (mod 4)`, `n` odd. -/
theorem isMin_sec7 (l m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hm : m % 4 = 2)
    (hn2 : n % 2 = 1) : ∃ R : Rot l m n, IsMin R := by
  obtain ⟨R, hR⟩ := sec7_tight m n hm hn2 hn hnm
  have h4 : ((m - 2) * (m + n - 2)) % 4 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, m - 2 = 4 * a := ⟨(m - 2) / 4, by omega⟩
    rw [ha, Nat.mul_assoc, Nat.mul_mod_right]
  exact isMin_from_tight (by omega) hnm le_rfl (by omega) (by omega) R hR h4 l hml

end WhiteGenus
