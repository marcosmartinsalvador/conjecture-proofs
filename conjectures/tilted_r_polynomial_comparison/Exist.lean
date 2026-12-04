import conjectures.tilted_r_polynomial_comparison.Order

/-!
# Existence of `a` with `u ≲_a v` (GGG `thm:lesssim-exist`, Thm 3.12; C4 of PROOF.md)

By `lessA_iff` one needs, for every `j : Fin n`, a point `r` that is lowest both for the
lattice path of the prefixes of length `j` and for that of length `j + 1`; then `a j := r`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### Auxiliary facts -/

private theorem cnt_self (X : Finset (Fin n)) : cnt X n = X.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem fun x _ => x.isLt]

private theorem cnt_insert_of_not_mem (X : Finset (Fin n)) (x : Fin n) (hx : x ∉ X) (m : ℕ) :
    (cnt (insert x X) m : ℤ) = cnt X m + if x.val < m then 1 else 0 := by
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun h' => hx (Finset.mem_filter.1 h').1]
    push_cast
    ring
  · simp

/-- If `g - f` takes its values in an interval of length `1`, a maximiser of `f + g` on a set
maximises both `f` and `g` there. -/
private theorem max_sum_max_both (f g : ℕ → ℤ) (hD : ∀ m m' : ℕ, (g m - f m) - (g m' - f m') ≤ 1)
    (r : ℕ) (hmax : ∀ m ≤ n, f m + g m ≤ f r + g r) :
    (∀ m ≤ n, f m ≤ f r) ∧ (∀ m ≤ n, g m ≤ g r) := by
  constructor
  · intro m hm
    have h1 := hmax m hm
    have h2 := hD r m
    by_contra h
    omega
  · intro m hm
    have h1 := hmax m hm
    have h2 := hD m r
    by_contra h
    omega

/-- Consecutive prefix paths share a lowest point (GGG, proof of `thm:lesssim-exist`).

Proof sketch: write `x = u_j`, `y = v_j` (the values added at position `j`), and
`ht_j(m) = cnt (u[j]) m - cnt (v[j]) m`, so `ht_{j+1}(m) = ht_j(m) + [x < m] - [y < m]`.
If `x = y` the paths agree. If `x < y`, `ht_{j+1} = ht_j + 1` on `(x, y]` and `= ht_j`
elsewhere: a lowest point of `ht_j` outside `(x, y]` is lowest for `ht_{j+1}`; if all lowest
points of `ht_j` lie in `(x, y]`, every other point of `ht_j` is at least `min + 1`, so a lowest
point of `ht_j` is lowest for `ht_{j+1}`. If `x > y`, the same with the roles of `j` and
`j + 1` exchanged. (For `j = 0` the path of length `0` is flat; points are taken in
`Fin n`, the height after `n` steps being `0` like after `0` steps.) -/
theorem exists_common_low (u v : Perm n) (j : Fin n) :
    ∃ r : Fin n, IsLow r (pre u j.val) (pre v j.val) ∧
      IsLow r (pre u (j.val + 1)) (pre v (j.val + 1)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  set f : ℕ → ℤ := fun m => (cnt (pre v j.val) m : ℤ) - cnt (pre u j.val) m with hf
  set g : ℕ → ℤ := fun m => (cnt (pre v (j.val + 1)) m : ℤ) - cnt (pre u (j.val + 1)) m
    with hg
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image (univ : Finset (Fin n))
    (fun m : Fin n => f m.val + g m.val) ⟨j, mem_univ _⟩
  -- the difference `g - f` takes values in an interval of length `1`
  have hD : ∀ m m' : ℕ, (g m - f m) - (g m' - f m') ≤ 1 := by
    intro m m'
    have e : ∀ m : ℕ, g m - f m =
        (if (v j).val < m then (1 : ℤ) else 0) - (if (u j).val < m then (1 : ℤ) else 0) := by
      intro m
      simp only [hf, hg, pre_succ, cnt_insert_of_not_mem _ _ (not_mem_pre_self _ _)]
      ring
    rw [e m, e m']
    split_ifs <;> omega
  -- the sum `f + g` is maximal at `r` among all `m ≤ n`
  have hcard : ∀ k : ℕ, (pre u k).card = (pre v k).card := fun k => by
    rw [card_pre, card_pre]
  have hmax : ∀ m ≤ n, f m + g m ≤ f r.val + g r.val := by
    intro m hm
    rcases Nat.lt_or_ge m n with h | h
    · exact hr ⟨m, h⟩ (mem_univ _)
    · have hm' : m = n := le_antisymm hm h
      have h0 := hr ⟨0, hn⟩ (mem_univ _)
      have e0 : f 0 + g 0 = 0 := by simp [hf, hg, cnt_zero]
      have en : f m + g m = 0 := by
        simp only [hf, hg, hm', cnt_self, hcard]
        ring
      simp only at h0
      omega
  have key := max_sum_max_both f g hD r.val hmax
  refine ⟨r, (isLow_iff_le _ _ _).2 fun m hm => key.1 m hm,
    (isLow_iff_le _ _ _).2 fun m hm => key.2 m hm⟩

/-- GGG `thm:lesssim-exist` (Thm 3.12): every pair is comparable for some `a`. (Choose `a j`
by `exists_common_low` and apply `lessA_iff`.) -/
theorem exists_lessA (u v : Perm n) : ∃ a : Fin n → Fin n, lessA a u v := by
  choose a ha using exists_common_low u v
  exact ⟨a, (lessA_iff a u v).2 ha⟩

end TiltedCore
