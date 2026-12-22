import conjectures.white_genus.FoldFace
import conjectures.white_genus.Ringel

/-!
# From packed tables to the defect of rotation systems

`Good a m n d`: some rotation system of `K_{a,m,n}` has `2 F ≥ a (m + n) + 2 m n - d`. The
lemmas give this for the tables of `TablesA.lean`, `TablesB.lean`, …, and White's value from it.
-/

namespace WhiteGenus

/-- Some rotation system of `K_{a,m,n}` has defect at most `d`. -/
def Good (a m n d : ℕ) : Prop := ∃ R : Rot a m n, a * (m + n) + 2 * (m * n) ≤ 2 * R.faces + d

section

variable {T : TD} {m n C : ℕ}

theorem good_one0 (d f : ℕ) (hδ : T.δ = d) (hF : T.F = f) (H : Fits T.w T.k m n) (hm : m ≠ 0)
    (h1 : T.CkOne m) (h2 : T.CkDia (nmC m) m) : Good m m n (f * d) := by
  have : NeZero m := ⟨hm⟩
  subst hδ hF
  exact td_faces_one H h1 h2

theorem good_one (d f : ℕ) (hδ : T.δ = d) (hF : T.F = f) (H : Fits T.w T.k m n) (hm : m ≠ 0)
    (h1 : T.CkOne m) (h2 : T.CkO m) (hd : 1 ≤ d) (hs : (m + n) % 4 = (d + 2) % 4) (j : ℕ)
    (hj : j ≤ f) (h3 : T.CkDia (nmC m) m) : Good (m + j) m n ((f - j) * d) := by
  have : NeZero m := ⟨hm⟩
  subst hδ hF
  exact td_ops_one H h1 h2 hd hs (h3.cov m) j hj (Or.inr h3)

theorem good_oneC (d f : ℕ) (hδ : T.δ = d) (hF : T.F = f) (H : Fits T.w T.k m n) (hm : m ≠ 0)
    (h1 : T.CkOne m) (h2 : T.CkO m) (hd : 1 ≤ d) (hs : (m + n) % 4 = (d + 2) % 4)
    (h3 : T.CkCov m (nmC m) m) : Good (m + f) m n 0 := by
  have : NeZero m := ⟨hm⟩
  subst hδ hF
  obtain ⟨R, hR⟩ := td_ops_one H h1 h2 hd hs h3 T.F le_rfl (Or.inl rfl)
  exact ⟨R, by rw [Nat.sub_self, Nat.zero_mul] at hR; exact hR⟩

theorem good_large0 (d f : ℕ) (hδ : T.δ = d) (hF : T.F = f) (H : Fits T.w T.k m n)
    (h1 : T.CkAll C 80) (h2 : T.CkDia (nmL 20 T.N) (20 + T.N + 4)) (hN : m % 4 = T.N % 4)
    (hm : T.N + 36 ≤ m) : Good m m n (f * d) := by
  have : NeZero m := ⟨by omega⟩
  subst hδ hF
  exact td_faces_large H h1 h2 hN hm

theorem good_large (d f : ℕ) (hδ : T.δ = d) (hF : T.F = f) (H : Fits T.w T.k m n)
    (h1 : T.CkAll C 80) (h2 : T.CkO (T.N + 20)) (hN : m % 4 = T.N % 4) (hm : T.N + 36 ≤ m)
    (hd : 1 ≤ d) (hs : (m + n) % 4 = (d + 2) % 4) (j : ℕ) (hj : j ≤ f)
    (h3 : T.CkDia (nmL 20 T.N) (20 + T.N + 4)) : Good (m + j) m n ((f - j) * d) := by
  have : NeZero m := ⟨by omega⟩
  subst hδ hF
  exact td_ops_large H h1 h2 hd (h3.cov _) hN hm hs j hj (Or.inr h3)

theorem good_largeC (d f : ℕ) (hδ : T.δ = d) (hF : T.F = f) (H : Fits T.w T.k m n)
    (h1 : T.CkAll C 80) (h2 : T.CkO (T.N + 20)) (hN : m % 4 = T.N % 4) (hm : T.N + 36 ≤ m)
    (hd : 1 ≤ d) (hs : (m + n) % 4 = (d + 2) % 4)
    (h3 : T.CkCov (T.N + 20) (nmL 20 T.N) (20 + T.N + 4)) : Good (m + f) m n 0 := by
  have : NeZero m := ⟨by omega⟩
  subst hδ hF
  obtain ⟨R, hR⟩ := td_ops_large H h1 h2 hd h3 hN hm hs T.F le_rfl (Or.inl rfl)
  exact ⟨R, by rw [Nat.sub_self, Nat.zero_mul] at hR; exact hR⟩

end

theorem dmin_val {p s : ℕ} (a b : ℕ) (h1 : (p - 2) % 4 = a) (h2 : (s - 2) % 4 = b) :
    dmin p s = (4 - (a * b) % 4) % 4 := by
  unfold dmin; rw [Nat.mul_mod, h1, h2]

/-- White's value at `l` from a small defect at `l`. -/
theorem Good.isMin {l m n d : ℕ} (h : Good l m n d) (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l)
    (hd : d ≤ dmin l (m + n)) : ∃ R : Rot l m n, IsMin R := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, isMin_of_defect hn hnm hml R (by omega)⟩

/-- White's value for all `l ≥ l₀` from the defect 0 at `l₀`. -/
theorem Good.isMin_from {l₀ m n : ℕ} (h : Good l₀ m n 0) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hml : m ≤ l₀) (hl₀ : 2 ≤ l₀) (hs : 3 ≤ m + n) (h4 : (l₀ - 2) % 4 = 0) (l : ℕ)
    (hl : l₀ ≤ l) : ∃ R : Rot l m n, IsMin R := by
  rcases Nat.eq_or_lt_of_le hl with rfl | hlt
  · exact h.isMin hn hnm hml (Nat.zero_le _)
  · obtain ⟨j, rfl⟩ : ∃ j, l = l₀ + j := ⟨l - l₀, by omega⟩
    obtain ⟨R, hR⟩ := h
    refine isMin_dsum hn hnm hml hl₀ hs R 0 hR j (by omega) ?_
    rw [Nat.zero_add]
    unfold dmin
    rw [Nat.mul_mod (l₀ + j - 2), show (l₀ + j - 2) % 4 = (j + 2 - 2) % 4 by omega, ← Nat.mul_mod]

end WhiteGenus
