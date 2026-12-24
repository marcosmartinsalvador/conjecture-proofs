import conjectures.meir_moser_squares.Geometry

/-!
Moves for the start: a run of consecutive squares in a row, cuts, and the staggered grid.
-/

namespace MeirMoser

open Finset

/-- The sum of the sides of the squares `n, ..., n + k - 1`. -/
noncomputable def hsum (n k : ℕ) : ℝ := ∑ i ∈ range k, 1 / ((n + i : ℕ) : ℝ)

/-- The gaps above the squares `n, ..., n + k - 1` in a row of height `H`. -/
noncomputable def gaps (H : ℝ) (n k : ℕ) : Multiset (ℝ × ℝ) :=
  (Multiset.range k).map fun i => (1 / ((n + i : ℕ) : ℝ), H - 1 / ((n + i : ℕ) : ℝ))

@[simp] theorem hsum_zero (n) : hsum n 0 = 0 := by simp [hsum]
theorem hsum_succ (n k) : hsum n (k + 1) = hsum n k + 1 / ((n + k : ℕ) : ℝ) := by simp [hsum, sum_range_succ]
theorem hsum_nonneg (n k) : 0 ≤ hsum n k := sum_nonneg fun _ _ => by positivity
@[simp] theorem gaps_zero (H n) : gaps H n 0 = 0 := by simp [gaps]
theorem gaps_succ (H n k) : gaps H n (k + 1) = (1 / ((n + k : ℕ) : ℝ), H - 1 / ((n + k : ℕ) : ℝ)) ::ₘ gaps H n k := by
  simp [gaps, Multiset.range_succ]

/-- A move that can be made next to any other free boxes. -/
def Mv (S : Multiset (ℝ × ℝ)) (A : Finset ℕ) (S' : Multiset (ℝ × ℝ)) : Prop := ∀ R, Move (S + R) A (S' + R)

theorem Mv.refl (S) : Mv S ∅ S := fun _ => Move.refl _
theorem Mv.trans {S T V A A'} (h : Mv S A T) (k : Mv T A' V) (hd : Disjoint A A') : Mv S (A ∪ A') V :=
  fun R => (h R).trans (k R) hd
theorem Mv.add {S S' T A} (h : Mv S A S') : Mv (S + T) A (S' + T) := fun R => by
  simpa [add_assoc] using h (T + R)
theorem Mv.add_left {S S' T A} (h : Mv S A S') : Mv (T + S) A (T + S') := by
  rw [add_comm T, add_comm T]; exact h.add
theorem Mv.move {S S' A} (h : Mv S A S') : Move S A S' := by simpa using h 0
theorem Fill.mv {w h A L} (hF : Fill w h A L) : Mv {(w, h)} A L := fun R => by
  simpa [Multiset.singleton_add] using hF.move R
/-- Two moves on different free boxes. -/
theorem Mv.par {S S' T T' A A'} (h : Mv S A S') (k : Mv T A' T') (hd : Disjoint A A') : Mv (S + T) (A ∪ A') (S' + T') :=
  h.add.trans k.add_left hd

/-- A run of consecutive squares in a row. -/
theorem Move.run (n k : ℕ) (hn : 0 < n) {W H : ℝ} (hW : hsum n k ≤ W) (hH : 1 / (n : ℝ) ≤ H) (R) :
    Move ((W, H) ::ₘ R) (Ico n (n + k)) ((W - hsum n k, H) ::ₘ (gaps H n k + R)) := by
  induction k with
  | zero => simpa using Move.refl _
  | succ k ih =>
    rw [hsum_succ] at hW
    have h0 : (0 : ℝ) ≤ 1 / ((n + k : ℕ) : ℝ) := by positivity
    have h1 := ih (by linarith)
    have hle : 1 / ((n + k : ℕ) : ℝ) ≤ H := le_trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) hH
    have h2 := Move.place (n + k) (W := W - hsum n k) (H := H) (by linarith) hle (gaps H n k + R)
    have h3 := h1.trans h2 (by simp)
    have e1 : Ico n (n + (k + 1)) = Ico n (n + k) ∪ {n + k} := by
      ext x; simp only [mem_Ico, mem_union, mem_singleton]; omega
    rw [e1, hsum_succ, gaps_succ, ← sub_sub, Multiset.cons_add]
    exact h3

/-- Cut a box in two with a vertical line. -/
theorem Move.cutW {W H u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ W) (R) : Move ((W, H) ::ₘ R) ∅ ((u, H) ::ₘ (W - u, H) ::ₘ R) := by
  have := (Fill.cut (h := H) h0 (sub_nonneg.2 h1)).move R
  rw [add_sub_cancel] at this
  convert this using 1; simp [← Multiset.singleton_add, add_assoc]

/-- Cut a box in two with a horizontal line. -/
theorem Move.cutH {W H u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ H) (R) : Move ((W, H) ::ₘ R) ∅ ((W, u) ::ₘ (W, H - u) ::ₘ R) := by
  have a := ((Fill.cut (h := W) h0 (sub_nonneg.2 h1)).swap).move R
  rw [add_sub_cancel] at a
  have b := Move.swap u W ((H - u, W) ::ₘ R)
  have c := Move.swap (H - u) W ((W, u) ::ₘ R)
  have a' : Move ((W, H) ::ₘ R) ∅ ((u, W) ::ₘ (H - u, W) ::ₘ R) := by
    convert a using 1; simp [← Multiset.singleton_add, add_assoc]
  have d := a'.trans b (by simp)
  rw [Multiset.cons_swap (W, u)] at d
  have e := d.trans c (by simp)
  rw [Multiset.cons_swap] at e
  simpa using e

/-- A box without area can be forgotten. -/
theorem Move.drop {W H : ℝ} (h : W * H = 0) (R) : Move ((W, H) ::ₘ R) ∅ R := by
  refine ⟨by simp [h], fun C U p B _ hp hr => ?_⟩
  obtain ⟨b, B0, hb, hr0, hB⟩ := Multiset.rel_cons_right.1 hr
  obtain ⟨l0, rfl⟩ := Quot.exists_rep B0
  have hperm : B.Perm (b :: l0) := Multiset.coe_eq_coe.1 (by simpa using hB)
  refine ⟨p, l0, ⟨by simpa using hp.sqIn, fun c hc => hp.boxIn c (hperm.mem_iff.2 (List.mem_cons_of_mem _ hc)), by simpa using hp.sqSq,
    fun n hn c hc => hp.sqBox n (by simpa using hn) c (hperm.mem_iff.2 (List.mem_cons_of_mem _ hc)),
    (List.pairwise_cons.1 ((hperm.pairwise_iff (fun h => h.symm)).1 hp.boxBox)).2⟩, by simpa using hr0, fun _ _ => rfl⟩

end MeirMoser
