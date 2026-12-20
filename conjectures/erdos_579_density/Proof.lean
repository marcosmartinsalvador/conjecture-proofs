import conjectures.erdos_579_density.Build
import conjectures.erdos_579_density.Layers
import conjectures.erdos_579_density.Sparse
import Mathlib.Tactic.Positivity

/-!
The lemmas `construct` and `small_α` are those of the Lean answer to Erdős problem 579 that
this folder builds on, unchanged. `family`, `result` and `claim_gives_answer` restate what
`construct` builds as a claim of its own.
-/

open SimpleGraph Filter Finset Classical
namespace Oct

lemma construct (layers : Layers) (sparse : Sparsify) (h : ℕ) (hh : 1 < h) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), h ≤ Fintype.card V ∧
      octahedron.Free G ∧ Small G h 3 ∧ Fintype.card V ^ 2 ≤ 36 * G.edgeFinset.card := by
  obtain ⟨t, ht, layer⟩ := layers h (by omega)
  let d := 3 * (h * (t * t * t + 1) + t)
  let I := Fin d
  have hd : Fintype.card I = d := Fintype.card_fin d
  have : Nonempty I := Fin.pos_iff_nonempty.mp (by unfold d; omega)
  obtain ⟨P, fp, Z, np, pcard, psmall⟩ := layer I
    (by rw [hd]; exact dvd_mul_right _ _) (by rw [hd]; unfold d; omega)
  obtain ⟨m, hm, dm, R, girth, small, proj⟩ :=
    sparse P (overlap Z t) h 1 (3 * t) hh np psmall
  let B := P × Fin m
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have cb : Fintype.card B = Fintype.card P * m := by simp [B]
  have mb : m ≤ Fintype.card B := cb.symm ▸ Nat.le_mul_of_pos_left m Fintype.card_pos
  let S : B → Finset I := fun b => Z b.1
  obtain ⟨X, fx, Y, nx, ycard, ysmall⟩ := layer B
    (by rw [cb]; exact dvd_mul_of_dvd_right dm _) (hm.trans mb)
  have bound : h * (t * t * t + 1) ≤ Fintype.card I := by rw [hd]; unfold d; omega
  have tm := template_small (S := S) bound girth (fun z w e => (proj z w e).2) ysmall
  obtain ⟨L, hl, _, A, girthA, smallA, projA⟩ :=
    sparse (X × I) _ h 2 h hh inferInstance tm
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (by omega)
  let U := Half X I B L
  let left : SimpleGraph U := (copies A B).comap (Equiv.prodComm _ _)
  let right : SimpleGraph U := copies R (LeftSide X I L)
  let C : U → U → Prop := sees S Y
  let G := join left right C
  refine ⟨Bool × U, inferInstance, G, ?_, ?_, ?_, ?_⟩
  · simp only [U, Half, LeftSide, Fintype.card_prod, Fintype.card_fin]
    exact hl.trans ((Nat.le_mul_of_pos_left L (Nat.mul_pos Fintype.card_pos Fintype.card_pos)).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))
  · exact free_join (short_relabel _ (copies_free girthA)) (copies_free girth) (avoids projA)
  · exact join_small (small_relabel _ (copies_small smallA)) (copies_small small)
  · have eq : 9 * countP (fun p : U × U => C p.1 p.2) = Fintype.card U ^ 2 :=
      cross_count (S := S) (fun z => pcard z.1) ycard
    have le := Nat.mul_le_mul_left 9 (join_edges left right C)
    rw [eq] at le
    rw [Fintype.card_prod, Fintype.card_bool]
    change (2 * Fintype.card U)^2 ≤ 36 * (join left right C).edgeFinset.card
    nlinarith

lemma small_α {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}
    (sm : Small G h 3) : h * G.indepNum ≤ 3 * Fintype.card V := by
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  have bd := sm (fun v => v ∈ s) (by
    intro x y hx hy e
    exact (G.isIndepSet_iff.mp hs.isIndepSet) hx hy e.ne e)
  rw [← hs.card_eq]
  have cnt : countP (fun v => v ∈ s) = s.card := by
    unfold countP
    congr 1
    ext x
    simp
  rwa [cnt] at bd

/-- The family in whole numbers: for every `h > 1` a graph on `n ≥ h` numbered vertices with
no octahedron, at least `n² / 36` edges and independence number at most `3n / h`. -/
lemma family (h : ℕ) (hh : 1 < h) :
    ∃ n : ℕ, h ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      octahedron.Free G ∧ n ^ 2 ≤ 36 * G.edgeFinset.card ∧ h * G.indepNum ≤ 3 * n := by
  obtain ⟨V, fv, G, hn, free, small, dense⟩ := construct layers_proved sparse_proved h hh
  let n := Fintype.card V
  let e := (Fintype.equivFin V).symm
  let H : SimpleGraph (Fin n) := G.comap e
  have iso : H ≃g G := Iso.comap e G
  have fr : octahedron.Free H := fun sub => free (sub.trans ⟨iso.toCopy⟩)
  have de : n ^ 2 ≤ 36 * H.edgeFinset.card := by
    rw [iso.card_edgeFinset_eq]
    exact dense
  have low : h * H.indepNum ≤ 3 * n := by
    have hu := small_α (small_relabel e small)
    rw [Fintype.card_fin] at hu
    exact hu
  exact ⟨n, hn, H, fr, de, low⟩

end Oct

open Oct

theorem result : Claim := by
  intro ε hε N
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  let h := m + N + 2
  have hh : 1 < h := by unfold h; omega
  obtain ⟨n, hn, G, free, dense, low⟩ := family h hh
  refine ⟨n, by unfold h at hn; omega, G, free, ?_, ?_⟩
  · have d' : (n : ℝ) ^ 2 ≤ 36 * (G.edgeFinset.card : ℝ) := by exact_mod_cast dense
    linarith
  · have low' : (h : ℝ) * G.indepNum ≤ 3 * (n : ℝ) := by exact_mod_cast low
    have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have big : 3 < (h : ℝ) * ε := by
      apply (div_lt_iff₀ hε).mp
      exact hm.trans_le (by exact_mod_cast (show m ≤ h by unfold h; omega))
    have step : 3 * (n : ℝ) ≤ (h : ℝ) * ε * n :=
      mul_le_mul_of_nonneg_right big.le (Nat.cast_nonneg n)
    have both : (h : ℝ) * G.indepNum ≤ (h : ℝ) * (ε * n) := by linarith
    exact le_of_mul_le_mul_left both hpos

/-- The claim is stronger than the negative answer to Erdős problem 579: it gives that answer
with `δ = 1/36`. (The negative answer itself was first proved by "Jordan", with `δ = 3/2048`.) -/
theorem claim_gives_answer : Claim → ¬ Oct.Question := by
  intro claim question
  obtain ⟨c, hc, eventually⟩ := question (1 / 36) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually
  obtain ⟨n, hn, G, free, dense, low⟩ := claim (c / 2) (by positivity) (N + 1)
  have high := hN n (by omega) G free (by linarith)
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  nlinarith
