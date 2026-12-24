import conjectures.union_closed_loglog.Statement
import conjectures.union_closed_loglog.End
import conjectures.union_closed_loglog.Square

/-! The claim from the bound on the loss: numbering the elements, and the VC dimension. -/

namespace UCL
open Finset Real

variable {α : Type} [DecidableEq α]

/-- a numbering of the elements -/
lemma exists_enum (F : Finset (Finset α)) (x0 : α) :
    ∃ (l : ℕ → α) (n : ℕ), ∀ A ∈ F, A ⊆ pre l n := by
  classical
  set S := F.sup id with hS
  refine ⟨fun i => if hi : i < S.card then (S.equivFin.symm ⟨i, hi⟩ : α) else x0, S.card, fun A hA x hx => ?_⟩
  have hxS : x ∈ S := (le_sup (f := id) hA : A ≤ S) hx
  refine mem_image.2 ⟨(S.equivFin ⟨x, hxS⟩ : ℕ), mem_range.2 (S.equivFin ⟨x, hxS⟩).2, ?_⟩
  simp

/-- in a union-closed family of VC dimension at most `d` there are no `d + 2` elements and members such that member `j` contains
element `k` exactly for `j = k` -/
lemma no_matching {F A : Finset (Finset α)} {l : ℕ → α} {d : ℕ} (hAF : A ⊆ F)
    (hU : ∀ x ∈ F, ∀ y ∈ F, x ∪ y ∈ F) (hd : F.vcDim ≤ d)
    (s : Fin (d + 1 + 1) → ℕ) (y : Fin (d + 1 + 1) → Finset α)
    (hy : ∀ j, y j ∈ A) : ¬ ∀ j k, (X l (y j) (s k) = true ↔ j = k) := by
  intro h
  have h' : ∀ j k, (l (s k) ∈ y j ↔ j = k) := fun j k => by simpa [X] using h j k
  have hsinj : Function.Injective fun k : Fin (d + 1) => l (s k.castSucc) := by
    intro a b hab
    have h1 := (h' a.castSucc a.castSucc).2 rfl
    have h2 : l (s a.castSucc) = l (s b.castSucc) := hab
    rw [h2] at h1
    exact Fin.castSucc_injective _ ((h' _ _).1 h1)
  have hc : (univ.image fun k : Fin (d + 1) => l (s k.castSucc)).card = d + 1 := by
    rw [card_image_of_injective _ hsinj]; simp
  have hns : ¬ F.Shatters (univ.image fun k : Fin (d + 1) => l (s k.castSucc)) := fun h => by
    have := h.card_le_vcDim; omega
  refine hns fun t ht => ?_
  -- the union of the members of a set of indices
  have hun : ∀ T : Finset (Fin (d + 1 + 1)), T.Nonempty → T.biUnion y ∈ F := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hAF (hy a)
    | cons a T ha hT ih => rw [cons_eq_insert, biUnion_insert]; exact hU _ (hAF (hy a)) _ ih
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨y (Fin.last _), hAF (hy _), ?_⟩
    ext x
    simp only [mem_inter, mem_image, mem_univ, true_and, notMem_empty, iff_false, not_and]
    rintro ⟨k, rfl⟩ hx
    exact (Fin.castSucc_lt_last k).ne' ((h' _ _).1 hx)
  · refine ⟨(univ.filter fun j : Fin (d + 1 + 1) => l (s j) ∈ t).biUnion y, hun _ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨k, _, rfl⟩ := mem_image.1 (ht hx)
      exact ⟨k.castSucc, by simpa using hx⟩
    · ext x
      simp only [mem_inter, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hx, j, hj, hxj⟩
        obtain ⟨k, _, rfl⟩ := mem_image.1 hx
        rwa [(h' _ _).1 hxj] at hj
      · intro hx
        obtain ⟨k, _, rfl⟩ := mem_image.1 (ht hx)
        exact ⟨ht hx, k.castSucc, hx, (h' _ _).2 rfl⟩

lemma vcDim_mono' {A F : Finset (Finset α)} (h : A ⊆ F) : A.vcDim ≤ F.vcDim := by
  unfold vcDim
  refine Finset.sup_mono fun S hS => ?_
  rw [mem_shatterer] at hS ⊢
  exact hS.mono_left h

/-- the bound needed for the entropies: no matching of size `q + 1` -/
def HitsBound (K : ℝ) : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (A : Finset ι) (X : ι → ℕ → Bool) (n q : ℕ), 1 ≤ q → A.Nonempty →
    (∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k)) →
    ∑ i ∈ range n, (cw A X i) ^ 2 ≤ K * (q * log (q + 1))

theorem claim_of_hits {K : ℝ} (hK0 : 0 ≤ K) (hK : HitsBound K) : Claim := by
  refine ⟨53 * (4 * K + 68), fun d α _ F hU hd hN => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (d + 1) * log (d + 2) := ⟨_, rfl⟩
  have hl2 := log_two_gt_d9
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hZ1 : 1 / 2 ≤ Z := by
    have : log 2 ≤ log ((d : ℝ) + 2) := log_le_log (by norm_num) (by linarith)
    rw [hZ]; nlinarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (4 * K + 68) * Z := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; nlinarith
  rw [← hZ, mul_assoc, ← hC] at hN
  have hN1 : exp 1 ≤ F.card := by
    refine le_trans (exp_le_exp.2 ?_) hN
    exact one_le_exp (by linarith)
  have h2' : (1 : ℝ) < F.card := lt_of_lt_of_le (by have := add_one_lt_exp (one_ne_zero (α := ℝ)); linarith) hN1
  have h2 : 1 < F.card := by exact_mod_cast h2'
  have hF : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 h2
  have hx : ∃ x0 : α, True := by
    by_contra hcon
    push Not at hcon
    exact hAB (Finset.ext fun x => absurd trivial (by simpa using hcon x))
  obtain ⟨x0, _⟩ := hx
  obtain ⟨l, n, hcov⟩ := exists_enum F x0
  have hZ' : (((d + 1 : ℕ) : ℝ) * log (((d + 1 : ℕ) : ℝ) + 1)) = Z := by
    rw [hZ]; push_cast; ring_nf
  have b1 : ∀ A ⊆ F, A.Nonempty → ∑ i ∈ range n, (cw A (X l) i) ^ 2 ≤ K * Z := fun A hA hAn => by
    have := hK _ A (X l) n (d + 1) (by omega) hAn (fun s y _ hy => no_matching hA hU hd s y hy)
    rwa [hZ'] at this
  have b2 : ∀ A ⊆ F, A.Nonempty → ∑ i ∈ range n, (h A l i / A.card) ^ 2 ≤ 34 * Z := fun A hA hAn => by
    have := sum_h_sq (l := l) (n := n) (q := d + 1) hAn (by omega)
      ((vcDim_mono' hA).trans (hd.trans (Nat.le_succ d)))
    rwa [hZ'] at this
  refine main (C := C) hU hcov hF (by linarith) (fun A hA hAn => ?_) ?_
  · have c1 := b1 A hA hAn
    have c2 := b1 F Subset.rfl hF
    have c3 := b2 A hA hAn
    have c4 := b2 F Subset.rfl hF
    calc ∑ i ∈ range n, ls A F l i ≤ ∑ i ∈ range n, (2 * ((cw A (X l) i) ^ 2 + (cw F (X l) i) ^ 2) +
          ((h A l i / A.card) ^ 2 + (h F l i / F.card) ^ 2)) := by
          refine sum_le_sum fun i _ => ?_
          unfold ls
          nlinarith [sq_nonneg (cw A (X l) i - cw F (X l) i), sq_nonneg (h A l i / A.card - h F l i / F.card)]
      _ ≤ C := by
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, hC]; linarith
  · have h3 : (0 : ℝ) < F.card := by linarith
    have h4 : exp (53 * C) ≤ log F.card := (le_log_iff_exp_le h3).2 hN
    refine lt_of_lt_of_le ?_ h4
    unfold thr
    have e1 : exp (4 * (C + 1)) ≤ exp (8 * C) := exp_le_exp.2 (by linarith)
    have e2 : 45 * C < exp (45 * C) := by have := add_one_le_exp (45 * C); linarith
    have e3 : exp (53 * C) = exp (45 * C) * exp (8 * C) := by rw [← exp_add]; ring_nf
    have e4 : 1 ≤ exp (8 * C) := one_le_exp (by linarith)
    rw [e3]
    calc _ ≤ 32 * C + 8 * C * exp (8 * C) + 5 := by gcongr
      _ ≤ (45 * C) * exp (8 * C) := by nlinarith
      _ < _ := mul_lt_mul_of_pos_right e2 (exp_pos _)

end UCL
