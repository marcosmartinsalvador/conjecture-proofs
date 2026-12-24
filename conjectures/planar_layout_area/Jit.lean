import conjectures.planar_layout_area.Ms

/-! The items after a jump. -/

noncomputable section

namespace PlanarLayout

open Classical
open Jp (jtr)

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} {F : Finset Rct} {L η nm ζ U : ℝ}

/-- the train and the small parts -/
def jit (P : Pic G C0) (R : Rct) (k : ℕ) (T S : ℕ → Rct) (F : Finset Rct) (L η nm : ℝ) : Finset Itm :=
  (if 0 < k then {.t (jtr P R k T S L η nm)} else ∅) ∪ rs F

/-- the new wires of a jump -/
def jW (P : Pic G C0) (k : ℕ) (T S : ℕ → Rct) : ℝ := 2 * ∑ s ∈ Finset.Ico (k - 20) k, (P.bt (S s).cells (T (s + 1)).cells : ℝ) + 5 * 10 ^ 6 * C0 * (P.s (T k).cells / (T k).lg + 1)

omit [Fintype N] in
theorem jit_mem {I : Itm} : I ∈ jit P R k T S F L η nm ↔ (0 < k ∧ I = .t (jtr P R k T S L η nm)) ∨ ∃ Q ∈ F, .r Q = I := by
  unfold jit
  rw [Finset.mem_union, mem_rs]
  by_cases h : 0 < k <;> simp [h]

omit [Fintype N] in
theorem jit_sum (f : Itm → ℝ) : ∑ I ∈ jit P R k T S F L η nm, f I = (if 0 < k then f (.t (jtr P R k T S L η nm)) else 0) + ∑ Q ∈ F, f (.r Q) := by
  unfold jit
  rw [Finset.sum_union, rs_sum]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro I h1 h2
    obtain ⟨Q, -, rfl⟩ := mem_rs.1 h2
    split_ifs at h1 <;> simp at h1

omit [Fintype N] in
/-- **The items of a jump are a bag.** -/
theorem Jp.items (J : Jp P R Z p k T S F) (hZ : Z.cells ⊆ R.cells) (hC : 1 ≤ C0) (h0 : 0 < η) (h1 : η ≤ 1) (hL : 1 ≤ L) (hLm : L ≤ nm) (hs : (jtr P R k T S L η nm).sz P ≤ nm) (hU1 : (jtr P R k T S L η nm).sz P ≤ U) (hU2 : P.n R.cells ≤ U) (hζ : ζ = 1053 * C0 / η) :
    Bag P L ζ U (jit P R k T S F L η nm) ∧ (jit P R k T S F L η nm).biUnion Itm.cells = (Itm.r R).cells ∧ ms (jit P R k T S F L η nm) < (Itm.r R).ms := by
  have okk := (J.H.ok k le_rfl).1
  have oR := J.ok
  have cT : (Itm.t (jtr P R k T S L η nm)).cells = cl S 0 k := rfl
  have dT : ∀ Q ∈ F, Disjoint (cl S 0 k) Q.cells := fun Q hQ => Finset.disjoint_of_subset_right (J.Fsub hQ).1 (J.H.cl_dj le_rfl)
  have uF : F.biUnion Rct.cells = (T k).cells := J.f1.un
  refine ⟨⟨fun I hI => ?_, fun I hI I' hI' hne => ?_⟩, ?_, ?_⟩
  · rcases jit_mem.1 hI with ⟨a, rfl⟩ | ⟨Q, hQ, rfl⟩
    · exact ⟨J.tr_ok hC h0 h1 hL a hs hLm hζ, hU1⟩
    · exact ⟨(J.f2 Q hQ).1, (P.n_mono (J.Fsub hQ).2).trans hU2⟩
  · rcases jit_mem.1 hI with ⟨a, rfl⟩ | ⟨Q, hQ, rfl⟩ <;> rcases jit_mem.1 hI' with ⟨a', rfl⟩ | ⟨Q', hQ', rfl⟩
    · exact absurd rfl hne
    · exact dT Q' hQ'
    · exact (dT Q hQ).symm
    · exact J.f1.dj Q hQ Q' hQ' fun h => hne (h ▸ rfl)
  · change _ = R.cells
    unfold jit
    rw [Finset.union_biUnion, rs_cells, uF, ← J.un]
    congr 1
    split_ifs with a
    · rw [Finset.singleton_biUnion, cT]
    · have : k = 0 := by omega
      rw [this, Finset.biUnion_empty]; unfold cl; simp
  · have a1 : (cl S 0 k).card + (T k).cells.card = R.cells.card := by rw [← Finset.card_union_of_disjoint (J.H.cl_dj le_rfl), J.un]
    have a2 : ∑ Q ∈ F, (Q.cells.card : ℝ) = (T k).cells.card := by
      have := J.f1.sum fun _ => 1
      simpa using this
    have a3 : (0 : ℝ) < (T k).cells.card := by
      have := Finset.card_pos.2 ⟨_, Rct.ne_cells ⟨okk.hx, okk.hy⟩⟩
      exact_mod_cast this
    have a4 : (1 : ℝ) ≤ (T k).cells.card := by exact_mod_cast a3
    have a5 : ∀ Q ∈ F, (Q.cells.card : ℝ) ≤ R.cells.card - 1 := by
      intro Q hQ
      have h2 := (J.f2 Q hQ).2
      have h3 := Finset.card_le_card hZ
      have : Q.cells.card + 1 ≤ R.cells.card := by omega
      have : (Q.cells.card : ℝ) + 1 ≤ R.cells.card := by exact_mod_cast this
      linarith
    have b1 : (ms (jit P R k T S F L η nm) : ℝ) = (if 0 < k then 2 * ((cl S 0 k).card : ℝ) ^ 2 + 1 else 0) + ∑ Q ∈ F, 2 * (Q.cells.card : ℝ) ^ 2 := by
      unfold ms; push_cast
      rw [jit_sum]
      unfold Itm.ms; push_cast
      simp only [add_zero]; rfl
    have b2 : ((Itm.r R).ms : ℝ) = 2 * (R.cells.card : ℝ) ^ 2 := by unfold Itm.ms; push_cast; rw [add_zero]; rfl
    have : (ms (jit P R k T S F L η nm) : ℝ) < ((Itm.r R).ms : ℝ) := by
      rw [b1, b2]
      have e : ((cl S 0 k).card : ℝ) + (T k).cells.card = R.cells.card := by exact_mod_cast a1
      split_ifs with hk
      · have c1 : (1 : ℝ) ≤ (cl S 0 k).card := by
          have h2 := (J.H.cen 0 hk).ok2
          have h3 : (S 0).cells ⊆ cl S 0 k := Finset.subset_biUnion_of_mem (fun t => (S t).cells) (Finset.mem_Ico.2 ⟨le_rfl, hk⟩)
          have h4 := Finset.card_pos.2 (Finset.Nonempty.mono h3 ⟨_, Rct.ne_cells ⟨h2.hx, h2.hy⟩⟩)
          exact_mod_cast h4
        have c2 : ∑ Q ∈ F, 2 * (Q.cells.card : ℝ) ^ 2 ≤ 2 * ((T k).cells.card : ℝ) ^ 2 := by
          rw [← a2, ← Finset.mul_sum]
          have := Finset.sum_sq_le_sq_sum_of_nonneg (s := F) (f := fun Q => (Q.cells.card : ℝ)) fun _ _ => Nat.cast_nonneg _
          linarith
        rw [← e]; nlinarith
      · have hk0 : k = 0 := by omega
        have c3 : ((T k).cells.card : ℝ) = R.cells.card := by rw [hk0, J.H.t0]
        have c2 : ∑ Q ∈ F, 2 * (Q.cells.card : ℝ) ^ 2 ≤ ∑ Q ∈ F, 2 * (R.cells.card - 1) * (Q.cells.card : ℝ) := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have := a5 Q hQ
          have : (0 : ℝ) ≤ Q.cells.card := Nat.cast_nonneg _
          nlinarith
        have c4 : ∑ Q ∈ F, 2 * (R.cells.card - 1) * (Q.cells.card : ℝ) = 2 * (R.cells.card - 1) * R.cells.card := by rw [← Finset.mul_sum, a2, c3]
        rw [c4] at c2
        rw [c3] at a4
        nlinarith
    exact_mod_cast this

omit [Fintype N] in
/-- the numbers of the new items -/
theorem Jp.nums (J : Jp P R Z p k T S F) (c5 : ℝ) :
    bN P (jit P R k T S F L η nm) = P.n R.cells + ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t ∧ bG P (jit P R k T S F L η nm) ≤ P.X R.cells + 1 + jW P k T S ∧
      bP P c5 L (jit P R k T S F L η nm) = (jtr P R k T S L η nm).pot P L + ∑ Q ∈ F, pot P c5 L Q := by
  have hs : (jtr P R k T S L η nm).sz P = ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t := Finset.sum_add_distrib
  refine ⟨?_, ?_, ?_⟩
  · unfold bN
    rw [jit_sum]
    have e1 : ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + P.n (T k).cells = P.n R.cells := J.sum P.m
    have e2 : ∑ Q ∈ F, (Itm.r Q).sz P = P.n (T k).cells := J.f1.sum P.m
    have x1 : (if 0 < k then (Itm.t (jtr P R k T S L η nm)).sz P else 0) = (jtr P R k T S L η nm).sz P := by
      split_ifs with a
      · rfl
      · have : k = 0 := by omega
        rw [hs, this]; simp
    rw [x1, e2, hs]; linarith
  · unfold bG
    rw [jit_sum]
    have h := J.wires
    have x1 : (if 0 < k then ((P.X (Itm.t (jtr P R k T S L η nm)).cells : ℝ) + 1) else 0) ≤ P.X (cl S 0 k) + 1 := by
      split_ifs with a
      · exact le_rfl
      · positivity
    change _ + ∑ Q ∈ F, ((P.X Q.cells : ℝ) + 1) ≤ _
    unfold jW; linarith
  · unfold bP
    rw [jit_sum]
    have x1 : (if 0 < k then (Itm.t (jtr P R k T S L η nm)).pot P c5 L else 0) = (jtr P R k T S L η nm).pot P L := by
      split_ifs with a
      · rfl
      · have : k = 0 := by omega
        subst this
        unfold Trn.pot Trn.sz jtr; simp
    rw [x1]; rfl

end PlanarLayout
