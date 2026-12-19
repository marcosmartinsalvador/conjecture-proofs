import conjectures.tripartite_odd.Walks

/-!
# Covering every edge with the right number of cycles is a decomposition

For the direct constructions of PROOF.md, section 9. The three parts may be any finite
types `A`, `B`, `C` (so that their points can be given convenient names). Closed walks of
length `L` on the vertices, each with `L` different vertices and changing part at every
step, as many as (number of edges)/`L`, which cover every edge at least once, cover every
edge exactly once.
-/

namespace TripartiteOdd

/-- The part of a vertex, for parts given as three types. -/
def prt {A B C : Type} : A ⊕ B ⊕ C → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

private lemma cover_card_E {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Fintype.card {p : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) // prt p.1 ≠ prt p.2} =
      2 * (Fintype.card A * Fintype.card B + Fintype.card A * Fintype.card C +
        Fintype.card B * Fintype.card C) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp [Fintype.sum_sum_type, prt]
  ring

private lemma cover_part_phi {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (x : A ⊕ B ⊕ C) :
    part ((Equiv.sumCongr (Fintype.equivFin A)
      (Equiv.sumCongr (Fintype.equivFin B) (Fintype.equivFin C))) x) = prt x := by
  rcases x with a | b | c <;> rfl

theorem decomp_of_cover {ι A B C : Type} [Fintype ι] [Fintype A] [Fintype B] [Fintype C]
    (L : ℕ) [NeZero L] (w : ι → ℕ → A ⊕ B ⊕ C)
    (hper : ∀ k, Per L (w k))
    (hinj : ∀ k i j, i < L → j < L → w k i = w k j → i = j)
    (hpart : ∀ k i, prt (w k i) ≠ prt (w k (i + 1)))
    (hcard : Fintype.card ι * L =
      Fintype.card A * Fintype.card B + Fintype.card A * Fintype.card C +
        Fintype.card B * Fintype.card C)
    (hcov : ∀ u v : A ⊕ B ⊕ C, prt u ≠ prt v →
      ∃ k i, (w k i = u ∧ w k (i + 1) = v) ∨ (w k i = v ∧ w k (i + 1) = u)) :
    HasCycleDecomposition L (Fintype.card A) (Fintype.card B) (Fintype.card C) := by
  classical
  have hL : 0 < L := NeZero.pos L
  have hmod : ∀ k i, w k (i % L) = w k i := fun k i => (hper k).mod i
  have hmod1 : ∀ k i, w k (i % L + 1) = w k (i + 1) := by
    intro k i
    rw [← (hper k).add_mul (i % L + 1) (i / L)]
    congr 1
    have := Nat.mod_add_div i L
    rw [Nat.mul_comm] at this
    omega
  have hsucc : ∀ k (i : Fin L), w k ((i + 1 : Fin L).val) = w k (i.val + 1) := by
    intro k i
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hmod]
  -- the map from positions with a direction to ordered pairs
  let E := {p : (A ⊕ B ⊕ C) × (A ⊕ B ⊕ C) // prt p.1 ≠ prt p.2}
  let f : ι × Fin L × Bool → E := fun x =>
    ⟨if x.2.2 then (w x.1 (x.2.1.val + 1), w x.1 x.2.1.val)
      else (w x.1 x.2.1.val, w x.1 (x.2.1.val + 1)), by
        split_ifs
        · exact (hpart _ _).symm
        · exact hpart _ _⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨k, i, h | h⟩ := hcov u v huv
    · refine ⟨(k, ⟨i % L, Nat.mod_lt _ hL⟩, false), ?_⟩
      apply Subtype.ext
      simp [f, hmod, hmod1, h.1, h.2]
    · refine ⟨(k, ⟨i % L, Nat.mod_lt _ hL⟩, true), ?_⟩
      apply Subtype.ext
      simp [f, hmod, hmod1, h.1, h.2]
  have hcardD : Fintype.card (ι × Fin L × Bool) = Fintype.card E := by
    rw [cover_card_E]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [← hcard]; ring
  have hfinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcardD⟩).1
  -- transport
  let φ : A ⊕ B ⊕ C ≃ V (Fintype.card A) (Fintype.card B) (Fintype.card C) :=
    Equiv.sumCongr (Fintype.equivFin A) (Equiv.sumCongr (Fintype.equivFin B) (Fintype.equivFin C))
  have hφ : ∀ x, part (φ x) = prt x := cover_part_phi
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let c : Fin (Fintype.card ι) → Fin L → V (Fintype.card A) (Fintype.card B) (Fintype.card C) :=
    fun k i => φ (w (e k) i.val)
  have hc1 : ∀ k (i : Fin L), c k (i + 1) = φ (w (e k) (i.val + 1)) := by
    intro k i; simp only [c, hsucc]
  refine ⟨Fintype.card ι, c, ?_, ?_, ?_⟩
  · intro k i j hij
    have h := φ.injective hij
    exact Fin.ext (hinj _ _ _ i.isLt j.isLt h)
  · intro k i
    rw [hc1, hφ, hφ]
    exact hpart _ _
  · intro u' v' huv'
    set u := φ.symm u' with hu
    set v := φ.symm v' with hv
    have hu' : φ u = u' := by simp [u]
    have hv' : φ v = v' := by simp [v]
    have huv : prt u ≠ prt v := by rw [← hφ, ← hφ, hu', hv']; exact huv'
    -- every position on the edge gives a preimage of (u, v)
    have hpre : ∀ p : Fin (Fintype.card ι) × Fin L,
        s(c p.1 p.2, c p.1 (p.2 + 1)) = s(u', v') →
          ∃ b, f (e p.1, p.2, b) = ⟨(u, v), huv⟩ := by
      rintro ⟨k, i⟩ hp
      rw [hc1, Sym2.eq_iff] at hp
      simp only [c] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨false, Subtype.ext ?_⟩
        rw [← hu'] at h1; rw [← hv'] at h2
        simp [f, φ.injective h1, φ.injective h2]
      · refine ⟨true, Subtype.ext ?_⟩
        rw [← hv'] at h1; rw [← hu'] at h2
        simp [f, φ.injective h1, φ.injective h2]
    obtain ⟨⟨k, i, b⟩, hkib⟩ := hsurj ⟨(u, v), huv⟩
    refine ⟨(e.symm k, i), ?_, ?_⟩
    · show s(c (e.symm k) i, c (e.symm k) (i + 1)) = s(u', v')
      rw [hc1]
      simp only [c, Equiv.apply_symm_apply]
      have h := congrArg Subtype.val hkib
      cases b
      · simp only [f] at h
        simp at h
        rw [h.1, h.2, hu', hv']
      · simp only [f] at h
        simp at h
        rw [h.1, h.2, hu', hv', Sym2.eq_swap]
    · intro p hp
      obtain ⟨b', hb'⟩ := hpre p hp
      have := hfinj (hb'.trans hkib.symm)
      simp only [Prod.mk.injEq] at this
      ext
      · simp [← this.1]
      · rw [this.2.1]

end TripartiteOdd
