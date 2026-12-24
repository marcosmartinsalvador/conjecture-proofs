import conjectures.evasiveness_general_bound.TestSem
import conjectures.evasiveness_general_bound.OliverAb

/-!
# The test theorem: `Hyps.test` for the world
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

variable {p r : ℕ}

theorem free_of_mask {D : ℕ} (h : D &&& 0xC0F0F = 0) : ∀ c < 20, D.testBit c = true → FreeC c := by
  intro c hc hb
  have h1 : (0xC0F0F : ℕ).testBit c = false := by
    have := congrArg (fun z => z.testBit c) h
    simpa [Nat.testBit_and, hb] using this
  have key : ∀ c < 20, (0xC0F0F : ℕ).testBit c = false → (4 ≤ c ∧ c < 8) ∨ (12 ≤ c ∧ c < 18) := by
    decide
  exact key c hc h1

open Classical in
/-- **A test.** If a decision tree for `P` is shallower than `6p² − 2p`, the sum of every valid test
is zero. -/
theorem test_sum (hO : OliverAb) [Fact p.Prime] (hp12 : p % 12 = 11) {n : ℕ}
    (E : Pt p r ≃ Fin n) (P : SimpleGraph (Fin n) → Prop)
    (hmono : ∀ G H : SimpleGraph (Fin n), G ≤ H → P G → P H)
    (hinv : ∀ (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n), P (G.map σ.toEmbedding) ↔ P G)
    (t : DTree (Pair n)) (ht : ∀ x, t.eval x = true ↔ P (graphOf x))
    (hdepth : t.depth < 6 * p ^ 2 - 2 * p)
    (A B : ℕ) (g : List ℕ) (hg : g ∈ syms) (hv : validTest A B g = true)
    (ho : orbitsOK g (B ^^^ A) = true) (hA : ¬ Q E P (WG A)) (hB : Q E P (WG B)) :
    ((testTerms A B g).map (fun q => if Q E P (WG q.2) then (0 : ℤ) else q.1)).sum = 0 := by
  simp only [validTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨hB20, hAB⟩, hmask⟩, hw⟩, hgA⟩, hgB⟩ := hv
  simp only [orbitsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at ho
  obtain ⟨⟨hnd, hall⟩, hcov⟩ := ho
  set D := B ^^^ A with hD
  have hA20 : A < 2 ^ 20 := by
    rw [← hAB]; exact lt_of_le_of_lt Nat.and_le_right hB20
  have hD20 : D < 2 ^ 20 := Nat.xor_lt_two_pow hB20 hA20
  have hfree := free_of_mask hmask
  have hlt20 : ∀ k, D.testBit k = true → k < 20 := by
    intro k hk
    by_contra hk'
    rw [testBit_lt_of_lt hD20 (not_lt.mp hk')] at hk
    exact absurd hk (by simp)
  have hABbit : ∀ k, A.testBit k = true → B.testBit k = true := by
    intro k hk
    have := congrArg (fun z => z.testBit k) hAB
    simpa [Nat.testBit_and, hk] using this
  have hAD : A &&& D = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [hD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    have := hABbit k
    cases hak : A.testBit k <;> cases hbk : B.testBit k <;> simp_all
  have hADor : A ||| D = B := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [hD, Nat.testBit_or, Nat.testBit_xor]
    have := hABbit k
    cases hak : A.testBit k <;> cases hbk : B.testBit k <;> simp_all
  -- the group
  obtain ⟨μ, hμ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set φ := phiPt (r := r) (gPerm g hg) μ with hφ
  have hφn : φ ∈ (NTr : Subgroup (Equiv.Perm (Pt p r))) := phiPt_mem_normalizer _ _
  have hPA : Gam0 φ hφn ≤ Pres A.testBit :=
    Gam0_le_Pres _ _ _ (phiPt_mem_Pres _ hg μ (act_bits hg hgA))
  have hPD : Gam0 φ hφn ≤ Pres D.testBit := by
    refine Gam0_le_Pres _ _ _ (phiPt_mem_Pres _ hg μ ?_)
    intro j hj
    rw [hD, Nat.testBit_xor, Nat.testBit_xor, act_bits hg hgA j hj, act_bits hg hgB j hj]
  let κ : FP p r D → ℕ := fun e => cls2 e.1
  let G : Finset (FP p r D) → Prop := fun U => Q E P (grU A U)
  have hGpick : ∀ M, M &&& D = M → (G (pick κ M) ↔ Q E P (WG (A ||| M))) := by
    intro M hM
    show Q E P (grU A (pick κ M)) ↔ _
    rw [grU_pick A D M hM]
  have hG0 : ¬ G ∅ := by
    have := hGpick 0 (by simp)
    rw [pick_zero, Nat.or_zero] at this
    rwa [this]
  have hG1 : G Finset.univ := by
    have h1 : pick κ D = Finset.univ := by
      ext e; simp only [mem_pick, Finset.mem_univ, iff_true]; exact e.2.2
    rw [← h1, hGpick D (Nat.and_self D), hADor]
    exact hB
  have hcyc : ∃ φ' ∈ down D (Gam0 φ hφn), ∀ γ ∈ down D (Gam0 φ hφn), ∃ k : ℤ,
      γ * (φ' ^ k)⁻¹ ∈ down D Tr := by
    obtain ⟨φ', hφ'⟩ := exists_ind D (hPD (phi_mem_Gam0 φ hφn))
    refine ⟨φ', mem_down.mpr ⟨φ, phi_mem_Gam0 φ hφn, hφ'⟩, ?_⟩
    intro δ hδ
    obtain ⟨γ, ⟨k, hk⟩, h⟩ := mem_down.mp hδ
    refine ⟨k, mem_down.mpr ⟨_, hk, ?_⟩⟩
    exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hφ' k))
  have hnormal : ∀ γ ∈ down D (Gam0 φ hφn), ∀ π ∈ down D Tr, γ * π * γ⁻¹ ∈ down D Tr := by
    intro δ hδ π hπ
    obtain ⟨γ, hγ, h⟩ := mem_down.mp hδ
    obtain ⟨τ, hτ, h'⟩ := mem_down.mp hπ
    refine mem_down.mpr ⟨γ * τ * γ⁻¹, ?_, ?_⟩
    · exact (Subgroup.mem_normalizer_iff.mp (Gam0_le_normalizer φ hφn hγ) τ).mp hτ
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h h') (Subgroup.inv_mem _ h)
  have hle : down D Tr ≤ down D (Gam0 φ hφn) := by
    intro δ hδ
    obtain ⟨γ, hγ, h⟩ := mem_down.mp hδ
    exact mem_down.mpr ⟨γ, Tr_le_Gam0 φ hφn hγ, h⟩
  have hGinv : ∀ γ ∈ down D (Gam0 φ hφn), ∀ U : Finset (FP p r D),
      G (U.map γ.toEmbedding) ↔ G U := by
    intro δ hδ U
    obtain ⟨γ, hγ, h⟩ := mem_down.mp hδ
    show Q E P (grU A (U.map δ.toEmbedding)) ↔ _
    rw [← grU_map A U h (hPA hγ)]
    exact Q_perm E P hinv _ γ
  have htree : ∃ t : DTree (FP p r D), (∀ x : FP p r D → Bool,
      t.eval x = true ↔ G (Finset.univ.filter (fun a => x a = true))) ∧
      t.depth < Fintype.card (FP p r D) := by
    refine ⟨t.restrict (fix E A D), fun x => ?_, ?_⟩
    · rw [DTree.eval_restrict, ht, graphOf_combine E A D hAD]
      exact Iff.rfl
    · exact lt_of_le_of_lt (DTree.depth_restrict _ _)
        (lt_of_lt_of_le hdepth (card_FP D hfree hw))
  have hsum := hO (FP p r D) p Fact.out G
    (fun U V hUV hU => Q_mono E P hmono (grU_mono A hUV) hU) hG0 hG1
    (down D (Gam0 φ hφn)) (down D Tr) hle hnormal (pow_down_Tr D) (comm_down_Tr D) hcyc hGinv (decidedIn_of_tree htree)
  -- the orbits
  have horb : ∀ a : FP p r D,
      Finset.univ.filter (fun b : FP p r D => ∃ γ ∈ down D (Gam0 φ hφn), γ a = b) =
        pick κ (orbit g (κ a)) := by
    intro a
    ext b
    rw [mem_pick, Finset.mem_filter]
    rw [← orbit_iff hp12 hg μ hμ a.1 b.1 a.2.1 b.2.1 (hfree _ (hlt20 _ b.2.2) b.2.2)]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      obtain ⟨γ, hγ, h⟩ := mem_down.mp hδ
      exact ⟨γ, hγ, (h a).symm⟩
    · rintro ⟨γ, hγ, h⟩
      obtain ⟨δ, hδ⟩ := exists_ind D (hPD hγ)
      exact ⟨δ, mem_down.mpr ⟨γ, hγ, hδ⟩, Subtype.ext ((hδ a).trans h)⟩
  have hocc : ∀ j, D.testBit j = true → ∃ a : FP p r D, κ a = j := by
    intro j hj
    obtain ⟨e, he, hej⟩ := occupied (p := p) (r := r) j (hlt20 j hj) (hfree j (hlt20 j hj) hj)
    exact ⟨⟨e, he, by rw [hej]; exact hj⟩, hej⟩
  have himg : Finset.univ.image (fun a : FP p r D =>
      Finset.univ.filter (fun b : FP p r D => ∃ γ ∈ down D (Gam0 φ hφn), γ a = b)) =
      ((orbits g D).map (pick κ)).toFinset := by
    ext U
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map, horb]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨orbit g (κ a), ?_, rfl⟩
      rcases hcov (κ a) (hlt20 _ a.2.2) with h | h
      · rw [show D.testBit (κ a) = true from a.2.2] at h; exact absurd h (by simp)
      · exact h
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨_, j, hj, hjD, hMj⟩ := hall M hM
      obtain ⟨a, ha⟩ := hocc j hjD
      exact ⟨a, by rw [ha, hMj]⟩
  have hinj : ((orbits g D).map (pick κ)).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro M hM N hN hMN
    apply Nat.eq_of_testBit_eq
    intro k
    have hMD := (hall M hM).1
    have hND := (hall N hN).1
    by_cases hk : D.testBit k = true
    · obtain ⟨a, ha⟩ := hocc k hk
      have h1 : a ∈ pick κ M ↔ a ∈ pick κ N := by rw [hMN]
      rw [mem_pick, mem_pick, ha] at h1
      exact Bool.eq_iff_iff.mpr h1
    · rw [← hMD, ← hND, Nat.testBit_and, Nat.testBit_and, Bool.eq_false_iff.mpr hk,
        Bool.and_false, Bool.and_false]
  have hu := sum_powerset_unions κ G (orbits g D) hinj ∅ 1
  simp only [Finset.empty_union, one_mul] at hu
  rw [himg] at hsum
  rw [testTerms, List.map_map]
  have hfin : ((unions (orbits g D)).map
      ((fun q : ℤ × ℕ => if Q E P (WG q.2) then (0 : ℤ) else q.1) ∘
        fun q => (q.1, A ||| q.2))) =
      (unions (orbits g D)).map (fun q => if G (pick κ q.2) then (0 : ℤ) else q.1) := by
    apply List.map_congr_left
    intro q hq
    have := hGpick q.2 (unions_sub D _ (fun M hM => (hall M hM).1) q hq)
    simp only [Function.comp, this]
  rw [hfin, ← hu]
  convert hsum

end Evasive.W
