import conjectures.queue_paper.Theorem11
import conjectures.queue_paper.Section4

/-! All statements of the paper together. Each one is proved in the file named after it; see
`GUIDE.md`. -/

open QueuePaper in
theorem result : Claim := by
  refine ⟨theorem_1_1, mixed_equivalence, corollary_1_2, fun _ => theorem_1_3,
    fun _ => inequality_1, not_polynomial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Q_ge_two_pow⟩
  · exact fun V V' _ _ G G' S t ht h => lemma_1_4 S ht fun {v w} => h v w
  · exact fun V _ G k h => theorem_1_5 G h
  · intro V _ G h
    obtain ⟨V', fin, G', S, h1, h2⟩ := theorem_1_6 G h
    exact ⟨V', fin, G', S, fun v w h => h1 h, h2⟩
  · exact fun X Y E q _ h => lemma_2_1 h
  · intro X Y κ _ _ E φ mono
    exact ⟨fun z z' y y' c hz h hc h' hc' => lemma_2_2a mono hz h hc h' hc',
      fun x y₁ y₂ d h₁ c₁ h₂ c₂ x' y h c lt₁ lt₂ => lemma_2_2b mono h₁ c₁ h₂ c₂ h c lt₁ lt₂⟩
  · exact fun D hD => ⟨treewidth_GD_le D, fun κ φ mono => theorem_2_3 hD φ mono⟩
  · exact fun D _ => ⟨inferInstance, lemma_2_4 D⟩
  · exact fun D _ => proposition_4_1 D
  · exact ⟨fun _ => proposition_4_2, treewidth_GD_isTheta⟩
