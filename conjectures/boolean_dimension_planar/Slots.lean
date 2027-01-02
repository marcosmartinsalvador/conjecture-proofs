import Mathlib

/-!
PROOF.md, part B, first part: arcs on a line that do not cross (B1).
-/

namespace BDP

/-- (B1), with the colours of the two ends prescribed. -/
theorem nc_aux (R : ℕ → ℕ → Prop)
    (hR : ∀ a b c d, R a c → R b d → a < b → b < c → c < d → False) :
    ∀ n i k : ℕ, k - i ≤ n → i < k → ∀ α β : Fin 3, α ≠ β →
      ∃ h : ℕ → Fin 3, h i = α ∧ h k = β ∧
        ∀ a b, i ≤ a → a < b → b ≤ k → R a b → h a ≠ h b := by
  intro n
  induction n with
  | zero => intro i k h1 h2; omega
  | succ n ih =>
    intro i k h1 h2 α β hab
    by_cases hk : k = i + 1
    · subst hk
      refine ⟨fun x => if x = i then α else β, by simp, by simp, ?_⟩
      intro a b ha hlt hb _
      have h3 : a = i := by omega
      have h4 : b = i + 1 := by omega
      subst h3; subst h4; simpa using hab
    · -- a point that splits all arcs but `(i,k)`
      have hj : ∃ j, i < j ∧ j < k ∧
          ∀ a b, i ≤ a → a < b → b ≤ k → R a b → (a = i ∧ b = k) ∨ b ≤ j ∨ j ≤ a := by
        by_cases hex : ∃ j, j < k ∧ i < j ∧ R i j
        · classical
          let T := (Finset.range k).filter (fun j => i < j ∧ R i j)
          have hT : T.Nonempty := by
            obtain ⟨j, h3, h4, h5⟩ := hex
            exact ⟨j, by simp [T, h3, h4, h5]⟩
          have hm := T.max'_mem hT
          have hm' : T.max' hT < k ∧ i < T.max' hT ∧ R i (T.max' hT) := by
            simpa [T] using hm
          refine ⟨T.max' hT, hm'.2.1, hm'.1, ?_⟩
          intro a b ha hlt hb hr
          by_contra hcon
          push Not at hcon
          obtain ⟨h6, h7, h8⟩ := hcon
          rcases Nat.lt_or_ge i a with h9 | h9
          · exact hR i a _ b hm'.2.2 hr h9 h8 h7
          · have h10 : a = i := by omega
            subst h10
            have h11 : b < k := lt_of_le_of_ne hb (h6 rfl)
            have h12 : b ∈ T := by simp [T, h11, hlt, hr]
            have := T.le_max' b h12
            omega
        · refine ⟨i + 1, by omega, by omega, ?_⟩
          intro a b ha hlt hb hr
          by_cases h9 : a = i
          · subst h9
            by_cases h10 : b = k
            · exact Or.inl ⟨rfl, h10⟩
            · exact absurd ⟨b, by omega, hlt, hr⟩ hex
          · right; right; omega
      obtain ⟨j, h3, h4, h5⟩ := hj
      obtain ⟨γ, hγ⟩ : ∃ γ : Fin 3, γ ≠ α ∧ γ ≠ β := by
        revert α β; decide
      obtain ⟨f, f1, f2, f3⟩ := ih i j (by omega) h3 α γ hγ.1.symm
      obtain ⟨g, g1, g2, g3⟩ := ih j k (by omega) h4 γ β hγ.2
      refine ⟨fun x => if x ≤ j then f x else g x, by simp [h3.le, f1], by simp [Nat.not_le.2 h4, g2], ?_⟩
      intro a b ha hlt hb hr
      rcases h5 a b ha hlt hb hr with ⟨h6, h7⟩ | h6 | h6
      · subst h6; subst h7
        simp [h3.le, Nat.not_le.2 h4, f1, g2, hab]
      · have h7 : a ≤ j := by omega
        simpa [h6, h7] using f3 a b ha hlt h6 hr
      · have h7 : ¬ b ≤ j := by omega
        by_cases h8 : a = j
        · subst h8
          have := g3 a b le_rfl hlt hb hr
          simpa [h7, f2, g1] using this
        · have h9 : ¬ a ≤ j := by omega
          simpa [h7, h9] using g3 a b h6 hlt hb hr

/-- (B1) -/
theorem nc3 (R : ℕ → ℕ → Prop)
    (hR : ∀ a b c d, R a c → R b d → a < b → b < c → c < d → False) (N : ℕ) :
    ∃ h : ℕ → Fin 3, ∀ a b, a < b → b ≤ N → R a b → h a ≠ h b := by
  obtain ⟨h, _, _, h3⟩ := nc_aux R hR (N + 1) 0 (N + 1) (by omega) (by omega) 0 1 (by decide)
  exact ⟨h, fun a b hab hb hr => h3 a b (Nat.zero_le _) hab (by omega) hr⟩

/-- Slots: cut the line at the points of `P`; intervals `(a i, b i)` that do not cross. -/
theorem slots {ι : Type*} (P : Finset ℤ) (a b : ι → ℤ)
    (h : ∀ i j, a i < a j → a j < b i → b i < b j → False) :
    ∃ c : ℤ → Fin 3, (∀ x y, (∀ z ∈ P, z < x ↔ z < y) → c x = c y) ∧
      ∀ i, (∃ z ∈ P, a i ≤ z ∧ z < b i) → c (a i) ≠ c (b i) := by
  classical
  let sl : ℤ → ℕ := fun x => (P.filter (· < x)).card
  have mono : ∀ x y, x ≤ y → sl x ≤ sl y := by
    intro x y hxy
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, by omega⟩
  have lt_of : ∀ x y, sl x < sl y → x < y := by
    intro x y hxy
    by_contra hc
    have := mono y x (by omega)
    omega
  obtain ⟨g, hg⟩ := nc3 (fun c d => ∃ i, sl (a i) = c ∧ sl (b i) = d) (by
    rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ h1 h2 h3
    exact h i j (lt_of _ _ h1) (lt_of _ _ h2) (lt_of _ _ h3)) P.card
  refine ⟨fun x => g (sl x), ?_, ?_⟩
  · intro x y hxy
    have : P.filter (· < x) = P.filter (· < y) := Finset.filter_congr (by simpa using hxy)
    simp [sl, this]
  · rintro i ⟨z, hz, h1, h2⟩
    apply hg
    · apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, by omega⟩
      · intro hc
        have := hc (Finset.mem_filter.2 ⟨hz, h2⟩)
        simp only [Finset.mem_filter] at this
        omega
    · exact Finset.card_filter_le _ _
    · exact ⟨i, rfl, rfl⟩

end BDP
