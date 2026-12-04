import Mathlib
import conjectures.tree_product_linear_growth.Family

/-!
`PROOF.md` (G3): a window of length `2 r` of the base path contains at most 6 ends of atoms of
length at least `r` (left ends and right ends counted separately).

Proof. Any two distinct atoms are either nested with a padding `s` (the outer one has length at
least `rho M * s`, the inner one at most `s`), or disjoint with a gap `d` where `M * d` is at
least both lengths (`atomsAt_rel`). Atoms of length in `[r, rho M * r)` ("critical") are then
pairwise disjoint, so their left ends (and their right ends) are more than `r` apart: at most
2 of each in the window. Atoms of length `≥ rho M * r` ("big") have all their ends more than
`2 r` apart, since `rho M > 2 M`: at most one end of a big atom in the window. Total `≤ 5`.
-/

namespace TPLG

/-- `A'` lies inside `A` with a padding `s` on both sides, and `A` has length `≥ rho M * s`. -/
def NestPad (M : ℕ) (A A' : ℕ × ℕ) : Prop :=
  ∃ s, A'.2 ≤ s ∧ rho M * s ≤ A.2 ∧ A.1 + s ≤ A'.1 ∧ A'.1 + A'.2 + s ≤ A.1 + A.2

/-- `A` lies to the left of `A'` with a gap `d ≥ 1`, and `M * d` is at least both lengths. -/
def DisjGap (M : ℕ) (A A' : ℕ × ℕ) : Prop :=
  ∃ d, 1 ≤ d ∧ A.2 ≤ M * d ∧ A'.2 ≤ M * d ∧ A.1 + A.2 + d ≤ A'.1

/-- The relative position of two distinct atoms. -/
def AtomRel (M : ℕ) (A A' : ℕ × ℕ) : Prop :=
  NestPad M A A' ∨ NestPad M A' A ∨ DisjGap M A A' ∨ DisjGap M A' A

theorem len_le_S (M : ℕ) (hM : 1 ≤ M) (γ o : ℕ) (A : ℕ × ℕ) (h : A ∈ atomsAt M γ o) :
    A.2 ≤ S M γ := by
  have := atomsAt_range M hM γ o A h
  omega

theorem rho_mul_S (M γ : ℕ) : rho M * S M γ = S M (γ + 1) := by
  simp only [S, E_succ]
  ring

theorem atomsAt_rel (M : ℕ) (hM : 1 ≤ M) : ∀ (γ o : ℕ) (A A' : ℕ × ℕ),
    A ∈ atomsAt M γ o → A' ∈ atomsAt M γ o → A ≠ A' → AtomRel M A A' := by
  intro γ
  induction γ with
  | zero =>
    intro o A A' hA hA' hne
    simp only [atomsAt, Finset.mem_singleton] at hA hA'
    exact absurd (hA.trans hA'.symm) hne
  | succ γ ih =>
    intro o A A' hA hA' hne
    have key_top : ∀ B, B ∈ (offs M (E M γ) M (o + S M γ)).biUnion (atomsAt M γ) →
        NestPad M (o, S M (γ + 1)) B := by
      intro B hB
      rw [Finset.mem_biUnion] at hB
      obtain ⟨o', ho', hB⟩ := hB
      have h1 := offs_range M (E M γ) M (o + S M γ) o' ho'
      have h2 := atomsAt_range M hM γ o' B hB
      have h3 := S_succ M γ hM
      have h4 : S M γ = M * E M γ := rfl
      refine ⟨S M γ, ?_, (rho_mul_S M γ).le, ?_, ?_⟩
      · omega
      · simp only
        omega
      · simp only
        omega
    have hgap : ∀ p q : ℕ, p ∈ offs M (E M γ) M (o + S M γ) →
        q ∈ offs M (E M γ) M (o + S M γ) → p < q →
        ∀ B ∈ atomsAt M γ p, ∀ B' ∈ atomsAt M γ q, DisjGap M B B' := by
      intro p q hp hq hpq B hB B' hB'
      have h1 := offs_sep M (E M γ) M (o + S M γ) p q hp hq hpq
      have h2 := atomsAt_range M hM γ p B hB
      have h3 := atomsAt_range M hM γ q B' hB'
      have h5 := len_le_S M hM γ p B hB
      have h6 := len_le_S M hM γ q B' hB'
      have h4 : S M γ = M * E M γ := rfl
      exact ⟨E M γ, E_pos M γ, by omega, by omega, by omega⟩
    rw [atomsAt, Finset.mem_insert] at hA hA'
    rcases hA with rfl | hA <;> rcases hA' with rfl | hA'
    · exact absurd rfl hne
    · exact Or.inl (key_top _ hA')
    · exact Or.inr (Or.inl (key_top _ hA))
    · rw [Finset.mem_biUnion] at hA hA'
      obtain ⟨o1, ho1, hA⟩ := hA
      obtain ⟨o2, ho2, hA'⟩ := hA'
      rcases lt_trichotomy o1 o2 with h | rfl | h
      · exact Or.inr (Or.inr (Or.inl (hgap o1 o2 ho1 ho2 h A hA A' hA')))
      · exact ih o1 A A' hA hA' hne
      · exact Or.inr (Or.inr (Or.inr (hgap o2 o1 ho2 ho1 h A' hA' A hA)))

theorem five_le_rho (M : ℕ) : 5 ≤ rho M := by
  have := Nat.one_le_two_pow (n := M - 1)
  unfold rho
  omega

theorem two_mul_lt_rho (M : ℕ) (hM : 1 ≤ M) : 2 * M < rho M := by
  have := Nat.lt_two_pow_self (n := M - 1)
  unfold rho
  omega

theorem big_gap (M r x d : ℕ) (hM : 1 ≤ M) (hr : 1 ≤ r) (hx : rho M * r ≤ x)
    (hd : x ≤ M * d) : 2 * r < d := by
  have h := two_mul_lt_rho M hM
  by_contra hc
  rw [not_lt] at hc
  have h1 : M * d ≤ M * (2 * r) := Nat.mul_le_mul_left M hc
  have h2 : (2 * M + 1) * r ≤ rho M * r := Nat.mul_le_mul_right r h
  nlinarith

theorem crit_pair (M r : ℕ) (A A' : ℕ × ℕ) (h : AtomRel M A A')
    (hA : r ≤ A.2) (hA2 : A.2 < rho M * r) (hA' : r ≤ A'.2) (hA'2 : A'.2 < rho M * r) :
    (A.1 + r < A'.1 ∨ A'.1 + r < A.1) ∧
      (A.1 + A.2 + r < A'.1 + A'.2 ∨ A'.1 + A'.2 + r < A.1 + A.2) := by
  rcases h with ⟨s, h1, h2, h3, h4⟩ | ⟨s, h1, h2, h3, h4⟩ | ⟨d, h1, h2, h3, h4⟩ |
      ⟨d, h1, h2, h3, h4⟩
  · have : rho M * r ≤ rho M * s := Nat.mul_le_mul_left _ (by omega)
    omega
  · have : rho M * r ≤ rho M * s := Nat.mul_le_mul_left _ (by omega)
    omega
  · omega
  · omega

theorem big_pair (M r : ℕ) (hM : 1 ≤ M) (hr : 1 ≤ r) (A A' : ℕ × ℕ) (h : AtomRel M A A')
    (hA : rho M * r ≤ A.2) (hA' : rho M * r ≤ A'.2) :
    (A.1 + 2 * r < A'.1 ∨ A'.1 + 2 * r < A.1) ∧
      (A.1 + A.2 + 2 * r < A'.1 + A'.2 ∨ A'.1 + A'.2 + 2 * r < A.1 + A.2) ∧
      (A.1 + 2 * r < A'.1 + A'.2 ∨ A'.1 + A'.2 + 2 * r < A.1) := by
  have hρ : 2 * r < rho M * r := by
    have := Nat.mul_le_mul_right r (five_le_rho M)
    omega
  rcases h with ⟨s, h1, h2, h3, h4⟩ | ⟨s, h1, h2, h3, h4⟩ | ⟨d, h1, h2, h3, h4⟩ |
      ⟨d, h1, h2, h3, h4⟩
  · omega
  · omega
  · have := big_gap M r A.2 d hM hr hA h2
    omega
  · have := big_gap M r A.2 d hM hr hA h3
    omega

theorem card_le_two_of_sep (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (r u : ℕ)
    (hw : ∀ A ∈ T, u ≤ f A ∧ f A ≤ u + 2 * r)
    (hs : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → f A + r < f B ∨ f B + r < f A) : T.card ≤ 2 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  have := hw a ha
  have := hw b hb
  have := hw c hc'
  have := hs a ha b hb hab
  have := hs a ha c hc' hac
  have := hs b hb c hc' hbc
  omega

theorem count_ends_window (M : ℕ) (hM : 1 ≤ M) (γ o r u : ℕ) (hr : 1 ≤ r) :
    ((atomsAt M γ o).filter (fun A => r ≤ A.2 ∧ u ≤ A.1 ∧ A.1 ≤ u + 2 * r)).card +
    ((atomsAt M γ o).filter
      (fun A => r ≤ A.2 ∧ u ≤ A.1 + A.2 ∧ A.1 + A.2 ≤ u + 2 * r)).card ≤ 6 := by
  have hrel := atomsAt_rel M hM γ o
  have hρr : 2 * r < rho M * r := by
    have := Nat.mul_le_mul_right r (five_le_rho M)
    omega
  set F := atomsAt M γ o with hF
  set L := F.filter (fun A => r ≤ A.2 ∧ u ≤ A.1 ∧ A.1 ≤ u + 2 * r) with hL
  set R := F.filter (fun A => r ≤ A.2 ∧ u ≤ A.1 + A.2 ∧ A.1 + A.2 ≤ u + 2 * r) with hR
  rw [← Finset.card_filter_add_card_filter_not (s := L) (fun A => A.2 < rho M * r),
    ← Finset.card_filter_add_card_filter_not (s := R) (fun A => A.2 < rho M * r)]
  have hLc : (L.filter (fun A => A.2 < rho M * r)).card ≤ 2 := by
    apply card_le_two_of_sep _ (fun A => A.1) r u
    · intro A hA
      simp only [hL, Finset.mem_filter] at hA
      omega
    · intro A hA B hB hne
      simp only [hL, Finset.mem_filter] at hA hB
      exact (crit_pair M r A B (hrel A B hA.1.1 hB.1.1 hne) hA.1.2.1 hA.2 hB.1.2.1 hB.2).1
  have hRc : (R.filter (fun A => A.2 < rho M * r)).card ≤ 2 := by
    apply card_le_two_of_sep _ (fun A => A.1 + A.2) r u
    · intro A hA
      simp only [hR, Finset.mem_filter] at hA
      omega
    · intro A hA B hB hne
      simp only [hR, Finset.mem_filter] at hA hB
      exact (crit_pair M r A B (hrel A B hA.1.1 hB.1.1 hne) hA.1.2.1 hA.2 hB.1.2.1 hB.2).2
  have hLb : (L.filter (fun A => ¬ A.2 < rho M * r)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro A hA B hB
    simp only [hL, Finset.mem_filter] at hA hB
    by_contra hne
    have := big_pair M r hM hr A B (hrel A B hA.1.1 hB.1.1 hne) (by omega) (by omega)
    omega
  have hRb : (R.filter (fun A => ¬ A.2 < rho M * r)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro A hA B hB
    simp only [hR, Finset.mem_filter] at hA hB
    by_contra hne
    have := big_pair M r hM hr A B (hrel A B hA.1.1 hB.1.1 hne) (by omega) (by omega)
    omega
  have hb : (L.filter (fun A => ¬ A.2 < rho M * r)).card +
      (R.filter (fun A => ¬ A.2 < rho M * r)).card ≤ 1 := by
    rcases Finset.eq_empty_or_nonempty (L.filter (fun A => ¬ A.2 < rho M * r)) with h | ⟨A, hA⟩
    · rw [h, Finset.card_empty]
      omega
    rcases Finset.eq_empty_or_nonempty (R.filter (fun A => ¬ A.2 < rho M * r)) with h | ⟨B, hB⟩
    · rw [h, Finset.card_empty]
      omega
    exfalso
    simp only [hL, hR, Finset.mem_filter] at hA hB
    by_cases hAB : A = B
    · subst hAB
      omega
    · have := big_pair M r hM hr A B (hrel A B hA.1.1 hB.1.1 hAB) (by omega) (by omega)
      omega
  omega

end TPLG
