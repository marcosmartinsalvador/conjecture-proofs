import Mathlib.Combinatorics.SimpleGraph.Operations
import conjectures.posa_square_cycle.Case

/-!
**Small sizes from the cases.** A counterexample with as many edges as possible has its points in a
round in which one pair is missing.
-/

namespace Posa

open Finset Classical

theorem small_of_noRound {k s1 s2 : ℕ} (hk : 2 ≤ k) (hs1 : s1 + 1 < 3 * k) (hs2 : s2 + 2 < 3 * k)
    (h1 : Cert.NoRound k s1 (s1 + 1)) (h2 : Cert.NoRound k s2 (s2 + 2))
    (IH : ∀ m, 3 ≤ m → m < 3 * k → Span m) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 3 * k) (hdeg : ∀ v, 2 * k ≤ #{y | G.Adj v y}) :
    ∃ l, SqCyc G l ∧ 2 * k < l.length := by
  by_contra hno
  push Not at hno
  obtain ⟨G', hG', hmax⟩ := (Set.toFinite {G' : SimpleGraph V | G ≤ G' ∧ ∀ l, SqCyc G' l →
    l.length ≤ 2 * k}).exists_maximal ⟨G, le_refl _, hno⟩
  obtain ⟨hle, hno'⟩ := hG'
  have hdeg' : ∀ G'' : SimpleGraph V, G ≤ G'' → ∀ v, 2 * k ≤ #{y | G''.Adj v y} := fun G'' h v =>
    le_trans (hdeg v) (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hy).2⟩)
  -- a graph above `G` with a round of all points has a long cycle
  have hfull : ∀ g, ¬ CycF G' (3 * k) g := fun g hg => by
    have := hno' _ (hg.toList 0)
    rw [seg_length] at this
    omega
  obtain ⟨x, y, hxy, hadj⟩ : ∃ x y, x ≠ y ∧ ¬ G'.Adj x y := by
    by_contra hc
    push Not at hc
    let e := (Fintype.equivFinOfCardEq hV).symm
    have hn : ∀ s t, s < t → t < s + 3 * k →
        e ⟨s % (3 * k), Nat.mod_lt _ (by omega)⟩ ≠ e ⟨t % (3 * k), Nat.mod_lt _ (by omega)⟩ :=
      fun s t h h' h'' => Cert.mod_ne' h h' (Fin.mk.inj_iff.1 (e.injective h''))
    exact hfull (fun i => e ⟨i % (3 * k), Nat.mod_lt _ (by omega)⟩)
      ⟨by omega, fun t => by simp, hn, fun t => hc _ _ (hn _ _ (by omega) (by omega)),
        fun t => hc _ _ (hn _ _ (by omega) (by omega))⟩
  -- add the pair `{x, y}`
  set G'' := G' ⊔ SimpleGraph.edge x y with hG''
  have hle'' : G' ≤ G'' := le_sup_left
  have hadj'' : ∀ a b, G''.Adj a b → G'.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b h
    rw [hG'', SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
    rcases h with h | ⟨h, -⟩
    · exact Or.inl h
    · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  obtain ⟨l, hl, hll⟩ : ∃ l, SqCyc G'' l ∧ 2 * k < l.length := by
    by_contra hc
    push Not at hc
    have := hmax ⟨le_trans hle hle'', hc⟩ hle''
    refine hadj (this ?_)
    rw [hG'', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
  obtain ⟨g, hg⟩ := full_of_long IH G'' hV (hdeg' G'' (le_trans hle hle'')) hl hll
  -- the missing pair is one or two places apart
  have key : ∀ t d s, (d = 1 ∨ d = 2) → s + d < 3 * k → ¬ G'.Adj (g t) (g (t + d)) →
      ¬ Cert.NoRound k s (s + d) := by
    intro t d s hd hs hnot hR
    have hgt : G''.Adj (g t) (g (t + d)) := by
      rcases hd with rfl | rfl
      · exact hg.adj1 t
      · exact hg.adj2 t
    have hxyt := (hadj'' _ _ hgt).resolve_left hnot
    set t0 := t + 3 * k - s with ht0
    have e1 : g (s + t0) = g t := by rw [show s + t0 = t + 3 * k by omega, hg.per]
    have e2 : g (s + d + t0) = g (t + d) := by
      rw [show s + d + t0 = t + d + 3 * k by omega, hg.per]
    have hinj : ∀ p q, p < 3 * k → q < 3 * k → g (p + t0) = g (q + t0) → p = q := by
      intro p q hp hq h
      rcases lt_trichotomy p q with h1 | h1 | h1
      · exact absurd h (hg.inj _ _ (by omega) (by omega))
      · exact h1
      · exact absurd h.symm (hg.inj _ _ (by omega) (by omega))
    refine hR V G' (fun i => g (i + t0)) hV (hdeg' G' hle) hinj ?_ ?_ hno'
    · intro p q hp hq hnear
      obtain ⟨n1, n2, n3⟩ := Cert.near_true hnear
      have hG2 : G''.Adj (g (p + t0)) (g (q + t0)) := by
        have a1 : ∀ a b, (b = a + 1 ∨ b = a + 2) → G''.Adj (g a) (g b) := by
          rintro a b (rfl | rfl)
          · exact hg.adj1 a
          · exact hg.adj2 a
        rcases le_or_gt p q with h | h
        · rw [show q + 3 * k - p = q - p + 3 * k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at n1
          by_cases h3 : q = p + 1 ∨ q = p + 2
          · exact a1 _ _ (by omega)
          · rw [← hg.per (p + t0)]
            exact (a1 _ _ (by omega)).symm
        · rw [Nat.mod_eq_of_lt (by omega)] at n1
          by_cases h3 : p = q + 1 ∨ p = q + 2
          · exact (a1 _ _ (by omega)).symm
          · rw [← hg.per (q + t0)]
            exact a1 _ _ (by omega)
      refine (hadj'' _ _ hG2).resolve_right fun h => ?_
      have h' : (g (p + t0) = g (s + t0) ∧ g (q + t0) = g (s + d + t0)) ∨
          (g (p + t0) = g (s + d + t0) ∧ g (q + t0) = g (s + t0)) := by
        rw [e1, e2]
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hxyt with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
          rw [a, b, a', b'] <;> simp
      rcases h' with ⟨a, b⟩ | ⟨a, b⟩
      · exact n2 ⟨hinj _ _ hp (by omega) a, hinj _ _ hq (by omega) b⟩
      · exact n3 ⟨hinj _ _ hp (by omega) a, hinj _ _ hq (by omega) b⟩
    · rw [e1, e2]; exact hnot
  refine hfull g ⟨hg.three, hg.per, hg.inj, fun t => ?_, fun t => ?_⟩
  · by_contra h; exact key t 1 s1 (Or.inl rfl) hs1 h h1
  · by_contra h; exact key t 2 s2 (Or.inr rfl) hs2 h h2

end Posa
