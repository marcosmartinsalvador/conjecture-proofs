import conjectures.posa_square_cycle.LkT
import conjectures.posa_square_cycle.Swap

/-!
**Paths for a link, all cases**: two disjoint pairs of `H` are joined by a path with at least half as
many points as the cycle, when any two disjoint edges are light enough together (`hF`).
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' p q r : V} {s t : ℕ}

/-- the heavy edges form a star -/
theorem far_star (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) (h2 : mu G H x' ≤ s) (hpH : p ∈ H) (hqH : q ∈ H)
    (hpq : p ≠ q)
    (hEs : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → G.Adj v w → mu G H v + mu G H w ≤ s)
    (hEt : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  by_cases p1 : p = x ∨ p = y
  · exact h.path_star hk hc hs ht w h1 hqH hpq p1 hEs hEt
  by_cases p2 : p = x' ∨ p = y'
  · exact (h.path_star hk hc hs ht w.symm h2 hqH hpq p2 hEs hEt).symm
  push Not at p1 p2
  by_cases q1 : q = x' ∨ q = y'
  · exact h.path_b hk hc hs ht w hpH ⟨p1.1, p1.2, p2.1, p2.2⟩ q1 hEs hEt
  by_cases q2 : q = x ∨ q = y
  · exact (h.path_b hk hc hs ht w.symm hpH ⟨p2.1, p2.2, p1.1, p1.2⟩ q2 hEs hEt).symm
  push Not at q1 q2
  refine h.path_t (Dr := {p, q}) hk hc hs ht w ?_ card_le_two ?_
    (hEt _ w.hx _ w.hy p1.1.symm p1.2.symm q2.1.symm q2.2.symm w.xy)
    (hEt _ w.hx' _ w.hy' p2.1.symm p2.2.symm q1.1.symm q1.2.symm w.xy') ?_
  · intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
  · intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [⟨p1.1, p1.2, p2.1, p2.2⟩, ⟨q2.1, q2.2, q1.1, q1.2⟩]
  · intro v hv w hw v1 w1 _ _ _ _ g
    simp only [mem_insert, mem_singleton, not_or] at v1 w1
    exact hEt v hv w hw v1.1 w1.1 v1.2 w1.2 g

/-- the heavy edges form a triangle -/
theorem far_tri (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) (h2 : mu G H x' ≤ s) {T : Finset V} (hT : T ⊆ H)
    (hT3 : #T = 3)
    (hE : ∀ v ∈ H, ∀ w ∈ H, ¬ (v ∈ T ∧ w ∈ T) → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  by_cases g1 : x ∈ T ∧ y ∈ T
  · exact h.path_tri hk hc hs ht w h1 hT hT3 g1.1 g1.2 hE
  by_cases g2 : x' ∈ T ∧ y' ∈ T
  · exact (h.path_tri hk hc hs ht w.symm h2 hT hT3 g2.1 g2.2 hE).symm
  have e1 := hE _ w.hx _ w.hy g1 w.xy
  have e2 := hE _ w.hx' _ w.hy' g2 w.xy'
  by_cases g3 : ∃ v ∈ T, v = x ∨ v = y ∨ v = x' ∨ v = y'
  · obtain ⟨v, hv, hvW⟩ := g3
    refine h.path_t (Dr := T \ {x, y, x', y'}) hk hc hs ht w (sdiff_subset.trans hT) ?_ ?_ e1 e2 ?_
    · have : T \ {x, y, x', y'} ⊆ T.erase v := by
        intro z hz
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
        refine mem_erase.2 ⟨?_, hz.1⟩
        rintro rfl
        tauto
      have := card_le_card this
      rw [card_erase_of_mem hv] at this
      omega
    · intro v hv
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
      exact hv.2
    · intro v hv w hw v1 _ v2 v3 v4 v5 g
      refine hE v hv w hw (fun g' => v1 ?_) g
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      exact ⟨g'.1, v2, v3, v4, v5⟩
  · push Not at g3
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := card_eq_three.1 hT3
    refine h.path_t (Dr := {p, q}) hk hc hs ht w ?_ card_le_two ?_ e1 e2 ?_
    · refine Finset.Subset.trans ?_ hT
      intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢; tauto
    · intro v hv
      exact g3 v (by simp only [mem_insert, mem_singleton] at hv ⊢; tauto)
    · intro v hv w hw v1 w1 _ _ _ _ g
      refine hE v hv w hw (fun g' => ?_) g
      simp only [mem_insert, mem_singleton, not_or] at v1 w1 g'
      obtain ⟨g4, g5⟩ := g'
      have a1 : v = r := by tauto
      have a2 : w = r := by tauto
      exact g.ne (a1.trans a2.symm)

/-- **The long path.** -/
theorem far (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (w : Two G H x y x' y')
    (h1 : mu G H x + 1 ≤ u) (h2 : mu G H x' + 1 ≤ u)
    (hF : ∀ x y x' y' : V, Two G H x y x' y' → u ≤ mu G H x + mu G H y →
      mu G H x' + mu G H y' + 2 ≤ u) : Far G f c x y x' y' := by
  obtain ⟨s, hs⟩ : ∃ s, s + 1 = u := ⟨u - 1, by omega⟩
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  by_cases hA : ∀ v ∈ H, ∀ w ∈ H, G.Adj v w → mu G H v + mu G H w ≤ s
  · exact h.path_a hk hc hs w hA
  push Not at hA
  obtain ⟨p, hp, q, hq, pq, fat⟩ := hA
  -- an edge that misses `p, q`
  have hs1 : 1 ≤ s := by
    obtain ⟨a, ha, ha2⟩ : ∃ a ∈ H, a ∉ ({p, q} : Finset V) := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show H ⊆ {p, q} from hcon)
      have := card_le_two (a := p) (b := q)
      omega
    have hma := h.mu_le ha
    have hmp := h.mu_le hp
    obtain ⟨b, hb, hbS, ab, -⟩ := comm' (G := G) (H := H) (S := {a, p, q}) (a := a) (b := p)
      (by simp) (by simp) (by rintro rfl; simp at ha2) (by
        have := card_le_three (a := a) (b := p) (c := q)
        omega)
    simp only [mem_insert, mem_singleton, not_or] at ha2 hbS
    have := hF p q a b ⟨hp, hq, ha, hb, pq, ab, Ne.symm ha2.1, Ne.symm hbS.2.1, Ne.symm ha2.2,
      Ne.symm hbS.2.2⟩ (by omega)
    omega
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = s := ⟨s - 1, by omega⟩
  have key : ∀ a ∈ H, ∀ b ∈ H, G.Adj a b → s < mu G H a + mu G H b → ∀ v ∈ H, ∀ w ∈ H, v ≠ a → w ≠ a →
      v ≠ b → w ≠ b → G.Adj v w → mu G H v + mu G H w ≤ t := by
    intro a ha b hb ab hab v hv w hw v1 w1 v2 w2 vw
    have := hF a b v w ⟨ha, hb, hv, hw, ab, vw, v1.symm, w1.symm, v2.symm, w2.symm⟩ (by omega)
    omega
  by_cases hP : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → G.Adj v w → mu G H v + mu G H w ≤ s
  · exact h.far_star hk hc hs ht w (by omega) (by omega) hp hq pq.ne hP (key p hp q hq pq fat)
  by_cases hQ : ∀ v ∈ H, ∀ w ∈ H, v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ s
  · refine h.far_star hk hc hs ht w (by omega) (by omega) hq hp pq.ne' hQ ?_
    intro v hv w hw a1 a2 a3 a4 g
    exact key p hp q hq pq fat v hv w hw a3 a4 a1 a2 g
  push Not at hP hQ
  obtain ⟨r, hr, rp, qr, fat1⟩ : ∃ r ∈ H, r ≠ p ∧ G.Adj q r ∧ s < mu G H q + mu G H r := by
    obtain ⟨v, hv, w, hw, v1, w1, vw, g⟩ := hP
    by_cases e1 : v = q
    · subst e1; exact ⟨w, hw, w1, vw, g⟩
    · by_cases e2 : w = q
      · subst e2; exact ⟨v, hv, v1, vw.symm, by omega⟩
      · have := key p hp q hq pq fat v hv w hw v1 w1 e1 e2 vw
        omega
  obtain ⟨r', hr', rq', pr', fat2⟩ : ∃ r ∈ H, r ≠ q ∧ G.Adj p r ∧ s < mu G H p + mu G H r := by
    obtain ⟨v, hv, w, hw, v1, w1, vw, g⟩ := hQ
    by_cases e1 : v = p
    · subst e1; exact ⟨w, hw, w1, vw, g⟩
    · by_cases e2 : w = p
      · subst e2; exact ⟨v, hv, v1, vw.symm, by omega⟩
      · have := key p hp q hq pq fat v hv w hw e1 e2 v1 w1 vw
        omega
  have rr : r' = r := by
    by_contra hne
    have := key q hq r hr qr fat1 p hp r' hr' pq.ne rq' rp.symm hne pr'
    omega
  subst rr
  refine h.far_tri (T := {p, q, r'}) hk hc hs ht w (by omega) (by omega) ?_ ?_ ?_
  · intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  · exact card_eq_three.2 ⟨p, q, r', pq.ne, rp.symm, qr.ne, rfl⟩
  · intro v hv w hw hvw g
    simp only [mem_insert, mem_singleton] at hvw
    by_contra hcon
    have k1 := key p hp q hq pq fat v hv w hw
    have k2 := key q hq r' hr qr fat1 v hv w hw
    have k3 := key p hp r' hr pr' fat2 v hv w hw
    rcases not_and_or.1 hvw with o | o
    · push Not at o
      by_cases a1 : w = p
      · subst a1; exact hcon (k2 o.2.1 pq.ne o.2.2 rp.symm g)
      · by_cases a2 : w = q
        · subst a2; exact hcon (k3 o.1 a1 o.2.2 qr.ne g)
        · exact hcon (k1 o.1 a1 o.2.1 a2 g)
    · push Not at o
      by_cases a1 : v = p
      · subst a1; exact hcon (k2 pq.ne o.2.1 rp.symm o.2.2 g)
      · by_cases a2 : v = q
        · subst a2; exact hcon (k3 a1 o.1 qr.ne o.2.2 g)
        · exact hcon (k1 a1 o.1 a2 o.2.1 g)

end Side

end Posa
