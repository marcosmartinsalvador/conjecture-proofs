import conjectures.posa_square_cycle.LkQ
import conjectures.posa_square_cycle.LkG

/-!
Paths for a link: the ends, and the shape of the heavy edges.
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' a b a' b' : V} {E E' : List V} {Dr : Finset V} {s r r0 t t1 t2 : ℕ}

theorem comm' {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hc : #S + mu G H a + mu G H b < #H) : ∃ z ∈ H, z ∉ S ∧ G.Adj a z ∧ G.Adj b z := by
  have h1 : #(S \ {a, b}) + 2 = #S := by
    have := card_sdiff_add_card_eq_card (s := {a, b}) (t := S) (by
      intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
    rwa [card_pair hab] at this
  obtain ⟨z, hz, hzD, az, bz⟩ := common (G := G) (H := H) (x := a) (y := b) (D := S \ {a, b}) (by omega)
  refine ⟨z, hz, fun hS => hzD ?_, az, bz⟩
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  exact ⟨hS, az.ne', bz.ne'⟩

/-- one more point for an end whose last point misses too much -/
theorem ext1 (T : Tip G H x y E a b) {S : Finset V} (hS : ∀ v ∈ E, v ∈ S)
    (hab : mu G H a + mu G H b ≤ t) (hc : #S + t < #H)
    (hr : ∀ z ∈ H, z ∉ S → G.Adj b z → mu G H b + mu G H z ≤ t) :
    ∃ E1 a1 b1, Tip G H x y E1 a1 b1 ∧ Lk.Tail t E.length (mu G H a1) (mu G H b1) E1.length ∧
      (∀ v ∈ E, v ∈ E1) ∧ (∀ v ∈ E1, v ∈ E ∨ v ∉ S) ∧
      (E1 = E ∧ a1 = a ∧ b1 = b ∨ a1 = b ∧ E1.length = E.length + 1 ∧ b1 ∉ S) := by
  by_cases h2 : 2 * mu G H b ≤ t
  · exact ⟨E, a, b, T, ⟨hab, Or.inl ⟨rfl, h2⟩⟩, fun v hv => hv, fun v hv => Or.inl hv,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨z, hz, hzS, az, bz⟩ := comm' (G := G) (H := H) (hS _ T.mem_a) (hS _ T.mem_b) T.ne (by omega)
    refine ⟨E ++ [z], b, z, T.snoc hz (fun h => hzS (hS _ h)) az bz,
      ⟨hr z hz hzS bz, Or.inr ⟨by simp, by omega⟩⟩, fun v hv => by simp [hv], fun v hv => ?_,
      Or.inr ⟨rfl, by simp, hzS⟩⟩
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact Or.inl hv
    · exact Or.inr hzS

/-- both ends -/
theorem ext2 (T : Tip G H x y E a b) (T' : Tip G H x' y' E' a' b') (hd : ∀ v ∈ E, v ∉ E')
    (hD1 : ∀ v ∈ Dr, v ∉ E ∧ v ∉ E') (h1 : mu G H a + mu G H b ≤ t1) (h2 : mu G H a' + mu G H b' ≤ t2)
    (hn1 : E.length + E'.length + #Dr + t1 < #H) (hn2 : E.length + 1 + E'.length + #Dr + t2 < #H)
    (r1 : ∀ z ∈ H, z ∉ E → z ∉ E' → z ∉ Dr → G.Adj b z → mu G H b + mu G H z ≤ t1)
    (r2 : ∀ z ∈ H, z ∉ E → z ∉ E' → z ∉ Dr → G.Adj b' z → mu G H b' + mu G H z ≤ t2) :
    ∃ E1 a1 b1 E2 a2 b2, Tip G H x y E1 a1 b1 ∧ Tip G H x' y' E2 a2 b2 ∧
      Lk.Tail t1 E.length (mu G H a1) (mu G H b1) E1.length ∧
      Lk.Tail t2 E'.length (mu G H a2) (mu G H b2) E2.length ∧
      (∀ v ∈ E1, v ∉ E2) ∧ (∀ v ∈ Dr, v ∉ E1 ∧ v ∉ E2) ∧ (∀ v ∈ E, v ∈ E1) ∧ (∀ v ∈ E', v ∈ E2) ∧
      (E1 = E ∧ a1 = a ∧ b1 = b ∨ a1 = b ∧ E1.length = E.length + 1 ∧ b1 ∉ E ∧ b1 ∉ E') ∧
      (E2 = E' ∧ a2 = a' ∧ b2 = b' ∨ a2 = b' ∧ E2.length = E'.length + 1 ∧ b2 ∉ E ∧ b2 ∉ E') := by
  have cd : ∀ L : List V, #(L.toFinset ∪ E'.toFinset ∪ Dr) ≤ L.length + E'.length + #Dr := by
    intro L
    have e1 := card_union_le (L.toFinset ∪ E'.toFinset) Dr
    have e2 := card_union_le L.toFinset E'.toFinset
    have e3 := List.toFinset_card_le L
    have e4 := List.toFinset_card_le E'
    omega
  have ms : ∀ (L : List V) v, v ∈ L.toFinset ∪ E'.toFinset ∪ Dr ↔ (v ∈ L ∨ v ∈ E') ∨ v ∈ Dr := by
    intro L v; simp only [mem_union, List.mem_toFinset]
  obtain ⟨E1, a1, b1, p1, p2, p3, p4, p5⟩ := ext1 T (S := E.toFinset ∪ E'.toFinset ∪ Dr)
    (fun v hv => (ms E v).2 (Or.inl (Or.inl hv))) h1 (by have := cd E; omega) (fun z hz hzS => by
      rw [ms] at hzS; push Not at hzS; exact r1 z hz hzS.1.1 hzS.1.2 hzS.2)
  have l1 : E1.length ≤ E.length + 1 := by
    rcases p5 with ⟨rfl, -⟩ | ⟨-, h, -⟩ <;> omega
  obtain ⟨E2, a2, b2, q1, q2, q3, q4, q5⟩ := ext1 T' (S := E1.toFinset ∪ E'.toFinset ∪ Dr)
    (fun v hv => (ms E1 v).2 (Or.inl (Or.inr hv))) h2 (by have := cd E1; omega) (fun z hz hzS => by
      rw [ms] at hzS; push Not at hzS
      exact r2 z hz (fun h => hzS.1.1 (p3 z h)) hzS.1.2 hzS.2)
  refine ⟨E1, a1, b1, E2, a2, b2, p1, q1, p2, q2, ?_, ?_, p3, q3, ?_, ?_⟩
  · intro v hv hv'
    rcases q4 v hv' with g | g
    · rcases p4 v hv with g' | g'
      · exact hd v g' g
      · exact g' ((ms E v).2 (Or.inl (Or.inr g)))
    · exact g ((ms E1 v).2 (Or.inl (Or.inl hv)))
  · intro v hv
    constructor
    · intro g
      rcases p4 v g with g' | g'
      · exact (hD1 v hv).1 g'
      · exact g' ((ms E v).2 (Or.inr hv))
    · intro g
      rcases q4 v g with g' | g'
      · exact (hD1 v hv).2 g'
      · exact g' ((ms E1 v).2 (Or.inr hv))
  · refine p5.imp id fun g => ⟨g.1, g.2.1, ?_⟩
    have := g.2.2; rw [ms] at this; push Not at this; exact this.1
  · refine q5.imp id fun g => ⟨g.1, g.2.1, ?_⟩
    have := g.2.2; rw [ms] at this; push Not at this
    exact ⟨fun h => this.1.1 (p3 _ h), this.1.2⟩

/-- from the ends to the path -/
theorem go (h : Side G k u c f H) (T : Tip G H x y E a b) (T' : Tip G H x' y' E' a' b')
    (hd : ∀ v ∈ E, v ∉ E') (hDr : Dr ⊆ H) (hD1 : ∀ v ∈ Dr, v ∉ E ∧ v ∉ E') (hs : s + 1 = u)
    (hr : ∀ v ∈ H, ∀ w ∈ H, v ∉ E → v ∉ E' → v ∉ Dr → w ∉ E → w ∉ E' → w ∉ Dr → G.Adj v w →
      mu G H v + mu G H w ≤ r)
    (hsee : ∀ v ∈ H, v ∉ E → v ∉ E' → v ∉ Dr → ∀ w ∈ H, (w = a ∨ w = b) ∨ (w = a' ∨ w = b') → G.Adj v w →
      mu G H v + mu G H w ≤ r0)
    (key : ∀ q J, q + E.length + E'.length + #Dr = #H →
      Lk.Need r0 #H q J (mu G H a) (mu G H b) (mu G H a') (mu G H b') →
      Lk.Fits s r (mu G H a) (mu G H b) (mu G H a') (mu G H b') #Dr q J) :
    ∃ P, Path G f x y y' x' P ∧ c ≤ 2 * P.length + 1 := by
  refine h.fin_path T T' hd hDr hD1 hs hr fun q J hq hJ => key q J hq ?_
  rcases hJ with h0 | ⟨v, hv, v1, v2, v3, m0, j1, j2⟩
  · exact Or.inl h0
  · have see := hsee v hv v1 v2 v3
    exact Or.inr ⟨mu G H v, m0, _, _, _, _, j1, j2, h.mu_le hv,
      see_of (see a (T.mem _ T.mem_a) (by simp)), see_of (see b (T.mem _ T.mem_b) (by simp)),
      see_of (see a' (T'.mem _ T'.mem_a) (by simp)), see_of (see b' (T'.mem _ T'.mem_b) (by simp))⟩

/-- the same when nothing is known about edges to `a` -/
theorem go3 (h : Side G k u c f H) (T : Tip G H x y E a b) (T' : Tip G H x' y' E' a' b')
    (hd : ∀ v ∈ E, v ∉ E') (hs : s + 1 = u)
    (hr : ∀ v ∈ H, ∀ w ∈ H, v ∉ E → v ∉ E' → w ∉ E → w ∉ E' → G.Adj v w →
      mu G H v + mu G H w ≤ r)
    (hsee : ∀ v ∈ H, v ∉ E → v ∉ E' → ∀ w ∈ H, w = b ∨ (w = a' ∨ w = b') → G.Adj v w →
      mu G H v + mu G H w ≤ r0)
    (key : ∀ q J, q + E.length + E'.length = #H →
      (J = 0 ∨ ∃ m m0 e2 e3 e4, 2 * J + q ≤ 3 * m0 + 3 ∧ m0 + e2 + e3 + e4 ≤ m ∧ 3 * m + 2 ≤ #H ∧
        Lk.See r0 m (mu G H b) e2 ∧ Lk.See r0 m (mu G H a') e3 ∧ Lk.See r0 m (mu G H b') e4) →
      Lk.Fits s r (mu G H a) (mu G H b) (mu G H a') (mu G H b') 0 q J) :
    ∃ P, Path G f x y y' x' P ∧ c ≤ 2 * P.length + 1 := by
  refine h.fin_path (Dr := ∅) (r := r) T T' hd (by simp) (by simp) hs
    (fun v hv w hw v1 v2 _ w1 w2 _ => hr v hv w hw v1 v2 w1 w2) fun q J hq hJ => ?_
  rw [card_empty] at hq ⊢
  refine key q J hq ?_
  rcases hJ with h0 | ⟨v, hv, v1, v2, v3, m0, j1, j2⟩
  · exact Or.inl h0
  · have see := hsee v hv v1 v2
    exact Or.inr ⟨mu G H v, m0, _, _, _, j1, by omega, h.mu_le hv,
      see_of (see b (T.mem _ T.mem_b) (by simp)),
      see_of (see a' (T'.mem _ T'.mem_a) (by simp)), see_of (see b' (T'.mem _ T'.mem_b) (by simp))⟩

end Side

end Posa
