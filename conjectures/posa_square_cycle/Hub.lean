import conjectures.posa_square_cycle.Far

/-!
**The hub.** If every edge of `H` avoids an exact edge (sum of degrees `c + 2`) at the place `o`,
then nearly all pairs are next to `o`.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

theorem At.symm {x y : V} {o : ℕ} (h : At S x y o) : At S y x o :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

theorem At.mod (h : Sys G H S N d c k u L) {x y : V} {o o' : ℕ} (e : o % c = o' % c)
    (ha : At S x y o) : At S x y o' := by
  have e1 := h.S_eq e
  have e2 : (o + 1) % c = (o' + 1) % c := by rw [Nat.add_mod, e, ← Nat.add_mod]
  have e3 := h.S_eq e2
  unfold At at *
  rw [← e1.1, ← e1.2, ← e3.2]; exact ha

/-- an edge at `o` goes in there -/
theorem At.inE {x y : V} {o : ℕ} (ha : At S x y o) : InE S N x y o ∨ InE S N y x o := by
  obtain ⟨h1, h2, h3 | h3, -⟩ := ha
  exacts [Or.inl ⟨h3, h1, Or.inl h2⟩, Or.inr ⟨h3, h2, Or.inl h1⟩]

/-- an edge at `o` goes out there -/
theorem At.outE {x y : V} {o : ℕ} (ha : At S x y o) :
    OutE S N x y (o + 1) ∨ OutE S N y x (o + 1) := by
  obtain ⟨h1, h2, -, h3 | h3⟩ := ha
  exacts [Or.inl ⟨h1, h3, Or.inl h2⟩, Or.inr ⟨h2, h3, Or.inl h1⟩]

/-- exact edges without a common end have the same place -/
theorem at_unique (h : Sys G H S N d c k u L) {x y x' y' : V} (hx : x ∈ H) (hy : y ∈ H)
    (hx' : x' ∈ H) (hy' : y' ∈ H) (g : G.Adj x y) (g' : G.Adj x' y') (ha : Apart x y x' y')
    (d1 : #(nonN G H x) ≤ u) (d2 : #(nonN G H y) ≤ u) (d3 : #(nonN G H x') ≤ u)
    (d4 : #(nonN G H y') ≤ u) {o o' : ℕ} (a1 : At S x y o) (a2 : At S x' y' o') :
    o % c = o' % c := by
  have h0 := h.hc0
  have hL := h.hL
  obtain ⟨h1, h2, h3, h4⟩ := ha
  -- one direction
  have key : ∀ {x y x' y' : V}, x ∈ H → y ∈ H → x' ∈ H → y' ∈ H → G.Adj x y → G.Adj x' y' →
      Apart x y x' y' → #(nonN G H x) ≤ u → #(nonN G H y) ≤ u → #(nonN G H x') ≤ u →
      #(nonN G H y') ≤ u → ∀ {o o' : ℕ}, At S x y o → At S x' y' o' → o + 1 ≤ o' → o' ≤ o + L →
      False := by
    intro x y x' y' hx hy hx' hy' g g' ⟨h1, h2, h3, h4⟩ d1 d2 d3 d4 o o' a1 a2 l1 l2
    rcases At.inE (N := N) a1 with i1 | i1 <;> rcases At.outE (N := N) a2 with i2 | i2
    · exact h.lk x hx y hy x' hx' y' hy' g g' ⟨h1, h2, h3, h4⟩ d1 d3 _ _ (by omega) (by omega) i1 i2
    · exact h.lk x hx y hy y' hy' x' hx' g g'.symm ⟨h2, h1, h4, h3⟩ d1 d4 _ _ (by omega) (by omega)
        i1 i2
    · exact h.lk y hy x hx x' hx' y' hy' g.symm g' ⟨h3, h4, h1, h2⟩ d2 d3 _ _ (by omega) (by omega)
        i1 i2
    · exact h.lk y hy x hx y' hy' x' hx' g.symm g'.symm ⟨h4, h3, h2, h1⟩ d2 d4 _ _ (by omega)
        (by omega) i1 i2
  by_contra hne
  have m1 := Nat.mod_lt o (show 0 < c by omega)
  have m2 := Nat.mod_lt o' (show 0 < c by omega)
  have b1 : At S x y (o % c) := At.mod h (Nat.mod_mod _ _).symm a1
  have b2 : At S x' y' (o' % c) := At.mod h (Nat.mod_mod _ _).symm a2
  have b1' : At S x y (o % c + c) := At.mod h (by simp) a1
  have b2' : At S x' y' (o' % c + c) := At.mod h (by simp) a2
  have ap : Apart x' y' x y := ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
  rcases Nat.lt_or_ge (o % c) (o' % c) with l | l
  · by_cases l2 : o' % c ≤ o % c + L
    · exact key hx hy hx' hy' g g' ⟨h1, h2, h3, h4⟩ d1 d2 d3 d4 b1 b2 (by omega) l2
    · exact key hx' hy' hx hy g' g ap d3 d4 d1 d2 b2 b1' (by omega) (by omega)
  · by_cases l2 : o % c ≤ o' % c + L
    · exact key hx' hy' hx hy g' g ap d3 d4 d1 d2 b2 b1 (by omega) l2
    · exact key hx hy hx' hy' g g' ⟨h1, h2, h3, h4⟩ d1 d2 d3 d4 b1 b2' (by omega) (by omega)

/-- every edge avoids an edge at `o` -/
def Hub (G : SimpleGraph V) (H : Finset V) (S : ℕ → Finset V) (u o : ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, G.Adj x y → ∃ a ∈ H, ∃ b ∈ H, G.Adj a b ∧ #(nonN G H a) ≤ u ∧ #(nonN G H b) ≤ u ∧
    At S a b o ∧ Apart a b x y

/-- a pair not next to `o` belongs only to points with `u` nonN-neighbours, which see both places -/
theorem hub_pair (h : Sys G H S N d c k u L) {o : ℕ} (hub : Hub G H S u o) {x : V}
    (dx : #(nonN G H x) ≤ u) {t : ℕ} (x1 : x ∈ S t) (x2 : x ∈ S (t + 1)) (n1 : t % c ≠ o % c)
    (n2 : t % c ≠ (o + 1) % c) : S t = nonN G H x ∧ S (t + 1) = nonN G H x := by
  have h0 := h.hc0
  have hL := h.hL
  have m1 := Nat.mod_lt o (show 0 < c by omega)
  have m2 := Nat.mod_lt t (show 0 < c by omega)
  have hxH := h.sub _ x1
  obtain ⟨A, B, hs, key⟩ : ∃ A B, Flip S t A B ∧
      ∀ y ∈ H, G.Adj x y → ¬ (y ∈ A ∨ y ∈ B ∧ #A = u) := by
    obtain ⟨j, j1, j2, j3⟩ : ∃ j, 2 ≤ j ∧ j < c ∧ t % c = (o % c + j) % c := by
      rcases Nat.lt_or_ge (t % c) (o % c) with l | l
      · refine ⟨t % c + c - o % c, ?_, by omega, ?_⟩
        · by_contra hh
          have : t % c + c = o % c + 1 := by omega
          apply n2
          rw [← Nat.mod_add_mod, ← this, Nat.add_mod_right, Nat.mod_mod]
        · rw [show o % c + (t % c + c - o % c) = t % c + c by omega, Nat.add_mod_right, Nat.mod_mod]
      · refine ⟨t % c - o % c, ?_, by omega, ?_⟩
        · by_contra hh
          have : t % c = o % c + 1 := by omega
          apply n2
          rw [← Nat.mod_add_mod, ← this, Nat.mod_mod]
        · rw [show o % c + (t % c - o % c) = t % c by omega, Nat.mod_mod]
    obtain ⟨p1, p2⟩ := h.S_eq j3
    have x1' : x ∈ S (o % c + j) := p1 ▸ x1
    have x2' : x ∈ S (o % c + j + 1) := p2 ▸ x2
    by_cases l : j ≤ L + 1
    · refine ⟨_, _, Or.inr ⟨rfl, rfl⟩, fun y hy gy hh => ?_⟩
      obtain ⟨a, ha, b, hb, gab, da, db, hat, q1, q2, q3, q4⟩ := hub x hxH y hy gy
      have hat := At.mod h (o' := o % c) (Nat.mod_mod _ _).symm hat
      have ho : OutE S N x y (o % c + j) :=
        ⟨x1', x2', hh.imp (p1 ▸ ·) fun h' => ⟨p2 ▸ h'.1, h.full _ (p1 ▸ h'.2)⟩⟩
      rcases At.inE (N := N) hat with i1 | i1
      · exact h.lk a ha b hb x hxH y hy gab gy ⟨q1, q2, q3, q4⟩ da dx _ _ (by omega) (by omega) i1 ho
      · exact h.lk b hb a ha x hxH y hy gab.symm gy ⟨q3, q4, q1, q2⟩ db dx _ _ (by omega) (by omega)
          i1 ho
    · refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, fun y hy gy hh => ?_⟩
      obtain ⟨a, ha, b, hb, gab, da, db, hat, q1, q2, q3, q4⟩ := hub x hxH y hy gy
      have hat := At.mod h (o' := o % c + c) (by simp) hat
      have ho : InE S N x y (o % c + j) :=
        ⟨x1', x2', hh.imp (p2 ▸ ·) fun h' => ⟨p1 ▸ h'.1, h.full _ (p2 ▸ h'.2)⟩⟩
      rcases At.outE (N := N) hat with i1 | i1
      · exact h.lk x hxH y hy a ha b hb gy gab ⟨q1.symm, q3.symm, q2.symm, q4.symm⟩ dx da _ _
          (by omega) (by omega) ho i1
      · exact h.lk x hxH y hy b hb a ha gy gab.symm ⟨q3.symm, q1.symm, q4.symm, q2.symm⟩ dx db _ _
          (by omega) (by omega) ho i1
  obtain ⟨l1, l2, -, -⟩ := hs.low h
  refine hs.eq h dx (fun y hy => ?_) (fun hA y hy => ?_)
  · by_contra hh
    exact key y (l1 hy) (by by_contra h'; exact hh (mem_non.2 ⟨l1 hy, h'⟩)) (Or.inl hy)
  · by_contra hh
    exact key y (l2 hy) (by by_contra h'; exact hh (mem_non.2 ⟨l2 hy, h'⟩)) (Or.inr ⟨hy, hA⟩)

/-- not everybody has the pairs at `o` and `o + 1` -/
theorem not_all_at (h : Sys G H S N d c k u L) (o : ℕ)
    (hall : ∀ x ∈ H, x ∈ S o ∧ x ∈ S (o + 1) ∧ x ∈ S (o + 2)) : False := by
  have h1 := h.low (o + 3)
  have h2 := h.one
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(S (o + 3)) by omega)
  obtain ⟨a1, a2, a3⟩ := hall x (h.sub _ hx)
  exact h.four o x a1 a2 a3 hx

end Sys

end Posa
