import conjectures.posa_square_cycle.Hub

/-!
Two unjoined points whose edges are all exact give a hub. The extreme case: `u` points that are
joined to nothing among themselves and to everything else. The case `u = 1`.
-/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k u L : ℕ}

theorem non_le (h : Sys G H S N d c k u L) {x : V} (hx : x ∈ H) : 3 * #(nonN G H x) ≤ k + u := by
  have := h.deg x hx; have := h.nar x hx; have := h.hc
  omega

/-- a neighbour outside a small set -/
theorem nbr (h : Sys G H S N d c k u L) {x : V} (hx : x ∈ H) (Q : Finset V) (hQ : #Q ≤ 6) :
    ∃ y ∈ H, G.Adj x y ∧ y ∉ Q := by
  have := h.non_le hx; have := h.hH; have := h.hk; have := h.one
  have := card_union_le (nonN G H x) Q
  exact exists_partner (A := H) (Q := Q) (b := x) subset_rfl (by omega)

/-- an exact edge that avoids one of two edges at `o` is at `o` too -/
theorem at_same (h : Sys G H S N d c k u L) {x y x' y' p q : V} {o : ℕ} (hx : x ∈ H) (hy : y ∈ H)
    (hx' : x' ∈ H) (hy' : y' ∈ H) (hp : p ∈ H) (hq : q ∈ H) (g : G.Adj x y) (g' : G.Adj x' y')
    (g'' : G.Adj p q) (ha : Apart x y x' y') (d1 : #(nonN G H x) ≤ u) (d2 : #(nonN G H y) ≤ u)
    (d3 : #(nonN G H x') ≤ u) (d4 : #(nonN G H y') ≤ u) (a2 : At S x' y' o)
    (hb : Apart x y p q) (e1 : c + 2 ≤ d x + d y) (e2 : c + 2 ≤ d p + d q) : At S p q o := by
  obtain ⟨-, -, o', b1, b2⟩ := h.f1 x hx y hy p hp q hq g g'' hb e1 e2
  exact At.mod h (h.at_unique hx hy hx' hy' g g' ha d1 d2 d3 d4 b1 a2) b2

theorem hub_of_two (h : Sys G H S N d c k u L) {s t : V} (hs : s ∈ H) (ht : t ∈ H) (hst : s ≠ t)
    (gst : ¬ G.Adj s t) (ds : #(nonN G H s) ≤ u) (dt : #(nonN G H t) ≤ u)
    (ha : ∀ z ∈ H, G.Adj s z → c + 2 ≤ d s + d z ∧ #(nonN G H z) ≤ u)
    (hb : ∀ v ∈ H, G.Adj s v → ∃ g ∈ H, G.Adj t g ∧ g ≠ v ∧ c + 2 ≤ d t + d g ∧
      #(nonN G H g) ≤ u) : ∃ o, Hub G H S u o := by
  obtain ⟨z1, hz1, gz1, -⟩ := h.nbr hs ∅ (by simp)
  obtain ⟨g1, hg1, gg1, n1, e1, dg1⟩ := hb z1 hz1 gz1
  have ap : ∀ {z g}, G.Adj s z → G.Adj t g → g ≠ z → Apart s z t g := fun g1 g2 n =>
    ⟨hst, fun e => gst (e ▸ g2).symm, fun e => gst (e ▸ g1), n.symm⟩
  have ap' : ∀ {x y x' y' : V}, Apart x y x' y' → Apart x' y' x y := fun ⟨a, b, c, d⟩ =>
    ⟨a.symm, c.symm, b.symm, d.symm⟩
  obtain ⟨-, -, o, o1, o2⟩ := h.f1 s hs z1 hz1 t ht g1 hg1 gz1 gg1 (ap gz1 gg1 n1)
    (ha z1 hz1 gz1).1 e1
  have hsz : ∀ z ∈ H, G.Adj s z → z ≠ g1 → At S s z o := fun z hz gz nz =>
    h.at_same ht hg1 hs hz1 hs hz gg1 gz1 gz (ap' (ap gz1 gg1 n1)) dt dg1 ds (ha z1 hz1 gz1).2 o1
      (ap' (ap gz gg1 nz.symm)) e1 (ha z hz gz).1
  refine ⟨o, fun x hx y hy gxy => ?_⟩
  -- an edge at `t` that avoids a neighbour of `s`
  have other : ∀ v ∈ H, G.Adj s v → ∃ g ∈ H, G.Adj t g ∧ g ≠ v ∧ #(nonN G H g) ≤ u ∧ At S t g o := by
    intro v hv gv
    obtain ⟨g, hg, gg, ng, eg, dg⟩ := hb v hv gv
    obtain ⟨z, hz, gz, nz⟩ := h.nbr hs {g, g1} (card_le_two.trans (by omega))
    simp only [mem_insert, mem_singleton, not_or] at nz
    exact ⟨g, hg, gg, ng, dg, h.at_same hs hz ht hg1 ht hg gz gg1 gg (ap gz gg1 (Ne.symm nz.2)) ds
      (ha z hz gz).2 dt dg1 o2 (ap gz gg (Ne.symm nz.1)) (ha z hz gz).1 eg⟩
  by_cases sx : s = x
  · subst sx
    obtain ⟨g, hg, gg, ng, dg, hat⟩ := other y hy gxy
    exact ⟨t, ht, g, hg, gg, dt, dg, hat, hst.symm, fun e => gst (e ▸ gxy),
      fun e => gst (e ▸ gg).symm, ng⟩
  by_cases sy : s = y
  · subst sy
    obtain ⟨g, hg, gg, ng, dg, hat⟩ := other x hx gxy.symm
    exact ⟨t, ht, g, hg, gg, dt, dg, hat, fun e => gst (e ▸ gxy.symm), hst.symm, ng,
      fun e => gst (e ▸ gg).symm⟩
  obtain ⟨z, hz, gz, nz⟩ := h.nbr hs {x, y, g1} (card_le_three.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at nz
  exact ⟨s, hs, z, hz, gz, ds, (ha z hz gz).2, hsz z hz gz nz.2.2, sx, sy, nz.1, nz.2.1⟩

theorem mem_of_pr (h : Sys G H S N d c k u L) {x : V} {o : ℕ} (h1 : o % c ∈ pr S c x) :
    x ∈ S o ∧ x ∈ S (o + 1) := by
  simp only [pr, mem_filter, h.mod, h.mod1] at h1
  exact h1.2

/-- **The extreme case.** -/
theorem extreme (h : Sys G H S N d c k u L) (hu : 2 ≤ u) {o : ℕ} (hub : Hub G H S u o)
    {M : Finset V} (hM : M ⊆ H) (cM : #M = u) (h1 : ∀ x ∈ M, nonN G H x = M)
    (h2 : ∀ y ∈ H, y ∉ M → #(nonN G H y) = 1) : False := by
  have h0 := h.hc0; have hH := h.hH; have hk := h.hk
  set D : Finset ℕ := {t ∈ range c | S t = M ∧ S (t + 1) = M} with hD
  set E : Finset ℕ := {o % c, (o + 1) % c} with hE
  have cE : #E ≤ 2 := card_le_two
  have p1 : ∀ x ∈ M, pr S c x ⊆ D ∪ E := by
    intro x hx t ht
    rw [pr, mem_filter] at ht
    by_contra hh
    simp only [hD, hE, mem_union, mem_filter, mem_insert, mem_singleton, not_or] at hh
    have ht' := Nat.mod_eq_of_lt (mem_range.1 ht.1)
    have := h.hub_pair hub (by rw [h1 x hx, cM]) ht.2.1 ht.2.2 (by rw [ht']; exact hh.2.1)
      (by rw [ht']; exact hh.2.2)
    rw [h1 x hx] at this
    exact hh.1 ⟨ht.1, this⟩
  have p2 : ∀ y ∈ H, y ∉ M → pr S c y ⊆ E := by
    intro y hy hyM t ht
    rw [pr, mem_filter] at ht
    by_contra hh
    simp only [hE, mem_insert, mem_singleton, not_or] at hh
    have ht' := Nat.mod_eq_of_lt (mem_range.1 ht.1)
    have h3 := h2 y hy hyM
    have := h.hub_pair hub (by omega) ht.2.1 ht.2.2 (by rw [ht']; exact hh.1)
      (by rw [ht']; exact hh.2)
    have h4 := h.low t
    rw [this.1] at h4
    omega
  have p3 : ∀ y, y ∉ M → D ⊆ zz S c y := by
    intro y hy t ht
    rw [hD, mem_filter] at ht
    rw [zz, mem_filter, ht.2.1, ht.2.2]
    exact ⟨ht.1, hy, hy⟩
  have q1 : ∀ x ∈ M, u + 1 ≤ #(pr S c x) := fun x hx => by
    have := h.pairs (hM hx)
    rw [h1 x hx, cM] at this
    omega
  have q2 : ∀ y ∈ H, y ∉ M → 3 + #D ≤ #(pr S c y) + u := fun y hy hyM => by
    have := h.pairs hy
    rw [h2 y hy hyM] at this
    have := card_le_card (p3 y hyM)
    omega
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #M by omega)
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #(H \ M) by
    have := card_sdiff_add_card_eq_card hM; omega)
  rw [mem_sdiff] at hy
  have r1 := q1 x hx
  have r2 := q2 y hy.1 hy.2
  have r3 := (card_le_card (p1 x hx)).trans (card_union_le _ _)
  have r4 := card_le_card (p2 y hy.1 hy.2)
  refine h.not_all_at o fun v hv => ?_
  have hE' : E ⊆ pr S c v := by
    by_cases hvM : v ∈ M
    · have := q1 v hvM
      have e := eq_of_subset_of_card_le (p1 v hvM) ((card_union_le _ _).trans (by omega))
      rw [e]; exact subset_union_right
    · have := q2 v hv hvM
      have e := eq_of_subset_of_card_le (p2 v hv hvM) (by omega)
      rw [e]
  have m1 := h.mem_of_pr (hE' (by simp [hE] : o % c ∈ E))
  have m2 := h.mem_of_pr (hE' (by simp [hE] : (o + 1) % c ∈ E))
  exact ⟨m1.1, m1.2, m2.2⟩

end Sys

end Posa
