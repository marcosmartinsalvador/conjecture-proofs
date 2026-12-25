import conjectures.posa_square_cycle.LkR

/-!
Paths for a link: the cases, by the place of the heavy edges.
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' p q : V} {Dr : Finset V} {s t : ℕ}

/-- two edges of `H` without a common point -/
structure Two (G : SimpleGraph V) (H : Finset V) (x y x' y' : V) : Prop where
  hx : x ∈ H
  hy : y ∈ H
  hx' : x' ∈ H
  hy' : y' ∈ H
  xy : G.Adj x y
  xy' : G.Adj x' y'
  xx : x ≠ x'
  xz : x ≠ y'
  yx : y ≠ x'
  yy : y ≠ y'

omit [Fintype V] in
theorem Two.symm (w : Two G H x y x' y') : Two G H x' y' x y :=
  ⟨w.hx', w.hy', w.hx, w.hy, w.xy', w.xy, w.xx.symm, w.yx.symm, w.xz.symm, w.yy.symm⟩

/-- there is a long path from `x, y` to `y', x'` -/
def Far (G : SimpleGraph V) (f : ℕ → V) (c : ℕ) (x y x' y' : V) : Prop :=
  ∃ P, Path G f x y y' x' P ∧ c ≤ 2 * P.length + 1

theorem Far.symm (h : Far G f c x' y' x y) : Far G f c x y x' y' := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨P.reverse, h1.symm, by simpa using h2⟩

/-- no fat edge -/
theorem path_a (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u)
    (w : Two G H x y x' y') (hE : ∀ v ∈ H, ∀ w ∈ H, G.Adj v w → mu G H v + mu G H w ≤ s) :
    Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, -, -⟩ :=
    ext2 (Dr := ∅) (Tip.two w.hx w.hy w.xy) (Tip.two w.hx' w.hy' w.xy')
      (by simp [w.xx, w.xz, w.yx, w.yy]) (by simp) (hE _ w.hx _ w.hy w.xy) (hE _ w.hx' _ w.hy' w.xy')
      (by simp; omega) (by simp; omega)
      (fun z hz _ _ _ g => hE _ w.hy _ hz g) (fun z hz _ _ _ g => hE _ w.hy' _ hz g)
  refine h.go (Dr := ∅) (r := s) (r0 := s) T1 T2 d1 (by simp) (by simp) hs
    (fun v hv w hw _ _ _ _ _ _ g => hE v hv w hw g) (fun v hv _ _ _ w hw _ g => hE v hv w hw g) ?_
  intro q J hq hJ
  rw [card_empty] at hq ⊢
  exact Lk.caseA (k := k) (h := #H) (by omega) hk (by omega) (by omega) hq l1 l2 hJ

/-- all edges are light after at most two points are dropped -/
theorem path_t (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (hDr : Dr ⊆ H) (hd : #Dr ≤ 2)
    (hD : ∀ v ∈ Dr, v ≠ x ∧ v ≠ y ∧ v ≠ x' ∧ v ≠ y')
    (h1 : mu G H x + mu G H y ≤ t) (h2 : mu G H x' + mu G H y' ≤ t)
    (hE : ∀ v ∈ H, ∀ w ∈ H, v ∉ Dr → w ∉ Dr → v ≠ x → v ≠ y → v ≠ x' → v ≠ y' → G.Adj v w →
      mu G H v + mu G H w ≤ t) : Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  have dy : y ∉ Dr := fun g => (hD y g).2.1 rfl
  have dy' : y' ∉ Dr := fun g => (hD y' g).2.2.2 rfl
  obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, -, -⟩ :=
    ext2 (Dr := Dr) (Tip.two w.hx w.hy w.xy) (Tip.two w.hx' w.hy' w.xy')
      (by simp [w.xx, w.xz, w.yx, w.yy])
      (fun v hv => by have := hD v hv; simp [this]) h1 h2
      (by simp; omega) (by simp; omega)
      (fun z hz z1 z2 z3 g => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at z1 z2
        have := hE z hz _ w.hy z3 dy z1.1 z1.2 z2.1 z2.2 g.symm
        omega)
      (fun z hz z1 z2 z3 g => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at z1 z2
        have := hE z hz _ w.hy' z3 dy' z1.1 z1.2 z2.1 z2.2 g.symm
        omega)
  have out : ∀ v, v ∉ E1 → v ∉ E2 → v ≠ x ∧ v ≠ y ∧ v ≠ x' ∧ v ≠ y' := fun v v1 v2 =>
    ⟨fun e => v1 (e ▸ m1 x (by simp)), fun e => v1 (e ▸ m1 y (by simp)),
      fun e => v2 (e ▸ m2 x' (by simp)), fun e => v2 (e ▸ m2 y' (by simp))⟩
  refine h.go (r := t) (r0 := t) T1 T2 d1 hDr d2 hs
    (fun v hv w hw v1 v2 v3 _ _ w3 g => ?_) (fun v hv v1 v2 v3 w hw hw' g => ?_) ?_
  · obtain ⟨o1, o2, o3, o4⟩ := out v v1 v2
    exact hE v hv w hw v3 w3 o1 o2 o3 o4 g
  · obtain ⟨o1, o2, o3, o4⟩ := out v v1 v2
    refine hE v hv w hw v3 (fun g => ?_) o1 o2 o3 o4 g
    have := d2 w g
    rcases hw' with (rfl | rfl) | (rfl | rfl)
    exacts [this.1 T1.mem_a, this.1 T1.mem_b, this.2 T2.mem_a, this.2 T2.mem_b]
  · intro q J hq hJ
    exact Lk.caseT (k := k) (h := #H) (by omega) hk (by omega) (by omega) ht hd hq l1 l2 hJ

/-- all edges without `x` are light after at most one point is dropped -/
theorem path_u (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (hDr : Dr ⊆ H) (hd : #Dr ≤ 1)
    (hD : ∀ v ∈ Dr, v ≠ x ∧ v ≠ y ∧ v ≠ x' ∧ v ≠ y')
    (h1 : mu G H x ≤ s) (h2 : mu G H x' + mu G H y' ≤ t)
    (hE : ∀ v ∈ H, ∀ w ∈ H, v ∉ Dr → w ∉ Dr → v ≠ x → v ≠ y → v ≠ x' → v ≠ y' → w ≠ x → G.Adj v w →
      mu G H v + mu G H w ≤ t) : Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  have hmy := h.mu_le w.hy
  have dy : y ∉ Dr := fun g => (hD y g).2.1 rfl
  have dy' : y' ∉ Dr := fun g => (hD y' g).2.2.2 rfl
  obtain ⟨z, hz, hzS, xz, yz⟩ := comm' (G := G) (H := H) (S := {x, y, x', y'} ∪ Dr) (a := x) (b := y)
    (by simp) (by simp) w.xy.ne (by
      have e1 := card_union_le {x, y, x', y'} Dr
      have e2 := card_le_four (a := x) (b := y) (c := x') (d := y')
      omega)
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hzS
  obtain ⟨⟨z1, z2, z3, z4⟩, z5⟩ := hzS
  have T0 := (Tip.two w.hx w.hy w.xy).snoc hz (by simp [z1, z2]) xz yz
  have hyz := hE z hz y w.hy z5 dy z1 z2 z3 z4 w.xy.ne' yz.symm
  obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, i1, i2⟩ :=
    ext2 (Dr := Dr) (t1 := t) (t2 := t) T0 (Tip.two w.hx' w.hy' w.xy')
      (by simp [w.xx, w.xz, w.yx, w.yy, z3, z4])
      (fun v hv => by have := hD v hv; have : v ≠ z := fun e => z5 (e ▸ hv); simp [*]) (by omega) h2
      (by simp; omega) (by simp; omega)
      (fun v hv v1 v2 v3 g => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at v1 v2
        have := hE v hv z hz v3 z5 v1.1 v1.2.1 v2.1 v2.2 z1 g.symm
        omega)
      (fun v hv v1 v2 v3 g => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at v1 v2
        have := hE v hv _ w.hy' v3 dy' v1.1 v1.2.1 v2.1 v2.2 w.xz.symm g.symm
        omega)
  have out : ∀ v, v ∉ E1 → v ∉ E2 → v ≠ x ∧ v ≠ y ∧ v ≠ x' ∧ v ≠ y' := fun v v1 v2 =>
    ⟨fun e => v1 (e ▸ m1 x (by simp)), fun e => v1 (e ▸ m1 y (by simp)),
      fun e => v2 (e ▸ m2 x' (by simp)), fun e => v2 (e ▸ m2 y' (by simp))⟩
  have nx : ∀ w, (w = a1 ∨ w = b1) ∨ (w = a2 ∨ w = b2) → w ≠ x := by
    rintro v ((rfl | rfl) | (rfl | rfl))
    · rcases i1 with ⟨-, rfl, -⟩ | ⟨rfl, -⟩
      exacts [w.xy.ne', z1]
    · rcases i1 with ⟨-, -, rfl⟩ | ⟨-, -, g, -⟩
      · exact z1
      · rintro rfl; simp at g
    · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_a
    · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_b
  refine h.go (r := t) (r0 := t) T1 T2 d1 hDr d2 hs
    (fun v hv w hw v1 v2 v3 w1 w2 w3 g => ?_) (fun v hv v1 v2 v3 w hw hw' g => ?_) ?_
  · obtain ⟨o1, o2, o3, o4⟩ := out v v1 v2
    exact hE v hv w hw v3 w3 o1 o2 o3 o4 (out w w1 w2).1 g
  · obtain ⟨o1, o2, o3, o4⟩ := out v v1 v2
    refine hE v hv w hw v3 (fun g => ?_) o1 o2 o3 o4 (nx w hw') g
    have := d2 w g
    rcases hw' with (rfl | rfl) | (rfl | rfl)
    exacts [this.1 T1.mem_a, this.1 T1.mem_b, this.2 T2.mem_a, this.2 T2.mem_b]
  · intro q J hq hJ
    exact Lk.caseU (k := k) (h := #H) (by omega) hk (by omega) (by omega) ht hd hq l1 l2 hJ

/-- a star with its centre outside the ends -/
theorem path_b (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (hp : p ∈ H) (hD : p ≠ x ∧ p ≠ y ∧ p ≠ x' ∧ p ≠ y') (hq : q = x' ∨ q = y')
    (hEs : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → G.Adj v w → mu G H v + mu G H w ≤ s)
    (hEt : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  have xq : x ≠ q := by rcases hq with rfl | rfl; exacts [w.xx, w.xz]
  have yq : y ≠ q := by rcases hq with rfl | rfl; exacts [w.yx, w.yy]
  obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, -, -⟩ :=
    ext2 (Dr := {p}) (t1 := t) (t2 := s) (Tip.two w.hx w.hy w.xy) (Tip.two w.hx' w.hy' w.xy')
      (by simp [w.xx, w.xz, w.yx, w.yy]) (by simp [hD])
      (hEt _ w.hx _ w.hy hD.1.symm hD.2.1.symm xq yq w.xy)
      (hEs _ w.hx' _ w.hy' hD.2.2.1.symm hD.2.2.2.symm w.xy')
      (by simp; omega) (by simp; omega)
      (fun z hz z1 z2 z3 g => hEt _ w.hy _ hz hD.2.1.symm (by simpa using z3) yq
        (by rintro rfl; rcases hq with rfl | rfl <;> simp at z2) g)
      (fun z hz z1 z2 z3 g => hEs _ w.hy' _ hz hD.2.2.2.symm (by simpa using z3) g)
  have nq : ∀ v, v ∉ E2 → v ≠ q := by
    rintro v hv rfl
    rcases hq with rfl | rfl <;> exact hv (m2 _ (by simp))
  have np : ∀ v, (v = a1 ∨ v = b1) ∨ (v = a2 ∨ v = b2) → v ≠ p := by
    have := d2 p (by simp)
    rintro v ((rfl | rfl) | (rfl | rfl)) rfl
    exacts [this.1 T1.mem_a, this.1 T1.mem_b, this.2 T2.mem_a, this.2 T2.mem_b]
  refine h.go (Dr := {p}) (r := t) (r0 := s) T1 T2 d1 (by simpa using hp) d2 hs
    (fun v hv w hw v1 v2 v3 w1 w2 w3 g => ?_) (fun v hv v1 v2 v3 w hw hw' g => ?_) ?_
  · exact hEt v hv w hw (by simpa using v3) (by simpa using w3) (nq v v2) (nq w w2) g
  · exact hEs v hv w hw (by simpa using v3) (np w hw') g
  · intro q J hq hJ
    rw [card_singleton] at hq ⊢
    exact Lk.caseB (k := k) (h := #H) (by omega) hk (by omega) (by omega) ht hq l1 l2 hJ

/-- a star with its centre the first point -/
theorem path_x (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) (hq : q = y ∨ q = x' ∨ q = y')
    (hEs : ∀ v ∈ H, ∀ w ∈ H, v ≠ x → w ≠ x → G.Adj v w → mu G H v + mu G H w ≤ s)
    (hEt : ∀ v ∈ H, ∀ w ∈ H, v ≠ x → w ≠ x → v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  have hmy := h.mu_le w.hy
  obtain ⟨z, hz, hzS, xz, yz⟩ := comm' (G := G) (H := H) (S := {x, y, x', y'}) (a := x) (b := y)
    (by simp) (by simp) w.xy.ne (by
      have e2 := card_le_four (a := x) (b := y) (c := x') (d := y')
      omega)
  simp only [mem_insert, mem_singleton, not_or] at hzS
  obtain ⟨z1, z2, z3, z4⟩ := hzS
  have T0 := (Tip.two w.hx w.hy w.xy).snoc hz (by simp [z1, z2]) xz yz
  obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, i1, i2⟩ :=
    ext2 (Dr := ∅) (t1 := s) (t2 := s) T0 (Tip.two w.hx' w.hy' w.xy')
      (by simp [w.xx, w.xz, w.yx, w.yy, z3, z4]) (by simp)
      (hEs _ w.hy _ hz w.xy.ne' z1 yz) (hEs _ w.hx' _ w.hy' w.xx.symm w.xz.symm w.xy')
      (by simp; omega) (by simp; omega)
      (fun v hv v1 v2 _ g => hEs _ hz _ hv z1 (by rintro rfl; simp at v1) g)
      (fun v hv v1 v2 _ g => hEs _ w.hy' _ hv w.xz.symm (by rintro rfl; simp at v1) g)
  have nx : ∀ w, (w = a1 ∨ w = b1) ∨ (w = a2 ∨ w = b2) → w ≠ x := by
    rintro v ((rfl | rfl) | (rfl | rfl))
    · rcases i1 with ⟨-, rfl, -⟩ | ⟨rfl, -⟩
      exacts [w.xy.ne', z1]
    · rcases i1 with ⟨-, -, rfl⟩ | ⟨-, -, g, -⟩
      · exact z1
      · rintro rfl; simp at g
    · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_a
    · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_b
  have ox : ∀ v, v ∉ E1 → v ≠ x := fun v hv e => hv (e ▸ m1 x (by simp))
  have nq : ∀ v, v ∉ E1 → v ∉ E2 → v ≠ q := by
    rintro v hv hv' rfl
    rcases hq with rfl | rfl | rfl
    exacts [hv (m1 _ (by simp)), hv' (m2 _ (by simp)), hv' (m2 _ (by simp))]
  refine h.go (Dr := ∅) (r := t) (r0 := s) T1 T2 d1 (by simp) d2 hs
    (fun v hv w hw v1 v2 v3 w1 w2 w3 g => ?_) (fun v hv v1 v2 v3 w hw hw' g => ?_) ?_
  · exact hEt v hv w hw (ox v v1) (ox w w1) (nq v v1 v2) (nq w w1 w2) g
  · exact hEs v hv w hw (ox v v1) (nx w hw') g
  · intro q J hq hJ
    rw [card_empty] at hq ⊢
    exact Lk.caseX (k := k) (h := #H) (by omega) hk (by omega) (by omega) ht hq l1 l2 hJ

end Side

end Posa
