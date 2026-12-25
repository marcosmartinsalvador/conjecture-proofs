import conjectures.posa_square_cycle.LkS

/-!
Paths for a link: a star with its centre at the second point, and all cases together.
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' p q : V} {Dr : Finset V} {s t : ℕ}

/-- a star with its centre at the second point; the other end of its fat edge lies on the ends -/
theorem path_y (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) (hq : q = x ∨ q = x' ∨ q = y')
    (hEs : ∀ v ∈ H, ∀ w ∈ H, v ≠ y → w ≠ y → G.Adj v w → mu G H v + mu G H w ≤ s)
    (hEt : ∀ v ∈ H, ∀ w ∈ H, v ≠ y → w ≠ y → v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  have hmy := h.mu_le w.hy
  have e2 := card_le_four (a := x) (b := y) (c := x') (d := y')
  obtain ⟨z, hz, hzS, xz, yz⟩ := comm' (G := G) (H := H) (S := {x, y, x', y'}) (a := x) (b := y)
    (by simp) (by simp) w.xy.ne (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hzS
  obtain ⟨z1, z2, z3, z4⟩ := hzS
  have hmz := h.mu_le hz
  have zq : z ≠ q := by rcases hq with rfl | rfl | rfl <;> assumption
  have hzt : mu G H z ≤ t := by
    obtain ⟨v, hv, hvS, xv, zv⟩ := comm' (G := G) (H := H) (S := {x, z, y, q}) (a := x) (b := z)
      (by simp) (by simp) xz.ne (by
        have := card_le_four (a := x) (b := z) (c := y) (d := q)
        omega)
    simp only [mem_insert, mem_singleton, not_or] at hvS
    have := hEt z hz v hv z2 hvS.2.2.1 zq hvS.2.2.2 zv
    omega
  have T0 := (Tip.two w.hx w.hy w.xy).snoc hz (by simp [z1, z2]) xz yz
  by_cases rule : 2 * (mu G H y + 2 * mu G H z) ≤ 3 * s
  · -- the short end
    obtain ⟨E2, a2, b2, T2, l2, m2, o2, i2⟩ :=
      ext1 (t := s) (S := insert z {x, y, x', y'}) (Tip.two w.hx' w.hy' w.xy') (by simp)
        (hEs _ w.hx' _ w.hy' w.yx.symm w.yy.symm w.xy')
        (by have := card_insert_le z {x, y, x', y'}; omega)
        (fun v hv v1 g => hEs _ w.hy' _ hv w.yy.symm (by rintro rfl; simp at v1) g)
    have ny : ∀ v ∈ E2, v ≠ y := by
      rintro v hv rfl
      rcases o2 _ hv with g | g
      · simp [w.yx, w.yy] at g
      · simp at g
    have oy : ∀ v, v ∉ [x, y] ++ [z] → v ≠ y := by rintro v hv rfl; simp at hv
    have nq : ∀ v, v ∉ [x, y] ++ [z] → v ∉ E2 → v ≠ q := by
      rintro v hv hv' rfl
      rcases hq with rfl | rfl | rfl
      exacts [hv (by simp), hv' (m2 _ (by simp)), hv' (m2 _ (by simp))]
    refine h.go3 (r := t) (r0 := s) T0 T2 (fun v hv hv' => ?_) hs
      (fun v hv w hw v1 v2 w1 w2 g => hEt v hv w hw (oy v v1) (oy w w1) (nq v v1 v2) (nq w w1 w2) g)
      (fun v hv v1 v2 w hw hw' g => hEs v hv w hw (oy v v1) ?_ g) ?_
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases o2 v hv' with g | g
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at g
        have a1 := w.xx; have a2 := w.xz; have a3 := w.yx; have a4 := w.yy
        rcases hv with rfl | rfl | rfl <;> rcases g with g | g <;> contradiction
      · apply g; rcases hv with rfl | rfl | rfl <;> simp
    · rcases hw' with rfl | rfl | rfl
      exacts [z2, ny _ T2.mem_a, ny _ T2.mem_b]
    · intro q J hq hJ
      exact Lk.caseY (k := k) (h := #H) (by omega) hk (by omega) (by omega) ht (by simpa using hq)
        rule hzt (by omega) l2 hJ
  · -- the long end
    obtain ⟨v, hv, hvS, yv, zv⟩ := comm' (G := G) (H := H) (S := insert z {x, y, x', y'}) (a := y) (b := z)
      (by simp) (by simp) yz.ne (by
        have := card_insert_le z {x, y, x', y'}
        omega)
    simp only [mem_insert, mem_singleton, not_or] at hvS
    obtain ⟨v0, v1, v2, v3, v4⟩ := hvS
    have vq : v ≠ q := by rcases hq with rfl | rfl | rfl <;> assumption
    have hzv := hEt z hz v hv z2 v2 zq vq zv
    have T3 := T0.snoc hv (by simp [v0, v1, v2]) yv zv
    obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, i1, i2⟩ :=
      ext2 (Dr := ∅) (t1 := t) (t2 := s) T3 (Tip.two w.hx' w.hy' w.xy')
        (by simp [w.xx, w.xz, w.yx, w.yy, z3, z4, v3, v4]) (by simp)
        hzv (hEs _ w.hx' _ w.hy' w.yx.symm w.yy.symm w.xy')
        (by simp; omega) (by simp; omega)
        (fun e he e1 e2 _ g => hEt _ hv _ he v2 (by rintro rfl; simp at e1) vq (by
          rintro rfl
          rcases hq with rfl | rfl | rfl
          exacts [e1 (by simp), e2 (by simp), e2 (by simp)]) g)
        (fun e he e1 e2 _ g => hEs _ w.hy' _ he w.yy.symm (by rintro rfl; simp at e1) g)
    have ny : ∀ w, (w = a1 ∨ w = b1) ∨ (w = a2 ∨ w = b2) → w ≠ y := by
      rintro e ((rfl | rfl) | (rfl | rfl))
      · rcases i1 with ⟨-, rfl, -⟩ | ⟨rfl, -⟩
        exacts [z2, v2]
      · rcases i1 with ⟨-, -, rfl⟩ | ⟨-, -, g, -⟩
        · exact v2
        · rintro rfl; simp at g
      · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_a
      · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_b
    have oy : ∀ v, v ∉ E1 → v ≠ y := fun v hv e => hv (e ▸ m1 y (by simp))
    have nq : ∀ v, v ∉ E1 → v ∉ E2 → v ≠ q := by
      rintro v hv hv' rfl
      rcases hq with rfl | rfl | rfl
      exacts [hv (m1 _ (by simp)), hv' (m2 _ (by simp)), hv' (m2 _ (by simp))]
    refine h.go (Dr := ∅) (r := t) (r0 := s) T1 T2 d1 (by simp) d2 hs
      (fun v hv w hw v1 v2 v3 w1 w2 w3 g => ?_) (fun v hv v1 v2 v3 w hw hw' g => ?_) ?_
    · exact hEt v hv w hw (oy v v1) (oy w w1) (nq v v1 v2) (nq w w1 w2) g
    · exact hEs v hv w hw (oy v v1) (ny w hw') g
    · intro q J hq hJ
      rw [card_empty] at hq ⊢
      refine Lk.caseV (k := k) (h := #H) (z := mu G H z) (by omega) hk (by omega) (by omega) ht hq
        (by simpa using l1) l2 (by omega) ?_ hJ
      rcases i1 with ⟨rfl, rfl, -⟩ | ⟨rfl, g, -⟩
      · left; simp
      · right; exact ⟨by simpa using g, hzv⟩

/-- a star with its centre at the second point; the other end of its fat edge lies elsewhere -/
theorem path_z (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) (hqH : q ∈ H) (hq : q ≠ x ∧ q ≠ y ∧ q ≠ x' ∧ q ≠ y')
    (hEs : ∀ v ∈ H, ∀ w ∈ H, v ≠ y → w ≠ y → G.Adj v w → mu G H v + mu G H w ≤ s)
    (hEt : ∀ v ∈ H, ∀ w ∈ H, v ≠ y → w ≠ y → v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  have hcu := h.cu
  have hH := h.cardH
  have gap := h.two_u
  have hmy := h.mu_le w.hy
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have e2 := card_le_four (a := x) (b := y) (c := x') (d := y')
  have e3 := card_insert_le q {x, y, x', y'}
  have light' := hEt _ w.hx' _ w.hy' w.yx.symm w.yy.symm q3.symm q4.symm w.xy'
  obtain ⟨z, hz, hzS, xz, yz⟩ := comm' (G := G) (H := H) (S := insert q {x, y, x', y'}) (a := x) (b := y)
    (by simp) (by simp) w.xy.ne (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hzS
  obtain ⟨zq, z1, z2, z3, z4⟩ := hzS
  have hmz := h.mu_le hz
  have hzt : mu G H z ≤ t := by
    obtain ⟨v, hv, hvS, xv, zv⟩ := comm' (G := G) (H := H) (S := {x, z, y, q}) (a := x) (b := z)
      (by simp) (by simp) xz.ne (by
        have := card_le_four (a := x) (b := z) (c := y) (d := q)
        omega)
    simp only [mem_insert, mem_singleton, not_or] at hvS
    have := hEt z hz v hv z2 hvS.2.2.1 zq hvS.2.2.2 zv
    omega
  have T0 := (Tip.two w.hx w.hy w.xy).snoc hz (by simp [z1, z2]) xz yz
  by_cases rule : 2 * (mu G H y + 2 * mu G H z) ≤ 3 * s
  · -- the short end
    obtain ⟨E2, a2, b2, T2, l2, m2, o2, i2⟩ :=
      ext1 (t := t) (S := insert z (insert q {x, y, x', y'})) (Tip.two w.hx' w.hy' w.xy') (by simp)
        light' (by have := card_insert_le z (insert q {x, y, x', y'}); omega)
        (fun v hv v1 g => hEt _ w.hy' _ hv w.yy.symm (by rintro rfl; simp at v1) q4.symm
          (by rintro rfl; simp at v1) g)
    have ny : ∀ v ∈ E2, v ≠ y := by
      rintro v hv rfl
      rcases o2 _ hv with g | g
      · simp [w.yx, w.yy] at g
      · simp at g
    have oy : ∀ v, v ∉ [x, y] ++ [z] → v ≠ y := by rintro v hv rfl; simp at hv
    refine h.go3 (r := s) (r0 := s) T0 T2 (fun v hv hv' => ?_) hs
      (fun v hv w hw v1 v2 w1 w2 g => hEs v hv w hw (oy v v1) (oy w w1) g)
      (fun v hv v1 v2 w hw hw' g => hEs v hv w hw (oy v v1) ?_ g) ?_
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases o2 v hv' with g | g
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at g
        have a1 := w.xx; have a2 := w.xz; have a3 := w.yx; have a4 := w.yy
        rcases hv with rfl | rfl | rfl <;> rcases g with g | g <;> contradiction
      · apply g; rcases hv with rfl | rfl | rfl <;> simp
    · rcases hw' with rfl | rfl | rfl
      exacts [z2, ny _ T2.mem_a, ny _ T2.mem_b]
    · intro q J hq hJ
      exact Lk.caseZ (k := k) (h := #H) (by omega) hk (by omega) (by omega) ht (by simpa using hq)
        rule hzt (by omega) l2 hJ
  · -- the long end
    obtain ⟨v, hv, hvS, yv, zv⟩ := comm' (G := G) (H := H) (S := insert z (insert q {x, y, x', y'}))
      (a := y) (b := z) (by simp) (by simp) yz.ne (by
        have := card_insert_le z (insert q {x, y, x', y'})
        omega)
    simp only [mem_insert, mem_singleton, not_or] at hvS
    obtain ⟨v0, vq, v1, v2, v3, v4⟩ := hvS
    have hzv := hEt z hz v hv z2 v2 zq vq zv
    have T3 := T0.snoc hv (by simp [v0, v1, v2]) yv zv
    obtain ⟨E1, a1, b1, E2, a2, b2, T1, T2, l1, l2, d1, d2, m1, m2, i1, i2⟩ :=
      ext2 (Dr := {q}) (t1 := t) (t2 := t) T3 (Tip.two w.hx' w.hy' w.xy')
        (by simp [w.xx, w.xz, w.yx, w.yy, z3, z4, v3, v4])
        (by simp [q1, q2, q3, q4, Ne.symm zq, Ne.symm vq])
        hzv light' (by simp; omega) (by simp; omega)
        (fun e he e1 e2 e3 g => hEt _ hv _ he v2 (by rintro rfl; simp at e1) vq (by simpa using e3) g)
        (fun e he e1 e2 e3 g => hEt _ w.hy' _ he w.yy.symm (by rintro rfl; simp at e1) q4.symm
          (by simpa using e3) g)
    have ny : ∀ w, (w = a1 ∨ w = b1) ∨ (w = a2 ∨ w = b2) → w ≠ y := by
      rintro e ((rfl | rfl) | (rfl | rfl))
      · rcases i1 with ⟨-, rfl, -⟩ | ⟨rfl, -⟩
        exacts [z2, v2]
      · rcases i1 with ⟨-, -, rfl⟩ | ⟨-, -, g, -⟩
        · exact v2
        · rintro rfl; simp at g
      · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_a
      · rintro rfl; exact d1 _ (m1 _ (by simp)) T2.mem_b
    have nq : ∀ w, (w = a1 ∨ w = b1) ∨ (w = a2 ∨ w = b2) → w ≠ q := by
      have := d2 q (by simp)
      rintro v ((rfl | rfl) | (rfl | rfl)) rfl
      exacts [this.1 T1.mem_a, this.1 T1.mem_b, this.2 T2.mem_a, this.2 T2.mem_b]
    have oy : ∀ v, v ∉ E1 → v ≠ y := fun v hv e => hv (e ▸ m1 y (by simp))
    refine h.go (Dr := {q}) (r := t) (r0 := t) T1 T2 d1 (by simpa using hqH) d2 hs
      (fun v hv w hw v1 v2 v3 w1 w2 w3 g => ?_) (fun v hv v1 v2 v3 w hw hw' g => ?_) ?_
    · exact hEt v hv w hw (oy v v1) (oy w w1) (by simpa using v3) (by simpa using w3) g
    · exact hEt v hv w hw (oy v v1) (ny w hw') (by simpa using v3) (nq w hw') g
    · intro q J hq hJ
      rw [card_singleton] at hq ⊢
      refine Lk.caseW (k := k) (h := #H) (z := mu G H z) (by omega) hk (by omega) (by omega) ht hq
        (by simpa using l1) l2 (by omega) ?_ hJ
      rcases i1 with ⟨rfl, rfl, -⟩ | ⟨rfl, g, -⟩
      · left; simp
      · right; exact ⟨by simpa using g, hzv⟩

/-- a star with its centre in the first pair -/
theorem path_star (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) (hqH : q ∈ H) (hpq : p ≠ q) (hp : p = x ∨ p = y)
    (hEs : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → G.Adj v w → mu G H v + mu G H w ≤ s)
    (hEt : ∀ v ∈ H, ∀ w ∈ H, v ≠ p → w ≠ p → v ≠ q → w ≠ q → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  rcases hp with rfl | rfl
  · by_cases hq : q = y ∨ q = x' ∨ q = y'
    · exact h.path_x hk hc hs ht w h1 hq hEs hEt
    · push Not at hq
      obtain ⟨q2, q3, q4⟩ := hq
      refine h.path_u (Dr := {q}) hk hc hs ht w (by simpa using hqH) (by simp)
        (by simp [hpq.symm, q2, q3, q4]) h1
        (hEt _ w.hx' _ w.hy' w.xx.symm w.xz.symm q3.symm q4.symm w.xy') ?_
      intro v hv w hw v1 w1 v2 _ _ _ w2 g
      exact hEt v hv w hw v2 w2 (by simpa using v1) (by simpa using w1) g
  · by_cases hq : q = x ∨ q = x' ∨ q = y'
    · exact h.path_y hk hc hs ht w h1 hq hEs hEt
    · push Not at hq
      obtain ⟨q2, q3, q4⟩ := hq
      exact h.path_z hk hc hs ht w h1 hqH ⟨q2, hpq.symm, q3, q4⟩ hEs hEt

/-- a triangle with an edge at the first pair -/
theorem path_tri (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 16 ≤ c) (hs : s + 1 = u) (ht : t + 1 = s)
    (w : Two G H x y x' y') (h1 : mu G H x ≤ s) {T : Finset V} (hT : T ⊆ H) (hT3 : #T = 3)
    (hx : x ∈ T) (hy : y ∈ T)
    (hE : ∀ v ∈ H, ∀ w ∈ H, ¬ (v ∈ T ∧ w ∈ T) → G.Adj v w → mu G H v + mu G H w ≤ t) :
    Far G f c x y x' y' := by
  have cT : #(T \ {x, y}) + 2 = 3 := by
    have := card_sdiff_add_card_eq_card (s := {x, y}) (t := T) (by
      intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
    rwa [card_pair w.xy.ne, hT3] at this
  have out' : ¬ (x' ∈ T ∧ y' ∈ T) := by
    rintro ⟨g1, g2⟩
    have g3 : ({x', y'} : Finset V) ⊆ T \ {x, y} := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      rcases hv with rfl | rfl
      exacts [⟨g1, w.xx.symm, w.yx.symm⟩, ⟨g2, w.xz.symm, w.yy.symm⟩]
    have := card_le_card g3
    rw [card_pair w.xy'.ne] at this
    omega
  refine h.path_u (Dr := T \ {x, y, x', y'}) hk hc hs ht w (sdiff_subset.trans hT) ?_ ?_ h1
    (hE _ w.hx' _ w.hy' out' w.xy') ?_
  · have : T \ {x, y, x', y'} ⊆ T \ {x, y} := sdiff_subset_sdiff subset_rfl (by
      intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢; tauto)
    have := card_le_card this
    omega
  · intro v hv
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
    exact hv.2
  · intro v hv w hw v1 _ v2 v3 v4 v5 _ g
    refine hE v hv w hw (fun g' => v1 ?_) g
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨g'.1, v2, v3, v4, v5⟩

end Side

end Posa
