import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto

/-!
The combinatorial heart. `E` is the set of the `2^n` elements. Its columns are: `p q r`, the last three input
letters; `a, h, s, l, z`, the `n - 1` middle letters, where `s` bundles all but the first two and the last two; and
`b1 b2 b3`, the first three output letters. Six windows of `n` consecutive letters are used, each a bijection
(`I..` says one to one, `S..` says onto). `x` and `y` are the two elements whose outputs are exchanged.
-/

namespace ShuffleExchange

lemma nee {E : Type} {f : E → Fin 2} {e e' : E} {i j : Fin 2} (h : f e = i) (h' : f e' = j) (hij : i ≠ j) :
    e ≠ e' := by
  rintro rfl
  exact hij (h.symm.trans h')

theorem core {E K : Type} (p q r a h l z b1 b2 b3 : E → Fin 2) (s : E → K) (x y : E)
    (I1 : ∀ e e', r e = r e' → a e = a e' → h e = h e' → s e = s e' → l e = l e' → z e = z e' → e = e')
    (S1 : ∀ r0 a0 h0 s0 l0 z0, ∃ e, r e = r0 ∧ a e = a0 ∧ h e = h0 ∧ s e = s0 ∧ l e = l0 ∧ z e = z0)
    (I2 : ∀ e e', a e = a e' → h e = h e' → s e = s e' → l e = l e' → z e = z e' → b1 e = b1 e' → e = e')
    (S2 : ∀ a0 h0 s0 l0 z0 b0, ∃ e, a e = a0 ∧ h e = h0 ∧ s e = s0 ∧ l e = l0 ∧ z e = z0 ∧ b1 e = b0)
    (I3 : ∀ e e', q e = q e' → r e = r e' → a e = a e' → h e = h e' → s e = s e' → l e = l e' → e = e')
    (S3 : ∀ q0 r0 a0 h0 s0 l0, ∃ e, q e = q0 ∧ r e = r0 ∧ a e = a0 ∧ h e = h0 ∧ s e = s0 ∧ l e = l0)
    (I4 : ∀ e e', h e = h e' → s e = s e' → l e = l e' → z e = z e' → b1 e = b1 e' → b2 e = b2 e' → e = e')
    (I5 : ∀ e e', p e = p e' → q e = q e' → r e = r e' → a e = a e' → h e = h e' → s e = s e' → e = e')
    (S5 : ∀ p0 q0 r0 a0 h0 s0, ∃ e, p e = p0 ∧ q e = q0 ∧ r e = r0 ∧ a e = a0 ∧ h e = h0 ∧ s e = s0)
    (I6 : ∀ e e', s e = s e' → l e = l e' → z e = z e' → b1 e = b1 e' → b2 e = b2 e' → b3 e = b3 e' → e = e')
    (S6 : ∀ s0 l0 z0 u1 u2 u3, ∃ e, s e = s0 ∧ l e = l0 ∧ z e = z0 ∧ b1 e = u1 ∧ b2 e = u2 ∧ b3 e = u3)
    -- the output letters
    (hb1 : ∀ e, b1 e = if r e = 0 then q e else p e)
    (hb2 : ∀ e, e ≠ x → e ≠ y → b2 e = if b1 e = 1 then r e else if r e = 0 then p e else q e)
    (hb3 : ∀ e, e ≠ x → e ≠ y → b3 e = if b1 e = 1 then (if r e = 0 then p e else q e) else r e)
    (px : p x = 0) (qx : q x = 0) (rx : r x = 1)
    (py : p y = 0) (qy : q y = 1) (ry : r y = 1) (b2y : b2 y = 0) (b3y : b3 y = 1) : False := by
  have b1x : b1 x = 0 := by simp [hb1, px, rx]
  have b1y : b1 y = 0 := by simp [hb1, py, ry]
  have ne1 : ∀ e, b1 e = 1 → e ≠ x ∧ e ≠ y :=
    fun e he => ⟨nee he b1x (by decide), nee he b1y (by decide)⟩
  -- equal middle letters: `r = b1` holds for both or for neither
  have A1 : ∀ e e', a e = a e' → h e = h e' → s e = s e' → l e = l e' → z e = z e' →
      (r e = b1 e ↔ r e' = b1 e') := by
    intro e e' h1 h2 h3 h4 h5
    by_cases hr : r e = r e'
    · rw [I1 e e' hr h1 h2 h3 h4 h5]
    by_cases hb : b1 e = b1 e'
    · rw [I2 e e' h1 h2 h3 h4 h5 hb]
    omega
  have A2 : ∀ e e', a e = a e' → h e = h e' → s e = s e' → l e = l e' → (r e = b1 e ↔ r e' = b1 e') →
      z e = z e' := by
    intro e e' h1 h2 h3 h4 hp
    obtain ⟨f, f0, f1, f2, f3, f4, f5⟩ := S1 0 (a e) (h e) (s e) (l e) (z e)
    obtain ⟨g, g0, g1, g2, g3, g4, g5⟩ := S1 0 (a e') (h e') (s e') (l e') (z e')
    have pf := A1 f e f1 f2 f3 f4 f5
    have pg := A1 g e' g1 g2 g3 g4 g5
    have qf := hb1 f
    have qg := hb1 g
    rw [ite_eq_left f0] at qf
    rw [ite_eq_left g0] at qg
    have : f = g := I3 f g (by omega) (by omega) (by rw [f1, g1, h1]) (by rw [f2, g2, h2])
      (by rw [f3, g3, h3]) (by rw [f4, g4, h4])
    rw [← f5, ← g5, this]
  have A3 : ∀ e e', a e ≠ a e' → h e = h e' → s e = s e' → l e = l e' → (r e = b1 e ↔ r e' = b1 e') →
      z e ≠ z e' := by
    intro e e' h1 h2 h3 h4 hp hz
    obtain ⟨f, f1, f2, f3, f4, f5, f0⟩ := S2 (a e) (h e) (s e) (l e) (z e) 1
    obtain ⟨g, g1, g2, g3, g4, g5, g0⟩ := S2 (a e') (h e') (s e') (l e') (z e') 1
    have pf := A1 f e f1 f2 f3 f4 f5
    have pg := A1 g e' g1 g2 g3 g4 g5
    have qf := hb2 f (ne1 f f0).1 (ne1 f f0).2
    have qg := hb2 g (ne1 g g0).1 (ne1 g g0).2
    rw [ite_eq_left f0] at qf
    rw [ite_eq_left g0] at qg
    have : f = g := I4 f g (by rw [f2, g2, h2]) (by rw [f3, g3, h3]) (by rw [f4, g4, h4]) (by rw [f5, g5, hz])
      (by omega) (by omega)
    exact h1 (by rw [← f1, ← g1, this])
  -- `y`-type elements against class `r = q = 0`
  have A4 : ∀ v, r v = 1 → b1 v = 0 → b2 v = 0 → ∃ w, p w = 1 ∧ q w = 0 ∧ r w = 0 ∧ a w = 1 - a v ∧
      h w = h v ∧ s w = s v ∧ l w = l v := by
    intro v h1 h2 h3
    obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := S3 0 0 (1 - a v) (h v) (s v) (l v)
    refine ⟨w, ?_, w1, w2, w3, w4, w5, w6⟩
    by_contra hpw
    have hpw : p w = 0 := by omega
    have b1w : b1 w = 0 := by rw [hb1, ite_eq_left w2, w1]
    have b2w : b2 w = 0 := by
      rw [hb2 w (nee w2 rx (by decide)) (nee w2 ry (by decide))]
      simp [b1w, w2, hpw]
    -- a third element with the letters of `w` and the parity of `v`
    obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := S3 1 0 (a w) (h w) (s w) (l w)
    have b1t : b1 t = 1 := by rw [hb1, ite_eq_left t2, t1]
    have z1 : z t ≠ z v := A3 t v (by omega) (by rw [t4, w4]) (by rw [t5, w5]) (by rw [t6, w6])
      (by rw [t2, b1t, h1, h2]; decide)
    have z2 : z t ≠ z w := by
      intro hz
      have := A1 t w t3 t4 t5 t6 hz
      rw [t2, b1t, w2, b1w] at this
      simp at this
    have : v = w := I4 v w w4.symm w5.symm w6.symm (by omega) (by rw [h2, b1w]) (by rw [h3, b2w])
    rw [this, w2] at h1
    simp at h1
  -- `x` and `y` agree in `a, h, s`
  have hxy : a x = a y ∧ h x = h y ∧ s x = s y := by
    obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := S5 0 0 1 (a y) (h y) (s y)
    by_cases hvx : v = x
    · rw [← hvx]; exact ⟨v4, v5, v6⟩
    exfalso
    have hvy : v ≠ y := nee v2 qy (by decide)
    have b1v : b1 v = 0 := by simp [hb1, v1, v3]
    have b2v : b2 v = 0 := by simp [hb2 v hvx hvy, b1v, v3, v2]
    obtain ⟨w, w1, w2, w3, w4, w5, w6, w7⟩ := A4 v v3 b1v b2v
    obtain ⟨t, t1, t2, t3, t4, t5, t6, t7⟩ := A4 y ry b1y b2y
    have hwt : w = t := I5 w t (by rw [w1, t1]) (by rw [w2, t2]) (by rw [w3, t3]) (by rw [w4, t4, v4])
      (by rw [w5, t5, v5]) (by rw [w6, t6, v6])
    have hl : l v = l y := by rw [← w7, ← t7, hwt]
    have hz := A2 v y v4 v5 v6 hl (by rw [v3, b1v, ry, b1y])
    exact hvy (I1 v y (by rw [v3, ry]) v4 v5 v6 hl hz)
  -- hence they differ in `l`
  have hl : l x ≠ l y := by
    intro hl
    have hz := A2 x y hxy.1 hxy.2.1 hxy.2.2 hl (by rw [rx, b1x, ry, b1y])
    have := I1 x y (by rw [rx, ry]) hxy.1 hxy.2.1 hxy.2.2 hl hz
    rw [this, qy] at qx
    simp at qx
  -- but the window of the last middle letters forces them to agree in `l`
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := S6 (s y) (l y) (1 - z y) 1 1 1
  have gne := ne1 g g4
  have rg : r g = 1 := by have := hb2 g gne.1 gne.2; rw [ite_eq_left g4] at this; rw [← this, g5]
  have qg : q g = 1 := by have := hb3 g gne.1 gne.2; rw [ite_eq_left g4, rg] at this; simpa [g6] using this.symm
  obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := S3 0 1 (a g) (h g) (s g) (l g)
  have b1v : b1 v = p v := by simp [hb1, v2]
  have pv : p v = 0 := by
    by_contra hpv
    have hz := A2 v g v3 v4 v5 v6 (by omega)
    have := I1 v g (by rw [v2, rg]) v3 v4 v5 v6 hz
    rw [this, qg] at v1
    simp at v1
  have hz : z v ≠ z g := by
    intro hz
    have := A1 v g v3 v4 v5 v6 hz
    rw [v2, b1v, pv, rg, g4] at this
    simp at this
  by_cases hvx : v = x
  · exact hl (by rw [← hvx, v6, g2])
  have hvy : v ≠ y := nee v1 qy (by decide)
  refine hvy (I6 v y (by rw [v5, g1]) (by rw [v6, g2]) (by omega) (by rw [b1v, pv, b1y]) ?_ ?_)
  · rw [hb2 v hvx hvy, b2y]; simp [b1v, pv, v2, v1]
  · rw [hb3 v hvx hvy, b3y]; simp [b1v, pv, v2]

end ShuffleExchange
