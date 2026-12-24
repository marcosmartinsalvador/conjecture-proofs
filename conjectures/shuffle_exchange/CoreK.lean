import Mathlib.Data.Fintype.Card

/-!
The combinatorial heart for three or more letters. `E` is the set of the `k^n` elements. Its columns are: `b c`, the
last two input letters; `a, s, z`, the `n - 1` middle letters, where `s` bundles all but the first and the last; and
`d e`, the first two output letters. `o, i, t` are three different letters. An element other than `x, y` has `e = b`,
and `d = c` unless `b = o`, when `d` comes from `c` by the cycle `o → i → t → o`. `x` and `y` have their outputs exchanged.
The idea (matchings that share all but one point are equal) is that of P. Chojecki, arXiv 2607.15296, for `n = 3`.
-/

namespace ShuffleExchange

theorem coreK {E A K : Type} (b c a z d e : E → A) (s : E → K) (x y : E) (o i t : A)
    (hoi : o ≠ i) (hot : o ≠ t) (hit : i ≠ t)
    (I1 : ∀ v w, c v = c w → a v = a w → s v = s w → z v = z w → v = w)
    (S1 : ∀ c0 a0 s0 z0, ∃ v, c v = c0 ∧ a v = a0 ∧ s v = s0 ∧ z v = z0)
    (I2 : ∀ v w, b v = b w → c v = c w → a v = a w → s v = s w → v = w)
    (S2 : ∀ b0 c0 a0 s0, ∃ v, b v = b0 ∧ c v = c0 ∧ a v = a0 ∧ s v = s0)
    (I3 : ∀ v w, a v = a w → s v = s w → z v = z w → d v = d w → v = w)
    (S3 : ∀ a0 s0 z0 d0, ∃ v, a v = a0 ∧ s v = s0 ∧ z v = z0 ∧ d v = d0)
    (I4 : ∀ v w, s v = s w → z v = z w → d v = d w → e v = e w → v = w)
    (S4 : ∀ s0 z0 d0 e0, ∃ v, s v = s0 ∧ z v = z0 ∧ d v = d0 ∧ e v = e0)
    (he : ∀ v, v ≠ x → v ≠ y → e v = b v)
    (hd : ∀ v, v ≠ x → v ≠ y → b v ≠ o → d v = c v)
    (h0 : ∀ v, v ≠ x → v ≠ y → b v = o → c v = o → d v = i)
    (h1 : ∀ v, v ≠ x → v ≠ y → b v = o → c v = i → d v = t)
    (h2 : ∀ v, v ≠ x → v ≠ y → b v = o → c v = t → d v = o)
    (h3 : ∀ v, v ≠ x → v ≠ y → b v = o → d v = o → c v = t)
    (bx : b x = o) (cx : c x = o) (dx : d x = t) (by' : b y ≠ o) (cy : c y = t) (dy : d y = i) : False := by
  -- the images of the classes `(o,o)` and `(o,t)` agree
  have A : ∀ v, b v = o → c v = o → ∃ w, b w = o ∧ c w = t ∧ a w = a v ∧ s w = s v ∧ z w = z v := by
    intro v bv cv
    obtain ⟨w, w1, w2, w3, w4⟩ := S3 (a v) (s v) (z v) o
    have wx : w ≠ x := by rintro rfl; exact hot (w4.symm.trans dx)
    have wy : w ≠ y := by rintro rfl; exact hoi (w4.symm.trans dy)
    by_cases bw : b w = o
    · exact ⟨w, bw, h3 w wx wy bw w4, w1, w2, w3⟩
    · have := I1 w v (by rw [← hd w wx wy bw, w4, cv]) w1 w2 w3
      exact absurd (this ▸ bv) bw
  have A' : ∀ v, b v = o → c v = t → ∃ w, b w = o ∧ c w = o ∧ a w = a v ∧ s w = s v ∧ z w = z v := by
    intro v bv cv
    obtain ⟨w, w4, w1, w2, w3⟩ := S1 o (a v) (s v) (z v)
    by_cases bw : b w = o
    · exact ⟨w, bw, w4, w1, w2, w3⟩
    have wx : w ≠ x := by rintro rfl; exact bw bx
    have wy : w ≠ y := by rintro rfl; exact hot (w4.symm.trans cy)
    have vx : v ≠ x := by rintro rfl; exact hot (cx.symm.trans cv)
    have vy : v ≠ y := by rintro rfl; exact by' bv
    have := I3 w v w1 w2 w3 (by rw [hd w wx wy bw, w4, h2 v vx vy bv cv])
    exact absurd (this ▸ bv) bw
  -- the class `(o,i)` has the values of `(o,o)`, but with that of `y` in the place of that of `x`
  have B : ∀ v, d v = i → c v ≠ i → ∃ w, b w = o ∧ c w = i ∧ d w = t ∧ e w = o ∧ a w = a v ∧ s w = s v ∧
      z w = z v := by
    intro v dv cv
    obtain ⟨w, w4, w1, w2, w3⟩ := S1 i (a v) (s v) (z v)
    have wx : w ≠ x := by rintro rfl; exact hoi (cx.symm.trans w4)
    have wy : w ≠ y := by rintro rfl; exact hit (w4.symm.trans cy)
    by_cases bw : b w = o
    · exact ⟨w, bw, w4, h1 w wx wy bw w4, by rw [he w wx wy, bw], w1, w2, w3⟩
    · have := I3 w v w1 w2 w3 (by rw [hd w wx wy bw, w4, dv])
      exact absurd (this ▸ w4) cv
  -- `y` shares its value with no element of the class `(o,o)`
  have C : ∀ v, b v = o → c v = o → a v = a y → s v = s y → z v = z y → False := by
    intro v bv cv e1 e2 e3
    obtain ⟨w, w1, w2, w3, w4, w5⟩ := A v bv cv
    have := I1 w y (by rw [w2, cy]) (by rw [w3, e1]) (by rw [w4, e2]) (by rw [w5, e3])
    exact by' (this ▸ w1)
  obtain ⟨y', y1, y2, y3, y4, y5, y6, y7⟩ := B y dy (by rw [cy]; exact hit.symm)
  have reg : ∀ v, b v = o → c v = o → v ≠ x → d v = i ∧ c v ≠ i := fun v bv cv hv =>
    ⟨h0 v hv (by rintro rfl; exact by' bv) bv cv, by rw [cv]; exact hoi⟩
  have ha : a x = a y ∧ s x = s y := by
    obtain ⟨v, v1, v2, v3, v4⟩ := S2 o o (a y) (s y)
    by_cases hv : v = x
    · rw [← hv]; exact ⟨v3, v4⟩
    exfalso
    obtain ⟨v', u1, u2, u3, u4, u5, u6, u7⟩ := B v (reg v v1 v2 hv).1 (reg v v1 v2 hv).2
    have : v' = y' := I2 v' y' (by rw [u1, y1]) (by rw [u2, y2]) (by rw [u5, y5, v3]) (by rw [u6, y6, v4])
    exact C v v1 v2 v3 v4 (by rw [← u7, ← y7, this])
  have hz : z x = z y := by
    obtain ⟨u, u1, u2, u3, u4⟩ := S4 (s y) (z y) o o
    have ux : u ≠ x := by rintro rfl; exact hot (u3.symm.trans dx)
    have uy : u ≠ y := by rintro rfl; exact hoi (u3.symm.trans dy)
    have bu : b u = o := by rw [← he u ux uy, u4]
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := A' u bu (h3 u ux uy bu u3)
    by_cases hv : v = x
    · rw [← hv, v5, u2]
    exfalso
    obtain ⟨v', w1, w2, w3, w4, w5, w6, w7⟩ := B v (reg v v1 v2 hv).1 (reg v v1 v2 hv).2
    have : v' = y' := I4 v' y' (by rw [w6, y6, v4, u1]) (by rw [w7, y7, v5, u2]) (by rw [w3, y3]) (by rw [w4, y4])
    exact C v v1 v2 (by rw [← w5, ← y5, this]) (by rw [v4, u1]) (by rw [v5, u2])
  exact C x bx cx ha.1 ha.2 hz

end ShuffleExchange
