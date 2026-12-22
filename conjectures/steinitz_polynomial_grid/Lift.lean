import conjectures.steinitz_polynomial_grid.Embed
import conjectures.steinitz_polynomial_grid.Exact
import conjectures.steinitz_polynomial_grid.Area

/-! (8.1), (8.3) and (8.4) of `PROOF.md`: the drawing is lifted to a convex surface, with a margin. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V}

/-- something that does not change from an inner triangle at `x` to the next one is constant at `x` -/
theorem around (hT : S.T (a 0) (a 1) (a 2)) (x : V) (P : V → V → ℝ)
    (h : ∀ y z z', InF S a x y z → InF S a x z z' → P y z = P z z') : ∃ κ, ∀ y z, InF S a x y z → P y z = κ := by
  obtain ⟨κ, y0, z0, h0, hout, hκ⟩ : ∃ κ y0 z0, S.T x y0 z0 ∧ (∀ y z z', S.T x y z → ¬InF S a x y z → InF S a x z z' → P z z' = κ) ∧
      ∀ z, InF S a x y0 z → P y0 z = κ := by
    by_cases hx : Inn a x
    · by_cases hne : ∃ y z, S.T x y z
      · obtain ⟨y, z, hy⟩ := hne
        exact ⟨P y z, y, z, hy, fun p q _ h1 h2 => absurd (InF.of_inn h1 (Or.inl hx)) h2, fun q hq => by rw [S.uniq hq.1 hy]⟩
      · exfalso
        push Not at hne
        have := S.conn {t | t = x} ⟨x, rfl⟩ (fun p q r h hp => absurd (hp ▸ h) (hne q r)) (a 0)
        exact hx 0 (Eq.symm this)
    · obtain ⟨i, rfl⟩ := not_inn hx
      have ho := outT hT i
      obtain ⟨z0, hz0⟩ := ho.adj₃
      refine ⟨P (a (i + 2)) z0, a (i + 2), z0, hz0, fun y z z' h1 h2 h3 => ?_, fun z hz => by rw [S.uniq hz.1 hz0]⟩
      have : ∃ j, a i = a j ∧ y = a (j + 1) ∧ z = a (j + 2) := by
        by_contra hcon; exact h2 ⟨h1, hcon⟩
      obtain ⟨j, e1, rfl, rfl⟩ := this
      have := a_inj hT e1; subst this
      rw [S.uniq h3.1 hz0]
  refine ⟨κ, fun y z hy => ?_⟩
  refine S.link x {y | ∀ z, InF S a x y z → P y z = κ} ⟨y0, z0, hκ, h0⟩ (fun p q hpq hp z' hz' => ?_) y z hy.1 z hy
  by_cases hin : InF S a x p q
  · rw [← h p q z' hin hz']; exact hp q hin
  · exact hout p q z' hpq hin hz'

theorem Ar_le {X : Fin 3 → V → ℝ} (h0 : ∀ b x, 0 ≤ X b x) (h1 : ∀ b x, X b x ≤ 1) (p q r : V) : Ar X p q r ≤ 3 := by
  have hm : ∀ i j k : Fin 3, ∀ x y z, 0 ≤ X i x * (X j y * X k z) ∧ X i x * (X j y * X k z) ≤ 1 := fun i j k x y z =>
    ⟨mul_nonneg (h0 _ _) (mul_nonneg (h0 _ _) (h0 _ _)),
      mul_le_one₀ (h1 _ _) (mul_nonneg (h0 _ _) (h0 _ _)) (mul_le_one₀ (h1 _ _) (h0 _ _) (h1 _ _))⟩
  have e : Ar X p q r = X 0 p * (X 1 q * X 2 r) - X 0 p * (X 2 q * X 1 r) - X 1 p * (X 0 q * X 2 r) + X 1 p * (X 2 q * X 0 r) +
      X 2 p * (X 0 q * X 1 r) - X 2 p * (X 1 q * X 0 r) := by unfold Ar; ring
  rw [e]
  linarith [(hm 0 1 2 p q r).2, (hm 0 2 1 p q r).1, (hm 1 0 2 p q r).1, (hm 1 2 0 p q r).2, (hm 2 0 1 p q r).2, (hm 2 1 0 p q r).1]

namespace Draw

variable {c : V → V → ℝ} {X : Fin 3 → V → ℝ} (H : Draw S a c X)
include H

theorem le_one (b : Fin 3) (x : V) : X b x ≤ 1 := by
  have := H.sum x; have h0 := H.nn 0 x; have h1 := H.nn 1 x; have h2 := H.nn 2 x
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- (8.1): planes over the inner triangles, `A` their coefficients, and the heights `h` -/
theorem exists_planes : ∃ (A : V → V → V → Fin 3 → ℝ) (h : V → ℝ), (∀ x y z, A y z x = A x y z) ∧
    (∀ u v w w' q, InF S a u v w → InF S a v u w' → lf X (A v u w') q = lf X (A u v w) q + c u v * Ar X u v q) ∧
    (∀ x y z, InF S a x y z → lf X (A x y z) x = h x) ∧ ∀ j, h (a j) = 0 := by
  have hbal : ∀ i j x, Inn a x → ∑ v, c x v * (X i x * X j v - X j x * X i v) = 0 := by
    intro i j x hx
    have e1 : ∑ v, c x v * (X i x * X j v - X j x * X i v) = -X i x * lap c (X j) x + X j x * lap c (X i) x := by
      unfold lap; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [e1, H.harm i x hx, H.harm j x hx]; ring
  have hpot : ∀ j : Fin 3, ∃ A : V → V → V → ℝ, (∀ x y z, A y z x = A x y z) ∧
      ∀ u v w w', InF S a u v w → InF S a v u w' → A v u w' - A u v w =
        c u v * (X (j + 1) u * X (j + 2) v - X (j + 2) u * X (j + 1) v) := by
    intro j
    exact exists_pot H.hT (J := fun u v => c u v * (X (j + 1) u * X (j + 2) v - X (j + 2) u * X (j + 1) v))
      (fun u v => by simp only [H.wt.symm v u]; ring) (fun u v h => by simp only [H.wt.zero h, zero_mul])
      (fun x hx => hbal _ _ x hx)
  choose A0 hcyc hjump using hpot
  let A : V → V → V → Fin 3 → ℝ := fun x y z j => A0 j x y z
  have hAc : ∀ x y z, A y z x = A x y z := fun x y z => funext fun j => hcyc j x y z
  have hA : ∀ u v w w' q, InF S a u v w → InF S a v u w' → lf X (A v u w') q = lf X (A u v w) q + c u v * Ar X u v q := by
    intro u v w w' q h1 h2
    have e0 := hjump 0 u v w w' h1 h2; have e1 := hjump 1 u v w w' h1 h2; have e2 := hjump 2 u v w w' h1 h2
    simp only [Fin.isValue, zero_add, Fin.reduceAdd] at e0 e1 e2
    simp only [lf, A, Ar]
    linear_combination X 0 q * e0 + X 1 q * e1 + X 2 q * e2
  have hh : ∀ x, ∃ κ, ∀ y z, InF S a x y z → lf X (A x y z) x = κ := fun x =>
    around H.hT x (fun y z => lf X (A x y z) x) fun y z z' h1 h2 => by
      have := hA z x y z' x h1.cyc.cyc h2
      rw [this, show A z x y = A x y z from (hAc z x y).symm, show Ar X z x x = 0 from Ar_self₂ X z x]; ring
  choose h0 hh0 using hh
  refine ⟨fun x y z j => A x y z j - h0 (a j), fun x => h0 x - (h0 (a 0) * X 0 x + h0 (a 1) * X 1 x + h0 (a 2) * X 2 x),
    fun x y z => funext fun j => by show A y z x j - _ = _; rw [hAc], fun u v w w' q h1 h2 => ?_, fun x y z h1 => ?_, fun j => ?_⟩
  · have := hA u v w w' q h1 h2
    unfold lf at this ⊢; linear_combination this
  · have := hh0 x y z h1
    unfold lf at this ⊢; linear_combination this
  · simp only [H.del]; fin_cases j <;> simp

/-- (8.2) again: a corner outside an inner triangle is strictly behind an edge, and there is an inner triangle behind it -/
theorem cross {u v w x : V} (hf : InF S a u v w) (h1 : x ≠ u) (h2 : x ≠ v) (h3 : x ≠ w) :
    ∃ u' v' w' g, InF S a u' v' w' ∧ ((u' = u ∧ v' = v ∧ w' = w) ∨ (u' = v ∧ v' = w ∧ w' = u) ∨ (u' = w ∧ v' = u ∧ w' = v)) ∧
      InF S a v' u' g ∧ 0 < Ar X u' v' x := by
  have key : ∀ u v w, InF S a u v w → Ar X v u x < 0 → ∃ g, InF S a v u g ∧ 0 < Ar X u v x := by
    intro u v w hf hneg
    obtain ⟨g, -, hg⟩ := S.back hf.1
    have hpos : 0 < Ar X u v x := by rw [Ar_swap]; linarith
    refine ⟨g, ⟨hg, fun ⟨i, e1, e2, e3⟩ => ?_⟩, hpos⟩
    have : Ar X v u x = X (i + 2) x := by
      rw [e1, e2]; unfold Ar; simp only [H.del]; fin_cases i <;> simp
    linarith [H.nn (i + 2) x]
  by_contra hcon
  push Not at hcon
  refine H.embed hf h1 h2 h3 ?_ ?_ ?_
  · by_contra h
    obtain ⟨g, hg, hp⟩ := key u v w hf (not_le.1 h)
    exact absurd hp (not_lt.2 (hcon u v w g hf (Or.inl ⟨rfl, rfl, rfl⟩) hg))
  · by_contra h
    obtain ⟨g, hg, hp⟩ := key w u v hf.cyc.cyc (not_le.1 h)
    exact absurd hp (not_lt.2 (hcon w u v g hf.cyc.cyc (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hg))
  · by_contra h
    obtain ⟨g, hg, hp⟩ := key v w u hf.cyc (not_le.1 h)
    exact absurd hp (not_lt.2 (hcon v w u g hf.cyc (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hg))

/-- (8.3), with a bound from the other side -/
theorem gap {A : V → V → V → Fin 3 → ℝ} {h : V → ℝ} (hc : ∀ x y z, A y z x = A x y z)
    (hj : ∀ u v w w' q, InF S a u v w → InF S a v u w' → lf X (A v u w') q = lf X (A u v w) q + c u v * Ar X u v q)
    (hh : ∀ x y z, InF S a x y z → lf X (A x y z) x = h x) {δ M : ℝ} (hδ : ∀ x y z, InF S a x y z → δ ≤ Ar X y x z)
    (c1 : ∀ x y, S.Adj x y → 1 ≤ c x y) (cM : ∀ x y, c x y ≤ M) (x : V) :
    ∀ k : ℕ, ∀ u v w, InF S a u v w → #{t : V × V × V | InF S a t.1 t.2.1 t.2.2 ∧ lf X (A u v w) x < lf X (A t.1 t.2.1 t.2.2) x} ≤ k →
      h x - 3 * M * k ≤ lf X (A u v w) x ∧ (x ≠ u → x ≠ v → x ≠ w → lf X (A u v w) x ≤ h x - δ) := by
  have hM : ∀ u v, S.Adj u v → 1 ≤ M := fun u v h => (c1 u v h).trans (cM u v)
  intro k
  induction k with
  | zero =>
    intro u v w hf hcard
    by_cases hx : x = u ∨ x = v ∨ x = w
    · have e : lf X (A u v w) x = h x := by
        rcases hx with rfl | rfl | rfl
        · exact hh _ _ _ hf
        · rw [← hc u x w]; exact hh _ _ _ hf.cyc
        · rw [← hc u v x, ← hc v x u]; exact hh _ _ _ hf.cyc.cyc
      refine ⟨by rw [e]; simp, fun h1 h2 h3 => ?_⟩
      rcases hx with hx | hx | hx
      exacts [absurd hx h1, absurd hx h2, absurd hx h3]
    · push Not at hx
      obtain ⟨u', v', w', g, hf', hrot, hg, hp⟩ := H.cross hf hx.1 hx.2.1 hx.2.2
      exfalso
      have e1 := hj u' v' w' g x hf' hg
      have e2 : A u' v' w' = A u v w := by
        rcases hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rfl
        · exact hc _ _ _
        · rw [← hc, ← hc]
      rw [e2] at e1
      have := mul_pos (H.wt.pos hf'.1.adj) hp
      have : (v', u', g) ∈ ({t : V × V × V | InF S a t.1 t.2.1 t.2.2 ∧ lf X (A u v w) x < lf X (A t.1 t.2.1 t.2.2) x} : Finset _) := by
        simp only [mem_filter, mem_univ, true_and]; exact ⟨hg, by linarith⟩
      rw [card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
      simp at this
  | succ k ih =>
    intro u v w hf hcard
    have hM1 := hM u v hf.1.adj
    by_cases hx : x = u ∨ x = v ∨ x = w
    · have e : lf X (A u v w) x = h x := by
        rcases hx with rfl | rfl | rfl
        · exact hh _ _ _ hf
        · rw [← hc u x w]; exact hh _ _ _ hf.cyc
        · rw [← hc u v x, ← hc v x u]; exact hh _ _ _ hf.cyc.cyc
      refine ⟨by rw [e]; have : 0 ≤ 3 * M * ((k + 1 : ℕ) : ℝ) := by positivity
                 linarith, fun h1 h2 h3 => ?_⟩
      rcases hx with hx | hx | hx
      exacts [absurd hx h1, absurd hx h2, absurd hx h3]
    · push Not at hx
      obtain ⟨u', v', w', g, hf', hrot, hg, hp⟩ := H.cross hf hx.1 hx.2.1 hx.2.2
      have e1 := hj u' v' w' g x hf' hg
      have e2 : A u' v' w' = A u v w := by
        rcases hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rfl
        · exact hc _ _ _
        · rw [← hc, ← hc]
      rw [e2] at e1
      have hpos := mul_pos (H.wt.pos hf'.1.adj) hp
      have hle : c u' v' * Ar X u' v' x ≤ M * 3 := mul_le_mul (cM _ _) (Ar_le H.nn H.le_one _ _ _) hp.le (by linarith)
      have hsub : #{t : V × V × V | InF S a t.1 t.2.1 t.2.2 ∧ lf X (A v' u' g) x < lf X (A t.1 t.2.1 t.2.2) x} <
          #{t : V × V × V | InF S a t.1 t.2.1 t.2.2 ∧ lf X (A u v w) x < lf X (A t.1 t.2.1 t.2.2) x} := by
        refine card_lt_card ⟨fun t ht => ?_, fun hcon => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨ht.1, by linarith [ht.2]⟩
        · have : (v', u', g) ∈ ({t : V × V × V | InF S a t.1 t.2.1 t.2.2 ∧ lf X (A u v w) x < lf X (A t.1 t.2.1 t.2.2) x} : Finset _) := by
            simp only [mem_filter, mem_univ, true_and]; exact ⟨hg, by linarith⟩
          have := hcon this
          simp only [mem_filter, mem_univ, true_and] at this
          exact lt_irrefl _ this.2
      obtain ⟨i1, i2⟩ := ih v' u' g hg (by omega)
      refine ⟨by push_cast; linarith, fun _ _ _ => ?_⟩
      have hx1 : x ≠ v' := by rcases hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
      have hx2 : x ≠ u' := by rcases hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
      by_cases hxg : x = g
      · subst hxg
        have e3 : lf X (A v' u' x) x = h x := by rw [← hc v' u' x, ← hc u' x v']; exact hh _ _ _ hg.cyc.cyc
        have h5 := hδ v' u' x hg
        have h6 := c1 u' v' hf'.1.adj
        have : Ar X u' v' x ≤ c u' v' * Ar X u' v' x := le_mul_of_one_le_left hp.le h6
        linarith
      · linarith [i2 hx1 hx2 hxg]

end Draw

/-- six times the volume of the tetrahedron, with sign -/
def vol {R : Type*} [CommRing R] (q : V → Fin 3 → R) (x y z w : V) : R :=
  (q y 0 - q x 0) * ((q z 1 - q x 1) * (q w 2 - q x 2) - (q z 2 - q x 2) * (q w 1 - q x 1)) -
  (q y 1 - q x 1) * ((q z 0 - q x 0) * (q w 2 - q x 2) - (q z 2 - q x 2) * (q w 0 - q x 0)) +
  (q y 2 - q x 2) * ((q z 0 - q x 0) * (q w 1 - q x 1) - (q z 1 - q x 1) * (q w 0 - q x 0))

/-- the volume over a plane -/
theorem vol_plane {X : Fin 3 → V → ℝ} (h1 : ∀ x, X 0 x + X 1 x + X 2 x = 1) {h : V → ℝ} (l : Fin 3 → ℝ) {x y z : V}
    (ex : lf X l x = h x) (ey : lf X l y = h y) (ez : lf X l z = h z) (w : V) :
    vol (fun v k => if k = 0 then X 2 v else if k = 1 then X 1 v else h v) x y z w = -(Ar X x y z * (h w - lf X l w)) := by
  have e : ∀ v, X 0 v = 1 - X 1 v - X 2 v := fun v => by linarith [h1 v]
  unfold vol; simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq]
  rw [← ex, ← ey, ← ez]; unfold Ar lf; rw [e x, e y, e z, e w]; ring

/-- (8.4): the lifted surface is convex, with a margin -/
theorem exists_lift (hT : S.T (a 0) (a 1) (a 2)) (hi : ∃ x, Inner a x) :
    ∃ q : V → Fin 3 → ℝ, (∀ x k, |q x k| ≤ (Fintype.card V : ℝ) ^ 74) ∧ ∀ x y z w, S.T x y z → w ≠ x → w ≠ y → w ≠ z →
      1 / (Fintype.card V : ℝ) ^ 2052 ≤ vol q x y z w := by
  have h3 : 3 ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective a (a_inj hT); simpa using this
  obtain ⟨c, hc, c1, cM, hδ⟩ := exists_weights hT hi (by omega)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h3
  have hn0 : 0 < n := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / n ^ 1026 := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδδ : δ * δ = 1 / n ^ 2052 := by rw [hδdef]; field_simp
  have H : Draw S a c (B c (base a)) := draw_B hc hT fun x y z h => hδ0.trans_le (hδ x y z h)
  generalize B c (base a) = X at H hδ
  obtain ⟨A, h, hAc, hj, hh, h0⟩ := H.exists_planes
  have hgap := fun x u v w hf => H.gap hAc hj hh hδ c1 cM x _ u v w hf le_rfl
  have hcard : ∀ s : Finset (V × V × V), ((#s : ℕ) : ℝ) ≤ n ^ 3 := by
    intro s
    have : #s ≤ Fintype.card V ^ 3 := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod]; exact le_of_eq (by ring)
    rw [hn]; exact_mod_cast this
  have hlow : ∀ u v w x, InF S a u v w → h x - n ^ 74 ≤ lf X (A u v w) x := by
    intro u v w x hf
    have e1 := (hgap x u v w hf).1
    have e3 : 3 * n ^ 70 * n ^ 3 ≤ n ^ 74 := by
      have : n ^ 74 = n * (n ^ 70 * n ^ 3) := by ring
      rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_right hn3 (by positivity)
    exact (sub_le_sub_left ((mul_le_mul_of_nonneg_left (hcard _) (by positivity : 0 ≤ 3 * n ^ 70)).trans e3) _).trans e1
  have hn74 : (1 : ℝ) ≤ n ^ 74 := one_le_pow₀ (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 74 := ⟨_, rfl⟩
  rw [← hN] at hn74 hlow ⊢
  have hAa : ∀ u v w j, lf X (A u v w) (a j) = A u v w j := by
    intro u v w j; simp only [lf, H.del]; fin_cases j <;> simp
  -- the heights of the inner corners
  have hinn : ∀ x, Inn a x → h x ≤ -(δ * δ) ∧ -N ≤ h x := by
    intro x hx
    obtain ⟨y, z, hT'⟩ : ∃ y z, S.T x y z := by
      by_contra hcon
      push Not at hcon
      have := S.conn {t | t = x} ⟨x, rfl⟩ (fun p q r h hp => absurd (hp ▸ h) (hcon q r)) (a 0)
      exact hx 0 (Eq.symm this)
    have hf := InF.of_inn hT' (Or.inl hx)
    have ehx := hh x y z hf
    constructor
    · have key : ∀ (j : Fin 3) (m : ℝ), m ≤ 1 → (y = a j ∨ z = a j → m = 0) → δ * (X j x * m) ≤ -(A x y z j * X j x) := by
        intro j m hm h0'
        have hX := H.nn j x
        have hz : A x y z j ≤ -δ ∨ m = 0 ∧ A x y z j ≤ 0 := by
          by_cases hj' : y = a j ∨ z = a j
          · refine Or.inr ⟨h0' hj', ?_⟩
            rw [← hAa]
            rcases hj' with e | e
            · rw [← e, ← hAc x y z, hh _ _ _ hf.cyc, e, h0]
            · rw [← e, hAc z x y, hh _ _ _ hf.cyc.cyc, e, h0]
          · push Not at hj'
            refine Or.inl ?_
            have := (hgap (a j) x y z hf).2 (hx j).symm hj'.1.symm hj'.2.symm
            rw [hAa, h0] at this; linarith
        rcases hz with hz | ⟨hz, hz'⟩
        · have e1 := mul_le_mul_of_nonneg_left hm hX
          have e2 := mul_le_mul_of_nonneg_right hz hX
          have e3 := mul_le_mul_of_nonneg_left e1 hδ0.le
          linarith
        · rw [hz]; have := mul_nonneg_of_nonpos_of_nonpos hz' (neg_nonpos.2 hX); linarith
      have hm : ∀ i k p q, X i p * X k q - X k p * X i q ≤ 1 := fun i k p q => by
        have := mul_le_one₀ (H.le_one i p) (H.nn k q) (H.le_one k q)
        have := mul_nonneg (H.nn k p) (H.nn i q)
        linarith
      have k0 := key 0 (X 2 y * X 1 z - X 1 y * X 2 z) (hm _ _ _ _) (by rintro (e | e) <;> rw [e] <;> simp [H.del])
      have k1 := key 1 (X 0 y * X 2 z - X 2 y * X 0 z) (hm _ _ _ _) (by rintro (e | e) <;> rw [e] <;> simp [H.del])
      have k2 := key 2 (X 1 y * X 0 z - X 0 y * X 1 z) (hm _ _ _ _) (by rintro (e | e) <;> rw [e] <;> simp [H.del])
      have hD := mul_le_mul_of_nonneg_left (hδ x y z hf) hδ0.le
      have e : Ar X y x z = X 0 x * (X 2 y * X 1 z - X 1 y * X 2 z) + X 1 x * (X 0 y * X 2 z - X 2 y * X 0 z) +
        X 2 x * (X 1 y * X 0 z - X 0 y * X 1 z) := by unfold Ar; ring
      rw [e] at hD
      rw [← ehx]; unfold lf
      linarith
    · have key : ∀ j, -N * X j x ≤ A x y z j * X j x := fun j => by
        refine mul_le_mul_of_nonneg_right ?_ (H.nn j x)
        have := hlow x y z (a j) hf
        rw [hAa, h0] at this; linarith
      have := H.sum x
      rw [← ehx]; unfold lf
      calc -N = -N * X 0 x + -N * X 1 x + -N * X 2 x := by rw [← mul_add, ← mul_add, this, mul_one]
        _ ≤ _ := by linarith [key 0, key 1, key 2]
  refine ⟨fun v k => if k = 0 then X 2 v else if k = 1 then X 1 v else h v, fun x k => ?_, fun x y z w hT' h1 h2 h3' => ?_⟩
  · have hX : ∀ b, |X b x| ≤ N := fun b => by rw [abs_of_nonneg (H.nn b x)]; exact (H.le_one b x).trans hn74
    show |if k = 0 then X 2 x else if k = 1 then X 1 x else h x| ≤ _
    split_ifs
    · exact hX 2
    · exact hX 1
    · by_cases hx : Inn a x
      · obtain ⟨e1, e2⟩ := hinn x hx
        rw [abs_le]; exact ⟨by linarith only [e2], by have := mul_pos hδ0 hδ0; linarith only [this, e1, hn74]⟩
      · obtain ⟨i, rfl⟩ := not_inn hx
        rw [h0, abs_zero]; linarith
  · rw [← hδδ]
    by_cases hf : InF S a x y z
    · rw [vol_plane H.sum (A x y z) (hh _ _ _ hf) (by rw [← hAc x y z]; exact hh _ _ _ hf.cyc)
        (by rw [hAc z x y]; exact hh _ _ _ hf.cyc.cyc) w]
      have e1 := (hgap w x y z hf).2 h1 h2 h3'
      have e2 := hδ x y z hf
      rw [Ar_swap X x y z] at e2
      calc δ * δ ≤ -Ar X x y z * (h w - lf X (A x y z) w) := mul_le_mul e2 (by linarith) hδ0.le (by linarith)
        _ = _ := by ring
    · have : ∃ i, x = a i ∧ y = a (i + 1) ∧ z = a (i + 2) := by
        by_contra hcon; exact hf ⟨hT', hcon⟩
      obtain ⟨i, rfl, rfl, rfl⟩ := this
      have e0 : ∀ v, lf X (fun _ => 0) v = 0 := fun v => by simp [lf]
      rw [vol_plane H.sum (fun _ => 0) (by rw [e0, h0]) (by rw [e0, h0]) (by rw [e0, h0]) w, H.out_area, e0]
      have hw : Inn a w := by
        intro k hk
        have : k = i ∨ k = i + 1 ∨ k = i + 2 := (by decide : ∀ k i : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2) k i
        rcases this with rfl | rfl | rfl
        exacts [h1 hk, h2 hk, h3' hk]
      linarith [(hinn w hw).1]

end Sphere

end PolyhedraGrid
