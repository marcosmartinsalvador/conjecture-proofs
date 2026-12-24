import conjectures.angular_resolution.CountSum
import conjectures.angular_resolution.Triples
import conjectures.angular_resolution.Colouring

/-!
The fine places: from good coarse places to a drawing in which every triple is `Good`.
-/

open Finset Function

namespace AngRes

universe u

theorem Good.swap {θ ta ha tb hb tc hc : ℝ} (h : Good θ ta ha tb hb tc hc) :
    Good θ tb hb ta ha tc hc := by
  have e : area tb hb ta ha tc hc = -area ta ha tb hb tc hc := by unfold area; ring
  have l : len tb hb ta ha = len ta ha tb hb := by
    unfold len; rw [abs_sub_comm tb ta, abs_sub_comm (tb ^ 2 + hb)]
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨by rw [e]; exact neg_ne_zero.2 h0, ?_, ?_, ?_⟩ <;> rw [e, abs_neg]
  · rw [l]; exact h2
  · rw [l]; exact h1
  · rw [mul_comm (len tb hb tc hc)]; exact h3

theorem Good.rot {θ ta ha tb hb tc hc : ℝ} (h : Good θ ta ha tb hb tc hc) :
    Good θ ta ha tc hc tb hb := by
  have e : area ta ha tc hc tb hb = -area ta ha tb hb tc hc := by unfold area; ring
  have l : len tc hc tb hb = len tb hb tc hc := by
    unfold len; rw [abs_sub_comm tc tb, abs_sub_comm (tc ^ 2 + hc)]
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨by rw [e]; exact neg_ne_zero.2 h0, ?_, ?_, ?_⟩ <;> rw [e, abs_neg]
  · rw [mul_comm (len ta ha tc hc)]; exact h1
  · rw [l]; exact h3
  · rw [l]; exact h2

variable {N Q : ℕ} {δ γ θ κ : ℝ}

/-- The fine place. -/
noncomputable def ff (p : Fin N × Fin N) (s : Fin Q) : ℝ := tt p + ((s : ℕ) : ℝ) / (N * Q)

theorem ff_ge (p : Fin N × Fin N) (s : Fin Q) : tt p ≤ ff p s := by
  unfold ff; have : (0 : ℝ) ≤ ((s : ℕ) : ℝ) / (N * Q) := by positivity
  linarith

theorem ff_le (p : Fin N × Fin N) (s : Fin Q) : ff p s ≤ tt p + 1 / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast p.1.pos
  have hQ : (0 : ℝ) < Q := by exact_mod_cast s.pos
  have hs : ((s : ℕ) : ℝ) ≤ Q := by exact_mod_cast s.isLt.le
  have : ((s : ℕ) : ℝ) / (N * Q) ≤ 1 / N := by
    rw [div_le_div_iff₀ (by positivity) hN]; nlinarith
  unfold ff; linarith

theorem ff_abs (p : Fin N × Fin N) (s : Fin Q) : |ff p s - tt p| ≤ 1 / N := by
  rw [abs_of_nonneg (by linarith [ff_ge p s])]; linarith [ff_le p s]

theorem tt_le_one (p : Fin N × Fin N) : tt p + 1 / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast p.1.pos
  have h : ((p.1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast p.1.isLt
  unfold tt; rw [← add_div, div_le_one hN]; exact h

theorem ff_sum (p q : Fin N × Fin N) (s r : Fin Q) : |ff p s + ff q r| ≤ 2 := by
  have h1 := tt_nonneg p
  have h2 := tt_nonneg q
  rw [abs_le]
  constructor <;> linarith [ff_ge p s, ff_ge q r, ff_le p s, ff_le q r, tt_le_one p, tt_le_one q]

theorem ff_diff (p q : Fin N × Fin N) (s r : Fin Q) :
    |(ff p s - ff q r) - (tt p - tt q)| ≤ 1 / N := by
  rw [abs_le]
  constructor <;> linarith [ff_ge p s, ff_ge q r, ff_le p s, ff_le q r]

theorem ff_far (p q : Fin N × Fin N) (s r : Fin Q) {g g' : ℝ} (h : g ≤ |tt p - tt q|)
    (hg : g' + 1 / N ≤ g) : g' ≤ |ff p s - ff q r| := by
  have h1 := ff_diff p q s r
  have h2 := abs_sub_abs_le_abs_sub (tt p - tt q) (ff p s - ff q r)
  rw [abs_sub_comm (tt p - tt q)] at h2
  linarith

theorem ff_tt_far (p q : Fin N × Fin N) (s : Fin Q) {g g' : ℝ} (h : g ≤ |tt p - tt q|)
    (hg : g' + 1 / N ≤ g) : g' ≤ |ff p s - tt q| := by
  have h1 := ff_abs p s
  have h2 := abs_sub_abs_le_abs_sub (tt p - tt q) (ff p s - tt q)
  have e : tt p - tt q - (ff p s - tt q) = -(ff p s - tt p) := by ring
  rw [e, abs_neg] at h2
  linarith

/-- The numbers of the fine step. -/
structure Small (N : ℕ) (δ γ θ κ : ℝ) : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  δ0 : 0 < δ
  δ1 : 384 * δ ≤ γ ^ 2
  N1 : 64 ≤ γ * N
  θ0 : 0 < θ
  θ1 : 256 * θ ≤ γ
  θ2 : 72 * θ ≤ 1 / N
  κ1 : 16 * θ + 64 * δ / (N * γ ^ 2) ≤ κ
  κ2 : κ ≤ 1 / N

/-- One far point: the triangle is good, unless the triple is active and the fine places of the two
near points are in conflict. -/
theorem far_case (hS : Small N δ γ θ κ) (a b c : Fin N × Fin N) (x y z : Fin Q)
    (h1 : γ / 2 ≤ |tt a - tt c|) (h2 : γ / 2 ≤ |tt b - tt c|)
    (h : ¬ (Act δ γ a b c ∧ |G (ff a x) (hh δ a) (ff b y) (hh δ b) (tt c) (hh δ c)| < κ)) :
    Good θ (ff a x) (hh δ a) (ff b y) (hh δ b) (ff c z) (hh δ c) := by
  obtain ⟨γ0, γ1, δ0, δ1, N1, θ0, θ1, θ2, κ1, κ2⟩ := hS
  have hN : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  have hN1 : 1 / (N : ℝ) ≤ γ / 64 := by rw [div_le_iff₀ hN]; linarith
  have hg : 0 < γ / 4 := by linarith
  have hδ2 : 24 * δ ≤ (γ / 4) ^ 2 := by nlinarith
  have hδ3 : 2 * δ ≤ (γ / 4) ^ 2 := by nlinarith
  have d := fun p q : Fin N × Fin N => hh_sub_le δ0.le p q
  have f1 : γ / 4 ≤ |ff a x - ff c z| := ff_far a c x z h1 (by linarith)
  have f2 : γ / 4 ≤ |ff b y - ff c z| := ff_far b c y z h2 (by linarith)
  have f3 : γ / 4 ≤ |ff a x - tt c| := ff_tt_far a c x h1 (by linarith)
  have f4 : γ / 4 ≤ |ff b y - tt c| := ff_tt_far b c y h2 (by linarith)
  have f5 : γ / 4 ≤ |tt a - tt c| := by linarith
  have f6 : γ / 4 ≤ |tt b - tt c| := by linarith
  refine far_good hg (by linarith) hδ2 θ0 (by linarith) (ff_sum _ _ _ _) (ff_sum _ _ _ _)
    (ff_sum _ _ _ _) (d _ _) (d _ _) (d _ _) f1 f2 ?_
  by_contra hG
  push Not at hG
  apply h
  -- the two near points are close
  have hclose : |ff a x - ff b y| ≤ γ / 4 := by
    have := AngRes.close (ha := hh δ a) hg hδ3 (d b c) f1 f2
    have h4 : 2 * |hh δ a - hh δ b| / (γ / 4) ≤ γ / 48 := by
      rw [div_le_iff₀ hg]
      have := d a b
      nlinarith
    linarith
  have hmove := move_upper hg (tc' := tt c) (d b c) (d a b) f1 f2 f3 f4 hclose
  have hm2 : 4 * δ * |ff c z - tt c| / (γ / 4) ^ 2 ≤ 64 * δ / (N * γ ^ 2) := by
    have h5 : 4 * δ * |ff c z - tt c| ≤ 4 * δ * (1 / N) :=
      mul_le_mul_of_nonneg_left (ff_abs c z) (by linarith)
    calc _ ≤ 4 * δ * (1 / N) / (γ / 4) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have hκ : |G (ff a x) (hh δ a) (ff b y) (hh δ b) (tt c) (hh δ c)| < κ := by
    have := abs_sub_abs_le_abs_sub (G (ff a x) (hh δ a) (ff b y) (hh δ b) (tt c) (hh δ c))
      (G (ff a x) (hh δ a) (ff b y) (hh δ b) (ff c z) (hh δ c))
    rw [abs_sub_comm (G (ff a x) (hh δ a) (ff b y) (hh δ b) (tt c) (hh δ c))] at this
    linarith
  refine ⟨⟨h1, h2, ?_⟩, hκ⟩
  have u1 := phi_upper hg hδ3 (d a c) f5 f3
  have u2 := phi_upper hg hδ3 (d b c) f4 f6
  rw [abs_sub_comm (tt a)] at u1
  have u3 := ff_abs a x
  have u4 := ff_abs b y
  have e : G (tt a) (hh δ a) (tt b) (hh δ b) (tt c) (hh δ c) =
      G (ff a x) (hh δ a) (ff b y) (hh δ b) (tt c) (hh δ c) +
      (phi (tt a) (hh δ a) (tt c) (hh δ c) - phi (ff a x) (hh δ a) (tt c) (hh δ c)) +
      (phi (ff b y) (hh δ b) (tt c) (hh δ c) - phi (tt b) (hh δ b) (tt c) (hh δ c)) := by
    unfold G; ring
  have h6 : 4 / (N : ℝ) = 4 * (1 / N) := by ring
  rw [e, h6]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le (G (ff a x) (hh δ a) (ff b y) (hh δ b) (tt c) (hh δ c))
    (phi (tt a) (hh δ a) (tt c) (hh δ c) - phi (ff a x) (hh δ a) (tt c) (hh δ c))
  linarith

/-- Three points near each other. -/
theorem near_case (hS : Small N δ γ θ κ) (a b c : Fin N × Fin N) (x y z : Fin Q)
    (h1 : |tt c - tt a| < γ) (h2 : |tt b - tt a| ≤ |tt c - tt a|)
    (h3 : |tt c - tt b| ≤ |tt c - tt a|) (h : ¬ Near δ γ a b c) :
    Good θ (ff a x) (hh δ a) (ff b y) (hh δ b) (ff c z) (hh δ c) := by
  obtain ⟨γ0, γ1, δ0, δ1, N1, θ0, θ1, θ2, κ1, κ2⟩ := hS
  have hN : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  have d := fun p q : Fin N × Fin N => hh_sub_le δ0.le p q
  have hA : 8 * (1 / (N : ℝ)) * |tt c - tt a| ^ 2 + 3 * (1 / N) * δ ≤
      |area (tt a) (hh δ a) (tt b) (hh δ b) (tt c) (hh δ c)| := by
    by_contra hA
    exact h ⟨h1, h2, h3, (not_le.1 hA).le⟩
  have hT : 1 / (N : ℝ) ≤ |tt c - tt a| := by
    by_cases h0 : c.1 = a.1
    · exfalso
      have e1 : tt c - tt a = 0 := by unfold tt; rw [h0]; ring
      rw [e1, abs_zero] at h2 h3
      have e2 := abs_nonpos_iff.1 h2
      have e3 : area (tt a) (hh δ a) (tt b) (hh δ b) (tt c) (hh δ c) = 0 := by
        unfold area; rw [e1, e2]; ring
      rw [e3, e1, abs_zero] at hA
      have : 0 < 3 * (1 / (N : ℝ)) * δ := by positivity
      linarith
    · rw [tt_diff]
      refine div_le_div_of_nonneg_right ?_ hN.le
      have : ((c.1 : ℕ) : ℤ) - ((a.1 : ℕ) : ℤ) ≠ 0 := fun e => h0 (Fin.ext (by omega))
      have := Int.one_le_abs this
      exact_mod_cast this
  exact near_good (by positivity) (by nlinarith) θ0 θ2 hT h2 le_rfl h3 (ff_sum _ _ _ _)
    (ff_sum _ _ _ _) (ff_sum _ _ _ _) (d _ _) (d _ _) (d _ _) (ff_diff _ _ _ _) (ff_diff _ _ _ _)
    (ff_diff _ _ _ _) hA

variable {V : Type u} [Fintype V] [DecidableEq V] {T : V → V → V → Prop} {D E : ℕ}

theorem fine [NeZero Q] (h : Triples T D E) (hS : Small N δ γ θ κ) (f : V → Fin N × Fin N) (t : ℕ)
    (p1 : ∀ a b c, T a b c → ¬ Near δ γ (f a) (f b) (f c))
    (p2 : ∀ a b c c', T a b c → T a b c' → Act δ γ (f a) (f b) (f c) →
      Act δ γ (f a) (f b) (f c') → c = c')
    (p4 : ∀ p q r x y z, T q p x → T q r y → T p r z → Act δ γ (f q) (f p) (f x) →
      Act δ γ (f q) (f r) (f y) → ¬ Act δ γ (f p) (f r) (f z))
    (p5 : ∀ v (S : Finset (V × V)), (∀ p ∈ S, T v p.1 p.2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) →
      (∀ p ∈ S, Act δ γ (f v) (f p.1) (f p.2)) → #S ≠ t)
    (hineq : 8 * t * (4 * κ * N + 1 / Q) ^ 2 * Real.exp (4 * t * (4 * κ * N + 1 / Q)) ≤ 1) :
    ∃ s : V → Fin Q, ∀ a b c, T a b c →
      Good θ (ff (f a) (s a)) (hh δ (f a)) (ff (f b) (s b)) (hh δ (f b))
        (ff (f c) (s c)) (hh δ (f c)) := by
  classical
  have hS' := hS
  obtain ⟨γ0, γ1, δ0, δ1, N1, θ0, θ1, θ2, κ1, κ2⟩ := hS'
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hκ0 : 0 ≤ κ := le_trans (by positivity) κ1
  let F : SimpleGraph V :=
    { Adj := fun a b => ∃ c, T a b c ∧ Act δ γ (f a) (f b) (f c)
      symm := ⟨fun a b ⟨c, h1, h2⟩ => ⟨c, h.swap h1, h2.symm⟩⟩
      loopless := ⟨fun a ⟨c, h1, _⟩ => h.ne h1 rfl⟩ }
  let conf : V → V → Fin Q → Fin Q → Prop := fun a b x y =>
    ∃ c, T a b c ∧ Act δ γ (f a) (f b) (f c) ∧
      |G (ff (f a) x) (hh δ (f a)) (ff (f b) y) (hh δ (f b)) (tt (f c)) (hh δ (f c))| < κ
  obtain ⟨s, hs⟩ := triangle_free_colouring (F := F) (conf := conf) (Δ := t)
    (β := 4 * κ * N + 1 / Q) (by
      rintro a b x y ⟨c, h1, h2, h3⟩
      refine ⟨c, h.swap h1, h2.symm, ?_⟩
      have e : ∀ ta ha tb hb tc hc : ℝ, G tb hb ta ha tc hc = -G ta ha tb hb tc hc := by
        intros; unfold G; ring
      rwa [e, abs_neg]) (by positivity) (by
      rintro u v w ⟨x, t1, k1⟩ ⟨y, t2, k2⟩ ⟨z, t3, k3⟩
      exact p4 v u w x y z t1 t2 t3 k1 k2 k3) (by
      intro v M hM
      by_contra hlt
      push Not at hlt
      obtain ⟨M', hM', hc⟩ := Finset.exists_subset_card_eq hlt.le
      have hM2 : ∀ u : M', ∃ c, T v u c ∧ Act δ γ (f v) (f u) (f c) := fun u => hM u (hM' u.2)
      choose c hc1 hc2 using hM2
      refine p5 v (univ.image fun u : M' => ((u : V), c u)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨u, -, rfl⟩ := mem_image.1 hp
        exact hc1 u
      · intro p hp q hq hne e
        obtain ⟨u, -, rfl⟩ := mem_image.1 hp
        obtain ⟨u', -, rfl⟩ := mem_image.1 hq
        exact hne (by rw [Subtype.ext e])
      · intro p hp
        obtain ⟨u, -, rfl⟩ := mem_image.1 hp
        exact hc2 u
      · rw [card_image_of_injective _ (fun u u' e => Subtype.ext (congrArg Prod.fst e)), card_univ,
          Fintype.card_coe, hc]) (by
      rintro u v ⟨c, t1, k1⟩ x
      have hN : (0 : ℝ) < N := by exact_mod_cast (f u).1.pos
      have hcf : ∑ y, cf conf u v x y = ((#{y | conf u v x y} : ℕ) : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold cf
        exact ite_iff Iff.rfl
      rw [hcf, Fintype.card_fin]
      have hN1 : 1 / (N : ℝ) ≤ γ / 64 := by rw [div_le_iff₀ hN]; linarith
      have := card_le_of_diff ({y | conf u v x y} : Finset (Fin Q)) (m := 4 * κ * N * Q)
        (by positivity) (by
        intro y hy y' hy'
        obtain ⟨c1, t2, k2, g2⟩ := (mem_filter.1 hy).2
        obtain ⟨c2, t3, k3, g3⟩ := (mem_filter.1 hy').2
        obtain rfl := p2 u v c c1 t1 t2 k1 k2
        obtain rfl := p2 u v c c2 t1 t3 k1 k3
        have l1 := phi_lower (δ := δ) (g := γ / 4) (by linarith) (by nlinarith)
          (hh_sub_le δ0.le (f v) (f c)) (ff_tt_far (f v) (f c) y k1.2.1 (by linarith))
          (ff_tt_far (f v) (f c) y' k1.2.1 (by linarith))
        have e1 : phi (ff (f v) y) (hh δ (f v)) (tt (f c)) (hh δ (f c)) -
            phi (ff (f v) y') (hh δ (f v)) (tt (f c)) (hh δ (f c)) =
            G (ff (f u) x) (hh δ (f u)) (ff (f v) y') (hh δ (f v)) (tt (f c)) (hh δ (f c)) -
            G (ff (f u) x) (hh δ (f u)) (ff (f v) y) (hh δ (f v)) (tt (f c)) (hh δ (f c)) := by
          unfold G; ring
        have l2 := abs_sub (G (ff (f u) x) (hh δ (f u)) (ff (f v) y') (hh δ (f v)) (tt (f c))
          (hh δ (f c))) (G (ff (f u) x) (hh δ (f u)) (ff (f v) y) (hh δ (f v)) (tt (f c)) (hh δ (f c)))
        rw [← e1] at l2
        have e2 : ff (f v) y - ff (f v) y' = (((y : ℕ) : ℝ) - ((y' : ℕ) : ℝ)) / (N * Q) := by
          unfold ff; ring
        rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * Q), div_le_iff₀ (by positivity)]
          at l1
        refine l1.trans ?_
        have l3 : 2 * |phi (ff (f v) y) (hh δ (f v)) (tt (f c)) (hh δ (f c)) -
            phi (ff (f v) y') (hh δ (f v)) (tt (f c)) (hh δ (f c))| ≤ 4 * κ := by linarith
        calc _ ≤ 4 * κ * (N * Q) := by gcongr
          _ = _ := by ring)
      refine this.trans (le_of_eq ?_)
      field_simp) hineq
  refine ⟨s, ?_⟩
  -- one far point
  have hfar : ∀ a b c, T a b c → γ / 2 ≤ |tt (f a) - tt (f c)| → γ / 2 ≤ |tt (f b) - tt (f c)| →
      Good θ (ff (f a) (s a)) (hh δ (f a)) (ff (f b) (s b)) (hh δ (f b))
        (ff (f c) (s c)) (hh δ (f c)) := by
    intro a b c t1 h1 h2
    refine far_case hS _ _ _ _ _ _ h1 h2 ?_
    rintro ⟨k1, k2⟩
    exact hs a b ⟨c, t1, k1⟩ ⟨c, t1, k1, k2⟩
  have hnear : ∀ a b c, T a b c → |tt (f c) - tt (f a)| < γ →
      |tt (f b) - tt (f a)| ≤ |tt (f c) - tt (f a)| →
      |tt (f c) - tt (f b)| ≤ |tt (f c) - tt (f a)| →
      Good θ (ff (f a) (s a)) (hh δ (f a)) (ff (f b) (s b)) (hh δ (f b))
        (ff (f c) (s c)) (hh δ (f c)) := fun a b c t1 h1 h2 h3 =>
    near_case hS _ _ _ _ _ _ h1 h2 h3 (p1 a b c t1)
  -- the two points at distance at least `γ`
  have hfar2 : ∀ a b c, T a b c → γ ≤ |tt (f a) - tt (f c)| →
      Good θ (ff (f a) (s a)) (hh δ (f a)) (ff (f b) (s b)) (hh δ (f b))
        (ff (f c) (s c)) (hh δ (f c)) := by
    intro a b c t1 h1
    by_cases h2 : γ / 2 ≤ |tt (f b) - tt (f c)|
    · exact hfar a b c t1 (by linarith) h2
    · have h3 := abs_add_le (tt (f a) - tt (f b)) (tt (f b) - tt (f c))
      have e : tt (f a) - tt (f b) + (tt (f b) - tt (f c)) = tt (f a) - tt (f c) := by ring
      rw [e] at h3
      push Not at h2
      have := hfar c b a (h.cba t1) (by rw [abs_sub_comm]; linarith)
        (by rw [abs_sub_comm]; linarith)
      exact this.swap.rot.swap
  intro a b c t1
  by_cases h1 : γ ≤ |tt (f a) - tt (f c)|
  · exact hfar2 a b c t1 h1
  by_cases h2 : γ ≤ |tt (f a) - tt (f b)|
  · exact (hfar2 a c b (h.rot t1) h2).rot
  by_cases h3 : γ ≤ |tt (f b) - tt (f c)|
  · exact (hfar2 b a c (h.swap t1) h3).swap
  push Not at h1 h2 h3
  rcases le_total |tt (f a) - tt (f b)| |tt (f a) - tt (f c)| with h4 | h4
  · rcases le_total |tt (f b) - tt (f c)| |tt (f a) - tt (f c)| with h5 | h5
    · refine hnear a b c t1 ?_ ?_ ?_ <;>
        simpa only [abs_sub_comm (tt (f c)), abs_sub_comm (tt (f b)) (tt (f a))] using ‹_›
    · refine (hnear b a c (h.swap t1) ?_ ?_ ?_).swap
      · rw [abs_sub_comm]; exact h3
      · rw [abs_sub_comm (tt (f c))]; exact h4.trans h5
      · rw [abs_sub_comm (tt (f c)), abs_sub_comm (tt (f c))]; exact h5
  · rcases le_total |tt (f b) - tt (f c)| |tt (f a) - tt (f b)| with h5 | h5
    · refine (hnear a c b (h.rot t1) ?_ ?_ ?_).rot
      · rw [abs_sub_comm]; exact h2
      · rw [abs_sub_comm (tt (f c)), abs_sub_comm (tt (f b))]; exact h4
      · rw [abs_sub_comm (tt (f b)) (tt (f a))]; exact h5
    · refine (hnear b a c (h.swap t1) ?_ ?_ ?_).swap
      · rw [abs_sub_comm]; exact h3
      · rw [abs_sub_comm (tt (f c))]; exact h5
      · rw [abs_sub_comm (tt (f c)), abs_sub_comm (tt (f c))]; exact h4.trans h5

end AngRes
