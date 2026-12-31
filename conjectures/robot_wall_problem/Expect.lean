import conjectures.robot_wall_problem.Level

/-! The expected number of rounds of a traverse, and the guarantee for the higher strips. -/

namespace RobotWall

open Finset

variable {S : Scene}

namespace Par

variable (P : Par)

/-- The potential at height `y`. -/
noncomputable def pot (lo y : ℝ) (p : W P.m) : ℝ := psi ((y - lo) / P.h) p

/-- The charge for a moving route. -/
noncomputable def c1 : ℝ := 8 * P.m * Lam P.m / P.h
/-- The charge for one window. -/
noncomputable def c2 : ℝ := 4 * (P.α + 1) / P.h

lemma c1_nonneg : 0 ≤ P.c1 := by
  have := P.h0
  have := Lam_nonneg P.m
  unfold c1; positivity

lemma c2_nonneg : 0 ≤ P.c2 := by
  have := P.h0
  have := P.α0
  unfold c2; positivity

/-- Rounds used so far plus potential; `R` is the number of rounds allowed. -/
noncomputable def val (R : ℕ) (lo : ℝ) (Q : ℝ → ℝ) (o : P.Res) (w : ℂ) : ℝ :=
  match o with
  | none => R
  | some q => (R : ℝ) - q.1 + 4 * P.pot lo (Q w.re) q.2

lemma pot_lip (lo y y' : ℝ) (p : W P.m) :
    4 * P.pot lo y' p ≤ 4 * P.pot lo y p + P.c1 * |y' - y| := by
  have hh := P.h0
  have h1 := psi_lip ((y' - lo) / P.h) ((y - lo) / P.h) p
  have h2 : (y' - lo) / P.h - (y - lo) / P.h = (y' - y) / P.h := by ring
  rw [h2, abs_div, abs_of_pos hh] at h1
  have h3 : P.c1 * |y' - y| = 4 * (2 * P.m * Lam P.m * (|y' - y| / P.h)) := by unfold c1; ring
  unfold pot
  rw [h3]; linarith

/-- The strip is covered by the cells. -/
def Fits (lo hi : ℝ) : Prop := hi - lo ≤ P.κ * P.H

lemma range_of_mem {lo hi y : ℝ} (hf : P.Fits lo hi) (hy : lo ≤ y ∧ y ≤ hi) :
    0 ≤ (y - lo) / P.h ∧ (y - lo) / P.h + 1 ≤ P.m := by
  have hh := P.h0
  have hH : P.H = 4 * P.h := by unfold h; ring
  refine ⟨div_nonneg (by linarith [hy.1]) hh.le, ?_⟩
  have : (y - lo) / P.h ≤ 4 * P.κ := by
    rw [div_le_iff₀ hh]
    unfold Fits at hf
    rw [hH] at hf
    linarith [hy.2]
  unfold m; push_cast; linarith

lemma body_ex {lo hi e : ℝ} {rest : ℕ → W P.m → ℂ → Prog P.Res} {z : ℂ} {R : ℕ} {C : ℝ}
    (hf : P.Fits lo hi)
    (hz : Ok S lo hi (max e z.re) z) (he : e ≤ z.re + 2 ^ P.K) {Q g : ℝ → ℝ}
    (hQ : Comp S P.u lo hi z.re (max e z.re) Q g) (hC : P.c1 ≤ C)
    (hrest : ∀ r p w, r ≤ R → Ok S lo hi e w → z.re ≤ w.re →
      ex S (rest r p w) w (P.val R lo Q) ≤
        (R : ℝ) - r + 4 * P.pot lo (Q w.re) p + C * (g e - g w.re) + 4)
    (r : ℕ) (hr : r ≤ R) (p : W P.m) :
    ex S (P.body lo hi e rest r p z) z (P.val R lo Q) ≤
      (R : ℝ) - r + 4 * P.pot lo (Q z.re) p + (C + P.c2) * (g (max e z.re) - g z.re) + 2 := by
  have h1' := P.c1_nonneg
  have h2' := P.c2_nonneg
  unfold body
  split_ifs with h1
  · rw [max_eq_right h1]; simp only [ex, val]; linarith
  push Not at h1
  have hmax : max e z.re = e := max_eq_left h1.le
  rw [hmax] at hz hQ ⊢
  have hg : 0 ≤ g e - g z.re := by linarith [hQ.mono le_rfl hz.re le_rfl]
  have hmem := P.range_of_mem hf (hQ.mem z.re le_rfl hz.re)
  have hpot0 : ∀ y (p : W P.m), 0 ≤ P.pot lo y p := fun y p => psi_nonneg _ _
  cases r with
  | zero =>
    have : 0 ≤ (C + P.c2) * (g e - g z.re) := mul_nonneg (by linarith) hg
    simp only [ex, val]
    have := hpot0 (Q z.re) p
    push_cast; linarith
  | succ r =>
    set X : Fin P.m → ℝ := fun i => ex S (P.cell lo hi e i z) z bad with hX
    set base : ℝ := (R : ℝ) - r + 4 * P.pot lo (Q z.re) p + C * (g e - g z.re) with hbase
    have hrR : r ≤ R := by omega
    have hcell : ∀ i : Fin P.m, ex S ((P.cell lo hi e i z).bind z fun b w =>
        if b then .ret (some (r, p)) else rest r (upd p i) w) z (P.val R lo Q) ≤
        base + 4 * (P.pot lo (Q z.re) (upd p i) - P.pot lo (Q z.re) p + 1) * X i := by
      intro i
      rw [ex_bind]
      refine ex_le_linear (P.cell_sure hz he i) ?_
      rintro b w c ⟨a1, a2, a3, a4, a5, a6, a7⟩
      have v1 := hQ.var z.re w.re le_rfl a2 a3
      have g1 := hQ.mono a2 a3 le_rfl
      cases b with
      | true =>
        have l := P.pot_lip lo (Q z.re) (Q w.re) p
        have : P.c1 * |Q w.re - Q z.re| ≤ C * (g e - g z.re) := by
          apply mul_le_mul hC _ (abs_nonneg _) (by linarith)
          linarith
        simp only [ex, val, bad, ite_true]
        linarith
      | false =>
        have l := P.pot_lip lo (Q z.re) (Q w.re) (upd p i)
        have : P.c1 * |Q w.re - Q z.re| ≤ C * (g w.re - g z.re) :=
          mul_le_mul hC v1 (abs_nonneg _) (by linarith)
        have := hrest r (upd p i) w hrR ⟨a1, a4, a5, a3⟩ a2
        simp only [bad]
        simp only [Bool.false_eq_true, ite_false]
        linarith
    have hsum : ex S (.flip p fun i => (P.cell lo hi e i z).bind z fun b w =>
        if b then .ret (some (r, p)) else rest r (upd p i) w) z (P.val R lo Q) ≤
        base + 4 * ∑ i, p.val i * X i * (P.pot lo (Q z.re) (upd p i) - P.pot lo (Q z.re) p + 1) := by
      simp only [ex]
      calc _ ≤ ∑ i, p.val i * (base +
            4 * (P.pot lo (Q z.re) (upd p i) - P.pot lo (Q z.re) p + 1) * X i) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcell i) (p.nonneg i)
        _ = (∑ i, p.val i) * base +
            4 * ∑ i, p.val i * X i * (P.pot lo (Q z.re) (upd p i) - P.pot lo (Q z.re) p + 1) := by
            rw [sum_mul, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [p.sum, one_mul]
    have hd := drift_psi p X (fun i => ex_bad_nonneg _ _) (fun i => ex_bad_le _ _) hmem.1 hmem.2
      (a := (P.α + 1) * (g e - g z.re) / P.h + 1 / 16) (fun i hi' => P.cell_prob hz he hQ i hi')
    have e2 : 4 * ((P.α + 1) * (g e - g z.re) / P.h) = P.c2 * (g e - g z.re) := by unfold c2; ring
    refine hsum.trans ?_
    unfold pot at *
    push_cast
    linarith

lemma trav_ex {lo hi : ℝ} (hf : P.Fits lo hi) {R : ℕ} {Q g : ℝ → ℝ} (k : ℕ) (hk : k ≤ P.K)
    (e : ℝ) (r : ℕ) (hr : r ≤ R) (p : W P.m) (z : ℂ)
    (hz : Ok S lo hi (max e z.re) z) (he : e ≤ z.re + 2 ^ k)
    (hQ : Comp S P.u lo hi z.re (max e z.re) Q g) :
    ex S (P.trav lo hi k e r p z) z (P.val R lo Q) ≤
      (R : ℝ) - r + 4 * P.pot lo (Q z.re) p +
        (P.c1 + (k + 1) * P.c2) * (g (max e z.re) - g z.re) + 2 := by
  have hpow : ∀ j, j ≤ P.K → (2 : ℝ) ^ j ≤ 2 ^ P.K := fun j hj =>
    pow_le_pow_right₀ (by norm_num) hj
  have h1' := P.c1_nonneg
  have h2' := P.c2_nonneg
  have hpot0 : ∀ y (p : W P.m), 0 ≤ P.pot lo y p := fun y p => psi_nonneg _ _
  induction k generalizing e r p z with
  | zero =>
    refine (P.body_ex hf hz (he.trans (by linarith [hpow 0 hk])) hQ le_rfl ?_ r hr p).trans
      (le_of_eq (by push_cast; ring))
    intro r p w hr hw hzw
    have hmax : max e z.re = e := max_eq_left (hzw.trans hw.re)
    rw [hmax] at hQ
    have hQ' := hQ.sub hzw le_rfl
    unfold rest0
    rw [ex_bind]
    have hs := sure_and (crawl_sure hw) (crawl_true hw (by
      simp only [pow_zero] at he; linarith) hQ'.mem hQ'.avoid)
    refine (ex_mono (g := fun _ _ => (R : ℝ) - r + 4 * P.pot lo (Q w.re) p +
      P.c1 * (g e - g w.re) + 4) hs ?_).trans (le_of_eq (ex_const _ _ _))
    rintro b v c ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hb⟩
    subst hb
    have l := P.pot_lip lo (Q w.re) (Q v.re) p
    have v1 := hQ'.var w.re v.re le_rfl a2 a3
    have v2 := hQ'.mono a2 a3 le_rfl
    have : P.c1 * |Q v.re - Q w.re| ≤ P.c1 * (g e - g w.re) :=
      mul_le_mul_of_nonneg_left (by linarith) h1'
    simp only [ex, val, ite_true]
    linarith
  | succ k ih =>
    refine (P.body_ex (C := P.c1 + (k + 1) * P.c2) hf hz
      (he.trans (by linarith [hpow (k + 1) hk])) hQ (by
        have : 0 ≤ ((k : ℝ) + 1) * P.c2 := by positivity
        linarith) ?_ r hr p).trans (le_of_eq (by push_cast; ring))
    intro r p w hr hw hzw
    have hmax : max e z.re = e := max_eq_left (hzw.trans hw.re)
    rw [hmax] at hQ
    have hQ' := hQ.sub hzw le_rfl
    have hCk : 0 ≤ P.c1 + ((k : ℝ) + 1) * P.c2 := by positivity
    unfold rest1
    rw [ex_bind]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hs : (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hmid : max (e - 2 ^ k) w.re ≤ e := max_le (by linarith) hw.re
    have okw : Ok S lo hi (max (e - 2 ^ k) w.re) w := ⟨hw.free, hw.lo, hw.hi, le_max_right _ _⟩
    have hsure := P.trav_sure k (by omega) (e - 2 ^ k) r p w okw (by linarith)
    have hex := ih (by omega) (e - 2 ^ k) r hr p w okw (by linarith) (hQ'.sub le_rfl hmid)
    set M := max (e - 2 ^ k) w.re with hM
    have gM : g M ≤ g e := hQ'.mono (le_max_right _ _) hmid le_rfl
    set K0 : ℝ := (P.c1 + (k + 1) * P.c2) * (g e - g M) + 2 with hK0
    have hK0' : 0 ≤ K0 := by
      have := mul_nonneg hCk (sub_nonneg.2 gM)
      linarith
    have step : ex S (P.trav lo hi k (e - 2 ^ k) r p w) w (fun o v =>
        ex S (match o with
          | none => (.ret none : Prog P.Res)
          | some q => P.trav lo hi k e q.1 q.2 v) v (P.val R lo Q)) ≤
        ex S (P.trav lo hi k (e - 2 ^ k) r p w) w (fun o v => P.val R lo Q o v + K0) := by
      refine ex_mono hsure ?_
      rintro o v c ⟨a1, a2, a3⟩
      cases o with
      | none => simp only [ex, val]; linarith
      | some q =>
        obtain ⟨b1, b2, b3⟩ := a3
        have hv : v.re = M := le_antisymm a1.re (max_le b1 a2)
        have hve : max e v.re = e := max_eq_left (by rw [hv]; exact hmid)
        have := ih (by omega) e q.1 (b2.trans hr) q.2 v
          ⟨a1.free, a1.lo, a1.hi, le_max_right _ _⟩ (by linarith)
          (by rw [hve]; exact hQ'.sub a2 le_rfl)
        rw [hve, hv] at this
        simp only [val]
        rw [hv]
        linarith
    refine step.trans ?_
    rw [ex_add _ _ (P.val R lo Q) (fun _ _ => K0), ex_const]
    have : (P.c1 + (k + 1) * P.c2) * (g M - g w.re) + (P.c1 + (k + 1) * P.c2) * (g e - g M) =
      (P.c1 + (k + 1) * P.c2) * (g e - g w.re) := by ring
    linarith

/-- The number of rounds. -/
noncomputable def R0 : ℕ := ⌈16 * (4 * Lam P.m + 2)⌉₊

lemma R0_ge : 16 * (4 * Lam P.m + 2) ≤ P.R0 := Nat.le_ceil _

lemma m_pos : 0 < P.m := by unfold m; omega

/-- The family for the higher strips. -/
noncomputable def up : Fam := fun lo hi e z =>
  (P.trav lo hi P.K e P.R0 (unif P.m P.m_pos) z).bind z fun o _ => .ret o.isSome

lemma kappa_le : (P.κ : ℝ) ≤ Lam P.m := by
  have hm : (P.m : ℝ) = 4 * P.κ + 1 := by unfold m; push_cast; ring
  have hκ : (0 : ℝ) ≤ P.κ := P.κ.cast_nonneg
  have h1 : 1 ≤ Real.log (128 * (P.m : ℝ) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by rw [hm]; positivity)]
    have := Real.exp_one_lt_d9
    rw [hm]; nlinarith
  unfold Lam
  calc (P.κ : ℝ) ≤ 4 * P.m * 1 := by rw [hm]; linarith
    _ ≤ 4 * P.m * Real.log (128 * (P.m : ℝ) ^ 2) := by gcongr

theorem up_good : Good P.up (2 ^ P.K) P.u (P.κ * P.H) (P.R0 * (3 * (P.κ * P.H) + P.B))
    (P.κ * P.m + (P.α + 1) * (P.K + 1)) := by
  have hB := P.B0
  have hH := P.H0
  have hκ : (1 : ℝ) ≤ P.κ := by exact_mod_cast P.κ1
  constructor
  · intro S lo hi e z hz hlen he
    have hmax : max e z.re = e := max_eq_left hz.re
    unfold up
    rw [sure_bind]
    refine sure_mono (P.trav_sure P.K le_rfl e P.R0 _ z (by rw [hmax]; exact hz) he) ?_
    rintro o w c ⟨a1, a2, a3⟩
    rw [hmax] at a1
    have hc0 : P.c0 lo hi ≤ 3 * (P.κ * P.H) + P.B := by unfold c0; linarith
    have hc0' : 0 ≤ P.c0 lo hi := by unfold c0; linarith [hz.lo.trans hz.hi]
    have h1 : (P.R0 : ℝ) * P.c0 lo hi ≤ P.R0 * (3 * (P.κ * P.H) + P.B) := by gcongr
    refine ⟨a1.free, a2, a1.re, a1.lo, a1.hi, ?_, ?_⟩
    · cases o with
      | none => simp
      | some q => exact fun _ => le_antisymm a1.re a3.1
    · cases o with
      | none => simp only [] at a3; linarith
      | some q =>
        have h2 : 0 ≤ (q.1 : ℝ) * P.c0 lo hi := by positivity
        have := a3.2.2
        linarith
  · intro S lo hi e z hz hlen he Q g hQ
    have hmax : max e z.re = e := max_eq_left hz.re
    have hh := P.h0
    have hα := P.α0
    have hL := Lam_nonneg P.m
    have hR := P.R0_ge
    have hκL := P.kappa_le
    have hg : 0 ≤ g e - g z.re := by linarith [hQ.mono le_rfl hz.re le_rfl]
    have hf : P.Fits lo hi := hlen
    have hRpos : (0 : ℝ) < P.R0 := by linarith
    have hmem := P.range_of_mem hf (hQ.mem z.re le_rfl hz.re)
    have h1 := P.trav_ex (R := P.R0) hf P.K le_rfl e P.R0 le_rfl (unif P.m P.m_pos) z
      (by rw [hmax]; exact hz) he (by rw [hmax]; exact hQ)
    rw [hmax] at h1
    have h2 : (P.R0 : ℝ) * ex S (P.up lo hi e z) z bad ≤
        ex S (P.trav lo hi P.K e P.R0 (unif P.m P.m_pos) z) z (P.val P.R0 lo Q) := by
      unfold up
      rw [ex_bind, ← ex_mul]
      refine ex_mono (P.trav_sure P.K le_rfl e P.R0 _ z (by rw [hmax]; exact hz) he) ?_
      rintro o w c ⟨a1, a2, a3⟩
      cases o with
      | none => simp [ex, bad, val]
      | some q =>
        have h3 : (q.1 : ℝ) ≤ P.R0 := by exact_mod_cast a3.2.1
        have h4 : 0 ≤ P.pot lo (Q w.re) q.2 := psi_nonneg _ _
        simp only [ex, bad, val, Option.isSome_some, ite_true]
        linarith
    have h3 : P.pot lo (Q z.re) (unif P.m P.m_pos) ≤ Lam P.m := psi_le hmem.1 hmem.2 _
    have h4 : (P.R0 : ℝ) * ex S (P.up lo hi e z) z bad ≤
        4 * Lam P.m + 2 + (P.c1 + (P.K + 1) * P.c2) * (g e - g z.re) := by linarith
    have h5 : P.c1 + (P.K + 1) * P.c2 ≤
        P.R0 * ((P.κ * P.m + (P.α + 1) * (P.K + 1)) / (P.κ * P.H)) := by
      have hm0 : (0 : ℝ) ≤ P.m := P.m.cast_nonneg
      have hK0 : (0 : ℝ) ≤ P.K := P.K.cast_nonneg
      have e1 : P.c1 + (P.K + 1) * P.c2 =
          (P.κ * (32 * P.m * Lam P.m + 16 * (P.α + 1) * (P.K + 1))) / (P.κ * P.H) := by
        unfold c1 c2 h; field_simp; ring
      rw [e1, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have a1 : (P.κ : ℝ) * (16 * (P.α + 1) * (P.K + 1)) ≤
          Lam P.m * (16 * (P.α + 1) * (P.K + 1)) := by gcongr
      have a2 : 16 * (4 * Lam P.m + 2) * (P.κ * P.m + (P.α + 1) * (P.K + 1)) ≤
          P.R0 * (P.κ * P.m + (P.α + 1) * (P.K + 1)) := by gcongr
      have a3 : 0 ≤ (P.κ : ℝ) * P.m := by positivity
      have a4 : 0 ≤ (P.α + 1) * ((P.K : ℝ) + 1) := by positivity
      nlinarith [mul_nonneg hL a3, mul_nonneg hL a4]
    have h6 : (P.R0 : ℝ) * ex S (P.up lo hi e z) z bad ≤ P.R0 *
        ((P.κ * P.m + (P.α + 1) * (P.K + 1)) * (g e - g z.re) / (P.κ * P.H) + 1 / 16) := by
      have a1 := mul_le_mul_of_nonneg_right h5 hg
      have a2 : (P.R0 : ℝ) * ((P.κ * P.m + (P.α + 1) * (P.K + 1)) / (P.κ * P.H)) * (g e - g z.re) =
        P.R0 * ((P.κ * P.m + (P.α + 1) * (P.K + 1)) * (g e - g z.re) / (P.κ * P.H)) := by ring
      linarith
    exact le_of_mul_le_mul_left h6 hRpos

end Par

/-- Strips of height at most `u`: give up at once if the window is long. -/
noncomputable def baseFam : Fam := fun lo hi e z =>
  open Classical in if e ≤ z.re + 1 then crawl lo hi e z else .ret false

theorem base_good {u N : ℝ} (hu : 0 < u) : Good baseFam N u u (2 * u) 1 := by
  constructor
  · intro S lo hi e z hz hlen he
    unfold baseFam
    split_ifs
    · refine sure_mono (crawl_sure hz) ?_
      rintro b w c ⟨a1, a2, a3, a4, a5, a6, a7⟩
      exact ⟨a1, a2, a3, a4, a5, a6, by linarith⟩
    · exact ⟨hz.free, le_rfl, hz.re, hz.lo, hz.hi, by simp, by linarith⟩
  · intro S lo hi e z hz hlen he Q g hQ
    have h1 := hQ.len z.re e le_rfl hz.re le_rfl
    unfold baseFam
    split_ifs with hc
    · have : ex S (crawl lo hi e z) z bad ≤ 0 := by
        refine (ex_mono (g := fun _ _ => 0) (crawl_true hz hc hQ.mem hQ.avoid) ?_).trans
          (le_of_eq (ex_const _ _ _))
        rintro b w c rfl; simp [bad]
      have h2 : 0 ≤ u * (e - z.re) := mul_nonneg hu.le (sub_nonneg.2 hz.re)
      have : 0 ≤ 1 * (g e - g z.re) / u := by
        apply div_nonneg _ hu.le; linarith
      linarith
    · push Not at hc
      have : 1 ≤ 1 * (g e - g z.re) / u := by
        rw [one_le_div hu]; nlinarith
      have e1 : ex S (Prog.ret false) z bad = 1 := by simp [ex, bad]
      rw [e1]; linarith

end RobotWall
