import conjectures.robot_wall_lower_bound.Robot

/-! The induction step: from copies of level `l` to copies of level `l + 1`. -/

namespace WallLower

open Finset

def b2r (b : Bool) : ℝ := if b = true then 1 else 0

lemma b2r_nonneg (b : Bool) : 0 ≤ b2r b := by unfold b2r; split_ifs <;> norm_num
lemma b2r_le (b : Bool) : b2r b ≤ 1 := by unfold b2r; split_ifs <;> norm_num

/-- number of small copies that a robot opens, second openings included -/
noncomputable def cntOn {T : ℕ} (β : Fin T → Bool → Bool) (sd op : Fin T → Bool) : ℝ :=
  ∑ t, (b2r (β t (sd t)) + if op t = true then b2r (β t (!sd t)) else 0)

/-- what the randomness of one level must give -/
def TopIneq {T : ℕ} (Λ : TopLaw T) (R R' D M : ℝ) : Prop :=
  ∀ ι : Equiv.Perm (Fin T), (ι = Equiv.refl _ ∨ ι = Fin.revPerm) → ∀ r : Rob T Bool,
    R' + D / 2 ≤ ∑ θ, Λ.w θ * (R * cntOn (fun t => Λ.on θ (ι t))
        (r.sd fun t => Λ.on θ (ι t)) (r.op fun t => Λ.on θ (ι t))
      + (D / 2 - 2 * M) * chg (r.sd fun t => Λ.on θ (ι t)))

section Step

variable {T : ℕ} [NeZero T] {Λ : TopLaw T} {n l : ℕ} {c : Str × ℤ}
  {h : Cnt Λ (l + 1) → ℤ → Str → Bool} {P : Cnt Λ (l + 1) → ℕ → ℤ × Str} {R₀ : ℝ} {D : ℕ → ℝ}

open Classical in
/-- cost of one small copy that is there, if it is opened -/
noncomputable def GB (n : ℕ) (R₀ : ℝ) (D : ℕ → ℝ) (M : ℝ) (u : Fin T × Bool → Cnt Λ l)
    (p : ℕ → ℤ × Str) (c : Str × ℤ) (B : Fin T × Bool) : ℝ :=
  if ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i then
    J Λ n R₀ D l (u B) p (sbc c B.1 B.2) +
      if crs (qq T l) n (pl l p) (sbc c B.1 B.2) then 0 else M
  else 0

open Classical in
noncomputable def IB (T : ℕ) (l n : ℕ) (p : ℕ → ℤ × Str) (c : Str × ℤ) (B : Fin T × Bool) : ℝ :=
  if ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i then 1 else 0

open Classical in
/-- the same, where coming in from the side counts too -/
noncomputable def IE (T : ℕ) (l n : ℕ) (p : ℕ → ℤ × Str) (c : Str × ℤ) (B : Fin T × Bool) : ℝ :=
  if ∃ i ≤ n, ent (qq T l) (pl l p) c B.1 B.2 i then 1 else 0

open Classical in
lemma sum_IE_le {p : ℕ → ℤ × Str} (gu : Good (qq T (l + 1)) (pl (l + 1) p)) (β : Fin T → Bool → Bool) :
    (∑ B : Fin T × Bool, if β B.1 B.2 = true then IE T l n p c B else 0)
      ≤ (∑ B : Fin T × Bool, if β B.1 B.2 = true then IB T l n p c B else 0)
        + sch (qq T l) n (pl l p) c T := by
  have h1 := card_sp_le (n := n) (c := c) (T := T) (q := qq T l) (p := pl l p) gu (qq_pos l)
  have h2 : (#{B : Fin T × Bool | (∃ i ≤ n, ent (qq T l) (pl l p) c B.1 B.2 i) ∧
      ¬ ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i} : ℝ) ≤ sch (qq T l) n (pl l p) c T := by
    exact_mod_cast h1
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [← mul_one (Nat.cast _), ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  unfold IE IB
  by_cases a1 : β B.1 B.2 = true <;>
    by_cases a2 : ∃ i ≤ n, ent (qq T l) (pl l p) c B.1 B.2 i <;>
    by_cases a3 : ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i <;>
    simp only [a1, a2, a3, if_true, if_false, true_and, false_and, and_true, and_false,
      not_true, not_false_iff, add_zero, zero_add, le_refl, zero_le_one, reduceCtorEq,
      le_add_iff_nonneg_right]

open Classical in
/-- average over the content of one small copy -/
lemma Hyp.sub_avg (H : Hyp h P c) {R M : ℝ} (hc : Clm Λ n R₀ D l R M) (θ : Λ.Θ) (B : Fin T × Bool)
    (hB : Λ.on θ B.1 B.2 = true) :
    R * ∑ u, wt (fun _ : Fin T × Bool => wgt Λ l) u * IB T l n (P (mkC θ u)) c B
      ≤ ∑ u, wt (fun _ : Fin T × Bool => wgt Λ l) u * GB n R₀ D M u (P (mkC θ u)) c B := by
  have key : ∀ F : (Fin T × Bool → Cnt Λ l) → ℝ,
      ∑ u, wt (fun _ : Fin T × Bool => wgt Λ l) u * F u
        = ∑ u, wt (fun _ : Fin T × Bool => wgt Λ l) u *
          ∑ v, wgt Λ l v * F (Function.update u B v) := by
    intro F
    have := resample (P := fun _ : Fin T × Bool => wgt Λ l) (fun _ => wgt_sum Λ l) B
      (fun u v => F (Function.update u B v)) (fun u v v' => by rw [Function.update_idem])
    simpa only [Function.update_eq_self] using this
  rw [key, key (fun u => GB n R₀ D M u (P (mkC θ u)) c B), mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg (fun _ v => wgt_nonneg Λ l v) _)
  by_cases ho : ∃ v, ∃ i ≤ n, opd (qq T l) (pl l (P (mkC θ (Function.update u B v)))) c B.1 B.2 i
  · obtain ⟨v₀, h0⟩ := ho
    have h1 : ∀ v, ∃ i ≤ n, opd (qq T l) (pl l (P (mkC θ (Function.update u B v)))) c B.1 B.2 i :=
      fun v => H.opd_upd θ u B v₀ v h0
    have h2 := hc (sbc c B.1 B.2) (fun v => h (mkC θ (Function.update u B v)))
      (fun v => P (mkC θ (Function.update u B v))) (fun v => H.good _)
      (fun v v' i hi => H.na _ _ i hi) (fun v z a hz => H.h_sub θ u B v hB z a hz)
      (fun v v' z a hz => H.h_upd θ u B v v' z a hz)
      (fun v => by obtain ⟨i, hi, h3⟩ := h1 v; exact ⟨i, hi, h3.1⟩)
    have h3 : ∑ v, wgt Λ l v * IB T l n (P (mkC θ (Function.update u B v))) c B = 1 := by
      rw [← wgt_sum Λ l]
      exact sum_congr rfl fun v _ => by unfold IB; rw [if_pos (h1 v), mul_one]
    rw [h3, mul_one]
    refine h2.trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    unfold GB
    rw [if_pos (h1 v), Function.update_self]
  · push_neg at ho
    have h1 : ∀ v, ¬ ∃ i ≤ n, opd (qq T l) (pl l (P (mkC θ (Function.update u B v)))) c B.1 B.2 i := by
      rintro v ⟨i, hi, h2⟩; exact ho v i hi h2
    refine le_of_eq ?_
    rw [sum_eq_zero fun v _ => by unfold IB; rw [if_neg (h1 v), mul_zero],
      sum_eq_zero fun v _ => by unfold GB; rw [if_neg (h1 v), mul_zero], mul_zero]

open Classical in
/-- along one path: opened copies, or the big copy is abandoned -/
lemma path_count {p : ℕ → ℤ × Str} (gu : Good (qq T (l + 1)) (pl (l + 1) p))
    (hself : ∀ (t : Fin T) σ i, ent (qq T l) (pl l p) c t σ i → ∃ i' ≤ i, ∃ σ, opd (qq T l) (pl l p) c t σ i')
    (β : Fin T → Bool → Bool) :
    cntOn β (sdf (qq T l) n (pl l p) c) (opf (qq T l) n (pl l p) c)
      ≤ (∑ B : Fin T × Bool, if β B.1 B.2 = true then IE T l n p c B else 0)
        + T * (if crs (qq T (l + 1)) n (pl (l + 1) p) c then 0 else 1) := by
  have e : (T : ℝ) * (if crs (qq T (l + 1)) n (pl (l + 1) p) c then 0 else 1)
      = ∑ _t : Fin T, (if crs (qq T (l + 1)) n (pl (l + 1) p) c then (0 : ℝ) else 1) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e, Fintype.sum_prod_type, ← sum_add_distrib]
  unfold cntOn
  refine sum_le_sum fun t _ => ?_
  set s := sdf (qq T l) n (pl l p) c t with hs
  have h2 : ∀ f : Bool → ℝ, ∑ σ, f σ = f s + f (!s) := by
    intro f; rw [Fintype.sum_bool]; cases s <;> simp [add_comm]
  rw [h2]
  dsimp only
  have hnn : ∀ σ, 0 ≤ (if β t σ = true then IE T l n p c (t, σ) else 0) := by
    intro σ; unfold IE; split_ifs <;> norm_num
  have hop : opf (qq T l) n (pl l p) c t = true → ∀ σ,
      b2r (β t σ) = if β t σ = true then IE T l n p c (t, σ) else 0 := by
    intro h3 σ
    have h4 := of_decide_eq_true h3 σ
    unfold IE b2r
    rw [if_pos h4]
  by_cases h3 : ∃ i ≤ n, ∃ σ, opd (qq T l) (pl l p) c t σ i
  · obtain ⟨i, hi, h4⟩ := h3
    obtain ⟨j, hj, h5⟩ := exists_fst hi h4
    obtain ⟨σ, h6⟩ := h5.2.1
    have h7 : s = σ := by rw [hs, sdf_of_fst h5, opd_side h6]
    have h8 : b2r (β t s) = if β t s = true then IE T l n p c (t, s) else 0 := by
      unfold IE b2r
      rw [if_pos (⟨j, h5.1, h7 ▸ h6.ent (qq_pos l)⟩ : ∃ i ≤ n, ent (qq T l) (pl l p) c t s i)]
    rw [h8]
    have h9 : (if opf (qq T l) n (pl l p) c t = true then b2r (β t (!s)) else 0)
        ≤ if β t (!s) = true then IE T l n p c (t, !s) else 0 := by
      split_ifs with h10 h11 h11
      · have := hop h10 (!s); rw [if_pos h11] at this; exact this.le
      · have := hop h10 (!s); rw [if_neg h11] at this; exact this.le
      · have := hnn (!s); rwa [if_pos h11] at this
      · exact le_rfl
    have h10 : (0 : ℝ) ≤ if crs (qq T (l + 1)) n (pl (l + 1) p) c then 0 else 1 := by
      split_ifs <;> norm_num
    linarith
  · have h4 : ¬ crs (qq T (l + 1)) n (pl (l + 1) p) c := fun h5 =>
      h3 (opd_of_crs gu (qq_pos l) h5 t)
    have h5 : ¬ opf (qq T l) n (pl l p) c t = true := by
      intro h6
      obtain ⟨i, hi, h7⟩ := of_decide_eq_true h6 true
      obtain ⟨i', hi', h8⟩ := hself t true i h7
      exact h3 ⟨i', hi'.trans hi, h8⟩
    rw [if_neg h4, if_neg h5]
    have := hnn s
    have := hnn (!s)
    have := b2r_le (β t s)
    linarith

open Classical in
/-- along one path: the charged cost, with the loss for abandoned small copies -/
lemma path_cost {p : ℕ → ℤ × Str} (gu : Good (qq T (l + 1)) (pl (l + 1) p)) (g : Good (qq T l) (pl l p)) {M : ℝ} (hM : 0 ≤ M) (θ : Λ.Θ)
    (u : Fin T × Bool → Cnt Λ l) :
    (∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true then GB n R₀ D M u p c B else 0)
      + (D l / 2 - 2 * M) * sch (qq T l) n (pl l p) c T - 2 * M
      ≤ J Λ n R₀ D (l + 1) (mkC θ u) p c := by
  rw [J_mk]
  have h1 := card_ab_le (n := n) (c := c) (T := T) gu g
  have h2 : (∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true then GB n R₀ D M u p c B else 0)
      ≤ (∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true ∧
          ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i
          then J Λ n R₀ D l (u B) p (sbc c B.1 B.2) else 0)
        + ∑ B : Fin T × Bool, if (∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i) ∧
          ¬ crs (qq T l) n (pl l p) (sbc c B.1 B.2) then M else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    unfold GB
    by_cases a1 : Λ.on θ B.1 B.2 = true <;>
      by_cases a2 : ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i <;>
      by_cases a3 : crs (qq T l) n (pl l p) (sbc c B.1 B.2) <;>
      simp only [a1, a2, a3, if_true, if_false, true_and, false_and, and_true, and_false,
        not_true, not_false_iff, add_zero, zero_add, le_refl, hM, reduceCtorEq]
  have h3 : (∑ B : Fin T × Bool, if (∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i) ∧
      ¬ crs (qq T l) n (pl l p) (sbc c B.1 B.2) then M else 0)
      ≤ 2 * (sch (qq T l) n (pl l p) c T + 1) * M := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    exact_mod_cast h1
  linarith

open Classical in
/-- **The induction step.** -/
theorem clm_succ {R R' M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hD : 2 * M + R ≤ D l / 2)
    (hT : TopIneq Λ R R' (D l) (M + R / 2)) (hc : Clm Λ n R₀ D l R M) :
    Clm Λ n R₀ D (l + 1) R' (T * R) := by
  intro c h P hg hna hin hout hop
  have H : Hyp h P c := ⟨hg, hna, hin, hout⟩
  let W : (Fin T × Bool → Cnt Λ l) → ℝ := wt (fun _ : Fin T × Bool => wgt Λ l)
  have hW : ∀ u, 0 ≤ W u := fun u => wt_nonneg (fun _ v => wgt_nonneg Λ l v) _
  have hW1 : ∑ u, W u = 1 := sum_wt (fun _ => wgt_sum Λ l)
  let nc : Λ.Θ → (Fin T × Bool → Cnt Λ l) → ℝ := fun θ u =>
    if crs (qq T (l + 1)) n (pl (l + 1) (P (mkC θ u))) c then 0 else 1
  let s : Λ.Θ → (Fin T × Bool → Cnt Λ l) → ℝ := fun θ u => sch (qq T l) n (pl l (P (mkC θ u))) c T
  let Y : Λ.Θ → (Fin T × Bool → Cnt Λ l) → ℝ := fun θ u =>
    R * cntOn (Λ.on θ) (sdf (qq T l) n (pl l (P (mkC θ u))) c) (opf (qq T l) n (pl l (P (mkC θ u))) c)
      + (D l / 2 - 2 * M - R) * s θ u - 2 * M
  -- the order of the slots
  have hord : ∀ u, ∃ ι : Equiv.Perm (Fin T), (ι = Equiv.refl _ ∨ ι = Fin.revPerm) ∧
      ∀ θ, InOrder (qq T l) (pl l (P (mkC θ u))) c ι := by
    intro u
    have θ₀ : Λ.Θ := thb Λ fun _ _ => true
    exact H.exists_order u θ₀ (by
      obtain ⟨i, _, h3⟩ := hop (mkC θ₀ u); exact ⟨i, h3⟩)
  -- average over the contents
  have h1 : ∀ θ, ∑ u, W u * Y θ u ≤ ∑ u, W u * (J Λ n R₀ D (l + 1) (mkC θ u) (P (mkC θ u)) c
      + if crs (qq T (l + 1)) n (pl (l + 1) (P (mkC θ u))) c then 0 else T * R) := by
    intro θ
    have e1 : ∀ u, W u * Y θ u ≤ W u * ((∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true then
        R * IB T l n (P (mkC θ u)) c B else 0)
        + (T * R * nc θ u + (D l / 2 - 2 * M) * s θ u - 2 * M)) := by
      intro u
      refine mul_le_mul_of_nonneg_left ?_ (hW u)
      have h0 := mul_le_mul_of_nonneg_left (path_count (n := n) (c := c) (H.good (mkC θ u) (l + 1))
        (fun t σ i hi => by
          obtain ⟨ι, _, hι⟩ := hord u
          obtain ⟨t, rfl⟩ := ι.surjective t
          exact hι θ t t le_rfl σ i hi) (Λ.on θ)) hR
      have h0' := mul_le_mul_of_nonneg_left (sum_IE_le (n := n) (c := c) (H.good (mkC θ u) (l + 1))
        (Λ.on θ)) hR
      have e2 : (∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true then
          R * IB T l n (P (mkC θ u)) c B else 0) = R * ∑ B : Fin T × Bool,
            if Λ.on θ B.1 B.2 = true then IB T l n (P (mkC θ u)) c B else 0 := by
        rw [mul_sum]; exact sum_congr rfl fun B _ => by split_ifs <;> simp
      rw [e2]
      simp only [Y, nc]
      linarith
    have e3 : ∀ u, W u * ((∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true then
        GB n R₀ D M u (P (mkC θ u)) c B else 0)
        + (T * R * nc θ u + (D l / 2 - 2 * M) * s θ u - 2 * M))
        ≤ W u * (J Λ n R₀ D (l + 1) (mkC θ u) (P (mkC θ u)) c
      + if crs (qq T (l + 1)) n (pl (l + 1) (P (mkC θ u))) c then 0 else T * R) := by
      intro u
      refine mul_le_mul_of_nonneg_left ?_ (hW u)
      have := path_cost (n := n) (c := c) (R₀ := R₀) (D := D) (H.good (mkC θ u) (l + 1)) (H.good (mkC θ u) l) hM θ u
      have e4 : T * R * nc θ u
          = if crs (qq T (l + 1)) n (pl (l + 1) (P (mkC θ u))) c then 0 else T * R := by
        simp only [nc]; split_ifs <;> simp
      rw [e4]
      linarith
    refine (sum_le_sum fun u _ => e1 u).trans (le_trans ?_ (sum_le_sum fun u _ => e3 u))
    simp_rw [mul_add (W _), sum_add_distrib, mul_sum]
    refine add_le_add ?_ le_rfl
    rw [sum_comm, sum_comm (s := univ (α := Fin T × Bool → Cnt Λ l))]
    refine sum_le_sum fun B _ => ?_
    by_cases hB : Λ.on θ B.1 B.2 = true
    · simp only [if_pos hB]
      have := H.sub_avg hc θ B hB
      rw [mul_sum] at this
      refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) this
      simp only [W]; ring
    · simp only [if_neg hB]; exact le_rfl
  -- the randomness of the highest level
  have h2 : ∀ u, R' ≤ ∑ θ, Λ.w θ * Y θ u := by
    intro u
    obtain ⟨ι, hι, hord⟩ := hord u
    have h3 := hT ι hι (rob n H u ι hord)
    have h4 : ∀ θ, Λ.w θ * (R * cntOn (fun t => Λ.on θ (ι t))
        ((rob n H u ι hord).sd fun t => Λ.on θ (ι t)) ((rob n H u ι hord).op fun t => Λ.on θ (ι t))
        + (D l / 2 - 2 * (M + R / 2)) * chg ((rob n H u ι hord).sd fun t => Λ.on θ (ι t)))
        ≤ Λ.w θ * Y θ u + Λ.w θ * (D l / 2) := by
      intro θ
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Λ.w_nonneg θ)
      have e1 : (rob n H u ι hord).sd (fun t => Λ.on θ (ι t))
          = fun t => sdf (qq T l) n (pl l (P (mkC θ u))) c (ι t) :=
        funext fun t => rob_sd H u ι hord θ t
      have e2 : (rob n H u ι hord).op (fun t => Λ.on θ (ι t))
          = fun t => opf (qq T l) n (pl l (P (mkC θ u))) c (ι t) :=
        funext fun t => rob_op H u ι hord θ t
      have e3 := chg_le (n := n) (H.good (mkC θ u) (l + 1)) (qq_pos l) ι (hord θ)
      have e4 : cntOn (fun t => Λ.on θ (ι t))
          (fun t => sdf (qq T l) n (pl l (P (mkC θ u))) c (ι t))
          (fun t => opf (qq T l) n (pl l (P (mkC θ u))) c (ι t))
          = cntOn (Λ.on θ) (sdf (qq T l) n (pl l (P (mkC θ u))) c)
            (opf (qq T l) n (pl l (P (mkC θ u))) c) := by
        unfold cntOn
        exact Equiv.sum_comp ι fun t => (b2r (Λ.on θ t (sdf (qq T l) n (pl l (P (mkC θ u))) c t)) +
          if opf (qq T l) n (pl l (P (mkC θ u))) c t = true
            then b2r (Λ.on θ t (!sdf (qq T l) n (pl l (P (mkC θ u))) c t)) else 0)
      rw [e1, e2, e4]
      have e5 : (chg (fun t => sdf (qq T l) n (pl l (P (mkC θ u))) c (ι t)) : ℝ) ≤ s θ u + 1 := by
        simp only [s]; exact_mod_cast e3
      have := mul_le_mul_of_nonneg_left e5 (by linarith : 0 ≤ D l / 2 - 2 * (M + R / 2))
      simp only [Y]
      linarith
    have h5 := h3.trans (sum_le_sum fun θ _ => h4 θ)
    rw [sum_add_distrib, ← sum_mul, Λ.w_sum] at h5
    linarith
  -- together
  calc R' = ∑ u, W u * R' := by rw [← sum_mul, hW1, one_mul]
    _ ≤ ∑ u, W u * ∑ θ, Λ.w θ * Y θ u :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h2 u) (hW u)
    _ = ∑ θ, Λ.w θ * ∑ u, W u * Y θ u := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun θ _ => sum_congr rfl fun u _ => by ring
    _ ≤ ∑ θ, Λ.w θ * ∑ u, W u * (J Λ n R₀ D (l + 1) (mkC θ u) (P (mkC θ u)) c
      + if crs (qq T (l + 1)) n (pl (l + 1) (P (mkC θ u))) c then 0 else T * R) :=
      sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h1 θ) (Λ.w_nonneg θ)
    _ = _ := by
      rw [sum_cnt_succ]
      refine sum_congr rfl fun θ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by rw [wgt_mk, mul_assoc]

end Step

end WallLower
