import conjectures.robot_wall_problem.Loop
import conjectures.robot_wall_problem.Route

/-! The tower of strips, the stages, and the bound for fixed parameters. -/

namespace RobotWall

open Finset

/-- The factor of the charge after `l` steps. -/
noncomputable def aa (κ K : ℕ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => κ * ((4 * κ + 1 : ℕ) : ℝ) + (aa κ K l + 1) * (K + 1)

/-- The number of rounds of a step. -/
noncomputable def rr (κ : ℕ) : ℕ := ⌈16 * (4 * Lam (4 * κ + 1) + 2)⌉₊

/-- The sure cost after `l` steps, per unit of height. -/
noncomputable def bb (κ : ℕ) : ℕ → ℝ
  | 0 => 2
  | l + 1 => rr κ * (3 + bb κ l / κ)

lemma aa_ge (κ K l : ℕ) : 1 ≤ aa κ K l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    have h1 : (0 : ℝ) ≤ κ * ((4 * κ + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ K := K.cast_nonneg
    unfold aa; nlinarith

lemma bb_ge (κ l : ℕ) : 2 ≤ bb κ l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    have h1 : (32 : ℝ) ≤ rr κ := by
      refine le_trans ?_ (Nat.le_ceil _)
      have := Lam_nonneg (4 * κ + 1)
      linarith
    have h2 : 0 ≤ bb κ l / κ := div_nonneg (by linarith) κ.cast_nonneg
    unfold bb; nlinarith

theorem tower (κ K : ℕ) (hκ : 1 ≤ κ) (l : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ F, Good F (2 ^ K) u ((κ : ℝ) ^ l * u) (bb κ l * ((κ : ℝ) ^ l * u)) (aa κ K l) := by
  induction l with
  | zero =>
    refine ⟨baseFam, ?_⟩
    simp only [pow_zero, one_mul, bb, aa]
    exact base_good hu
  | succ l ih =>
    obtain ⟨F, hF⟩ := ih
    have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
    let P : Par :=
      { F := F, u := u, H := (κ : ℝ) ^ l * u, B := bb κ l * ((κ : ℝ) ^ l * u), α := aa κ K l
        κ := κ, K := K, good := hF, u0 := hu.le, H0 := by positivity
        B0 := by have := bb_ge κ l; positivity
        α0 := by linarith [aa_ge κ K l], κ1 := hκ }
    refine ⟨P.up, ?_⟩
    have h := P.up_good
    have e1 : (κ : ℝ) ^ (l + 1) * u = κ * ((κ : ℝ) ^ l * u) := by ring
    have e2 : bb κ (l + 1) * ((κ : ℝ) ^ (l + 1) * u) =
        rr κ * (3 * (κ * ((κ : ℝ) ^ l * u)) + bb κ l * ((κ : ℝ) ^ l * u)) := by
      rw [e1]; simp only [bb]; field_simp
    rw [e2, e1]
    exact h

variable {S : Scene}

/-- The parameters of the whole strategy. -/
structure Top where
  n : ℝ
  κ : ℕ
  K : ℕ
  L : ℕ
  n1 : 1 ≤ n
  κ1 : 1 ≤ κ
  nK : n ≤ 2 ^ K
  big : 16 * aa κ K L * n ≤ (κ : ℝ) ^ L

namespace Top

variable (P : Top)

/-- Half the height of the strip of stage `i`. -/
noncomputable def w (i : ℕ) : ℝ := 2 ^ i * P.n

lemma w_pos (i : ℕ) : 0 < P.w i := by have := P.n1; unfold w; positivity

lemma w_succ (i : ℕ) : P.w (i + 1) = 2 * P.w i := by unfold w; ring

lemma w_mono {i j : ℕ} (h : i ≤ j) : P.w i ≤ P.w j := by
  have := P.n1
  unfold w
  have : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
  gcongr

lemma kpos : (0 : ℝ) < (P.κ : ℝ) ^ P.L := by
  have : (0 : ℝ) < P.κ := by exact_mod_cast P.κ1
  positivity

/-- The unit of stage `i`. -/
noncomputable def u (i : ℕ) : ℝ := 2 * P.w i / (P.κ : ℝ) ^ P.L

lemma u_pos (i : ℕ) : 0 < P.u i := by have := P.w_pos i; have := P.kpos; unfold u; positivity

lemma exists_fam (i : ℕ) : ∃ F, Good F (2 ^ P.K) (P.u i) (2 * P.w i)
    (bb P.κ P.L * (2 * P.w i)) (aa P.κ P.K P.L) := by
  obtain ⟨F, hF⟩ := tower P.κ P.K P.κ1 P.L (P.u_pos i)
  have : (P.κ : ℝ) ^ P.L * P.u i = 2 * P.w i := by
    have := P.kpos.ne'
    unfold u; field_simp
  rw [this] at hF
  exact ⟨F, hF⟩

/-- The family of stage `i`. -/
noncomputable def fam (i : ℕ) : Fam := (P.exists_fam i).choose

lemma fam_good (i : ℕ) : Good (P.fam i) (2 ^ P.K) (P.u i) (2 * P.w i)
    (bb P.κ P.L * (2 * P.w i)) (aa P.κ P.K P.L) := (P.exists_fam i).choose_spec

/-- Stage `i`. -/
noncomputable def st (i : ℕ) (z : ℂ) : Prog Bool := P.fam i (-P.w i) (P.w i) P.n z

/-- Where stage `i` may start. -/
def V (S : Scene) (i : ℕ) (z : ℂ) : Prop := Ok S (-P.w i) (P.w i) P.n z ∧ 0 ≤ z.re

/-- The sure cost of stage `i`. -/
noncomputable def B (i : ℕ) : ℝ := bb P.κ P.L * (2 * P.w i)

lemma B_pos (i : ℕ) : 0 < P.B i := by
  have := bb_ge P.κ P.L; have := P.w_pos i; unfold B; positivity

lemma B_succ (i : ℕ) : P.B (i + 1) = 2 * P.B i := by unfold B; rw [w_succ]; ring

lemma B_mono {i j : ℕ} (h : i ≤ j) : P.B i ≤ P.B j := by
  have := bb_ge P.κ P.L
  have := P.w_mono h
  unfold B; gcongr

lemma st_sure {i : ℕ} {z : ℂ} (hz : P.V S i z) :
    sure S (P.st i z) z (Post S (-P.w i) (P.w i) P.n z (P.B i)) := by
  refine (P.fam_good i).surely S _ _ _ z hz.1 (by linarith) ?_
  linarith [P.nK, hz.2]

lemma V_of_post {i : ℕ} {z : ℂ} (hz : P.V S i z) {b : Bool} {w : ℂ} {c : ℝ}
    (h : Post S (-P.w i) (P.w i) P.n z (P.B i) b w c) :
    P.V S (i + 1) w ∧ (b = true → P.n ≤ w.re) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  have := P.w_pos i
  exact ⟨⟨⟨a1, by rw [w_succ]; linarith, by rw [w_succ]; linarith, a3⟩, hz.2.trans a2⟩,
    fun hb => (a6 hb).ge⟩

lemma st_sure' {i : ℕ} {z : ℂ} (hz : P.V S i z) :
    sure S (P.st i z) z fun b w _ => P.V S (i + 1) w ∧ (b = true → P.n ≤ w.re) :=
  sure_mono (P.st_sure hz) fun _ _ _ h => P.V_of_post hz h

/-- A stage that is large enough fails with chance at most `1/4`. -/
lemma st_bad {T : ℝ} {Q g : ℝ → ℝ} (hQ : Route S P.n T Q g) {i : ℕ}
    (hi : 8 * aa P.κ P.K P.L * T ≤ P.w i) {z : ℂ} (hz : P.V S i z) :
    ex S (P.st i z) z bad ≤ 1 / 4 := by
  have hn := P.n1
  have ha := aa_ge P.κ P.K P.L
  have hw := P.w_pos i
  have hu := P.u_pos i
  have hT : 0 ≤ T := (abs_nonneg _).trans (hQ.mem 0 le_rfl (by linarith))
  have hTw : T ≤ P.w i := by nlinarith
  have hc : Comp S (P.u i) (-P.w i) (P.w i) z.re P.n Q (fun x => g x + P.u i * x) := by
    refine ⟨fun s h1 h2 => ?_, fun O hO h1 h2 => hQ.avoid O hO (hz.2.trans h1) h2,
      fun a b h1 h2 h3 => ?_, fun a b h1 h2 h3 => ?_⟩
    · exact abs_le.1 ((hQ.mem s (hz.2.trans h1) h2).trans hTw)
    · have := hQ.var a b (hz.2.trans h1) h2 h3
      have := mul_le_mul_of_nonneg_left h2 hu.le
      show _ ≤ g b + P.u i * b - (g a + P.u i * a)
      linarith
    · have := (abs_nonneg _).trans (hQ.var a b (hz.2.trans h1) h2 h3)
      show _ ≤ g b + P.u i * b - (g a + P.u i * a)
      linarith
  refine ((P.fam_good i).prob S _ _ _ z hz.1 (by linarith) (by linarith [P.nK, hz.2]) Q _ hc).trans ?_
  have h1 : g P.n + P.u i * P.n - (g z.re + P.u i * z.re) ≤ T + P.u i * P.n := by
    have := (abs_nonneg _).trans (hQ.var 0 z.re le_rfl hz.2 hz.1.re)
    have := hQ.total
    have := mul_nonneg hu.le hz.2
    linarith
  have h2 : aa P.κ P.K P.L * (T + P.u i * P.n) / (2 * P.w i) =
      aa P.κ P.K P.L * T / (2 * P.w i) + aa P.κ P.K P.L * P.n / (P.κ : ℝ) ^ P.L := by
    have := P.kpos.ne'
    unfold u; field_simp
  have h3 : aa P.κ P.K P.L * T / (2 * P.w i) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : aa P.κ P.K P.L * P.n / (P.κ : ℝ) ^ P.L ≤ 1 / 16 := by
    rw [div_le_iff₀ P.kpos]; linarith [P.big]
  have h5 : aa P.κ P.K P.L * (g P.n + P.u i * P.n - (g z.re + P.u i * z.re)) / (2 * P.w i) ≤
      aa P.κ P.K P.L * (T + P.u i * P.n) / (2 * P.w i) := by gcongr
  linarith

/-- What stage `i` and all later ones cost at most, on average. -/
noncomputable def D (j i : ℕ) : ℝ := if i < j then 3 * P.B j - P.B i else 2 * P.B i

lemma D_nonneg (j i : ℕ) : 0 ≤ P.D j i := by
  have := P.B_pos i
  have := P.B_pos j
  unfold D; split_ifs with h
  · linarith [P.B_mono h.le]
  · linarith

lemma stages {T : ℝ} {Q g : ℝ → ℝ} (hQ : Route S P.n T Q g) {j : ℕ}
    (hj : 8 * aa P.κ P.K P.L * T ≤ P.w j) :
    Stages S P.n P.st (P.V S) (fun i z => P.D j i + (P.n - z.re)) where
  free i z hz := hz.1.free
  surely i z hz := P.st_sure' hz
  G0 i z hz := by have := P.D_nonneg j i; have := hz.1.re; linarith
  bound i z hz := by
    have h1 : exc S (P.st i z) z (fun b w c => c + if b then 0 else P.D j (i + 1) + (P.n - w.re)) ≤
        ex S (P.st i z) z fun b w => (P.n - z.re + P.B i) + P.D j (i + 1) * bad b w := by
      refine exc_le_ex (P.st_sure hz) ?_
      rintro b w c ⟨a1, a2, a3, a4, a5, a6, a7⟩
      cases b with
      | true => simp [bad]; linarith
      | false => simp [bad]; linarith
    rw [ex_add _ _ (fun _ _ => P.n - z.re + P.B i) (fun b w => P.D j (i + 1) * bad b w), ex_const,
      ex_mul] at h1
    refine h1.trans ?_
    have hD := P.D_nonneg j (i + 1)
    have hB := P.B_pos i
    by_cases hij : i < j
    · have h2 : P.D j (i + 1) * ex S (P.st i z) z bad ≤ P.D j (i + 1) * 1 :=
        mul_le_mul_of_nonneg_left (ex_bad_le _ _) hD
      have h3 : P.B i + P.D j (i + 1) ≤ P.D j i := by
        have := P.B_succ i
        unfold D
        rw [ite_eq_left hij]
        split_ifs with h4
        · linarith
        · obtain rfl : j = i + 1 := by omega
          linarith
      linarith
    · have h2 : P.D j (i + 1) * ex S (P.st i z) z bad ≤ P.D j (i + 1) * (1 / 4) :=
        mul_le_mul_of_nonneg_left
          (P.st_bad hQ (hj.trans (P.w_mono (by omega))) hz) hD
      have h3 : P.D j (i + 1) = 4 * P.B i := by
        unfold D; rw [ite_eq_right (by omega), P.B_succ]; ring
      have h4 : P.D j i = 2 * P.B i := by unfold D; rw [ite_eq_right hij]
      rw [h3] at h2 ⊢
      rw [h4]
      linarith

lemma start_ok (S : Scene) : P.V S 0 0 := by
  have := P.w_pos 0
  have := P.n1
  exact ⟨⟨S.start_free, by simp; linarith, by simp; linarith, by simp; linarith⟩, by simp⟩

lemma exists_stage (T : ℝ) : ∃ j, 8 * aa P.κ P.K P.L * T ≤ P.w j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (8 * aa P.κ P.K P.L * T) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, hj.le.trans ?_⟩
  have := P.n1
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  unfold w; nlinarith

/-- The expected length. -/
theorem length_bound {T : ℝ} {Q g : ℝ → ℝ} (hQ : Route S P.n T Q g) (hT : P.n ≤ T) :
    (rob P.st).expectedLength S P.n ≤
      ENNReal.ofReal (97 * (aa P.κ P.K P.L * bb P.κ P.L) * T) := by
  classical
  have ha := aa_ge P.κ P.K P.L
  have hb := bb_ge P.κ P.L
  have hn := P.n1
  set j := Nat.find (P.exists_stage T) with hjdef
  have hj : 8 * aa P.κ P.K P.L * T ≤ P.w j := Nat.find_spec (P.exists_stage T)
  have haT : T ≤ aa P.κ P.K P.L * T := by nlinarith
  have hj' : P.w j ≤ 16 * aa P.κ P.K P.L * T := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; unfold w; simp; linarith
    · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min (P.exists_stage T) (m := i) (by omega)
      rw [hi, P.w_succ]; linarith
  have hs := P.stages hQ hj
  have hstart := P.start_ok S
  unfold Robot.expectedLength
  refine iSup_le fun k => ?_
  rw [run_eq_iter]
  have h1 := length_le hs k 0 0 (P.st 0 0) 0 le_rfl hstart.1.free (hs.surely 0 0 hstart)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [exc_const_add]
  have h2 := hs.bound 0 0 hstart
  have hB : P.B j ≤ 32 * (aa P.κ P.K P.L * bb P.κ P.L) * T := by
    unfold B
    have : bb P.κ P.L * (2 * P.w j) ≤ bb P.κ P.L * (2 * (16 * aa P.κ P.K P.L * T)) := by gcongr
    linarith
  have h3 : P.D j 0 ≤ 3 * P.B j := by
    have := P.B_pos 0
    unfold D; split_ifs with h
    · linarith
    · have : j = 0 := by omega
      rw [this]; linarith
  have h4 : T ≤ (aa P.κ P.K P.L * bb P.κ P.L) * T := by
    have : 1 ≤ aa P.κ P.K P.L * bb P.κ P.L := by nlinarith
    nlinarith
  simp only [Complex.zero_re, sub_zero] at h2
  linarith

lemma miss_pow {T : ℝ} {Q g : ℝ → ℝ} (hQ : Route S P.n T Q g) {j : ℕ}
    (hj : 8 * aa P.κ P.K P.L * T ≤ P.w j) (t : ℕ) : ∀ i, j ≤ i → ∀ z, P.V S i z → ∀ l, ∃ k,
    ev (rob P.st) S P.n k ⟨z, (i, z, P.st i z), l⟩ (miss (rob P.st) P.n) ≤
      ENNReal.ofReal (1 / 4) ^ t := by
  induction t with
  | zero =>
    intro i _ z _ l
    refine ⟨0, ?_⟩
    rw [ev_zero]; unfold miss; split_ifs <;> simp
  | succ t ih =>
    intro i hi z hz l
    obtain ⟨k, hk⟩ := miss_le i _ (fun w hw l => ih (i + 1) (by omega) w hw l) (P.st i z) z l
      hz.1.free (P.st_sure' hz)
    refine ⟨k, hk.trans ?_⟩
    rw [pow_succ']
    gcongr
    exact P.st_bad hQ (hj.trans (P.w_mono hi)) hz

lemma miss_pow' {T : ℝ} {Q g : ℝ → ℝ} (hQ : Route S P.n T Q g) {j : ℕ}
    (hj : 8 * aa P.κ P.K P.L * T ≤ P.w j) (t d : ℕ) : ∀ i, j ≤ i + d → ∀ z, P.V S i z → ∀ l, ∃ k,
    ev (rob P.st) S P.n k ⟨z, (i, z, P.st i z), l⟩ (miss (rob P.st) P.n) ≤
      ENNReal.ofReal (1 / 4) ^ t := by
  induction d with
  | zero => exact fun i hi => P.miss_pow hQ hj t i (by omega)
  | succ d ih =>
    intro i hi z hz l
    obtain ⟨k, hk⟩ := miss_le i _ (fun w hw l => ih (i + 1) (by omega) w hw l) (P.st i z) z l
      hz.1.free (P.st_sure' hz)
    refine ⟨k, hk.trans ?_⟩
    calc _ ≤ 1 * ENNReal.ofReal (1 / 4) ^ t := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (ex_bad_le _ _)
      _ = _ := one_mul _

/-- The wall is reached. -/
theorem reach (S : Scene) : (⨆ k, (rob P.st).probAtWall S P.n k) = 1 := by
  classical
  obtain ⟨Y, _, hY⟩ := exists_high_route S P.n
  obtain ⟨j, hj⟩ := P.exists_stage Y
  have hsplit : ∀ k, (rob P.st).probAtWall S P.n k +
      ev (rob P.st) S P.n k ⟨0, (0, 0, P.st 0 0), 0⟩ (miss (rob P.st) P.n) = 1 := by
    intro k
    unfold Robot.probAtWall ev pe
    rw [PMF.toOuterMeasure_apply, run_eq_iter]
    show _ + ∑' a, iter (rob P.st) S P.n k ⟨0, (0, 0, P.st 0 0), 0⟩ a * _ = 1
    rw [← tsum_add]
    rw [← PMF.tsum_coe (iter (rob P.st) S P.n k ⟨0, (0, 0, P.st 0 0), 0⟩)]
    refine tsum_congr fun a => ?_
    by_cases h : P.n ≤ a.pos.re
    · have h1 : a ∈ {c : Config (rob P.st).Memory | P.n ≤ c.pos.re} := h
      rw [Set.indicator_of_mem h1]
      simp only [miss, h, ite_true, mul_zero, add_zero]
      rfl
    · have h1 : a ∉ {c : Config (rob P.st).Memory | P.n ≤ c.pos.re} := h
      rw [Set.indicator_of_notMem h1]
      simp only [miss, h, ite_false, mul_one, zero_add]
  have hle : ∀ t : ℕ, 1 ≤ (⨆ k, (rob P.st).probAtWall S P.n k) + ENNReal.ofReal (1 / 4) ^ t := by
    intro t
    obtain ⟨k, hk⟩ := P.miss_pow' hY hj t j 0 (by omega) 0 (P.start_ok S) 0
    rw [← hsplit k]
    gcongr
    exact le_iSup (fun k => (rob P.st).probAtWall S P.n k) k
  apply le_antisymm
  · refine iSup_le fun k => ?_
    rw [← hsplit k]; exact le_self_add
  · have ht : Filter.Tendsto (fun t : ℕ => (⨆ k, (rob P.st).probAtWall S P.n k) +
        ENNReal.ofReal (1 / 4) ^ t) Filter.atTop
        (nhds ((⨆ k, (rob P.st).probAtWall S P.n k) + 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [ENNReal.ofReal_lt_one]; norm_num))
    rw [add_zero] at ht
    exact ge_of_tendsto' ht hle

end Top

end RobotWall
