import conjectures.planar_layout_area.Bal

/-! A heavy rectangle that is split: the bags of the tiles fit, so the whole bag fits. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct}

/-- a bag with one chosen rectangle -/
theorem Bag.pick {L ζ U : ℝ} {Bg : Finset Itm} (h : Bag P L ζ U Bg) (hR : Itm.r R ∈ Bg) (c5 : ℝ) :
    (bnd P Bg = P.nd R.cells ∪ bnd P (Bg.erase (.r R)) ∧ ∀ u ∈ bnd P (Bg.erase (.r R)), P.loc u ∉ R.cells) ∧ bN P Bg = P.n R.cells + bN P (Bg.erase (.r R)) ∧ bG P Bg = (P.X R.cells + 1) + bG P (Bg.erase (.r R)) ∧ bP P c5 L Bg = pot P c5 L R + bP P c5 L (Bg.erase (.r R)) ∧
      ((cut (.plain G) (P.nd R.cells ∪ bnd P (Bg.erase (.r R)))).card : ℝ) + 1 ≤ bG P Bg := by
  have e1 : bnd P Bg = P.nd R.cells ∪ bnd P (Bg.erase (.r R)) := by
    unfold bnd
    conv_lhs => rw [← Finset.insert_erase hR, Finset.biUnion_insert]
    ext u
    simp only [Finset.mem_union, mem_nd]
    exact Iff.rfl
  refine ⟨⟨e1, fun u hu hx => ?_⟩, (Finset.add_sum_erase Bg (fun I : Itm => I.sz P) hR).symm, (Finset.add_sum_erase Bg (fun I : Itm => (P.X I.cells : ℝ) + 1) hR).symm, (Finset.add_sum_erase Bg (fun I : Itm => I.pot P c5 L) hR).symm, ?_⟩
  · obtain ⟨S, hS, h1⟩ := Finset.mem_biUnion.1 (mem_nd.1 hu)
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hS
    exact Finset.disjoint_left.1 (h.dj S h3 _ hR h2) h1 hx
  · rw [← e1]
    refine le_trans ?_ (cut_bag Bg)
    have : 1 ≤ Bg.card := Finset.card_pos.2 ⟨_, hR⟩
    have : (1 : ℝ) ≤ Bg.card := by exact_mod_cast this
    linarith

/-- sizes of a bag with a heavy rectangle -/
theorem heavy {Γ lam M l n nZ gB pB ε c GZ : ℝ} (l0 : 0 < l) (hn0 : 0 ≤ n) (hZ : 0 ≤ nZ) (lam0 : 0 < lam) (Γ0 : 0 < Γ) (ll : l ^ 2 = lam ^ 2 * n) (hn : 74 / 100 * (n + nZ) ≤ n) (hW : Γ * gB ≤ 1 / 10 * (lam * √(n + nZ))) (g0 : 0 ≤ gB) (hp : lam * M * pB ≤ ε * (lam ^ 2 * (n + nZ))) (e1 : ε ≤ 1 / 1000)
    (c0 : 0 < c) (g6 : 2 * 10 ^ 6 / c ^ 2 ≤ Γ) (G0 : 0 ≤ GZ) (hG : GZ + 1 ≤ gB) :
    lam * √(n + nZ) ≤ 117 / 100 * l ∧ (lam * √(n + nZ) + Γ * gB) ^ 2 + lam * M * pB ≤ 4 * l ^ 2 ∧ (lam * √nZ) ^ 2 ≤ 36 / 100 * l ^ 2 ∧ Γ * GZ ≤ 12 / 100 * l ∧ GZ + gB + 1 ≤ c ^ 2 / 5000 * l ∧ 2 * GZ ^ 2 ≤ (c ^ 2 / 10 ^ 6) ^ 2 * (Γ * GZ) ^ 2 := by
  have h1 : lam ^ 2 * (n + nZ) ≤ 13514 / 10000 * l ^ 2 := by
    rw [ll]
    have := mul_le_mul_of_nonneg_left hn (sq_nonneg lam)
    have : 0 ≤ lam ^ 2 * n := by positivity
    linarith
  have h2 : (lam * √(n + nZ)) ^ 2 = lam ^ 2 * (n + nZ) := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have h3 : lam * √(n + nZ) ≤ 117 / 100 * l := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h2, mul_pow]; linarith [sq_nonneg l]
  have h4 : Γ * gB ≤ 12 / 100 * l := by linarith
  have c2 : 0 < c ^ 2 := by positivity
  have h5 : gB ≤ c ^ 2 / (2 * 10 ^ 6) * (12 / 100 * l) := by
    calc gB = c ^ 2 / (2 * 10 ^ 6) * (2 * 10 ^ 6 / c ^ 2 * gB) := by field_simp
      _ ≤ c ^ 2 / (2 * 10 ^ 6) * (Γ * gB) := by gcongr
      _ ≤ _ := by gcongr
  have h6 : 0 < c ^ 2 * l := by positivity
  have hs : 0 ≤ lam * √(n + nZ) := by positivity
  refine ⟨h3, ?_, ?_, ?_, by linarith, ?_⟩
  · have a1 : (lam * √(n + nZ) + Γ * gB) ^ 2 ≤ (129 / 100 * l) ^ 2 := by gcongr; linarith
    have a2 : ε * (lam ^ 2 * (n + nZ)) ≤ 1 / 1000 * (lam ^ 2 * (n + nZ)) := by gcongr
    rw [mul_pow] at a1
    linarith [sq_nonneg l]
  · rw [mul_pow, Real.sq_sqrt hZ]
    linarith [sq_nonneg l]
  · refine le_trans ?_ h4
    gcongr; linarith
  · have a1 : 2 * 10 ^ 6 / c ^ 2 * GZ ≤ Γ * GZ := by gcongr
    have a2 : (2 * GZ) ^ 2 ≤ (c ^ 2 / 10 ^ 6 * (Γ * GZ)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc 2 * GZ = c ^ 2 / 10 ^ 6 * (2 * 10 ^ 6 / c ^ 2 * GZ) := by field_simp
        _ ≤ _ := by gcongr
    rw [mul_pow (c ^ 2 / 10 ^ 6)] at a2
    linarith [sq_nonneg GZ]

/-- the cost of the last cut -/
theorem cap {T b c l Q : ℝ} (c0 : 0 < c) (l0 : 0 < l) (b0 : 0 ≤ b) (h : T + 200 / c * b * l ≤ Q) (hQ : Q ≤ 4 * l ^ 2) : T + cutCost c b T ≤ Q := by
  have h0 : 0 ≤ 200 / c * b * l := by positivity
  have h1 : √T ≤ 2 * l := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow]; linarith⟩
  have h2 : 100 / c * b * √T ≤ 100 / c * b * (2 * l) := by gcongr
  unfold cutCost
  have h3 : 100 / c * b * (2 * l) = 200 / c * b * l := by ring
  linarith

variable {l g δ lam κc ρ θ K Λ : ℝ} {m : ℕ} {B : Finset Dq} [Fintype (Tl l g B)] {bx : Tl l g B → Rct} {F : Tl l g B → Finset Rct}
  {c k δw Γ M ε L CL U c5 A eps Kf C : ℝ}

/-- **The stage.** -/
theorem Sta.fit (D : Sta P R l g δ lam κc ρ m B Λ bx c A eps Kf k δw C) (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) (T : Tn c δw k Γ M lam Λ κc K δ ε L CL U m) {Bg : Finset Itm} {ζ : ℝ} (h : Bag P L ζ U Bg) (hR : Itm.r R ∈ Bg) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2)
    (one : ∀ W : Tl l g B, 1 ≤ Λ * W.1.sd l) (hn : 74 / 100 * bN P Bg ≤ P.n R.cells) (hW : Γ * bG P Bg ≤ 1 / 10 * (lam * √(bN P Bg)))
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms Bg → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) {κ C1 KL E : ℝ}
    (ek : k = 32 * (1024 * Λ + 9 * κc)) (eκ : κc * l = C1 * P.X R.cells) (eΛ : Λ * l ^ 2 = KL * (lam * wR P R L)) (hp : ∑ W, bP P c5 L (rs (F W)) + κ * wR P R L ≤ pot P c5 L R)
    (eE : E = 3 * C + 520 / c) (c1 : C + 400 / c ≤ 8 / 10 * Γ) (c2 : 480 / c + 288 * E * C1 ≤ Γ / 4) (c3 : (7 * Γ * K + 320 / c * (K + 1) + 32768 * E) * KL ≤ M * κ) :
    Fits (.plain G) c 11 11 ∅ (bnd P Bg) (need P Γ lam M c5 L Bg) := by
  have S := D.S
  have H := D.H
  have hl := S.l0
  have c0 := T.c0
  have Γ0 := T.Γ0
  have lam0 := T.l0
  have M0 := T.M0
  have k0 := T.k0
  obtain ⟨⟨eb, hZ⟩, eN, eG, eP, hcut⟩ := h.pick hR c5
  rw [eb]
  have rst := fun W => H.rest S hF h hR θ0 θ1 W
  have bZ : Bag P L ζ U (Bg.erase (.r R)) := h.sub (Finset.erase_subset _ Bg)
  have mZ : ms (Bg.erase (.r R)) < ms Bg := ms_sub h (Finset.erase_subset _ Bg) fun e => Finset.notMem_erase _ Bg (by rw [e]; exact hR)
  have uR : P.n R.cells ≤ U := (h.ok _ hR).2
  generalize Bg.erase (.r R) = Z at *
  have fZ := IH Z bZ mZ
  have G0 := bG_nonneg (P := P) Z
  have n0 := P.n_nonneg R.cells
  have nZ0 := bN_nonneg (P := P) Z
  have X0 : (0 : ℝ) ≤ P.X R.cells := Nat.cast_nonneg _
  have pZ0 := bP_nonneg (P := P) (c5 := c5) T.hL bZ
  have wR0 : 0 ≤ wR P R L := by
    unfold wR
    have := P.s_nonneg R.cells
    have := Real.sqrt_nonneg L
    positivity
  have hpB := lamP_small (P := P) (c5 := c5) T.hL T.hU T.hCL lam0.le M0 T.p h
  have C00 : 0 ≤ C := by rw [D.W.hC]; positivity
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := heavy (M := M) (pB := bP P c5 L Bg) (GZ := bG P Z) (gB := bG P Bg) (ε := ε) (c := c) hl n0 nZ0 lam0 Γ0 S.ll (by rw [← eN]; exact hn) (by rw [← eN]; exact hW) (bG_nonneg _) (by rw [← eN]; exact hpB) T.e1 c0 T.g6 G0 (by rw [eG]; linarith)
  obtain ⟨s1, s2⟩ := T.tb_sum (c5 := c5) S H hF
  have hr : (lam * √(P.n R.cells + bN P Z)) ^ 2 = l ^ 2 + (lam * √(bN P Z)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt nZ0, S.ll]; ring
  have lr : l ≤ lam * √(P.n R.cells + bN P Z) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hr]; linarith [sq_nonneg (lam * √(bN P Z))]
  have bal := balB (pZ := bP P c5 L Z) (w := Γ * bG P Z) (gR := P.X R.cells + 1) hl c0 Γ0 G0 X0 C00 wR0 lam0 M0 T.K0 T.Λ0 rfl rfl ek eκ eΛ hp hr lr eE c1 c2 c3
  have nB : need P Γ lam M c5 L Bg = (lam * √(P.n R.cells + bN P Z) + Γ * (P.X R.cells + 1 + bG P Z)) ^ 2 + lam * M * (pot P c5 L R + bP P c5 L Z) := by
    unfold need; rw [eN, eG, eP]
  have nB4 : need P Γ lam M c5 L Bg ≤ 4 * l ^ 2 := by unfold need; rw [eN]; exact v2
  have kb : k ≤ c ^ 2 / 12000 := by
    have a1 : 100 / c * k ≤ c / 120 := by
      refine le_trans ?_ (T.q.trans (by linarith [T.e3]))
      have := T.K0; have := T.Λ0; have := T.κ0
      gcongr
      have : 0 ≤ K * Λ := by positivity
      linarith
    calc k = c / 100 * (100 / c * k) := by field_simp
      _ ≤ c / 100 * (c / 120) := by gcongr
      _ = _ := by ring
  have hbig : ∀ {t : ℝ}, l ^ 2 ≤ t → k * l + bG P Z + bG P Bg + 1 ≤ c ^ 2 / 2000 * √t := by
    intro t ht
    have a1 : l ≤ √t := Real.le_sqrt_of_sq_le ht
    have a2 : k * l ≤ c ^ 2 / 12000 * l := by gcongr
    have a3 : c ^ 2 / 2000 * l ≤ c ^ 2 / 2000 * √t := by gcongr
    have a4 : 0 < c ^ 2 * l := by positivity
    linarith
  have b0 : 0 ≤ k * l + bG P Z + bG P Bg + 1 := by have := bG_nonneg (P := P) Bg; positivity
  have fit1 : ∀ W, Fits (.plain G) c 11 11 ∅ (sn P bx W) (need P Γ lam M c5 L (rs (F W))) := fun W => by
    rw [H.sn_eq S hF W]
    exact IH _ (Bxs.bagF hF uR W) (rst W).2.2.2
  have cut1 : ∀ W, ((cut (.plain G) (sn P bx W)).card : ℝ) ≤ bG P (rs (F W)) := fun W => by
    rw [H.sn_eq S hF W]
    have := cut_bag (P := P) (rs (F W))
    have : (0 : ℝ) ≤ (rs (F W)).card := Nat.cast_nonneg _
    linarith
  have cutZ : ((cut (.plain G) (bnd P Z)).card : ℝ) ≤ bG P Z := by
    have := cut_bag (P := P) Z
    have : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    linarith
  have rl0 : 0 ≤ rloss C k (bG P Z) l := by unfold rloss; positivity
  obtain ⟨W0, h0⟩ := D.corner
  rcases le_or_gt (need P Γ lam M c5 L Z) (3 / 10 * W0.1.sd l ^ 2) with hz | hz
  · -- the rest rides in the corner tile
    obtain ⟨a, haa⟩ : ∃ a : Tl l g B → ℝ, a = fun V => if V = W0 then need P Γ lam M c5 L (rs (F W0) ∪ Z) else need P Γ lam M c5 L (rs (F V)) := ⟨_, rfl⟩
    obtain ⟨gw, hgg⟩ : ∃ gw : Tl l g B → ℝ, gw = fun V => if V = W0 then bG P (rs (F W0)) + 2 * bG P Z else bG P (rs (F V)) := ⟨_, rfl⟩
    have a0 : a W0 = need P Γ lam M c5 L (rs (F W0) ∪ Z) := by rw [haa]; simp
    have g0 : gw W0 = bG P (rs (F W0)) + 2 * bG P Z := by rw [hgg]; simp
    have a1 : ∀ V, V ≠ W0 → a V = need P Γ lam M c5 L (rs (F V)) := fun V hV => by rw [haa]; simp [hV]
    have g1 : ∀ V, V ≠ W0 → gw V = bG P (rs (F V)) := fun V hV => by rw [hgg]; simp [hV]
    have tA := fun V (hV : V ≠ W0) => T.tileA (c5 := c5) S H hF V (a1 V hV) (g1 V hV) uR (one V)
    obtain ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7⟩ := T.tileB (c5 := c5) S H hF bZ W0 (rst W0).2.1 a0 g0 uR (one W0) hz
    have en : (lam * √(bN P Z)) ^ 2 = lam ^ 2 * bN P Z := by rw [mul_pow, Real.sq_sqrt nZ0]
    have lo : l ^ 2 ≤ ∑ V, yy c k a gw V := by
      rw [← s1]
      refine Finset.sum_le_sum fun V _ => ?_
      by_cases hV : V = W0
      · subst hV; exact le_trans (le_add_of_nonneg_right (by positivity)) t6
      · exact (tA V hV).2.2.2.2
    have up : ∑ V, yy c k a gw V ≤ ∑ V, tb P R bx F c k Γ lam M c5 L Λ K V + ((lam ^ 2 * bN P Z + (Γ * bG P Z) ^ 2 + lam * M * bP P c5 L Z) + 12 / 10 * l * (Γ * bG P Z)) := by
      calc ∑ V, yy c k a gw V ≤ ∑ V, (tb P R bx F c k Γ lam M c5 L Λ K V + if V = W0 then ((lam ^ 2 * bN P Z + (Γ * bG P Z) ^ 2 + lam * M * bP P c5 L Z) + 12 / 10 * l * (Γ * bG P Z)) else 0) := by
            refine Finset.sum_le_sum fun V _ => ?_
            by_cases hV : V = W0
            · subst hV; rw [if_pos rfl]; linarith
            · rw [if_neg hV, add_zero]; exact (tA V hV).2.2.2.1
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ W0]; simp
    have l2 : 0 < l ^ 2 := by positivity
    have res := D.inside (Z := bnd P Z) hZ (a := a) (gw := gw) (X := bG P Z) (gg := bG P Bg) (fun V => by
        by_cases hV : V = W0
        · subst hV; exact t1
        · exact (tA V hV).1) h0 (fun V hV => by rw [a1 V hV]; exact fit1 V)
      (by
        rw [a0, H.sn_eq S hF W0, ← bnd_union]
        exact IH _ (rst W0).1 (rst W0).2.2.1)
      (fun V hV => by rw [g1 V hV]; exact cut1 V) cutZ
      (by
        rw [g0, H.sn_eq S hF W0, ← bnd_union]
        have := cut_bag (P := P) (rs (F W0) ∪ Z)
        have : (0 : ℝ) ≤ (rs (F W0) ∪ Z).card := Nat.cast_nonneg _
        rw [bG_union (rst W0).2.1] at *
        linarith)
      (fun V => by
        by_cases hV : V = W0
        · subst hV; exact t2
        · exact (tA V hV).2.1)
      (fun V hV => (tA V hV).2.2.1) ⟨t3, t4⟩ t7 (by linarith) (hbig (by linarith)) (by linarith)
    refine res.up (cap c0 hl b0 ?_ nB4)
    rw [nB]
    refine le_trans ?_ bal
    rw [en]
    have e1 : k * l + bG P Z + bG P Bg + 1 = k * l + bG P Z + (P.X R.cells + 1 + bG P Z) + 1 := by rw [eG]
    rw [e1]
    linarith
  · -- the rest sits beside the square
    obtain ⟨a, haa⟩ : ∃ a : Tl l g B → ℝ, a = fun V => need P Γ lam M c5 L (rs (F V)) := ⟨_, rfl⟩
    obtain ⟨gw, hgg⟩ : ∃ gw : Tl l g B → ℝ, gw = fun V => bG P (rs (F V)) := ⟨_, rfl⟩
    have a1 : ∀ V, a V = need P Γ lam M c5 L (rs (F V)) := fun V => by rw [haa]
    have g1 : ∀ V, gw V = bG P (rs (F V)) := fun V => by rw [hgg]
    have tA := fun V => T.tileA (c5 := c5) S H hF V (a1 V) (g1 V) uR (one V)
    have lo : l ^ 2 ≤ ∑ V, yy c k a gw V := by
      rw [← s1]; exact Finset.sum_le_sum fun V _ => (tA V).2.2.2.2
    have up : ∑ V, yy c k a gw V ≤ ∑ V, tb P R bx F c k Γ lam M c5 L Λ K V := Finset.sum_le_sum fun V _ => (tA V).2.2.2.1
    have l2 : 0 < l ^ 2 := by positivity
    have u0 : 0 ≤ lam * √(bN P Z) := by positivity
    have w0 : 0 ≤ Γ * bG P Z := by positivity
    have ul : lam * √(bN P Z) ≤ 6 / 10 * l := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow (6 / 10 : ℝ)]; linarith
    have ez : need P Γ lam M c5 L Z = (lam * √(bN P Z)) ^ 2 + 2 * (lam * √(bN P Z)) * (Γ * bG P Z) + (Γ * bG P Z) ^ 2 + lam * M * bP P c5 L Z := by unfold need; ring
    have uw : 2 * (lam * √(bN P Z)) * (Γ * bG P Z) ≤ 12 / 10 * l * (Γ * bG P Z) := mul_le_mul_of_nonneg_right (by linarith) w0
    have pz : lam * M * bP P c5 L Z ≤ 1 / 1000 * (36 / 100 * l ^ 2) := by
      refine (lamP_small (P := P) (c5 := c5) T.hL T.hU T.hCL lam0.le M0 T.p bZ).trans ?_
      have en : (lam * √(bN P Z)) ^ 2 = lam ^ 2 * bN P Z := by rw [mul_pow, Real.sq_sqrt nZ0]
      rw [← en]
      have := T.e0
      have := T.e1
      gcongr
    have w2 : (Γ * bG P Z) ^ 2 ≤ (12 / 100 * l) ^ 2 := by gcongr
    have uw2 : 12 / 10 * l * (Γ * bG P Z) ≤ 12 / 10 * l * (12 / 100 * l) := by gcongr
    rw [mul_pow (12 / 100 : ℝ)] at w2
    have pz0 : 0 ≤ lam * M * bP P c5 L Z := by positivity
    have zw : (Γ * bG P Z) ^ 2 ≤ need P Γ lam M c5 L Z := by
      rw [ez]
      have := mul_nonneg u0 w0
      linarith [sq_nonneg (lam * √(bN P Z))]
    have znn : 0 ≤ need P Γ lam M c5 L Z := (sq_nonneg _).trans zw
    have res := D.beside (Z := bnd P Z) hZ (a := a) (gw := gw) (X := bG P Z) (gg := bG P Bg) (fun V => (tA V).1) (fun V => by rw [a1 V]; exact fit1 V) (fun V => by rw [g1 V]; exact cut1 V)
      (fun V => (tA V).2.1) (fun V => (tA V).2.2.1) fZ cutZ (v6.trans (by gcongr)) (by rw [ez]; linarith) h0 hz.le (by linarith) (hbig (by linarith)) (by linarith)
    refine res.up (cap c0 hl b0 ?_ nB4)
    rw [nB]
    refine le_trans ?_ bal
    have e1 : k * l + bG P Z + bG P Bg + 1 = k * l + bG P Z + (P.X R.cells + 1 + bG P Z) + 1 := by rw [eG]
    rw [e1]
    linarith

end PlanarLayout
