import conjectures.planar_layout_area.Jump

/-! The potential pays for a jump, and for breaking a train. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} {F : Finset Rct} {L η nm : ℝ}

/-- the potential of a part with at most two thirds of the size -/
theorem pot_part {c5 n : ℝ} (hL : 1 ≤ L) {Q : Rct} (oQ : Q.Ok) (h8 : 8 ≤ n) (h : P.n Q.cells ≤ 2 / 3 * n) :
    pot P c5 L Q ≤ pf2 L Q.ar (P.s Q.cells) (P.n Q.cells) + 8 * P.n Q.cells * (Real.logb 2 (1 + n) - 1 / 2) / √L := by
  have n0 := P.n_nonneg Q.cells
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have h1 := lgd n0 h8 h
  have h2 : 0 ≤ Real.logb 2 (1 + P.n Q.cells) := Real.logb_nonneg (by norm_num) (by linarith)
  have h3 := (Rct.pf2_num (P := P) hL ⟨oQ.hx, oQ.hy⟩).1
  unfold pot pt
  split_ifs
  · have : 0 ≤ Real.logb 2 (1 + n) - 1 / 2 := by linarith
    have := n0.trans h3
    positivity
  · unfold pf; gcongr

/-- the numbers of the fall -/
theorem fall_num {r CL η n nS nk Se Λ b E pS pk pR : ℝ} (r0 : 0 < r) (η0 : 0 ≤ η) (hn : n = nS + nk) (nS0 : 0 ≤ nS) (nk0 : 0 ≤ nk) (Se0 : 0 ≤ Se) (hΛ : 0 ≤ Λ) (hU : 8 * Λ ≤ 2 * CL * r ^ 2) (hCL : 0 ≤ CL) (hη : 10080 * CL * η ≤ 1) (b0 : 0 ≤ b) (E0 : 0 ≤ E)
    (hS : r * Se ≤ 21 * η * (6 * b + 24 * (r * E))) (h1 : pS + pk + (r / 2 * E + b * (1 / 5)) ≤ pR + n / (2 * r)) :
    pS + 8 * (nS + Se) * (Λ - 1 / 2 + 1 / 5) / r + (pk + nk / (2 * r) + 8 * nk * (Λ - 1 / 2) / r) + 1 / 10 * (b + r * E + n / r) ≤ pR + 8 * n * Λ / r := by
  have e1 : 8 * Se * Λ / r ≤ 1 / 10 * (b + r * E) := by
    rw [div_le_iff₀ r0]
    have h2 : 8 * Se * Λ ≤ Se * (2 * CL * r ^ 2) := by nlinarith
    have h3 : r * Se * (2 * CL * r) ≤ 21 * η * (6 * b + 24 * (r * E)) * (2 * CL * r) := by gcongr
    have h4 : 21 * η * (6 * b + 24 * (r * E)) * (2 * CL * r) ≤ 10080 * CL * η * (1 / 10 * (b + r * E) * r) := by
      have : 0 ≤ CL * η * b * r := by positivity
      linarith
    have h5 : 10080 * CL * η * (1 / 10 * (b + r * E) * r) ≤ 1 * (1 / 10 * (b + r * E) * r) := mul_le_mul_of_nonneg_right hη (by positivity)
    linarith
  have e2 : 8 * (nS + Se) * (Λ - 1 / 2 + 1 / 5) / r = 8 * nS * Λ / r - 12 / 5 * (nS / r) + 8 * Se * Λ / r - 12 / 5 * (Se / r) := by ring
  have e3 : 8 * nk * (Λ - 1 / 2) / r = 8 * nk * Λ / r - 4 * (nk / r) := by ring
  have e4 : 8 * n * Λ / r = 8 * nS * Λ / r + 8 * nk * Λ / r := by rw [hn]; ring
  have e5 : n / (2 * r) = 1 / 2 * (nS / r) + 1 / 2 * (nk / r) := by rw [hn]; field_simp
  have e6 : nk / (2 * r) = 1 / 2 * (nk / r) := by field_simp
  have e7 : n / r = nS / r + nk / r := by rw [hn]; ring
  have a1 : 0 ≤ nS / r := by positivity
  have a2 : 0 ≤ nk / r := by positivity
  have a3 : 0 ≤ Se / r := by positivity
  have a4 : 0 ≤ r * E := by positivity
  rw [e2, e3, e4, e6, e7]
  rw [e5] at h1
  linarith

/-- **The potential pays for a jump.** -/
theorem Jp.pays (J : Jp P R Z p k T S F) {c5 CL n : ℝ} (hn : n = P.n R.cells) (hL : 1 ≤ L) (h8 : 8 ≤ n) (hc : c5 * L < n) (η0 : 0 ≤ η) (hCL : 0 ≤ CL) (hη : 10080 * CL * η ≤ 1) (hη' : 3780 * η ≤ 1) (hU : 8 * Real.logb 2 (1 + n) ≤ 2 * CL * L)
    (hd : 400 * (T k).ar ≤ R.ar) (hk : n / 2 ≤ P.n (T k).cells) (hF : ∀ Q ∈ F, P.n Q.cells ≤ n / 2) :
    (jtr P R k T S L η n).pot P L + ∑ Q ∈ F, pot P c5 L Q + 1 / 10 * (P.s R.cells * √(n / R.ar) + √L * en P R T S 0 k + n / √L) ≤ pot P c5 L R ∧ (jtr P R k T S L η n).sz P ≤ 2 / 3 * n := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have oR := J.ok
  have A1 := oR.ar_pos
  have okk := (J.H.ok k le_rfl).1
  have A2 := okk.ar_pos
  have n0 : 0 < P.n R.cells := by linarith
  have s0 := P.s_nonneg R.cells
  have m := J.main_fall hL n0
  have u := uneven (A := R.ar) (Ak := (T k).ar) (by linarith) (by linarith) (by linarith : 0 < n) hd hk
  rw [← hn] at m
  have m' : ∑ t ∈ Finset.Ico 0 k, pf2 L (S t).ar (P.s (S t).cells) (P.n (S t).cells) + pf2 L (T k).ar (P.s (T k).cells) (P.n (T k).cells) + (√L / 2 * en P R T S 0 k + P.s R.cells * √(n / R.ar) * (1 / 5)) ≤ pf2 L R.ar (P.s R.cells) n + n / (2 * √L) := by
    have : P.s R.cells * √(n / R.ar) * (1 / 5) ≤ P.s R.cells * √(n / R.ar) * (1 / 2 * ((T k).ar / R.ar * (1 - √(P.n (T k).cells / (T k).ar) / √(n / R.ar)) ^ 2)) := by gcongr
    linarith
  obtain ⟨z1, z2⟩ := J.sz_tr η0 hL (nm := n) hn.ge
  obtain ⟨z3, z4⟩ := J.e_sum (η := η) (nm := n) η0 hL (by linarith)
  have e1 : ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + P.n (T k).cells = n := by rw [hn]; exact J.sum P.m
  have nS0 : 0 ≤ ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells := Finset.sum_nonneg fun _ _ => P.n_nonneg _
  have hs : (jtr P R k T S L η n).sz P ≤ 2 / 3 * n := by
    rw [z1]
    have : 630 * η * n ≤ 1 / 6 * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine ⟨?_, hs⟩
  have lt := lgd ((jtr P R k T S L η n).sz_nonneg (P := P)) h8 hs
  have Λ0 : 0 ≤ Real.logb 2 (1 + n) := Real.logb_nonneg (by norm_num) (by linarith)
  have hFs : ∑ Q ∈ F, pot P c5 L Q ≤ pf2 L (T k).ar (P.s (T k).cells) (P.n (T k).cells) + P.n (T k).cells / (2 * √L) + 8 * P.n (T k).cells * (Real.logb 2 (1 + n) - 1 / 2) / √L := by
    have a1 : ∑ Q ∈ F, pot P c5 L Q ≤ ∑ Q ∈ F, (pf2 L Q.ar (P.s Q.cells) (P.n Q.cells) + 8 * P.n Q.cells * (Real.logb 2 (1 + n) - 1 / 2) / √L) :=
      Finset.sum_le_sum fun Q hQ => pot_part hL (J.f2 Q hQ).1 h8 (by linarith [hF Q hQ])
    have a2 : ∑ Q ∈ F, 8 * P.n Q.cells * (Real.logb 2 (1 + n) - 1 / 2) / √L = 8 * P.n (T k).cells * (Real.logb 2 (1 + n) - 1 / 2) / √L := by
      have : P.n (T k).cells = ∑ Q ∈ F, P.n Q.cells := (J.f1.sum P.m).symm
      rw [this]
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    have a3 := pf2_drop (F := F) (A' := Rct.ar) (s' := fun Q => P.s Q.cells) (n' := fun Q => P.n Q.cells) (A := (T k).ar) (s := P.s (T k).cells) (n := P.n (T k).cells) hL A2 (P.s_nonneg _) (by linarith)
      (fun Q hQ => (J.f2 Q hQ).1.ar_pos) (fun Q _ => P.s_nonneg _) (fun Q hQ => by rw [← Rct.card_cells (J.f2 Q hQ).1]; exact P.sq_le _) (J.f1.ar okk) (J.f1.sum P.w) (J.f1.sum P.m)
    have a4 : 0 ≤ √L / 2 * ∑ Q ∈ F, Q.ar * (P.s Q.cells / Q.ar - P.s (T k).cells / (T k).ar) ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun Q hQ => ?_)
      have := (J.f2 Q hQ).1.ar_pos
      positivity
    have a5 : 0 ≤ P.s (T k).cells * √(P.n (T k).cells / (T k).ar) * (1 / 2 * ∑ Q ∈ F, Q.ar / (T k).ar * (1 - √(P.n Q.cells / Q.ar) / √(P.n (T k).cells / (T k).ar)) ^ 2) := by
      have := P.s_nonneg (T k).cells
      refine mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun Q hQ => ?_))
      have := (J.f2 Q hQ).1.ar_pos
      positivity
    rw [Finset.sum_add_distrib, a2] at a1
    linarith
  have hT : (jtr P R k T S L η n).pot P L ≤ ∑ t ∈ Finset.Ico 0 k, pf2 L (S t).ar (P.s (S t).cells) (P.n (S t).cells) + 8 * (∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η n).e t) * (Real.logb 2 (1 + n) - 1 / 2 + 1 / 5) / √L := by
    rw [← z1]
    have := (jtr P R k T S L η n).sz_nonneg (P := P)
    change _ + 8 * (jtr P R k T S L η n).sz P * (Real.logb 2 (1 + (jtr P R k T S L η n).sz P) + 1 / 5) / √L ≤ _
    refine add_le_add le_rfl ?_
    gcongr
  have hR : pot P c5 L R = pf2 L R.ar (P.s R.cells) n + 8 * n * Real.logb 2 (1 + n) / √L := by
    unfold pot pt; rw [if_neg (by rw [← hn]; exact not_le.2 hc)]; unfold pf; rw [hn]
  rw [hR]
  have := fall_num (r := √L) (CL := CL) (η := η) (n := n) (nk := P.n (T k).cells) r0 η0 e1.symm nS0 (P.n_nonneg _) z3 Λ0 (by rw [Real.sq_sqrt (by linarith)]; exact hU) hCL hη (by positivity) J.H.en_nonneg z4 m'
  linarith

/-- **The potential pays for breaking a train** at `t`, when both sides have at most two thirds. -/
theorem train_pays {Q : Trn} {ζ c5 : ℝ} (hL : 1 ≤ L) (h : Q.Ok P L ζ) (h8 : 8 ≤ Q.sz P) {t : ℕ} (h1 : Q.i ≤ t) (h2 : t < Q.j)
    (l1 : ∑ s ∈ Finset.Ico Q.i t, (P.n (Q.S s).cells + Q.e s) ≤ 2 / 3 * Q.sz P) (l2 : ∑ s ∈ Finset.Ico (t + 1) Q.j, (P.n (Q.S s).cells + Q.e s) ≤ 2 / 3 * Q.sz P) :
    Trn.pot P L { Q with j := t } + pot P c5 L (Q.S t) + Trn.pot P L { Q with i := t + 1 } + 8 / 5 * (Q.sz P / √L) ≤ Q.pot P L := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have sp : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.Ico Q.i Q.j, f s = ∑ s ∈ Finset.Ico Q.i t, f s + f t + ∑ s ∈ Finset.Ico (t + 1) Q.j, f s := by
    intro f
    rw [← Finset.sum_Ico_consecutive f h1 h2.le, ← Finset.sum_Ico_consecutive f (Nat.le_succ t) h2, Nat.Ico_succ_singleton, Finset.sum_singleton, add_assoc]
  obtain ⟨x, hx⟩ : ∃ x, x = Q.sz P := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y, y = ∑ s ∈ Finset.Ico Q.i t, (P.n (Q.S s).cells + Q.e s) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = ∑ s ∈ Finset.Ico (t + 1) Q.j, (P.n (Q.S s).cells + Q.e s) := ⟨_, rfl⟩
  have e0 := Q.e0 t
  have n0 := P.n_nonneg (Q.S t).cells
  have y10 : 0 ≤ y1 := by rw [hy1]; exact Finset.sum_nonneg fun s _ => add_nonneg (P.n_nonneg _) (Q.e0 s)
  have y20 : 0 ≤ y2 := by rw [hy2]; exact Finset.sum_nonneg fun s _ => add_nonneg (P.n_nonneg _) (Q.e0 s)
  have ex : x = y1 + (P.n (Q.S t).cells + Q.e t) + y2 := by rw [hx, hy1, hy2]; exact sp _
  rw [← hx, ← hy1] at l1; rw [← hx, ← hy2] at l2
  rw [← hx] at h8 ⊢
  have L1 := lgd y10 h8 l1
  have L2 := lgd y20 h8 l2
  have hp : pot P c5 L (Q.S t) ≤ pf2 L (Q.S t).ar (P.s (Q.S t).cells) (P.n (Q.S t).cells) + 8 * P.n (Q.S t).cells * Real.logb 2 (1 + x) / √L := by
    have oQ := h.ok t h1 h2
    have h3 := (Rct.pf2_num (P := P) hL ⟨oQ.hx, oQ.hy⟩).1
    have h4 : 0 ≤ Real.logb 2 (1 + x) := Real.logb_nonneg (by norm_num) (by linarith)
    have := n0.trans h3
    unfold pot pt
    split_ifs
    · positivity
    · unfold pf
      have : Real.logb 2 (1 + P.n (Q.S t).cells) ≤ Real.logb 2 (1 + x) := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      gcongr
  have u1 : Trn.pot P L { Q with j := t } = ∑ s ∈ Finset.Ico Q.i t, pf2 L (Q.S s).ar (P.s (Q.S s).cells) (P.n (Q.S s).cells) + 8 * y1 * (Real.logb 2 (1 + y1) + 1 / 5) / √L := by rw [hy1]; rfl
  have u2 : Trn.pot P L { Q with i := t + 1 } = ∑ s ∈ Finset.Ico (t + 1) Q.j, pf2 L (Q.S s).ar (P.s (Q.S s).cells) (P.n (Q.S s).cells) + 8 * y2 * (Real.logb 2 (1 + y2) + 1 / 5) / √L := by rw [hy2]; rfl
  have u3 : Q.pot P L = ∑ s ∈ Finset.Ico Q.i Q.j, pf2 L (Q.S s).ar (P.s (Q.S s).cells) (P.n (Q.S s).cells) + 8 * x * (Real.logb 2 (1 + x) + 1 / 5) / √L := by rw [hx]; rfl
  rw [u1, u2, u3, sp]
  have v1 : 8 * y1 * (Real.logb 2 (1 + y1) + 1 / 5) / √L ≤ 8 * y1 * (Real.logb 2 (1 + x) - 1 / 2 + 1 / 5) / √L := by gcongr
  have v2 : 8 * y2 * (Real.logb 2 (1 + y2) + 1 / 5) / √L ≤ 8 * y2 * (Real.logb 2 (1 + x) - 1 / 2 + 1 / 5) / √L := by gcongr
  have Λ0 : 0 ≤ Real.logb 2 (1 + x) := Real.logb_nonneg (by norm_num) (by linarith)
  have v3 : 8 * y1 * (Real.logb 2 (1 + x) - 1 / 2 + 1 / 5) / √L + 8 * y2 * (Real.logb 2 (1 + x) - 1 / 2 + 1 / 5) / √L + 8 * P.n (Q.S t).cells * Real.logb 2 (1 + x) / √L + 8 / 5 * (x / √L) ≤ 8 * x * (Real.logb 2 (1 + x) + 1 / 5) / √L := by
    have : 8 * x * (Real.logb 2 (1 + x) + 1 / 5) / √L - (8 * y1 * (Real.logb 2 (1 + x) - 1 / 2 + 1 / 5) / √L + 8 * y2 * (Real.logb 2 (1 + x) - 1 / 2 + 1 / 5) / √L + 8 * P.n (Q.S t).cells * Real.logb 2 (1 + x) / √L + 8 / 5 * (x / √L)) = (8 * Q.e t * Real.logb 2 (1 + x) + 12 / 5 * (y1 + y2)) / √L := by
      rw [ex]; ring
    have : 0 ≤ (8 * Q.e t * Real.logb 2 (1 + x) + 12 / 5 * (y1 + y2)) / √L := by positivity
    linarith
  linarith

end PlanarLayout
