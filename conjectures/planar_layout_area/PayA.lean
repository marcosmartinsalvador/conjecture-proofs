import conjectures.planar_layout_area.Jit

/-! Few wires: breaking a heavy train, and a jump in a heavy rectangle. -/

noncomputable section

namespace PlanarLayout

open Classical
open Jp (jtr)

/-- the middle of a list of numbers -/
theorem median {f : ℕ → ℝ} (h0 : ∀ t, 0 ≤ f t) {i j : ℕ} (hij : i < j) : ∃ t, i ≤ t ∧ t < j ∧ ∑ s ∈ Finset.Ico i t, f s ≤ 1 / 2 * ∑ s ∈ Finset.Ico i j, f s ∧ ∑ s ∈ Finset.Ico (t + 1) j, f s ≤ 1 / 2 * ∑ s ∈ Finset.Ico i j, f s := by
  have S0 : 0 ≤ ∑ s ∈ Finset.Ico i j, f s := Finset.sum_nonneg fun s _ => h0 s
  have hx : ∃ t, i ≤ t ∧ 1 / 2 * ∑ s ∈ Finset.Ico i j, f s ≤ ∑ s ∈ Finset.Ico i (t + 1), f s := by
    refine ⟨j - 1, by omega, ?_⟩
    rw [show j - 1 + 1 = j by omega]; linarith
  obtain ⟨h1, h2⟩ := Nat.find_spec hx
  have hm : Nat.find hx ≤ j - 1 := by
    refine Nat.find_min' hx ⟨by omega, ?_⟩
    rw [show j - 1 + 1 = j by omega]; linarith
  refine ⟨Nat.find hx, h1, by omega, ?_, ?_⟩
  · rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, Finset.Ico_self, Finset.sum_empty]; linarith
    · have := Nat.find_min hx (m := Nat.find hx - 1) (by omega)
      rw [show Nat.find hx - 1 + 1 = Nat.find hx by omega] at this
      by_contra h4
      exact this ⟨by omega, (not_le.1 h4).le⟩
  · have := Finset.sum_Ico_consecutive f (m := i) (n := Nat.find hx + 1) (k := j) (by omega) (by omega)
    linarith

/-- the new wires against the old need -/
theorem pay_num {ν ν' Γ G g' Y x x1 : ℝ} (ν0 : 0 ≤ ν) (ν'0 : 0 ≤ ν') (Γ0 : 0 ≤ Γ) (G0 : 0 ≤ G) (g0 : 0 ≤ g') (Y0 : 0 ≤ Y) (hg : g' ≤ G + Y) (hW : Γ * G ≤ 1 / 10 * ν) (hY : Γ * Y ≤ ν) (h1 : ν' ^ 2 ≤ ν ^ 2 + x) (h2 : ν' ≤ 11 / 10 * ν) (x0 : 0 ≤ x1) (h3 : 2 * ν * (ν' - ν) ≤ x1) :
    (ν' + Γ * g') ^ 2 ≤ (ν + Γ * G) ^ 2 + x + 1 / 10 * x1 + 4 * ν * (Γ * Y) := by
  have a1 : (ν' + Γ * g') ^ 2 ≤ (ν' + (Γ * G + Γ * Y)) ^ 2 := by
    have : Γ * g' ≤ Γ * G + Γ * Y := by rw [← mul_add]; gcongr
    gcongr
  obtain ⟨a, ha⟩ : ∃ a, a = Γ * G := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Γ * Y := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  rw [← ha, ← hy] at a1; rw [← ha] at hW ⊢; rw [← hy] at hY ⊢
  have a2 : 2 * (ν' - ν) * a ≤ 1 / 10 * x1 := by
    rcases le_total ν' ν with h | h
    · nlinarith
    · nlinarith
  have a3 : ν' * y ≤ 11 / 10 * ν * y := by gcongr
  have a4 : a * y ≤ 1 / 10 * ν * y := by gcongr
  have a5 : y * y ≤ ν * y := by gcongr
  have a6 : 0 ≤ ν * y := by positivity
  nlinarith

/-- breaking a train: the numbers -/
theorem breakA_num {L Γ lam M ζ n n' x e z G g' Q' Q : ℝ} (hL : 1 ≤ L) (Γ0 : 0 < Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (ζ0 : 0 ≤ ζ) (k1 : 5 * Γ * ζ * √L ≤ lam) (k2 : 5 * Γ * ζ ≤ M) (e0 : 0 ≤ e) (ex : e ≤ x) (xn : x ≤ n) (e1 : n' = n - e) (hn : 74 / 100 * n ≤ x) (x0 : 0 < x)
    (z0 : 0 ≤ z) (z2 : (z + 3) * √x ≤ ζ * (√L * e + x / √L)) (hW : Γ * G ≤ 1 / 10 * (lam * √n)) (n4 : 0 ≤ G) (n3 : 0 ≤ g') (G1 : g' ≤ G + (z + 2)) (c8 : Q' + 8 / 5 * (x / √L) ≤ Q) :
    (lam * √n' + Γ * g') ^ 2 + lam * M * Q' ≤ (lam * √n + Γ * G) ^ 2 + lam * M * Q := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have r2 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have q0 : 0 < √x := Real.sqrt_pos.2 x0
  have q2 : √x * √x = x := Real.mul_self_sqrt x0.le
  have n2 : 0 ≤ n := by linarith
  have n1 : 0 ≤ n' := by linarith
  have qn : √n ≤ 117 / 100 * √x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, pow_two (√x), q2]; linarith
  have qx : √x ≤ √n := Real.sqrt_le_sqrt xn
  have w1 : √L * e + x / √L ≤ 2 * √L * x := by
    have a1 : √L * e ≤ √L * x := by gcongr
    have a2 : x / √L ≤ √L * x := by
      rw [div_le_iff₀ r0]
      have : √L * x * √L = √L * √L * x := by ring
      rw [this, r2]; exact le_mul_of_one_le_left x0.le hL
    linarith
  have Y1 : Γ * (z + 2) ≤ lam * √n := by
    have a1 : (z + 3) * √x ≤ 2 * ζ * √L * √x * √x := by
      calc _ ≤ ζ * (√L * e + x / √L) := z2
        _ ≤ ζ * (2 * √L * x) := by gcongr
        _ = _ := by rw [mul_assoc _ (√x), q2]; ring
    have a2 := le_of_mul_le_mul_right a1 q0
    have a3 : 0 ≤ Γ * ζ * √L * √x := by positivity
    calc Γ * (z + 2) ≤ Γ * (2 * ζ * √L * √x) := by gcongr; linarith
      _ ≤ 5 * Γ * ζ * √L * √x := by linarith
      _ ≤ lam * √n := by gcongr
  have ν0 : 0 ≤ lam * √n := by positivity
  have s1 : (lam * √n') ^ 2 = (lam * √n) ^ 2 + -(lam ^ 2 * e) := by rw [mul_pow, mul_pow, Real.sq_sqrt n1, Real.sq_sqrt n2, e1]; ring
  have s2 : lam * √n' ≤ lam * √n := by
    have : √n' ≤ √n := Real.sqrt_le_sqrt (by linarith)
    gcongr
  have key := pay_num ν0 (by positivity) Γ0.le n4 n3 (by linarith) G1 hW Y1 s1.le (by linarith) le_rfl (by nlinarith)
  have c9 : lam * M * Q' + lam * M * (8 / 5 * (x / √L)) ≤ lam * M * Q := by
    rw [← mul_add]; gcongr
  have cost : 4 * (lam * √n) * (Γ * (z + 2)) ≤ lam ^ 2 * e + lam * M * (8 / 5 * (x / √L)) := by
    have a1 : (z + 2) * √x ≤ ζ * (√L * e + x / √L) := le_trans (by gcongr; linarith) z2
    have a2 : 0 ≤ ζ * (√L * e + x / √L) := by positivity
    calc 4 * (lam * √n) * (Γ * (z + 2)) ≤ 4 * (lam * (117 / 100 * √x)) * (Γ * (z + 2)) := by gcongr
      _ = 468 / 100 * lam * Γ * ((z + 2) * √x) := by ring
      _ ≤ 5 * lam * Γ * (ζ * (√L * e + x / √L)) := by gcongr; norm_num
      _ = lam * e * (5 * Γ * ζ * √L) + lam * (x / √L) * (5 * Γ * ζ) := by ring
      _ ≤ lam * e * lam + lam * (x / √L) * M := by gcongr
      _ ≤ _ := by
        have : 0 ≤ lam * M * (x / √L) := by positivity
        linarith
  linarith

/-- a jump: the numbers -/
theorem jumpA_num {L Γ lam M C0 η n n' m e Y w G g' Q' Q : ℝ} (hC : 1 ≤ C0) (hL : 1 ≤ L) (Γ0 : 0 < Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (η0 : 0 < η) (hη' : 3780 * η ≤ 1) (k1 : 4 * 10 ^ 9 * C0 * Γ * √L ≤ lam) (k2 : 10 ^ 11 * C0 * Γ ≤ M) (k3 : 11100 * η * lam ≤ M * √L)
    (mn : m ≤ n) (hn : 74 / 100 * n ≤ m) (m0 : 0 < m) (e3 : 0 ≤ e) (e2 : e ≤ 630 * η * m) (e5 : √L * e ≤ 504 * η * w) (e1 : n' = n + e) (w0 : 0 ≤ w) (w1 : w ≤ 3 * √L * m) (Y0 : 0 ≤ Y) (w3 : (Y + 1) * √m ≤ 10 ^ 9 * C0 * w)
    (hW : Γ * G ≤ 1 / 10 * (lam * √n)) (n4 : 0 ≤ G) (n3 : 0 ≤ g') (G1 : g' ≤ G + Y) (c8 : Q' + 1 / 10 * w ≤ Q) :
    (lam * √n' + Γ * g') ^ 2 + lam * M * Q' ≤ (lam * √n + Γ * G) ^ 2 + lam * M * Q := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have n2 : 0 ≤ n := by linarith
  have n1 : 0 ≤ n' := by linarith
  have q0 : 0 < √m := Real.sqrt_pos.2 m0
  have q2 : √m * √m = m := Real.mul_self_sqrt m0.le
  have qn : √n ≤ 117 / 100 * √m := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, pow_two (√m), q2]; linarith
  have qx : √m ≤ √n := Real.sqrt_le_sqrt mn
  have Y1 : Γ * Y ≤ lam * √n := by
    have a1 : (Y + 1) * √m ≤ 3 * 10 ^ 9 * C0 * √L * √m * √m := by
      calc _ ≤ 10 ^ 9 * C0 * w := w3
        _ ≤ 10 ^ 9 * C0 * (3 * √L * m) := by gcongr
        _ = _ := by rw [mul_assoc _ (√m), q2]; ring
    have a2 := le_of_mul_le_mul_right a1 q0
    have a3 : 0 ≤ C0 * Γ * √L * √m := by positivity
    calc Γ * Y ≤ Γ * (3 * 10 ^ 9 * C0 * √L * √m) := by gcongr; linarith
      _ ≤ 4 * 10 ^ 9 * C0 * Γ * √L * √m := by linarith
      _ ≤ lam * √n := by gcongr
  have ν0 : 0 ≤ lam * √n := by positivity
  have s1 : (lam * √n') ^ 2 = (lam * √n) ^ 2 + lam ^ 2 * e := by rw [mul_pow, mul_pow, Real.sq_sqrt n1, Real.sq_sqrt n2, e1]; ring
  have s2 : lam * √n' ≤ 11 / 10 * (lam * √n) := by
    have : √n' ≤ 11 / 10 * √n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt n2, e1]
      have : 630 * η * m ≤ 1 / 6 * m := mul_le_mul_of_nonneg_right (by linarith) m0.le
      linarith
    calc lam * √n' ≤ lam * (11 / 10 * √n) := by gcongr
      _ = _ := by ring
  have s3 : 2 * (lam * √n) * (lam * √n' - lam * √n) ≤ lam ^ 2 * e := by linarith [sq_nonneg (lam * √n' - lam * √n)]
  have key := pay_num ν0 (by positivity) Γ0.le n4 n3 Y0 G1 hW Y1 s1.le s2 (by positivity) s3
  have c9 : lam * M * Q' + lam * M * (1 / 10 * w) ≤ lam * M * Q := by
    rw [← mul_add]; gcongr
  have cost1 : 4 * (lam * √n) * (Γ * Y) ≤ lam * M * (1 / 20 * w) := by
    have a1 : Y * √m ≤ 10 ^ 9 * C0 * w := le_trans (by gcongr; linarith) w3
    calc 4 * (lam * √n) * (Γ * Y) ≤ 4 * (lam * (117 / 100 * √m)) * (Γ * Y) := by gcongr
      _ = 468 / 100 * lam * Γ * (Y * √m) := by ring
      _ ≤ 5 * lam * Γ * (10 ^ 9 * C0 * w) := by gcongr; norm_num
      _ = lam * (1 / 20 * w) * (10 ^ 11 * C0 * Γ) := by ring
      _ ≤ lam * (1 / 20 * w) * M := by gcongr
      _ = _ := by ring
  have cost2 : lam ^ 2 * e + 1 / 10 * (lam ^ 2 * e) ≤ lam * M * (1 / 20 * w) := by
    have a1 : lam ^ 2 * e * √L ≤ lam * M * w / 22 * √L := by
      calc lam ^ 2 * e * √L = lam ^ 2 * (√L * e) := by ring
        _ ≤ lam ^ 2 * (504 * η * w) := by gcongr
        _ = lam * w * (11100 * η * lam) * (504 / 11100) := by ring
        _ ≤ lam * w * (M * √L) * (504 / 11100) := by gcongr
        _ ≤ lam * M * w / 22 * √L := by
          have : 0 ≤ lam * w * M * √L := by positivity
          linarith
    have a2 := le_of_mul_le_mul_right a1 r0
    linarith
  linarith

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U Γ lam M c5 c η : ℝ}

/-- **Few wires, a heavy train.** -/
theorem breakA {B : Finset Itm} (h : Bag P L ζ U B) (hL : 1 ≤ L) (Γ0 : 0 < Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (ζ0 : 0 ≤ ζ) (k1 : 5 * Γ * ζ * √L ≤ lam) (k2 : 5 * Γ * ζ ≤ M)
    {Q : Trn} (hQ : Itm.t Q ∈ B) (hn : 74 / 100 * bN P B ≤ Q.sz P) (nL : 8 * L ≤ Q.sz P) (hW : Γ * bG P B ≤ 1 / 10 * (lam * √(bN P B)))
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  obtain ⟨oQ, uQ⟩ := h.ok _ hQ
  change Q.sz P ≤ U at uQ
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  obtain ⟨t, t1, t2, t3, t4⟩ := median (f := fun s => P.n (Q.S s).cells + Q.e s) (fun s => add_nonneg (P.n_nonneg _) (Q.e0 s)) oQ.ij
  obtain ⟨z, z0, z1, z2⟩ := oQ.br t t1 t2
  have z1 := z1 Q.i Q.j le_rfl t1 t2 le_rfl
  have z2 := z2 (Q.sz P) (by linarith) (le_max_left _ _)
  have p := train_pays (c5 := c5) hL oQ (by linarith) t1 t2 (t3.trans (by change _ * Q.sz P ≤ _; linarith [Q.sz_nonneg (P := P)])) (t4.trans (by change _ * Q.sz P ≤ _; linarith [Q.sz_nonneg (P := P)]))
  obtain ⟨b1, b2, b3, b4⟩ := Trn.brk_ok oQ uQ t1 t2
  obtain ⟨g1, g2⟩ := Trn.brk_num (c5 := c5) hL oQ t1 t2 z1
  obtain ⟨c1, -, c3, c4, c5', c6, c7⟩ := h.repl hQ b1 b2 b3 c5
  rw [← g2] at p
  have f := IH _ c1 c4
  rw [c3] at f
  refine f.up ?_
  have ex : Q.e t ≤ Q.sz P := by
    have := Finset.single_le_sum (f := fun s => P.n (Q.S s).cells + Q.e s) (s := Finset.Ico Q.i Q.j) (fun s _ => add_nonneg (P.n_nonneg _) (Q.e0 s)) (Finset.mem_Ico.2 ⟨t1, t2⟩)
    have n0 := P.n_nonneg (Q.S t).cells
    unfold Trn.sz
    linarith
  have xn : Q.sz P ≤ bN P B := Finset.single_le_sum (f := fun I : Itm => I.sz P) (fun I _ => I.sz_nonneg) hQ
  rw [b4] at c5'
  change _ = bN P B - Q.sz P + (Q.sz P - Q.e t) at c5'
  have c8 : bP P c5 L (B.erase (.t Q) ∪ Q.brk t) + 8 / 5 * (Q.sz P / √L) ≤ bP P c5 L B := by
    rw [c7]; change _ - Q.pot P L + _ + _ ≤ _
    linarith
  exact breakA_num hL Γ0 l0 hM ζ0 k1 k2 (Q.e0 t) ex xn (by linarith) hn (by linarith) z0 z2 hW (bG_nonneg B) (bG_nonneg _) (by rw [c6]; linarith) c8

/-- **Few wires, a heavy rectangle with a dense spot.** -/
theorem jumpA (hC : 1 ≤ C0) {B : Finset Itm} (h : Bag P L ζ U B) (hL : 1 ≤ L) (Γ0 : 0 < Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (η0 : 0 < η) (hζ : ζ = 1053 * C0 / η) {CL : ℝ} (hCL : 0 ≤ CL) (hη : 10080 * CL * η ≤ 1) (hη' : 3780 * η ≤ 1) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L)
    (k1 : 4 * 10 ^ 9 * C0 * Γ * √L ≤ lam) (k2 : 10 ^ 11 * C0 * Γ ≤ M) (k3 : 11100 * η * lam ≤ M * √L)
    {R Z : Rct} (hR : Itm.r R ∈ B) (hn : 74 / 100 * bN P B ≤ P.n R.cells) (nL : 8 * L ≤ P.n R.cells) (nc : c5 * L < P.n R.cells) (hW : Γ * bG P B ≤ 1 / 10 * (lam * √(bN P B)))
    (oZ : Z.Ok) (sZ : Z.cells ⊆ R.cells) (aZ : 300 ≤ Z.ar) (hZ : P.n R.cells / 2 ≤ P.n Z.cells) (mZ : ∀ S : Rct, S.Ok → S.cells ⊆ R.cells → S.cells.card < Z.cells.card → P.n S.cells < P.n R.cells / 2) (tiny : 691200 * Z.ar ≤ R.ar)
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  obtain ⟨oR, uR⟩ := h.ok _ hR
  change R.Ok at oR; change P.n R.cells ≤ U at uR
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  obtain ⟨p, k, T, S, F, J⟩ := jp_ex (P := P) hC oR oZ sZ aZ
  obtain ⟨m, hm⟩ : ∃ m, m = P.n R.cells := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; linarith
  have hU' : 8 * Real.logb 2 (1 + m) ≤ 2 * CL * L := by
    have : Real.logb 2 (1 + m) ≤ Real.logb 2 (1 + U) := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    linarith
  obtain ⟨p1, p2⟩ := J.pays (c5 := c5) hm hL (by linarith) (by linarith) η0.le hCL hη hη' hU' (by linarith [J.ak]) (by rw [hm]; exact hZ.trans (P.n_mono (J.H.ok k le_rfl).2.2)) (fun Q hQ => by rw [hm]; exact (mZ Q (J.f2 Q hQ).1 (J.Fsub hQ).2 (J.f2 Q hQ).2).le)
  obtain ⟨-, e2⟩ := J.sz_tr η0.le hL (nm := m) hm.ge
  obtain ⟨e3, e4⟩ := J.e_sum (η := η) (nm := m) η0.le hL m0.le
  obtain ⟨-, w1⟩ := J.cost_le hL (nm := m) hm.ge
  have w2 := J.wires_num hC hL (nm := m) (by linarith)
  obtain ⟨b1, b2, b3⟩ := J.items (U := U) sZ hC η0 (by linarith) hL (nm := m) (by linarith) (by linarith) (by linarith) uR hζ
  obtain ⟨g1, g2, g3⟩ := J.nums (L := L) (η := η) (nm := m) c5
  obtain ⟨c1, -, c3, c4, c5', c6, c7⟩ := h.repl hR b1 b2 b3 c5
  have f := IH _ c1 c4
  rw [c3] at f
  refine f.up ?_
  rw [g1] at c5'; rw [g3] at c7
  have E0 := J.H.en_nonneg
  have s0 := P.s_nonneg R.cells
  have A1 := oR.ar_pos
  have b0 : 0 ≤ P.s R.cells * √(m / R.ar) := by positivity
  have q00 : 0 ≤ m / √L := by positivity
  have w00 : 0 ≤ √L * en P R T S 0 k := by positivity
  have Y0 : 0 ≤ jW P k T S := by
    unfold jW
    have a1 := P.s_nonneg (T k).cells
    have a2 := (Rct.lg_ar (J.H.ok k le_rfl).1).2.2
    have a3 : 0 ≤ C0 := by linarith
    positivity
  have e5 := e4.trans (show 21 * η * (6 * (P.s R.cells * √(m / R.ar)) + 24 * (√L * en P R T S 0 k)) ≤ 504 * η * (P.s R.cells * √(m / R.ar) + √L * en P R T S 0 k + m / √L) by
    have a1 : 0 ≤ η * (P.s R.cells * √(m / R.ar)) := by positivity
    have a2 : 0 ≤ η * (m / √L) := by positivity
    linarith)
  have mn : m ≤ bN P B := by
    rw [hm]; exact Finset.single_le_sum (f := fun I : Itm => I.sz P) (fun I _ => I.sz_nonneg) hR
  change _ = bN P B - P.n R.cells + (P.n R.cells + _) at c5'
  have c8 : bP P c5 L (B.erase (.r R) ∪ jit P R k T S F L η m) + 1 / 10 * (P.s R.cells * √(m / R.ar) + √L * en P R T S 0 k + m / √L) ≤ bP P c5 L B := by
    rw [c7]; change _ - pot P c5 L R + _ + _ ≤ _
    linarith
  refine jumpA_num hC hL Γ0 l0 hM η0 hη' k1 k2 k3 mn (by rw [hm]; exact hn) m0 e3 e2 e5 (by linarith) (by linarith) w1 Y0 w2 hW (bG_nonneg B) (bG_nonneg _) ?_ c8
  rw [c6]; change _ - ((P.X R.cells : ℝ) + 1) + _ ≤ _; linarith

end PlanarLayout
