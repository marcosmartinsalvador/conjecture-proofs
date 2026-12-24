import conjectures.planar_layout_area.World

/-! `FA`: a set of nodes can be laid out in every frame of a square. From the quarters to the square. -/

noncomputable section

namespace PlanarLayout

open Reg

/-- the constants of a coarse world -/
structure Par (c th A eps Kf k : ℝ) : Prop where
  c0 : 0 < c
  c1 : c ≤ 1 / 4
  A1 : 1 ≤ A
  Ath : A ^ 2 ≤ th
  Ac : c * A ^ 2 ≤ 1
  e0 : 0 < eps
  e1 : 100 * A ^ 2 * eps ≤ lamOf c
  K0 : 0 ≤ Kf
  K1 : Kf ≤ 1 / 10 ^ 11
  k0 : 0 ≤ k
  k1 : 1000 * A * k ≤ 1

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {mk : Sym2 N → Mark} {c th A eps Kf k : ℝ}

theorem Par.k2 (P : Par c th A eps Kf k) : 100 * A * k ≤ 1 := by
  have := P.A1; have := P.k0; have := P.k1
  have : 0 ≤ A * k := by positivity
  linarith

theorem Par.lam (P : Par c th A eps Kf k) : 0 < lamOf c ∧ lamOf c ≤ c / 1000 ∧ lamOf c ≤ 1 / 4000 := by
  have h0 := P.c0
  have h1 := P.c1
  have h2 : c ^ 2 ≤ 1 := by nlinarith
  have : lamOf c = c * (c ^ 2 / 1000) := by unfold lamOf; ring
  have h3 : lamOf c ≤ c / 1000 := by rw [this]; nlinarith
  exact ⟨by unfold lamOf; positivity, h3, by linarith⟩

theorem Par.eps_le (P : Par c th A eps Kf k) : eps ≤ 1 / 10 ^ 5 := by
  have h1 := P.lam.2.2
  have h2 := P.e1
  have h3 : 1 ≤ A ^ 2 := one_le_pow₀ P.A1
  have h4 : 100 * eps ≤ 100 * A ^ 2 * eps := by nlinarith [P.e0]
  linarith

/-- the frame region is a near-rectangle -/
theorem Par.nr (P : Par c th A eps Kf k) {w : Fr} {l α : ℝ} (hl : 0 < l) (hP : w.Psi l ≤ (eps * l) ^ 2) (h1 : 1 ≤ A * α) (h2 : α ≤ A) : NR c th th (w.scale α).reg := by
  have he := P.e0
  have hA := P.A1
  have hc := P.c0
  have a0 : 0 < α := by by_contra h; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (neg_nonneg.2 (not_lt.1 h))]
  obtain ⟨L0, L1, L2⟩ := P.lam
  obtain ⟨e, hee⟩ : ∃ e, e = eps * l := ⟨_, rfl⟩
  rw [← hee] at hP
  have ee : 0 ≤ e := by rw [hee]; positivity
  have small : 300 * e ≤ l := by rw [hee]; have := P.eps_le; nlinarith
  have big0 : 100 * A ^ 2 * e ≤ lamOf c * l := by
    rw [hee]
    calc 100 * A ^ 2 * (eps * l) = 100 * A ^ 2 * eps * l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right P.e1 hl.le
  have F := Fr.scale_fl hP ee hl small hA h1 h2 (lam := lamOf c) (by nlinarith [mul_nonneg (sq_nonneg A) ee]) L0.le
  have Z := F.quad
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := Fr.corners hP ee
  have ia : 1 / α ≤ A := by rw [div_le_iff₀ a0]; exact h1
  have m : ∀ {a b C : ℝ}, |b - C| ≤ 3 * e → |a| ≤ e / 10 → |α * b - α * C| + |α * a| ≤ 4 * α * e := by
    intro a b C h h'
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos a0, ← mul_add]
    calc α * (|b - C| + |a|) ≤ α * (4 * e) := mul_le_mul_of_nonneg_left (by linarith) a0.le
      _ = _ := by ring
  have d : ∀ {a b C : ℝ}, |b - C| ≤ 3 * e → |a| ≤ e / 10 → |b / α - C / α| + |a / α| ≤ 4 * (1 / α) * e := by
    intro a b C h h'
    rw [← sub_div, abs_div, abs_div, abs_of_pos a0, ← add_div, div_le_iff₀ a0]
    calc |b - C| + |a| ≤ 4 * e := by linarith
      _ = _ := by field_simp
  have m1 : α * e ≤ A * e := mul_le_mul_of_nonneg_right h2 ee
  have m2 : 1 / α * e ≤ A * e := mul_le_mul_of_nonneg_right ia ee
  have p1 : 0 < 1 / α := by positivity
  have q1 : 0 ≤ α * e := by positivity
  have q2 : 0 ≤ 1 / α * e := by positivity
  have sl : ∀ y, α * w.x0 - 4 * α * e ≤ (w.scale α).reg.l y ∧ (w.scale α).reg.l y ≤ α * w.x0 + 4 * α * e := fun y =>
    bend_near (m (by rw [sub_self, abs_zero]; linarith) c8) (m c1 c8)
  have sr : ∀ y, α * (w.x0 + l) - 4 * α * e ≤ (w.scale α).reg.r y ∧ (w.scale α).reg.r y ≤ α * (w.x0 + l) + 4 * α * e := fun y =>
    bend_near (m (by rw [← sub_sub]; exact c2) c7) (m (by rw [← sub_sub]; exact c3) c7)
  have sb : ∀ y, w.y0 / α - 4 * (1 / α) * e ≤ (w.scale α).reg.b y ∧ (w.scale α).reg.b y ≤ w.y0 / α + 4 * (1 / α) * e := fun y =>
    bend_near (d (by rw [sub_self, abs_zero]; linarith) c9) (d c4 c9)
  have st : ∀ y, (w.y0 + l) / α - 4 * (1 / α) * e ≤ (w.scale α).reg.t y ∧ (w.scale α).reg.t y ≤ (w.y0 + l) / α + 4 * (1 / α) * e := fun y =>
    bend_near (d (by rw [← sub_sub]; exact c5) c10) (d (by rw [← sub_sub]; exact c6) c10)
  have W : α * (w.x0 + l) + 4 * α * e - (α * w.x0 - 4 * α * e) = α * (l + 8 * e) := by ring
  have W' : (w.y0 + l) / α + 4 * (1 / α) * e - (w.y0 / α - 4 * (1 / α) * e) = 1 / α * (l + 8 * e) := by field_simp; ring
  have big : 16 * (8 * A * e) ≤ c * (1 / A * l) := by
    have h3 : 100 * A ^ 2 * e ≤ c / 1000 * l := big0.trans (mul_le_mul_of_nonneg_right L1 hl.le)
    rw [show c * (1 / A * l) = c * l / A by ring, le_div_iff₀ (by linarith)]
    nlinarith [mul_pos hc hl]
  have i1 : 1 / A ≤ α := by rw [div_le_iff₀ (by linarith)]; linarith
  have i2 : 1 / A ≤ 1 / α := one_div_le_one_div_of_le a0 h2
  have le1 : ∀ {β : ℝ}, 1 / A ≤ β → 1 / A * l ≤ β * (l + 8 * e) := fun hβ => mul_le_mul hβ (by linarith) hl.le (le_trans (by positivity) hβ)
  have lp : 0 < l + 8 * e := by linarith
  have sqA : α ≤ A ^ 2 * (1 / α) := by
    rw [mul_one_div, le_div_iff₀ a0]
    nlinarith
  have sqA' : 1 / α ≤ A ^ 2 * α := by
    rw [div_le_iff₀ a0]
    calc (1 : ℝ) ≤ (A * α) ^ 2 := one_le_pow₀ h1
      _ = _ := by ring
  have cA : ∀ {u v : ℝ}, 0 < v → u ≤ A ^ 2 * v → c * u ≤ 2 * v := by
    intro u v hv h
    calc c * u ≤ c * (A ^ 2 * v) := mul_le_mul_of_nonneg_left h hc.le
      _ = c * A ^ 2 * v := by ring
      _ ≤ 1 * v := mul_le_mul_of_nonneg_right P.Ac hv.le
      _ ≤ 2 * v := by linarith
  refine ⟨α * w.x0 - 4 * α * e, α * (w.x0 + l) + 4 * α * e, w.y0 / α - 4 * (1 / α) * e, (w.y0 + l) / α + 4 * (1 / α) * e, 8 * A * e,
    ⟨Z.fl, Z.fr, Z.fb, Z.ft, fun y => ⟨(sl y).1, by linarith [(sl y).2]⟩, fun y => ⟨by linarith [(sr y).1], (sr y).2⟩, fun y => ⟨(sb y).1, by linarith [(sb y).2]⟩, fun y => ⟨by linarith [(st y).1], (st y).2⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [W]; positivity
  · rw [W']; positivity
  · rw [W]; exact big.trans (mul_le_mul_of_nonneg_left (le1 i1) hc.le)
  · rw [W']; exact big.trans (mul_le_mul_of_nonneg_left (le1 i2) hc.le)
  · rw [W, W', ← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (cA p1 sqA) lp.le
  · rw [W, W', ← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (cA a0 sqA') lp.le
  · rw [W, W', ← mul_assoc]; exact mul_le_mul_of_nonneg_right (sqA.trans (mul_le_mul_of_nonneg_right P.Ath p1.le)) lp.le
  · rw [W, W', ← mul_assoc]; exact mul_le_mul_of_nonneg_right (sqA'.trans (mul_le_mul_of_nonneg_right P.Ath a0.le)) lp.le

/-- `T` can be laid out in every frame of `Q` of small distortion and of area `a` or a little more. -/
def FA (G : Net N E) (mk : Sym2 N → Mark) (A eps Kf : ℝ) (Q : Sq) (T : Finset N) (a : ℝ) : Prop :=
  ∀ (α l : ℝ) (w : Fr), 1 ≤ A * α → α ≤ A → Q.L / 2 ≤ l → w.Psi l ≤ (eps * l) ^ 2 → a + Kf * w.Psi l ≤ w.area → Emb G T (w.scale α).reg (fun e => cpin Q (w.scale α) (mk e))

/-- facts about a stretched frame -/
theorem Par.geo (P : Par c th A eps Kf k) {w : Fr} {l α : ℝ} (hl : 0 < l) (hP : w.Psi l ≤ (eps * l) ^ 2) (h1 : 1 ≤ A * α) (h2 : α ≤ A) :
    0 < α ∧ (w.scale α).Fl (lamOf c) ∧ (w.scale α).Nr (α * w.x0) (w.y0 / α) (α * l) (l / α) := by
  have hA := P.A1
  have a0 : 0 < α := by by_contra h; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (neg_nonneg.2 (not_lt.1 h))]
  have ee : 0 ≤ eps * l := mul_nonneg P.e0.le hl.le
  have small : 300 * (eps * l) ≤ l := by have := P.eps_le; nlinarith
  exact ⟨a0, Fr.scale_fl hP ee hl small hA h1 h2 (by have := mul_le_mul_of_nonneg_right P.e1 hl.le; nlinarith [mul_nonneg (sq_nonneg A) ee]) P.lam.1.le, Fr.scale_nr hP ee hl small a0⟩

theorem Par.wide (P : Par c th A eps Kf k) {L l α : ℝ} (hl : 0 < l) (hL : L / 2 ≤ l) (h1 : 1 ≤ A * α) (h2 : α ≤ A) (a0 : 0 < α) : L ≤ 2 * A * (α * l) ∧ L ≤ 2 * A * (l / α) := by
  constructor
  · nlinarith
  · rw [← mul_div_assoc, le_div_iff₀ a0]
    calc L * α ≤ (2 * l) * α := by gcongr; linarith
      _ ≤ (2 * l) * A := by gcongr
      _ = _ := by ring

/-- area of the region of a frame -/
theorem Par.area (P : Par c th A eps Kf k) {w : Fr} {l α : ℝ} (hl : 0 < l) (hP : w.Psi l ≤ (eps * l) ^ 2) (h1 : 1 ≤ A * α) (h2 : α ≤ A) : (w.scale α).reg.area = w.area := by
  obtain ⟨a0, F, H⟩ := P.geo hl hP h1 h2
  rw [← Fr.scale_area w a0]
  have w0 := H.w0
  have h0 := H.h0
  have b0 := abs_le.1 H.x0; have b1 := abs_le.1 H.x2; have b2 := abs_le.1 H.x4; have b3 := abs_le.1 H.x6
  have c0 := abs_le.1 H.y0; have c1 := abs_le.1 H.y2; have c2 := abs_le.1 H.y4; have c3 := abs_le.1 H.y6
  have d0 := H.al; have d1 := H.be; have d2 := H.ga; have d3 := H.ze
  refine Fr.reg_area F P.lam.1.le (by linarith [P.lam.2.2]) (u := α * w.x0 + α * l / 2) (v := w.y0 / α + l / α / 2) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- a set that fits everywhere fits in frames -/
theorem Par.emb (P : Par c th A eps Kf k) {Q : Sq} {T : Finset N} (B : Bor G mk A k Q T) (hL : 0 < Q.L) {b : ℝ} (hF : Fits G c th th ∅ T b) {w : Fr} {l α : ℝ} (hP : w.Psi l ≤ (eps * l) ^ 2) (h1 : 1 ≤ A * α) (h2 : α ≤ A)
    (l1 : Q.L / 2 ≤ l) (hb : b ≤ w.area) : Emb G T (w.scale α).reg (fun e => cpin Q (w.scale α) (mk e)) := by
  have hl : 0 < l := by linarith
  obtain ⟨a0, F, H⟩ := P.geo hl hP h1 h2
  obtain ⟨w1, w2⟩ := P.wide hl l1 h1 h2 a0
  exact hF _ (P.nr hl hP h1 h2) (by simp) (by rw [P.area hl hP h1 h2]; exact hb) _ (B.good hL P.A1 P.k2 F P.lam.1.le (by linarith [P.lam.2.2]) H w1 w2)

theorem Par.leafA (P : Par c th A eps Kf k) {Q : Sq} {T : Finset N} (B : Bor G mk A k Q T) (hL : 0 < Q.L) {a : ℝ} (hF : Fits G c th th ∅ T a) : FA G mk A eps Kf Q T a := by
  intro α l w h1 h2 l1 hP hX
  exact P.emb B hL hF hP h1 h2 l1 (by have := mul_nonneg P.K0 (w.Psi_nonneg l); linarith)

/-- **From the quarters to the square.** -/
theorem Par.stepA (P : Par c th A eps Kf k) {Q : Sq} {S : Bool × Bool → Finset N} {T : Finset N} (hT : ∀ x, x ∈ T ↔ ∃ i, x ∈ S i) (hS : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hL : 0 < Q.L) (B : Bor G mk A k Q T) (Bk : ∀ i, Bor G mk A k (Q.kid i.1 i.2) (S i)) {a : Bool → Bool → ℝ} {d aT b : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ eps / 10 ^ 5)
    (ha : ∀ r u r' u', |a r u - a r' u'| ≤ d * Q.L ^ 2) (hA : ∀ i, FA G mk A eps Kf (Q.kid i.1 i.2) (S i) (a i.1 i.2)) (hF : Fits G c th th ∅ T b)
    (h1 : Fr.sum4 a + Kf * (2 * 10 ^ 8 * d ^ 2 * Q.L ^ 2) ≤ aT) (h2 : b ≤ aT + Kf * (eps ^ 2 * Q.L ^ 2 / 16)) : FA G mk A eps Kf Q T aT := by
  intro α l w α1 α2 l1 hP hX
  have hl : 0 < l := by linarith
  have he := P.e0
  have hK := P.K0
  by_cases small : w.Psi l ≤ (eps * l) ^ 2 / 4
  · have L1 : Q.L ^ 2 ≤ 4 * l ^ 2 := by nlinarith
    have e5 := P.eps_le
    have l2 : 0 < l ^ 2 := by positivity
    -- the differences of the needs, in units of the frame
    obtain ⟨d', hd'⟩ : ∃ d', d' = d * Q.L ^ 2 / l ^ 2 := ⟨_, rfl⟩
    have e1 : d' * l ^ 2 = d * Q.L ^ 2 := by rw [hd']; field_simp
    have d0 : 0 ≤ d' := by rw [hd']; positivity
    have d1 : d' ≤ 4 * d := by rw [hd', div_le_iff₀ l2]; nlinarith
    have dd : d' ^ 2 * l ^ 2 * (2 * 10 ^ 6) ≤ 2 * 10 ^ 8 * d ^ 2 * Q.L ^ 2 := by
      calc d' ^ 2 * l ^ 2 * (2 * 10 ^ 6) = d' * (d' * l ^ 2) * (2 * 10 ^ 6) := by ring
        _ ≤ (4 * d) * (d * Q.L ^ 2) * (2 * 10 ^ 6) := by rw [e1]; gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg Q.L)]
    have hP' : w.Psi l ≤ (l / 10000) ^ 2 := hP.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
    obtain ⟨s, tL, tR, hst⟩ := Fr.step (z := w) (K := Kf) (d := d') hl hP' hK P.K1 a d0 (by linarith)
      (fun r u r' u' => (ha r u r' u').trans e1.ge) (by
        have := mul_le_mul_of_nonneg_left dd hK
        have e : Kf * (2 * 10 ^ 6 * d' ^ 2 * l ^ 2) = Kf * (d' ^ 2 * l ^ 2 * (2 * 10 ^ 6)) := by ring
        rw [e]; linarith)
    have hd2 : d' ^ 2 ≤ 16 * (eps ^ 2 / 10 ^ 10) := by
      calc d' ^ 2 ≤ (4 * (eps / 10 ^ 5)) ^ 2 := pow_le_pow_left₀ d0 (by linarith) 2
        _ = _ := by ring
    have kP : ∀ r u, (w.kid s tL tR r u).Psi (l / 2) ≤ (eps * (l / 2)) ^ 2 := by
      intro r u
      refine (hst r u).2.trans ?_
      have : 2 * 10 ^ 6 * d' ^ 2 * l ^ 2 ≤ 2 * 10 ^ 6 * (16 * (eps ^ 2 / 10 ^ 10)) * l ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by norm_num)) (sq_nonneg _)
      have e : (eps * l) ^ 2 = eps ^ 2 * l ^ 2 := by ring
      have p0 : 0 ≤ eps ^ 2 * l ^ 2 := by positivity
      rw [e] at small
      calc _ ≤ 1 / 2 * (eps ^ 2 * l ^ 2 / 4) + 2 * 10 ^ 6 * (16 * (eps ^ 2 / 10 ^ 10)) * l ^ 2 := by linarith
        _ ≤ _ := by nlinarith
    obtain ⟨a0, F, H⟩ := P.geo hl hP α1 α2
    obtain ⟨w1, w2⟩ := P.wide hl l1 α1 α2 a0
    have l2' : 0 < l / 2 := by linarith
    have hel : 0 ≤ eps * (l / 2) := by positivity
    have eel : eps * (l / 2) / 10 ≤ l / 100 := by nlinarith
    have s1 : |s| ≤ l / 100 := (Fr.corners (kP false false) hel).2.2.2.2.2.2.1.trans eel
    have s2 : |tL| ≤ l / 100 := (Fr.corners (kP false false) hel).2.2.2.2.2.2.2.2.2.trans eel
    have s3 : |tR| ≤ l / 100 := (Fr.corners (kP true true) hel).2.2.2.2.2.2.2.2.1.trans eel
    have A0 : 0 < A := by linarith [P.A1]
    have nn : ∀ {l' : ℝ} {m : Mark}, 0 < m.q → (m.n : ℝ) + 1 ≤ m.q / (4 * A) → Q.L ≤ 2 * A * l' → (m.n : ℝ) + 1 ≤ m.q * l' / (2 * Q.L) := by
      intro l' m hq hn hl
      refine hn.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc m.q * (2 * Q.L) ≤ m.q * (2 * (2 * A * l')) := by gcongr
        _ = _ := by ring
    refine quad_emb (s := α * s) (tL := tL / α) (tR := tR / α) hT hS hL F ?_ P.lam.1.le (by linarith [P.lam.2.2]) H ?_ ?_ ?_ ?_ (fun i => (Bk i).on) B.on ?_
    · intro r u
      rw [Fr.scale_kid]
      exact (P.geo l2' (kP r u) α1 α2).2.1
    · rw [abs_mul, abs_of_pos a0]; nlinarith
    · rw [abs_div, abs_of_pos a0, div_right_comm]; gcongr
    · rw [abs_div, abs_of_pos a0, div_right_comm]; gcongr
    · intro i e he
      have q1 := (Bk i).q0 e he
      have q2 := (Bk i).nq e he
      exact ⟨q1, nn q1 q2 w1, nn q1 q2 w2⟩
    · intro i
      rw [Fr.scale_kid]
      exact hA i α (l / 2) _ α1 α2 (by show Q.L / 2 / 2 ≤ _; linarith) (kP i.1 i.2) (hst i.1 i.2).1
  · refine P.emb B hL hF hP α1 α2 l1 (h2.trans (le_trans ?_ hX))
    have : eps ^ 2 * Q.L ^ 2 / 16 ≤ w.Psi l := by
      have : Q.L ^ 2 ≤ 4 * l ^ 2 := by nlinarith
      calc eps ^ 2 * Q.L ^ 2 / 16 ≤ eps ^ 2 * (4 * l ^ 2) / 16 := by gcongr
        _ = (eps * l) ^ 2 / 4 := by ring
        _ ≤ _ := (not_le.1 small).le
    linarith [mul_le_mul_of_nonneg_left this hK]

end PlanarLayout
