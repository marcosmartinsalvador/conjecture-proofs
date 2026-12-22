import conjectures.tree_drawing_area.Fill
import conjectures.tree_drawing_area.Final

/-! Sections 1 and 6 of PROOF.md: the main induction on the area of the strip. -/

namespace TreeDrawingArea

open Filter Real

/-- the statement (P) for strips of area less than `A` -/
def HypP (V : Type*) (C0 A : ℝ) : Prop :=
  ∀ (p : V × List (Tr V)) (K : Cat V) (z : V) (l : List (Tr V)) (L h : ℕ),
    (vsP (p :: K ++ [(z, l)])).Nodup → 32 ≤ h → h ≤ L → L ≤ h ^ 4 → (L : ℝ) * h < A →
    gm (C0 * wP (p :: K ++ [(z, l)])) ≤ L * h → ChainOK p K z l L h

variable {V : Type*}

theorem wT_le_wP {K : Cat V} {q : V × List (Tr V)} (hq : q ∈ K) {s : Tr V} (hs : s ∈ q.2) :
    wT s ≤ wP K := by
  induction K with
  | nil => simp at hq
  | cons p K ih =>
    rw [wP_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · have := wT_le_wF hs; omega
    · have := ih hq; omega

theorem pow4_le (h : ℕ) (hh : 32 ≤ h) : h ^ 4 ≤ 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have h2 : 32 * n ^ 3 ≤ n ^ 4 := by
        have := Nat.mul_le_mul_right (n ^ 3) hn
        calc 32 * n ^ 3 ≤ n * n ^ 3 := this
          _ = n ^ 4 := by ring
      have h3 : 32 * n ^ 2 ≤ n ^ 3 := by
        have := Nat.mul_le_mul_right (n ^ 2) hn
        calc 32 * n ^ 2 ≤ n * n ^ 2 := this
          _ = n ^ 3 := by ring
      have h4 : 32 * n ≤ n ^ 2 := by nlinarith
      have e : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
      omega
    rw [pow_succ 2 n]; omega

/-- low strips: the standard drawing -/
theorem low_star {C0 : ℝ} (hC : 1 ≤ C0) {l h : ℕ} (hh : 32 ≤ h) (hhC : (h : ℝ) ≤ C0)
    (hl : l ≤ h ^ 4) {a : V} {F : List (Tr V)} (hn : (a :: vsF F).Nodup)
    (hg : gm (C0 * (1 + wF F)) ≤ l * h) : BoxOK a F l h := by
  have hw : (0 : ℝ) ≤ wF F := by positivity
  have h1 : (1 : ℝ) ≤ C0 * (1 + wF F) := by nlinarith
  have h2 := (gm_ge h1).trans hg
  have h3 : (l : ℝ) * h ≤ l * C0 := mul_le_mul_of_nonneg_left hhC (by positivity)
  have h4 : 1 + (wF F : ℝ) ≤ l := by
    have : C0 * (1 + (wF F : ℝ)) ≤ C0 * l := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h5 : 1 + wF F ≤ l := by exact_mod_cast h4
  have h6 := pow4_le h hh
  obtain ⟨c, k1, k2⟩ := (base_fill h).1 a F hn (fun s hs => by have := wT_le_wF hs; omega) h le_rfl
  exact k1.mono (by omega) le_rfl

theorem low_chain {C0 : ℝ} (hC : 1 ≤ C0) {l h : ℕ} (hh : 32 ≤ h) (hhC : (h : ℝ) ≤ C0)
    (hl : l ≤ h ^ 4) {p : V × List (Tr V)} {K : Cat V} {z : V} {F : List (Tr V)}
    (hn : (vsP (p :: K ++ [(z, F)])).Nodup)
    (hg : gm (C0 * wP (p :: K ++ [(z, F)])) ≤ l * h) : ChainOK p K z F l h := by
  have e : wP (p :: K ++ [(z, F)]) = wP (p :: K) + (1 + wF F) := by rw [wP_append]; simp
  have hw : (1 : ℝ) ≤ wP (p :: K ++ [(z, F)]) := by
    exact_mod_cast (by omega : 1 ≤ wP (p :: K ++ [(z, F)]))
  have h1 : (1 : ℝ) ≤ C0 * wP (p :: K ++ [(z, F)]) := by nlinarith
  have h2 := (gm_ge h1).trans hg
  have h3 : (l : ℝ) * h ≤ l * C0 := mul_le_mul_of_nonneg_left hhC (by positivity)
  have h4 : (wP (p :: K ++ [(z, F)]) : ℝ) ≤ l := by
    have : C0 * (wP (p :: K ++ [(z, F)]) : ℝ) ≤ C0 * l := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h5 : wP (p :: K ++ [(z, F)]) ≤ l := by exact_mod_cast h4
  have h6 := pow4_le h hh
  obtain ⟨n1, n2, _⟩ := nodup_vsP_append hn
  obtain ⟨c, k1, k2⟩ := (base_fill h).2 (p :: K) (by simp) n1
    (fun q hq s hs => by have := wT_le_wP hq hs; omega) h le_rfl
  obtain ⟨c', k3, k4⟩ := (base_fill h).1 z F (by simpa using n2)
    (fun s hs => by have := wT_le_wF hs; omega) h le_rfl
  exact ChainOK.of_path hn k1 k3 (by omega)

/-- the pieces for a high strip, from the statements for smaller strips -/
theorem pieces {C0 A : ℝ} (hC : 1 ≤ C0)
    (hbig : ∀ D : ℝ, 1 ≤ D → C0 ≤ D ^ (1.85 : ℝ) → Big D) {h d l : ℕ} (H : BigH h) (H' : FinH h)
    (hCh : C0 ≤ h) (hyp : Hyp V C0 A) (hypP : HypP V C0 A) (hd : h ≤ 2 * d) (hd' : d ≤ h)
    (hdh : (d : ℝ) < h) (hhl : h ≤ l) (hA : A = (l : ℝ) * h) {Xt : ℝ}
    (hXt : (2 - (h : ℝ) ^ (-0.019 : ℝ)) / d * Xt + ((h : ℝ) ^ (0.25 : ℝ) + 2) ≤ l) :
    Pieces V C0 ((2 - (h : ℝ) ^ (-0.019 : ℝ)) / d) ((h : ℝ) ^ (0.25 : ℝ) + 2)
      ((h : ℝ) ^ (1.3 : ℝ)) ((h : ℝ) ^ (1.34 : ℝ)) Xt d h := by
  have h1 := H.one
  have h0 : (0 : ℝ) < h := by linarith
  have rp : ∀ a b : ℝ, (h : ℝ) ^ a * (h : ℝ) ^ b = (h : ℝ) ^ (a + b) :=
    fun a b => (rpow_add h0 a b).symm
  have ps : ∀ a : ℝ, 0 < (h : ℝ) ^ a := fun a => rpow_pos_of_pos h0 a
  have mo : ∀ a b : ℝ, a ≤ b → (h : ℝ) ^ a ≤ (h : ℝ) ^ b :=
    fun a b hab => rpow_le_rpow_of_exponent_le h1 hab
  have e1 : (h : ℝ) = (h : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
  have hdR : (h : ℝ) ≤ 2 * d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hhlR : (h : ℝ) ≤ l := by exact_mod_cast hhl
  have hy1 : (h : ℝ) ^ (-0.019 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hlam : 0 ≤ (2 - (h : ℝ) ^ (-0.019 : ℝ)) / d := div_nonneg (by linarith) hd0.le
  obtain ⟨lam, hl⟩ : ∃ lam, lam = (2 - (h : ℝ) ^ (-0.019 : ℝ)) / d := ⟨_, rfl⟩
  have hld : lam * d = 2 - (h : ℝ) ^ (-0.019 : ℝ) := by rw [hl]; field_simp
  rw [← hl] at hXt hlam ⊢
  have p25 := ps 0.25
  have hA1 : (h : ℝ) * h ≤ A := by rw [hA]; exact mul_le_mul_of_nonneg_right hhlR h0.le
  refine ⟨?_, ?_, by linarith, hlam, by linarith, ps _, ?_⟩
  · intro v F hn hF hx
    have hx0 : 0 ≤ C0 * (wF F : ℝ) := by positivity
    have hlx : 0 ≤ lam * (C0 * wF F) := mul_nonneg hlam hx0
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈lam * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ)⌉₊ := ⟨_, rfl⟩
    have L1 : lam * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ) ≤ L := by rw [hL]; exact Nat.le_ceil _
    have L2 : (L : ℝ) < lam * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ) + 1 := by
      rw [hL]; exact Nat.ceil_lt_add_one (by linarith)
    refine ⟨L, ?_, by linarith⟩
    have L3 : (L : ℝ) < l := by
      have := mul_le_mul_of_nonneg_left hx hlam
      linarith
    refine star_box hC hbig H hCh hyp hd hd' hA1 ?_ (by linarith) hn
      (fun t ht => (hF t ht).le.trans (mo _ _ (by norm_num))) ?_
    · rw [hA]
      have : 0 ≤ (L : ℝ) := by positivity
      exact mul_lt_mul L3 hdh.le hd0 (by linarith)
    · have := mul_le_mul_of_nonneg_right L1 hd0.le
      have e : (lam * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ)) * d =
          lam * d * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ) * d := by ring
      rw [e, hld] at this
      exact this
  · intro p K z F G hn hG hG' hx1 hx
    generalize hwP : wP (p :: K ++ [(z, F)]) = w at *
    have hw1 : (1 : ℝ) ≤ w := by
      have : 1 ≤ w := by rw [← hwP, wP_append]; simp; omega
      exact_mod_cast this
    have hX1 : 1 ≤ C0 * (w : ℝ) := by nlinarith
    have hX0 : 0 < C0 * (w : ℝ) := by linarith
    have hlx : 0 ≤ lam * (C0 * w) := mul_nonneg hlam hX0.le
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈lam * (C0 * w) + (h : ℝ) ^ (0.25 : ℝ)⌉₊ := ⟨_, rfl⟩
    have L1 : lam * (C0 * w) + (h : ℝ) ^ (0.25 : ℝ) ≤ L := by rw [hL]; exact Nat.le_ceil _
    have L2 : (L : ℝ) < lam * (C0 * w) + (h : ℝ) ^ (0.25 : ℝ) + 1 := by
      rw [hL]; exact Nat.ceil_lt_add_one (by linarith)
    refine ⟨L, PathOK.of_chain ?_, by linarith⟩
    have hGR : (d : ℝ) ≤ G := by exact_mod_cast hG
    have hGR' : (G : ℝ) ≤ h := by exact_mod_cast hG'
    -- the strip is narrow
    have L3 : (L : ℝ) ≤ h / 2 := by
      have q1 : lam * (C0 * w) * d ≤ 2 * (h : ℝ) ^ (1.34 : ℝ) := by
        have e : lam * (C0 * w) * d = lam * d * (C0 * w) := by ring
        rw [e, hld]
        exact mul_le_mul (by have := ps (-0.019); linarith) hx1 hX0.le (by norm_num)
      have q2 : (h : ℝ) ^ (0.34 : ℝ) * h = (h : ℝ) ^ (1.34 : ℝ) := by
        nth_rw 2 [e1]; rw [rp]; norm_num
      have q3 : lam * (C0 * w) ≤ 4 * (h : ℝ) ^ (0.34 : ℝ) := by
        have : lam * (C0 * w) * d ≤ 4 * (h : ℝ) ^ (0.34 : ℝ) * d := by
          have := mul_le_mul_of_nonneg_left hdR (ps 0.34).le
          linarith
        exact le_of_mul_le_mul_right this hd0
      have q4 := mo 0.25 0.34 (by norm_num)
      have q5 : 1 ≤ (h : ℝ) ^ (0.34 : ℝ) := one_le_rpow h1 (by norm_num)
      have := H'.c6
      linarith
    have b1 := H.b1
    refine hypP p K z F G L hn ?_ ?_ ?_ ?_ ?_
    · exact_mod_cast (by linarith : (32 : ℝ) ≤ L)
    · exact_mod_cast (by linarith : (L : ℝ) ≤ G)
    · have e : ((h : ℝ) ^ (0.25 : ℝ)) ^ 4 = h := by
        rw [← rpow_natCast, ← rpow_mul h0.le]; norm_num
      have : ((h : ℝ) ^ (0.25 : ℝ)) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ p25.le (by linarith) 4
      rw [e] at this
      exact_mod_cast hGR'.trans this
    · refine lt_of_lt_of_le ?_ hA1
      have h3 : (G : ℝ) * L ≤ h * (h / 2) := mul_le_mul hGR' L3 (by positivity) h0.le
      have : 0 < (h : ℝ) * h := by positivity
      linarith
    · rw [hwP]
      have hz : (h : ℝ) ^ (-0.019 : ℝ) ≤ (C0 * (w : ℝ)) ^ (-0.01 : ℝ) := by
        have := rpow_le_rpow_of_nonpos hX0 hx1 (by norm_num : (-0.01 : ℝ) ≤ 0)
        rw [← rpow_mul h0.le] at this
        refine le_trans (mo _ _ (by norm_num)) this
      have q1 : gm (C0 * w) ≤ lam * d * (C0 * w) := by
        rw [hld]; unfold gm; rw [rpow99 hX0]
        have := mul_le_mul_of_nonneg_left hz hX0.le
        linarith
      have q2 : lam * (C0 * w) * d ≤ L * G :=
        mul_le_mul (by linarith) hGR hd0.le (by positivity)
      linarith
  · have q1 := H'.c5
    have q2 := mo 1 1.3 (by norm_num)
    rw [← e1] at q2
    linarith

/-- the statement for one strip, from smaller strips -/
theorem step {C0 : ℝ} (hC : 1 ≤ C0)
    (hbig : ∀ D : ℝ, 1 ≤ D → C0 ≤ D ^ (1.85 : ℝ) → Big D)
    (hbigH : ∀ h : ℝ, C0 ≤ h → BigH h ∧ FinH h) {h l : ℕ} (hCh : C0 ≤ h) (hhl : h ≤ l)
    (hl4 : l ≤ h ^ 4) (hyp : Hyp V C0 ((l : ℝ) * h)) (hypP : HypP V C0 ((l : ℝ) * h)) :
    (∀ (a : V) (F : List (Tr V)), (a :: vsF F).Nodup → gm (C0 * (1 + wF F)) ≤ l * h →
      BoxOK a F l h) ∧
    (∀ (p : V × List (Tr V)) (K : Cat V) (z : V) (F : List (Tr V)),
      (vsP (p :: K ++ [(z, F)])).Nodup → gm (C0 * wP (p :: K ++ [(z, F)])) ≤ l * h →
      ChainOK p K z F l h) := by
  obtain ⟨H, H'⟩ := hbigH h hCh
  have h1 := H.one
  have h0 : (0 : ℝ) < h := by linarith
  have h0' : h ≠ 0 := by rintro rfl; norm_num at h0
  obtain ⟨t, ht⟩ : ∃ t, t = 5 * (Nat.log 2 h + 1) := ⟨_, rfl⟩
  have t1 : (t : ℝ) ≤ (h : ℝ) ^ (0.001 : ℝ) := by
    refine le_trans ?_ H'.c7
    rw [ht]; push_cast
    have := Real.natLog_le_logb h 2
    push_cast at this
    linarith
  have t2 : 2 * t ≤ h := by
    have := H'.c8
    exact_mod_cast (by linarith : 2 * (t : ℝ) ≤ h)
  have t3 : h ^ 5 < 2 ^ t := by
    have h2 : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by norm_num) h
    have := Nat.pow_lt_pow_left h2 (by norm_num : 5 ≠ 0)
    rwa [← pow_mul, mul_comm (Nat.log 2 h + 1) 5, ← ht] at this
  have t4 : 0 < t := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = h - t := ⟨_, rfl⟩
  have hdR : (d : ℝ) = h - t := by rw [hd]; push_cast [show t ≤ h by omega]; ring
  have hhlR : (h : ℝ) ≤ l := by exact_mod_cast hhl
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have ht0' : (0 : ℝ) < t := by exact_mod_cast t4
  have hd0 : (0 : ℝ) < d := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have hy1 : (h : ℝ) ^ (-0.019 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hX0 : 0 < (h : ℝ) ^ (1.3 : ℝ) := rpow_pos_of_pos h0 _
  have hB : 0 < (h : ℝ) ^ (0.25 : ℝ) + 2 := by have := rpow_pos_of_pos h0 0.25; linarith
  have hlam : 0 ≤ (2 - (h : ℝ) ^ (-0.019 : ℝ)) / d := div_nonneg (by linarith) hd0.le
  -- weights are small
  have small : ∀ w : ℕ, 1 ≤ w → gm (C0 * w) ≤ l * h → w < 2 ^ t := by
    intro w hw hg
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have k1 : 1 ≤ C0 * (w : ℝ) := by nlinarith
    have k2 := (gm_ge k1).trans hg
    have k3 : (w : ℝ) ≤ l * h := by nlinarith
    have k4 : w ≤ l * h := by exact_mod_cast k3
    have k5 : l * h ≤ h ^ 5 := by
      rw [pow_succ]; exact Nat.mul_le_mul_right h hl4
    omega
  -- the estimate
  have fin : ∀ X : ℝ, 1 ≤ X → gm X ≤ l * h →
      Pieces V C0 ((2 - (h : ℝ) ^ (-0.019 : ℝ)) / d) ((h : ℝ) ^ (0.25 : ℝ) + 2)
        ((h : ℝ) ^ (1.3 : ℝ)) ((h : ℝ) ^ (1.34 : ℝ)) X d h ∧
      (2 - (h : ℝ) ^ (-0.019 : ℝ)) / d * X +
        ((h : ℝ) ^ (0.25 : ℝ) + 2) * (5 * (t + 1) * (X / (h : ℝ) ^ (1.3 : ℝ)) + 2) ≤ l := by
    intro X hX hg
    have k1 := final_bound H H' ht0 t1 hdR hhlR hX hg
    refine ⟨pieces hC hbig H H' hCh hyp hypP (by omega) (by omega) (by linarith) hhl rfl ?_, k1⟩
    refine le_trans ?_ k1
    have k2 : 0 ≤ X / (h : ℝ) ^ (1.3 : ℝ) := by positivity
    have k3 : 0 ≤ 5 * ((t : ℝ) + 1) * (X / (h : ℝ) ^ (1.3 : ℝ)) := by positivity
    have k4 := mul_le_mul_of_nonneg_left
      (by linarith : 1 ≤ 5 * ((t : ℝ) + 1) * (X / (h : ℝ) ^ (1.3 : ℝ)) + 2) hB.le
    linarith
  generalize (2 - (h : ℝ) ^ (-0.019 : ℝ)) / d = lam at *
  generalize (h : ℝ) ^ (0.25 : ℝ) + 2 = B at *
  generalize (h : ℝ) ^ (1.3 : ℝ) = X0 at *
  constructor
  · intro a F hn hg
    have hw0 : (0 : ℝ) ≤ wF F := by positivity
    obtain ⟨P, k1⟩ := fin (C0 * (1 + wF F)) (by nlinarith) hg
    have hs := small (1 + wF F) (by omega) (by push_cast; exact hg)
    obtain ⟨c, j1, j2, _⟩ := (fill P t).1 a F hn
      (fun s hs' => by have := wT_le_wF hs'; omega) h (by omega) le_rfl (by linarith)
    refine j1.mono ?_ le_rfl
    have q1 : C0 * (wF F : ℝ) / X0 ≤ C0 * (1 + wF F) / X0 :=
      div_le_div_of_nonneg_right (by linarith) hX0.le
    have q2 : 0 ≤ C0 * (wF F : ℝ) / X0 := by positivity
    have q3 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 5 * ((t : ℝ) + 1))
    have q4 : B * (1 + (5 * t + 1) * (C0 * wF F / X0)) ≤
        B * (5 * (t + 1) * (C0 * (1 + wF F) / X0) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hB.le
    have q5 : lam * (C0 * wF F) ≤ lam * (C0 * (1 + wF F)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam
    exact_mod_cast (by linarith : (c : ℝ) ≤ l)
  · intro p K z F hn hg
    have e : wP (p :: K ++ [(z, F)]) = wP (p :: K) + (1 + wF F) := by rw [wP_append]; simp
    have eR : C0 * (wP (p :: K ++ [(z, F)]) : ℝ) = C0 * wP (p :: K) + (C0 + C0 * wF F) := by
      rw [e]; push_cast; ring
    have hs := small _ (by omega : 1 ≤ wP (p :: K ++ [(z, F)])) hg
    have hw0 : 0 ≤ C0 * (wF F : ℝ) := by positivity
    have hw1 : 0 ≤ C0 * (wP (p :: K) : ℝ) := by positivity
    obtain ⟨P, k1⟩ := fin (C0 * wP (p :: K ++ [(z, F)])) (by linarith) hg
    obtain ⟨n1, n2, _⟩ := nodup_vsP_append hn
    obtain ⟨c, j1, j2, _⟩ := (fill P t).2 _ (p :: K) le_rfl (by simp) n1
      (fun q hq s hs' => by have := wT_le_wP hq hs'; omega) h (by omega) le_rfl (by linarith)
    obtain ⟨c', j3, j4, _⟩ := (fill P t).1 z F (by simpa using n2)
      (fun s hs' => by have := wT_le_wF hs'; omega) h (by omega) le_rfl (by linarith)
    refine ChainOK.of_path hn j1 j3 ?_
    have q1 : C0 * (wP (p :: K) : ℝ) / X0 + C0 * wF F / X0 ≤
        C0 * wP (p :: K ++ [(z, F)]) / X0 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hX0.le
    have q2 : 0 ≤ C0 * (wF F : ℝ) / X0 := by positivity
    have q3 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 5 * ((t : ℝ) + 1))
    have q4 : B * (5 * (t + 1) * (C0 * wP (p :: K) / X0) + 1) +
        B * (1 + (5 * t + 1) * (C0 * wF F / X0)) ≤
        B * (5 * (t + 1) * (C0 * wP (p :: K ++ [(z, F)]) / X0) + 2) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hB.le
    have q5 : lam * (C0 * wP (p :: K)) + lam * (C0 * wF F) ≤
        lam * (C0 * wP (p :: K ++ [(z, F)])) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hlam
    exact_mod_cast (by linarith : (c : ℝ) + 1 + c' ≤ l)

/-- the Proposition -/
theorem main : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ (V : Type) (n : ℕ), Hyp V C0 n ∧ HypP V C0 n := by
  obtain ⟨D0, hD0⟩ := eventually_atTop.1 ev_big
  obtain ⟨h0, hh0⟩ := eventually_atTop.1 (ev_bigH.and ev_finH)
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = max (max 1 h0) ((max 1 D0) ^ (1.85 : ℝ) + 1) := ⟨_, rfl⟩
  have hC : 1 ≤ C0 := by rw [hC0]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hbigH : ∀ h : ℝ, C0 ≤ h → BigH h ∧ FinH h := fun h hh => hh0 h (by
    refine le_trans ?_ hh; rw [hC0]; exact (le_max_right _ _).trans (le_max_left _ _))
  have hbig : ∀ D : ℝ, 1 ≤ D → C0 ≤ D ^ (1.85 : ℝ) → Big D := by
    intro D h1 h2
    apply hD0
    by_contra h3
    push Not at h3
    have h4 : D ^ (1.85 : ℝ) ≤ (max 1 D0) ^ (1.85 : ℝ) :=
      rpow_le_rpow (by linarith) (h3.le.trans (le_max_right _ _)) (by norm_num)
    have h5 : (max 1 D0) ^ (1.85 : ℝ) + 1 ≤ C0 := by rw [hC0]; exact le_max_right _ _
    linarith
  refine ⟨C0, hC, fun V n => ?_⟩
  induction n with
  | zero =>
    constructor
    · intro a F l h _ _ _ _ h1 _
      have : (0 : ℝ) ≤ l * h := by positivity
      push_cast at h1; linarith
    · intro p K z F l h _ _ _ _ h1 _
      have : (0 : ℝ) ≤ l * h := by positivity
      push_cast at h1; linarith
  | succ n ih =>
    have key : ∀ l h : ℕ, 32 ≤ h → h ≤ l → l ≤ h ^ 4 → (l : ℝ) * h < (n + 1 : ℕ) →
        (∀ (a : V) (F : List (Tr V)), (a :: vsF F).Nodup → gm (C0 * (1 + wF F)) ≤ l * h →
          BoxOK a F l h) ∧
        (∀ (p : V × List (Tr V)) (K : Cat V) (z : V) (F : List (Tr V)),
          (vsP (p :: K ++ [(z, F)])).Nodup → gm (C0 * wP (p :: K ++ [(z, F)])) ≤ l * h →
          ChainOK p K z F l h) := by
      intro l h h1 h2 h3 h4
      have h5 : l * h ≤ n := by
        have : l * h < n + 1 := by exact_mod_cast h4
        omega
      have h6 : (l : ℝ) * h ≤ n := by exact_mod_cast h5
      rcases le_total (h : ℝ) C0 with hc | hc
      · exact ⟨fun a F hn hg => low_star hC h1 hc h3 hn hg,
          fun p K z F hn hg => low_chain hC h1 hc h3 hn hg⟩
      · refine step hC hbig hbigH hc h2 h3 ?_ ?_
        · intro a F l' h' k1 k2 k3 k4 k5 k6
          exact ih.1 a F l' h' k1 k2 k3 k4 (by linarith) k6
        · intro p K z F l' h' k1 k2 k3 k4 k5 k6
          exact ih.2 p K z F l' h' k1 k2 k3 k4 (by linarith) k6
    exact ⟨fun a F l h k1 k2 k3 k4 k5 k6 => (key l h k2 k3 k4 k5).1 a F k1 k6,
      fun p K z F l h k1 k2 k3 k4 k5 k6 => (key l h k2 k3 k4 k5).2 p K z F k1 k6⟩

end TreeDrawingArea
