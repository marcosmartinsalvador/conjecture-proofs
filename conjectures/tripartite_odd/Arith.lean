import conjectures.tripartite_odd.Weights

/-!
# The numbers of section 6 and the estimates of section 7 (PROOF.md)

Everything here is arithmetic of natural numbers: the numbers of packets and of mixed words,
and the inequality that leaves enough pure A packets.
-/

namespace TripartiteOdd

/-- The hypotheses of Theorem 1. -/
structure Hyp (k r s t : ℕ) : Prop where
  hk : 4 ≤ k
  hr : 2000000000 * k ^ 8 ≤ r
  hrs : r ≤ s
  hst : s ≤ t
  h1 : r % 2 = s % 2
  h2 : s % 2 = t % 2
  hdiv : (2 * k + 1) ∣ r * s + r * t + s * t
  hb : t * (r + s) ≤ 2 * k * r * s

/-- The number of labels in a part. -/
def gK (k : ℕ) : ℕ := 4 * (k + 1)

/-- The number of words in a packet. -/
def HK (k : ℕ) : ℕ := 64 * (k + 1) ^ 2

def PK (k : ℕ) : ℕ := (k - 1) * HK k

/-- The number of cycles. -/
def NK (k r s t : ℕ) : ℕ := (r * s + r * t + s * t) / (2 * k + 1)

def zK (k r s t : ℕ) : ℕ := (r * s - NK k r s t) / 2

/-- The number of pure C packets. -/
def cK (k r s t : ℕ) : ℕ := zK k r s t / PK k

def z0K (k r s t : ℕ) : ℕ := zK k r s t % PK k

def dlt (s t : ℕ) : ℕ := (t - s) / 2

def dK (k r s t : ℕ) : ℕ := (gK k * dlt s t * (r / gK k)) / PK k

/-- The number of pure B packets. -/
def bK (k r s t : ℕ) : ℕ := cK k r s t + dK k r s t

/-- The number of Y words marked at the label `v` of part 0 (not counting the `z0K` pairs). -/
def DvK (k r s t : ℕ) (v : Lab (k + 1)) : ℕ :=
  wgt k r s t v * dlt s t - dK k r s t * (PK k / gK k)

/-- The number of mixed words. -/
def TK (k r s t : ℕ) : ℕ := 2 * z0K k r s t + (r * dlt s t - dK k r s t * PK k)

/-- The number of words left for the pure A packets and the correction. -/
def N2K (k r s t : ℕ) : ℕ := NK k r s t - (bK k r s t + cK k r s t) * HK k - TK k r s t

/-- The number of pure A packets. -/
def JK (k r s t : ℕ) : ℕ := N2K k r s t / HK k

theorem arith_Pg (k : ℕ) : PK k = gK k * (4 * gK k * (k - 1)) := by
  unfold PK HK gK; ring

private lemma ar_gpos (k : ℕ) : 0 < gK k := by unfold gK; omega

theorem arith_Pg' (k : ℕ) : PK k / gK k = 4 * gK k * (k - 1) := by
  rw [arith_Pg]; exact Nat.mul_div_cancel_left _ (ar_gpos k)

theorem arith_N {k r s t : ℕ} (h : Hyp k r s t) :
    (2 * k + 1) * NK k r s t = r * s + r * t + s * t := by
  unfold NK; exact Nat.mul_div_cancel' h.hdiv

theorem arith_dlt {k r s t : ℕ} (h : Hyp k r s t) : 2 * dlt s t + s = t := by
  have := h.h2; have := h.hst; unfold dlt; omega

private lemma ar_Nle {k r s t : ℕ} (h : Hyp k r s t) : NK k r s t ≤ r * s := by
  have hN := arith_N h
  have hb := h.hb
  have h3 : (2 * k + 1) * NK k r s t ≤ (2 * k + 1) * (r * s) := by
    rw [hN]; nlinarith
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

private lemma ar_par {k r s t : ℕ} (h : Hyp k r s t) : NK k r s t % 2 = (r * s) % 2 := by
  have hN := arith_N h
  have h1 := h.h1; have h2 := h.h2
  have e1 : ((2 * k + 1) * NK k r s t) % 2 = NK k r s t % 2 := by
    rw [Nat.mul_mod]; simp [Nat.add_mod]
  rw [← e1, hN]
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    simp [Nat.add_mod, Nat.mul_mod, hr, ← h1, ← h2]

/-- `r s - N` is even and not negative. -/
theorem arith_z {k r s t : ℕ} (h : Hyp k r s t) : 2 * zK k r s t + NK k r s t = r * s := by
  have a := ar_Nle h; have b := ar_par h
  unfold zK; omega

theorem arith_zc (k r s t : ℕ) : cK k r s t * PK k + z0K k r s t = zK k r s t := by
  unfold cK z0K; exact Nat.div_add_mod' _ _

theorem arith_dP {k r s t : ℕ} (h : Hyp k r s t) : dK k r s t * PK k ≤ r * dlt s t := by
  unfold dK
  calc _ ≤ gK k * dlt s t * (r / gK k) := Nat.div_mul_le_self _ _
    _ = dlt s t * (gK k * (r / gK k)) := by ring
    _ ≤ dlt s t * r := Nat.mul_le_mul_left _ (Nat.mul_div_le r (gK k))
    _ = r * dlt s t := by ring

/-- The numbers of Y words are not negative. -/
theorem arith_Dv {k r s t : ℕ} (h : Hyp k r s t) (v : Lab (k + 1)) (hv : lp v = 0) :
    dK k r s t * (PK k / gK k) ≤ wgt k r s t v * dlt s t := by
  have hw := wgt_lo k r s t v
  rw [hv] at hw
  simp only [Matrix.cons_val_zero] at hw
  have hP : PK k = gK k * (PK k / gK k) := by rw [arith_Pg']; exact arith_Pg k
  have h1 : gK k * (dK k r s t * (PK k / gK k)) ≤ gK k * (dlt s t * (r / gK k)) := by
    calc gK k * (dK k r s t * (PK k / gK k)) = dK k r s t * PK k := by
          conv_rhs => rw [hP]
          ring
      _ ≤ gK k * dlt s t * (r / gK k) := by unfold dK; exact Nat.div_mul_le_self _ _
      _ = _ := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 (ar_gpos k)
  calc _ ≤ dlt s t * (r / gK k) := h2
    _ ≤ dlt s t * wgt k r s t v := Nat.mul_le_mul_left _ (by unfold gK; exact hw)
    _ = _ := by ring

private lemma ar_Ppos {k : ℕ} (hk : 4 ≤ k) : 0 < PK k := by
  unfold PK HK; apply Nat.mul_pos (by omega); positivity

private lemma ar_spos {k r s t : ℕ} (h : Hyp k r s t) : 0 < s := by
  have := h.hr; have := h.hrs; have := h.hk
  have : 0 < 2000000000 * k ^ 8 := by positivity
  omega

private lemma ar_t {k r s t : ℕ} (h : Hyp k r s t) : t ≤ 2 * k * r := by
  have hb := h.hb
  have hs := ar_spos h
  have h3 : t * s ≤ (2 * k * r) * s := by nlinarith
  exact Nat.le_of_mul_le_mul_right h3 hs

private lemma ar_dlt_le {k r s t : ℕ} (h : Hyp k r s t) : dlt s t ≤ k * r := by
  have := ar_t h; unfold dlt
  have : 2 * k * r = 2 * (k * r) := by ring
  omega

theorem arith_T {k r s t : ℕ} (h : Hyp k r s t) : TK k r s t ≤ 3 * PK k + gK k * (k * r) := by
  have hP := ar_Ppos h.hk
  have hg := ar_gpos k
  have hz0 : z0K k r s t < PK k := by unfold z0K; exact Nat.mod_lt _ hP
  have hr := (Nat.div_add_mod r (gK k)).symm
  have hm := Nat.mod_lt r hg
  set q := r / gK k
  set m := r % gK k
  set δ := dlt s t
  have hX := (Nat.div_add_mod' (gK k * δ * q) (PK k)).symm
  have he := Nat.mod_lt (gK k * δ * q) hP
  have hd : dK k r s t = gK k * δ * q / PK k := rfl
  set e := (gK k * δ * q) % PK k
  rw [← hd] at hX
  have key : r * δ = dK k r s t * PK k + e + m * δ := by
    calc r * δ = (gK k * q + m) * δ := by rw [← hr]
      _ = gK k * δ * q + m * δ := by ring
      _ = _ := by rw [← hX]
  have hmd : m * δ ≤ gK k * δ := Nat.mul_le_mul_right _ hm.le
  have hδ : gK k * δ ≤ gK k * (k * r) := Nat.mul_le_mul_left _ (ar_dlt_le h)
  unfold TK
  rw [key]
  omega

theorem arith_bc {k r s t : ℕ} (h : Hyp k r s t) :
    3 * ((bK k r s t + cK k r s t) * HK k) ≤ 2 * NK k r s t := by
  have hk := h.hk
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  have hzc := arith_zc (k1 + 1) r s t
  have hdP := arith_dP h
  have hz := arith_z h
  have hd := arith_dlt h
  have hN := arith_N h
  have hPH : PK (k1 + 1) = k1 * HK (k1 + 1) := by unfold PK; simp
  have h1 : r * s ≤ s * t := by nlinarith [h.hrs, h.hst]
  have h2 : r * t ≤ s * t := Nat.mul_le_mul_right _ h.hrs
  have hrd : r * t = r * s + 2 * (r * dlt s t) := by
    conv_lhs => rw [← hd]
    ring
  set N := NK (k1 + 1) r s t
  set H := HK (k1 + 1)
  set c := cK (k1 + 1) r s t
  set d := dK (k1 + 1) r s t
  have key : 2 * k1 * (3 * ((bK (k1 + 1) r s t + c) * H)) ≤ 2 * k1 * (2 * N) := by
    have e1 : 2 * k1 * (3 * ((bK (k1 + 1) r s t + c) * H)) = 12 * (c * PK (k1 + 1)) + 6 * (d * PK (k1 + 1)) := by
      unfold bK; rw [hPH]; ring
    have e2 : (2 * (k1 + 1) + 1) * N = 2 * (k1 * N) + 3 * N := by ring
    rw [e1]
    have e3 : 2 * k1 * (2 * N) = 4 * (k1 * N) := by ring
    rw [e3]
    omega
  exact Nat.le_of_mul_le_mul_left key (by omega)

private lemma ar_g5 {k : ℕ} (hk : 4 ≤ k) : gK k ≤ 5 * k := by unfold gK; omega

private lemma ar_H {k : ℕ} (hk : 4 ≤ k) : HK k ≤ 100 * k ^ 2 := by unfold HK; nlinarith

private lemma ar_P {k : ℕ} (hk : 4 ≤ k) : PK k ≤ 100 * k ^ 3 := by
  unfold PK
  calc (k - 1) * HK k ≤ k * (100 * k ^ 2) := Nat.mul_le_mul (by omega) (ar_H hk)
    _ = 100 * k ^ 3 := by ring

private lemma ar_T2 {k r s t : ℕ} (h : Hyp k r s t) : TK k r s t ≤ 300 * k ^ 3 + 5 * k ^ 2 * r := by
  have h1 := arith_T h
  have h2 := ar_P h.hk
  have h3 : gK k * (k * r) ≤ 5 * k * (k * r) := Nat.mul_le_mul_right _ (ar_g5 h.hk)
  have e : 5 * k * (k * r) = 5 * k ^ 2 * r := by ring
  omega

private lemma ar_kN {k r s t : ℕ} (h : Hyp k r s t) : r * r ≤ k * NK k r s t := by
  have hN := arith_N h
  have h1 : r * r ≤ r * s := Nat.mul_le_mul_left _ h.hrs
  have h2 : r * r ≤ r * t := Nat.mul_le_mul_left _ (h.hrs.trans h.hst)
  have h3 : r * r ≤ s * t := Nat.mul_le_mul h.hrs (h.hrs.trans h.hst)
  have h4 : (2 * k + 1) * NK k r s t ≤ 3 * (k * NK k r s t) := by
    have := h.hk
    nlinarith
  have : 3 * (r * r) ≤ 3 * (k * NK k r s t) := by omega
  omega

private lemma ar_r {k r s t : ℕ} (h : Hyp k r s t) : 1000 * k ^ 4 ≤ r := by
  have := h.hr
  have : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right (by have := h.hk; omega) (by norm_num)
  omega

private lemma ar_T3 {k r s t : ℕ} (h : Hyp k r s t) : 3 * TK k r s t ≤ NK k r s t := by
  have hT := ar_T2 h
  have hkN := ar_kN h
  have hr := ar_r h
  have hk := h.hk
  have k3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hkpos : 0 < k := by omega
  have key : k * (3 * TK k r s t) ≤ k * NK k r s t := by
    have a1 : k * (3 * TK k r s t) ≤ 900 * k ^ 4 + 15 * k ^ 3 * r := by
      calc k * (3 * TK k r s t) ≤ k * (3 * (300 * k ^ 3 + 5 * k ^ 2 * r)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 900 * k ^ 4 + 15 * k ^ 3 * r := by ring
    have a2 : 15 * k ^ 3 * r ≤ 15 * k ^ 4 * r := by
      have := Nat.mul_le_mul_right r k3; nlinarith
    have a3 : 1000 * k ^ 4 * r ≤ r * r := Nat.mul_le_mul_right _ hr
    have a4 : 900 * k ^ 4 ≤ 900 * k ^ 4 * r := by
      have : 1 ≤ r := by have : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hkpos; omega
      nlinarith
    nlinarith
  exact Nat.le_of_mul_le_mul_left key hkpos

theorem arith_N2 {k r s t : ℕ} (h : Hyp k r s t) :
    (bK k r s t + cK k r s t) * HK k + TK k r s t ≤ NK k r s t := by
  have := arith_bc h; have := ar_T3 h; omega

private lemma ar_B {k r s t : ℕ} (h : Hyp k r s t) :
    2 * (2 * k + 1) * HK k + 16 * gK k * (r + s + t) + 48 * gK k ^ 2 +
      4 * (2 * k + 1) * TK k r s t ≤ 200 * k ^ 3 * r := by
  have hk := h.hk
  have hg := ar_g5 hk
  have hH := ar_H hk
  have hT := ar_T2 h
  have ht := ar_t h
  have hr := ar_r h
  have hst := h.hst
  have hL : 2 * k + 1 ≤ 3 * k := by omega
  have t1 : 2 * (2 * k + 1) * HK k ≤ 600 * k ^ 3 := by
    calc 2 * (2 * k + 1) * HK k ≤ 2 * (3 * k) * (100 * k ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hH
      _ = 600 * k ^ 3 := by ring
  have hrk : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
  have hsum : r + s + t ≤ 5 * (k * r) := by
    have : 2 * k * r = 2 * (k * r) := by ring
    omega
  have t2 : 16 * gK k * (r + s + t) ≤ 400 * k ^ 2 * r := by
    calc 16 * gK k * (r + s + t) ≤ 16 * (5 * k) * (5 * (k * r)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hg) hsum
      _ = 400 * k ^ 2 * r := by ring
  have t3 : 48 * gK k ^ 2 ≤ 1200 * k ^ 2 := by
    calc 48 * gK k ^ 2 ≤ 48 * (5 * k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 2)
      _ = 1200 * k ^ 2 := by ring
  have t4 : 4 * (2 * k + 1) * TK k r s t ≤ 3600 * k ^ 4 + 60 * k ^ 3 * r := by
    calc 4 * (2 * k + 1) * TK k r s t ≤ 4 * (3 * k) * (300 * k ^ 3 + 5 * k ^ 2 * r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hT
      _ = 3600 * k ^ 4 + 60 * k ^ 3 * r := by ring
  have k23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k34 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
  have u1 : 1000 * k ^ 4 ≤ k ^ 3 * r := by nlinarith
  have u2 : 400 * k ^ 2 * r ≤ 100 * k ^ 3 * r := by
    have : 4 * k ^ 2 ≤ k ^ 3 := by
      have : k ^ 3 = k * k ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hk
    nlinarith
  nlinarith

/-- Section 7: the cost of the correction is at most the number of pure A packets. -/
theorem estimate {k r s t : ℕ} (h : Hyp k r s t) :
    1406 * k ^ 2 * (2 * (2 * k + 1) * HK k + 16 * gK k * (r + s + t) + 48 * gK k ^ 2 +
      4 * (2 * k + 1) * TK k r s t) ≤ JK k r s t := by
  have hk := h.hk
  have hB := ar_B h
  have hH := ar_H hk
  have hHpos : 0 < HK k := by unfold HK; positivity
  unfold JK
  rw [Nat.le_div_iff_mul_le hHpos]
  set X := 1406 * k ^ 2 * (2 * (2 * k + 1) * HK k + 16 * gK k * (r + s + t) + 48 * gK k ^ 2 +
      4 * (2 * k + 1) * TK k r s t) with hXdef
  have hX : X * HK k ≤ 28120000 * k ^ 7 * r := by
    calc X * HK k ≤ (1406 * k ^ 2 * (200 * k ^ 3 * r)) * (100 * k ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) hH
      _ = 28120000 * k ^ 7 * r := by ring
  have hbc := arith_bc h
  have hN2 := arith_N2 h
  have h3 : NK k r s t ≤ 3 * N2K k r s t + 3 * TK k r s t := by unfold N2K; omega
  have hkN := ar_kN h
  have hT := ar_T2 h
  have hr := h.hr
  have k48 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k38 : k ^ 3 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hr1 : 1 ≤ r := by have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ (by omega); omega
  have a1 : 3 * k * (X * HK k) ≤ 84360000 * (k ^ 8 * r) := by
    calc 3 * k * (X * HK k) ≤ 3 * k * (28120000 * k ^ 7 * r) := Nat.mul_le_mul_left _ hX
      _ = 84360000 * (k ^ 8 * r) := by ring
  have a2 : 3 * k * TK k r s t ≤ 915 * (k ^ 8 * r) := by
    have b1 : 3 * k * TK k r s t ≤ 900 * k ^ 4 + 15 * (k ^ 3 * r) := by
      calc 3 * k * TK k r s t ≤ 3 * k * (300 * k ^ 3 + 5 * k ^ 2 * r) := Nat.mul_le_mul_left _ hT
        _ = 900 * k ^ 4 + 15 * (k ^ 3 * r) := by ring
    have b2 : k ^ 4 ≤ k ^ 8 * r := le_trans k48 (Nat.le_mul_of_pos_right _ hr1)
    have b3 : k ^ 3 * r ≤ k ^ 8 * r := Nat.mul_le_mul_right _ k38
    omega
  have a3 : 2000000000 * (k ^ 8 * r) ≤ r * r := by
    calc 2000000000 * (k ^ 8 * r) = (2000000000 * k ^ 8) * r := by ring
      _ ≤ r * r := Nat.mul_le_mul_right _ hr
  have a4 : k * NK k r s t ≤ 3 * k * N2K k r s t + 3 * k * TK k r s t := by
    calc k * NK k r s t ≤ k * (3 * N2K k r s t + 3 * TK k r s t) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  have key : 3 * k * (X * HK k) ≤ 3 * k * N2K k r s t := by omega
  exact Nat.le_of_mul_le_mul_left key (by omega)

end TripartiteOdd
