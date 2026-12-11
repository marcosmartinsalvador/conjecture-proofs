import conjectures.tripartite_c5.Data

namespace TripartiteC5

/-! ### Sizes -/

lemma size_eq (n : ℕ) : (n : ℤ) = 4 * (aN n : ℤ) + eZ n := by
  unfold aN eZ; omega

lemma eZ_cases (n : ℕ) : eZ n = -1 ∨ eZ n = 0 ∨ eZ n = 1 ∨ eZ n = 2 := by
  unfold eZ; omega

lemma aN_pos (n : ℕ) (h : eZ n = -1) : 1 ≤ aN n := by
  unfold aN eZ at *; omega

lemma aN_mono {a b : ℕ} (h : a ≤ b) : aN a ≤ aN b := by
  unfold aN; omega

lemma aN_le (n : ℕ) : 4 * aN n ≤ n + 1 := by
  unfold aN; omega

lemma hv_sum (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1 ∨ e = 2) :
    hv e 0 + hv e 1 + hv e 2 + hv e 3 = e := by
  rcases he with h | h | h | h <;> subst h <;> simp [hv]

lemma wt_nonneg (n : ℕ) (i : Fin 4) : 0 ≤ (aN n : ℤ) + hv (eZ n) i := by
  have h1 := aN_pos n
  have h2 := eZ_cases n
  unfold hv
  split_ifs <;> omega

theorem wtZ_nonneg (r s t : ℕ) (g : Grp) : 0 ≤ wtZ r s t g :=
  wt_nonneg _ _

lemma part_sum (n : ℕ) :
    ((aN n : ℤ) + hv (eZ n) 0).toNat + ((aN n : ℤ) + hv (eZ n) 1).toNat
      + ((aN n : ℤ) + hv (eZ n) 2).toNat + ((aN n : ℤ) + hv (eZ n) 3).toNat = n := by
  have h := hv_sum (eZ n) (eZ_cases n)
  have h0 := wt_nonneg n 0
  have h1 := wt_nonneg n 1
  have h2 := wt_nonneg n 2
  have h3 := wt_nonneg n 3
  have hs := size_eq n
  omega

theorem wtN_sum (r s t : ℕ) :
    wtN r s t 0 + wtN r s t 1 + wtN r s t 2 + wtN r s t 3 = r ∧
    wtN r s t 4 + wtN r s t 5 + wtN r s t 6 + wtN r s t 7 = s ∧
    wtN r s t 8 + wtN r s t 9 + wtN r s t 10 + wtN r s t 11 = t :=
  ⟨part_sum r, part_sum s, part_sum t⟩

/-! ### Tables are additive -/

lemma count_append (L₁ L₂ : Table) (g h : Grp) :
    count (L₁ ++ L₂) g h = count L₁ g h + count L₂ g h := by
  simp [count]

lemma count_scale (m : ℕ) (L : Table) (g h : Grp) :
    count (scale m L) g h = m * count L g h := by
  induction L with
  | nil => simp [count, scale]
  | cons x L ih =>
    simp only [count, scale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma tf_append {σ : Grp → Grp → Bool} {e : Fin 3 → ℤ} {L₁ L₂ : Table} {l₁ l₂ : ℤ}
    {d₁ d₂ q₁ q₂ : Fin 3 → ℤ} (h₁ : TableFact σ e L₁ l₁ d₁ q₁)
    (h₂ : TableFact σ e L₂ l₂ d₂ q₂) :
    TableFact σ e (L₁ ++ L₂) (l₁ + l₂) (d₁ + d₂) (q₁ + q₂) := by
  refine ⟨fun x hx => ?_, fun g h hgh => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h₁.1 x hx
    · exact h₂.1 x hx
  · rw [count_append]; push_cast
    have e1 := h₁.2 g h hgh
    have e2 := h₂.2 g h hgh
    simp only [num, Pi.add_apply] at e1 e2 ⊢
    linear_combination e1 + e2

lemma tf_scale {σ : Grp → Grp → Bool} {e : Fin 3 → ℤ} {L : Table} {l : ℤ}
    {d q : Fin 3 → ℤ} (m : ℕ) (h : TableFact σ e L l d q) :
    TableFact σ e (scale m L) ((m : ℤ) * l) ((m : ℤ) • d) ((m : ℤ) • q) := by
  refine ⟨fun x hx => ?_, fun g h' hgh => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h.1 y hy
  · rw [count_scale]; push_cast
    have e1 := h.2 g h' hgh
    simp only [num, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    linear_combination (m : ℤ) * e1

/-! ### The key identity -/

lemma third_eq (I J : Fin 3) (q : Fin 3 → ℤ) (S : Fin 3 → ℤ)
    (hA : q 0 + q 1 + 3 * q 2 = S 0 * S 1) (hB : q 0 + 3 * q 1 + q 2 = S 0 * S 2)
    (hC : 3 * q 0 + q 1 + q 2 = S 1 * S 2) (hIJ : I ≠ J) :
    q 0 + q 1 + q 2 + 2 * q (third I J) = S I * S J := by
  fin_cases I <;> fin_cases J <;> simp [third] at hIJ ⊢ <;>
    first | linear_combination hA | linear_combination hB | linear_combination hC

lemma num_key (e d q S : Fin 3 → ℤ) (hS : ∀ I, S I = 4 * d I + e I)
    (hA : q 0 + q 1 + 3 * q 2 = S 0 * S 1) (hB : q 0 + 3 * q 1 + q 2 = S 0 * S 2)
    (hC : 3 * q 0 + q 1 + q 2 = S 1 * S 2) (g h : Grp) (hgh : gpart g ≠ gpart h) :
    num e 1 d q g h = 16 * ((d (gpart g) + hv (e (gpart g)) (gidx g))
      * (d (gpart h) + hv (e (gpart h)) (gidx h))) := by
  unfold num
  rw [third_eq _ _ q S hA hB hC hgh, hS, hS]
  ring

/-! ### Residues (PROOF.md, section 6) -/

lemma omega_core (z y x N N' P P' Q Q' w v u m n l : ℤ)
    (h1 : 10 * z = N) (h2 : 16 ∣ N - N') (h3 : 2 ∣ N') (hw : w = (5 * (N' / 2)) % 8)
    (h4 : 2 * (y - z) = P) (h5 : 16 ∣ P - P') (h6 : 2 ∣ P') (hv : v = 24 + (w + P' / 2) % 8)
    (h7 : x + y + 3 * z = Q) (h8 : 16 ∣ Q - Q') (hu : u = 96 + (Q' - v - 3 * w) % 16) :
    8 * ((x - u - 96 * m - 64 * n - 32 * l) / 8) = x - u - 96 * m - 64 * n - 32 * l ∧
    8 * ((y - v - 32 * l) / 8) = y - v - 32 * l ∧ 8 * ((z - w) / 8) = z - w ∧
    ((x - u - 96 * m - 64 * n - 32 * l) / 8 + (y - v - 32 * l) / 8 + (z - w) / 8) % 2 = 0 ∧
    0 ≤ w ∧ w < 8 ∧ 24 ≤ v ∧ v < 32 ∧ 96 ≤ u ∧ u < 112 := by
  omega

lemma xyz_eqs {r s t : ℕ} (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2)
    (h5 : 5 ∣ r * s + r * t + s * t) :
    10 * zZ r s t = 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s) ∧
    2 * (yZ r s t - zZ r s t) = (r : ℤ) * ((t : ℤ) - s) ∧
    2 * (xZ r s t - zZ r s t) = (s : ℤ) * ((t : ℤ) - r) ∧
    xZ r s t + yZ r s t + 3 * zZ r s t = (r : ℤ) * s ∧
    xZ r s t + 3 * yZ r s t + zZ r s t = (r : ℤ) * t ∧
    3 * xZ r s t + yZ r s t + zZ r s t = (s : ℤ) * t := by
  have h5' : (5 : ℤ) ∣ (r : ℤ) * s + (r : ℤ) * t + (s : ℤ) * t := by
    have := Int.natCast_dvd_natCast.mpr h5; push_cast at this; exact this
  have hRS : (2 : ℤ) ∣ (r : ℤ) + s := by omega
  have hTS : (2 : ℤ) ∣ (t : ℤ) - s := by omega
  have hTR : (2 : ℤ) ∣ (t : ℤ) - r := by omega
  have hN2 : (2 : ℤ) ∣ 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s) :=
    dvd_sub ⟨2 * (r : ℤ) * s, by ring⟩ (Dvd.dvd.mul_left hRS _)
  have hN5 : (5 : ℤ) ∣ 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s) := by
    have e : 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s)
        = 5 * ((r : ℤ) * s) - ((r : ℤ) * s + (r : ℤ) * t + (s : ℤ) * t) := by ring
    rw [e]; exact dvd_sub (dvd_mul_right _ _) h5'
  have hN10 : (10 : ℤ) ∣ 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s) := by
    generalize 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s) = N at hN2 hN5; omega
  have hz : 10 * zZ r s t = 4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s) :=
    Int.mul_ediv_cancel' hN10
  have hy : 2 * (yZ r s t - zZ r s t) = (r : ℤ) * ((t : ℤ) - s) := by
    unfold yZ; rw [add_sub_cancel_left]; exact Int.mul_ediv_cancel' (Dvd.dvd.mul_left hTS _)
  have hx : 2 * (xZ r s t - zZ r s t) = (s : ℤ) * ((t : ℤ) - r) := by
    unfold xZ; rw [add_sub_cancel_left]; exact Int.mul_ediv_cancel' (Dvd.dvd.mul_left hTR _)
  refine ⟨hz, hy, hx, ?_, ?_, ?_⟩ <;> linarith

lemma digits_eqs {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) :
    (r : ℤ) = 16 * (mN r : ℤ) + rPr (eT r s t) (iN r) ∧
    (s : ℤ) = 16 * ((mN r : ℤ) + nN r s) + sPr (eT r s t) (iN r) (jN r s) ∧
    (t : ℤ) = 16 * ((mN r : ℤ) + nN r s + lN s t) + tPr (eT r s t) (iN r) (jN r s) (kN s t) := by
  have h1 := aN_mono hrs
  have h2 := aN_mono hst
  have hr := size_eq r
  have hs := size_eq s
  have ht := size_eq t
  have e0 : eT r s t 0 = eZ r := rfl
  have e1 : eT r s t 1 = eZ s := rfl
  have e2 : eT r s t 2 = eZ t := rfl
  simp only [rPr, sPr, tPr, e0, e1, e2, mN, iN, nN, jN, lN, kN]
  omega

lemma XYZ_eqs {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (hp1 : r % 2 = s % 2)
    (hp2 : s % 2 = t % 2) (h5 : 5 ∣ r * s + r * t + s * t) :
    8 * XZ r s t = xZ r s t - uR (eT r s t) (iN r) (jN r s) (kN s t) - 96 * (mN r : ℤ)
      - 64 * (nN r s : ℤ) - 32 * (lN s t : ℤ) ∧
    8 * YZ r s t = yZ r s t - vR (eT r s t) (iN r) (jN r s) (kN s t) - 32 * (lN s t : ℤ) ∧
    8 * ZZ r s t = zZ r s t - wR (eT r s t) (iN r) (jN r s) (kN s t) ∧
    (XZ r s t + YZ r s t + ZZ r s t) % 2 = 0 ∧
    0 ≤ wR (eT r s t) (iN r) (jN r s) (kN s t) ∧ wR (eT r s t) (iN r) (jN r s) (kN s t) < 8 ∧
    24 ≤ vR (eT r s t) (iN r) (jN r s) (kN s t) ∧ vR (eT r s t) (iN r) (jN r s) (kN s t) < 32 ∧
    96 ≤ uR (eT r s t) (iN r) (jN r s) (kN s t) ∧
      uR (eT r s t) (iN r) (jN r s) (kN s t) < 112 := by
  obtain ⟨hz, hy, -, hA, -, -⟩ := xyz_eqs hp1 hp2 h5
  obtain ⟨hR, hS, hT⟩ := digits_eqs (t := t) hrs hst
  set e := eT r s t
  set r' := rPr e (iN r)
  set s' := sPr e (iN r) (jN r s)
  set t' := tPr e (iN r) (jN r s) (kN s t)
  have mr : r' ≡ (r : ℤ) [ZMOD 16] := Int.modEq_iff_dvd.mpr ⟨(mN r : ℤ), by rw [hR]; ring⟩
  have ms : s' ≡ (s : ℤ) [ZMOD 16] :=
    Int.modEq_iff_dvd.mpr ⟨(mN r : ℤ) + nN r s, by rw [hS]; ring⟩
  have mt : t' ≡ (t : ℤ) [ZMOD 16] :=
    Int.modEq_iff_dvd.mpr ⟨(mN r : ℤ) + nN r s + lN s t, by rw [hT]; ring⟩
  have hrs' : (2 : ℤ) ∣ r' + s' := by omega
  have hts' : (2 : ℤ) ∣ t' - s' := by omega
  have hN' : (2 : ℤ) ∣ 4 * r' * s' - t' * (r' + s') :=
    dvd_sub ⟨2 * r' * s', by ring⟩ (Dvd.dvd.mul_left hrs' _)
  have hP' : (2 : ℤ) ∣ r' * (t' - s') := Dvd.dvd.mul_left hts' _
  have dN := (((mr.mul_left 4).mul ms).sub (mt.mul (mr.add ms))).dvd
  have dP := (mr.mul (mt.sub ms)).dvd
  have dQ := (mr.mul ms).dvd
  exact omega_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz dN hN' rfl hy dP hP' rfl hA dQ rfl

/-! ### Combining the tables (PROOF.md, section 6) -/

lemma decomp (X Y Z : ℤ) (h1 : 0 ≤ Y) (h2 : 0 ≤ Z) (h3 : Z ≤ Y + 3) (h4 : Y + 18 ≤ 2 * X)
    (hp : (X + Y + Z) % 2 = 0) :
    ∃ a b f g u : ℕ, X = 2 * a + 2 * b + f + g + 2 * u ∧ Y = 4 * a + 4 * b + f ∧
      Z = 4 * a + g := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = min Y Z / 4 := ⟨(min Y Z / 4).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = (Y - 4 * a) / 4 := ⟨((Y - 4 * a) / 4).toNat, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ℤ) = Y - 4 * a - 4 * b :=
    ⟨(Y - 4 * a - 4 * b).toNat, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = Z - 4 * a := ⟨(Z - 4 * a).toNat, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = (X - 2 * a - 2 * b - f - g) / 2 :=
    ⟨((X - 2 * a - 2 * b - f - g) / 2).toNat, by omega⟩
  exact ⟨a, b, f, g, u, by omega, by omega, by omega⟩

lemma num_congr (e : Fin 3 → ℤ) {l l' : ℤ} {d d' q q' : Fin 3 → ℤ} (g h : Grp) (hl : l = l')
    (hd : ∀ I, d I = d' I) (hq : ∀ I, q I = q' I) : num e l d q g h = num e l' d' q' g h := by
  rw [hl, funext hd, funext hq]

lemma eT_eq (r s t : ℕ) (I : Fin 3) : eT r s t I = eZ (![r, s, t] I) := by
  fin_cases I <;> rfl

lemma eT_pattern {r s t : ℕ} (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) :
    (∀ I, eT r s t I = -1 ∨ eT r s t I = 1) ∨ (∀ I, eT r s t I = 0 ∨ eT r s t I = 2) := by
  have e0 : eT r s t 0 = eZ r := rfl
  have e1 : eT r s t 1 = eZ s := rfl
  have e2 : eT r s t 2 = eZ t := rfl
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · right; intro I
    fin_cases I
    · show eT r s t 0 = 0 ∨ eT r s t 0 = 2; rw [e0]; unfold eZ; omega
    · show eT r s t 1 = 0 ∨ eT r s t 1 = 2; rw [e1]; unfold eZ; omega
    · show eT r s t 2 = 0 ∨ eT r s t 2 = 2; rw [e2]; unfold eZ; omega
  · left; intro I
    fin_cases I
    · show eT r s t 0 = -1 ∨ eT r s t 0 = 1; rw [e0]; unfold eZ; omega
    · show eT r s t 1 = -1 ∨ eT r s t 1 = 1; rw [e1]; unfold eZ; omega
    · show eT r s t 2 = -1 ∨ eT r s t 2 = 1; rw [e2]; unfold eZ; omega

theorem table_of_cond5 {r s t : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) (h5 : 5 ∣ r * s + r * t + s * t)
    (hz : t * (r + s) ≤ 4 * r * s) (hc : Cond5 r s t) :
    ∃ (p : Fin 16) (L : Table), (∀ x ∈ L, Valid (sig p) x.1) ∧
      ∀ g h, gpart g ≠ gpart h → (count L g h : ℤ) = wtZ r s t g * wtZ r s t h := by
  obtain ⟨-, -, -, hA, hB, hC⟩ := xyz_eqs hp1 hp2 h5
  obtain ⟨hX, hY, hZ, hpar, -⟩ := XYZ_eqs hrs hst hp1 hp2 h5
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  obtain ⟨a, b, f, g, u, ha, hb, hg⟩ := decomp _ _ _ hc1 hc2 hc3 hc4 hpar
  obtain ⟨p, hp⟩ := pat_surj _ (eT_pattern hp1 hp2)
  have F := tf_append (tf_append (tf_append (tf_append (tf_append (tf_append (tf_append
    (tf_append (fact_R p (iN r) (jN r s) (kN s t) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)))
    (tf_scale (mN r) (fact_M p))) (tf_scale (nN r s) (fact_N p)))
    (tf_scale (lN s t) (fact_L p))) (tf_scale u (fact_U p))) (tf_scale f (fact_V p)))
    (tf_scale g (fact_W p))) (tf_scale b (fact_P p))) (tf_scale a (fact_Q p))
  rw [hp] at F
  refine ⟨p, _, F.1, fun g' h' hgh => ?_⟩
  have h16 := F.2 g' h' hgh
  have hd := digits_eqs (t := t) hrs hst
  have h1 := aN_mono hrs
  have h2 := aN_mono hst
  rw [num_congr _ g' h' (l' := 1) (d' := fun I => ((aN (![r, s, t] I) : ℕ) : ℤ))
    (q' := ![xZ r s t, yZ r s t, zZ r s t]) (by ring) ?_ ?_] at h16
  · rw [num_key (eT r s t) _ _ (fun I => ((![r, s, t] I : ℕ) : ℤ))
      (fun I => by rw [eT_eq]; exact size_eq _) hA hB hC g' h' hgh] at h16
    simp only [eT_eq] at h16
    unfold wtZ
    linarith
  · intro I
    fin_cases I <;>
      simp [d0, mN, iN, nN, jN, lN, kN] <;> omega
  · intro I
    fin_cases I <;>
      simp [qR] <;> omega

/-! ### Large triples pass the test (PROOF.md, section 7) -/

lemma mnl_bounds {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) :
    16 * mN r ≤ r + 1 ∧ 16 * nN r s ≤ s - r + 3 ∧ 16 * lN s t ≤ t - s + 3 := by
  unfold mN nN lN aN; omega

lemma vR_flat (r s : ℕ) :
    vR (eT r s s) (iN r) (jN r s) (kN s s) = 24 + wR (eT r s s) (iN r) (jN r s) (kN s s) := by
  have hk : kN s s = 0 := by simp [kN]
  have h2 : eT r s s 2 = eT r s s 1 := rfl
  have ht : tPr (eT r s s) (iN r) (jN r s) (kN s s) = sPr (eT r s s) (iN r) (jN r s) := by
    rw [hk]; simp only [tPr, sPr, h2]; push_cast; ring
  have hw : 0 ≤ wR (eT r s s) (iN r) (jN r s) (kN s s) ∧
      wR (eT r s s) (iN r) (jN r s) (kN s s) < 8 := by
    unfold wR; omega
  unfold vR
  rw [ht, sub_self, mul_zero, Int.zero_ediv, add_zero]
  omega

theorem cond5_of_large {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t)
    (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) (h5 : 5 ∣ r * s + r * t + s * t)
    (hz : t * (r + s) ≤ 4 * r * s) (hr : 100 ≤ r) (h3 : s ≠ 3 * r) : Cond5 r s t := by
  obtain ⟨hz10, hy2, hx2, -, -, -⟩ := xyz_eqs hp1 hp2 h5
  obtain ⟨hX, hY, hZ, -, hw0, hw8, hv24, hv32, hu96, hu112⟩ := XYZ_eqs hrs hst hp1 hp2 h5
  obtain ⟨hm, hn, hl⟩ := mnl_bounds (t := t) hrs hst
  have hm' : 16 * (mN r : ℤ) ≤ r + 1 := by exact_mod_cast hm
  have hn' : 16 * (nN r s : ℤ) ≤ (s : ℤ) - r + 3 := by omega
  have hl' : 16 * (lN s t : ℤ) ≤ (t : ℤ) - s + 3 := by omega
  have hz' : (t : ℤ) * ((r : ℤ) + s) ≤ 4 * (r : ℤ) * s := by exact_mod_cast hz
  have hR : (100 : ℤ) ≤ r := by exact_mod_cast hr
  have hRS : (r : ℤ) ≤ s := by exact_mod_cast hrs
  have hST : (s : ℤ) ≤ t := by exact_mod_cast hst
  have hm0 : (0 : ℤ) ≤ mN r := by positivity
  have hn0 : (0 : ℤ) ≤ nN r s := by positivity
  have hl0 : (0 : ℤ) ≤ lN s t := by positivity
  -- the last inequality of the test
  have hlast : YZ r s t + 18 ≤ 2 * XZ r s t := by
    have key : 20 * (2 * xZ r s t - yZ r s t)
        = 2 * (9 * (s : ℤ) * t - (r : ℤ) * s - 6 * (r : ℤ) * t) := by
      linear_combination 2 * hz10 + 20 * hx2 - 10 * hy2
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hRS),
      mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (hRS.trans hST)),
      mul_nonneg (sub_nonneg.mpr hRS) (sub_nonneg.mpr (hRS.trans hST)),
      mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hR)]
  have hz0 : 0 ≤ zZ r s t := by nlinarith
  have hZ0 : 0 ≤ ZZ r s t := by omega
  rcases Nat.lt_or_ge s t with hlt | hge
  · -- t > s
    have hTS : (s : ℤ) + 1 ≤ t := by exact_mod_cast hlt
    have hyz : 100 * ((t : ℤ) - s) ≤ 2 * (yZ r s t - zZ r s t) := by
      rw [hy2]; nlinarith
    exact ⟨by omega, hZ0, by omega, hlast⟩
  · -- t = s
    have hts : t = s := le_antisymm hge hst
    subst hts
    have hv := vR_flat r t
    have hl0 : lN t t = 0 := by simp [lN]
    rw [hl0] at hY
    have hyz : yZ r t t = zZ r t t := by
      have := hy2; rw [sub_self, mul_zero] at this; linarith
    have h3r : (t : ℤ) ≤ 3 * r := by
      have hneg : (t : ℤ) * ((t : ℤ) - 3 * r) ≤ 0 := by linarith
      by_contra hc
      replace hc := lt_of_not_ge hc
      have : 0 < (t : ℤ) * ((t : ℤ) - 3 * r) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have h3r' : (t : ℤ) + 2 ≤ 3 * r := by
      have : (t : ℤ) ≠ 3 * r := by exact_mod_cast h3
      omega
    have hz31 : 31 ≤ zZ r t t := by
      have hp := mul_nonneg (sub_nonneg.mpr (hR.trans hRS)) (sub_nonneg.mpr h3r')
      linarith
    exact ⟨by omega, hZ0, by omega, hlast⟩

end TripartiteC5
