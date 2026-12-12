import conjectures.tripartite_c7.Defs

namespace TripartiteC7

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
    (hA : q 0 + q 1 + 5 * q 2 = 2 * S 0 * S 1) (hB : q 0 + 5 * q 1 + q 2 = 2 * S 0 * S 2)
    (hC : 5 * q 0 + q 1 + q 2 = 2 * S 1 * S 2) (hIJ : I ≠ J) :
    q 0 + q 1 + q 2 + 4 * q (third I J) = 2 * S I * S J := by
  fin_cases I <;> fin_cases J <;> simp [third] at hIJ ⊢ <;>
    first | linear_combination hA | linear_combination hB | linear_combination hC

lemma num_key (e d q S : Fin 3 → ℤ) (hS : ∀ I, S I = 4 * d I + e I)
    (hA : q 0 + q 1 + 5 * q 2 = 2 * S 0 * S 1) (hB : q 0 + 5 * q 1 + q 2 = 2 * S 0 * S 2)
    (hC : 5 * q 0 + q 1 + q 2 = 2 * S 1 * S 2) (g h : Grp) (hgh : gpart g ≠ gpart h) :
    num e 1 d q g h = 32 * ((d (gpart g) + hv (e (gpart g)) (gidx g))
      * (d (gpart h) + hv (e (gpart h)) (gidx h))) := by
  unfold num
  rw [third_eq _ _ q S hA hB hC hgh, hS, hS]
  ring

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

/-! ### Equations (1) and (2) -/

lemma xyz {r s t : ℕ} (h1 : r % 2 = s % 2) (h2 : s % 2 = t % 2)
    (h7 : 7 ∣ r * s + r * t + s * t) :
    7 * cycles r s t = (r : ℤ) * s + (r : ℤ) * t + (s : ℤ) * t ∧
    cycles r s t + 2 * xZ r s t = (s : ℤ) * t ∧
    cycles r s t + 2 * yZ r s t = (r : ℤ) * t ∧
    cycles r s t + 2 * zZ r s t = (r : ℤ) * s ∧
    xZ r s t + yZ r s t + zZ r s t = 2 * cycles r s t := by
  have he : 7 * cycles r s t = (r : ℤ)*s + (r : ℤ)*t + (s : ℤ)*t := by
    have := Int.natCast_dvd_natCast.mpr h7
    push_cast at this
    exact Int.mul_ediv_cancel' this
  have hst : (2 : ℤ) ∣ (s : ℤ)*t - (r : ℤ)*t := by
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (by omega) _
  have hrt : (2 : ℤ) ∣ (r : ℤ)*t - (r : ℤ)*s := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (by omega) _
  unfold xZ yZ zZ
  omega

lemma digit_congr {r s t : ℕ} (hst : s ≤ t) :
    rPr (eT r s t) (iN r) ≡ (r : ℤ) [ZMOD 16] ∧
    sPr (eT r s t) (iN s) ≡ (s : ℤ) [ZMOD 16] ∧
    tPr (eT r s t) (iN s) (kN s t) ≡ (t : ℤ) [ZMOD 16] := by
  have h := aN_mono hst
  have e0 : eT r s t 0 = eZ r := rfl
  have e1 : eT r s t 1 = eZ s := rfl
  have e2 : eT r s t 2 = eZ t := rfl
  have hr := size_eq r
  have hs := size_eq s
  have ht := size_eq t
  simp only [Int.modEq_iff_dvd, rPr, sPr, tPr, e0, e1, e2, iN, kN]
  omega

/-- The nonnegative test in raw coordinates can be evaluated using floors,
without evaluating any of the residue tables. -/
def packets (r s t : ℕ) : ℤ := cycles r s t / 16 - 5 - 6 * ((mN r : ℤ) + mN s) - 4 * (lN s t : ℤ)
def blue (r s t : ℕ) : ℤ := yZ r s t / 8 - 2 - 4 * (lN s t : ℤ)
def green (r s t : ℕ) : ℤ := zZ r s t / 8

lemma leftover {r s t : ℕ} (hst : s ≤ t) (h1 : r % 2 = s % 2) (h2 : s % 2 = t % 2)
    (h7 : 7 ∣ r * s + r * t + s * t) :
    XZ r s t = 8 * (4 * packets r s t - blue r s t - green r s t) ∧
    YZ r s t = 8 * blue r s t ∧ ZZ r s t = 8 * green r s t := by
  obtain ⟨he, hx, hy, hz, hsum⟩ := xyz h1 h2 h7
  obtain ⟨hr, hs, ht⟩ := digit_congr (r := r) hst
  have hN := (((hr.mul hs).add (hr.mul ht)).add (hs.mul ht)).mul_left 7
  rw [← he] at hN
  have hn : (7 : ℤ) * (7 * cycles r s t) ≡ cycles r s t [ZMOD 16] :=
    Int.modEq_iff_dvd.mpr ⟨-3 * cycles r s t, by ring⟩
  have hu : uR (eT r s t) (iN r) (iN s) (kN s t) = 80 + cycles r s t % 16 :=
    congrArg (80 + ·) (show _ % 16 = _ % 16 from hN.trans hn)
  have update (a b z n : ℤ) (ha : a ≡ b [ZMOD 16]) (hb : n + 2*z = b) :
      (a - (80 + n % 16)) / 2 % 8 = z % 8 := by
    have hh := ha.dvd
    have hd : (2 : ℤ) ∣ a - (80 + n % 16) := by omega
    have heq := Int.mul_ediv_cancel' hd
    exact Int.modEq_iff_dvd.mpr (by omega)
  unfold XZ YZ ZZ packets blue green pR vR wR
  rw [hu, update _ _ _ _ (hr.mul ht) hy, update _ _ _ _ (hr.mul hs) hz]
  omega

lemma cond7_of_large {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t)
    (h1 : r % 2 = s % 2) (h2 : s % 2 = t % 2) (h7 : 7 ∣ r * s + r * t + s * t)
    (hb : t * (r + s) ≤ 6 * r * s) (hr : 100 ≤ r) (hs : s ≠ 5 * r) : Cond7 r s t := by
  obtain ⟨he, hx, hy, hz, _⟩ := xyz h1 h2 h7
  have hA : (100 : ℤ) ≤ r := by omega
  have hB : (r : ℤ) ≤ s := by omega
  have hC : (s : ℤ) ≤ t := by omega
  have hD : (t : ℤ) * (r + (s : ℤ)) ≤ 6 * (r : ℤ) * s := by exact_mod_cast hb
  have hm : 16 * (mN r : ℤ) ≤ r + 5 := by unfold mN aN; omega
  have hf : 16 * (mN s : ℤ) ≤ s + 5 := by unfold mN aN; omega
  have hl : 16 * (lN s t : ℤ) ≤ (t : ℤ) - s + 7 := by unfold lN aN; omega
  have low : 352 + 12 * (r : ℤ) + 6 * s + 6 * t ≤ xZ r s t := by
    nlinarith only [he, hx, hA, hB, hC,
      mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hA),
      mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB),
      mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr (hB.trans hC)),
      mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr (hB.trans hC))]
  have low' : 23 + 32 * (lN s t : ℤ) ≤ yZ r s t := by
    rcases hst.eq_or_lt with h | h
    · subst t
      have hzero : lN s s = 0 := by simp [lN]
      have hss : (s : ℤ) + 2 ≤ 5 * r := by
        have : (s : ℤ) ≤ 5 * r := by nlinarith
        omega
      have hprod := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hss)
      have hprod' := mul_nonneg (show (0 : ℤ) ≤ r - (2 : ℤ) by omega)
        (show (0 : ℤ) ≤ 5 * (r : ℤ) - s by omega)
      simp only [hzero, Nat.cast_zero, mul_zero, add_zero]
      nlinarith only [he, hy, hprod, hprod', hA]
    · have hdiff : (s : ℤ) + 2 ≤ t := by omega
      have hprod := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hC)
      nlinarith
  unfold Cond7 XZ YZ pR vR wR uR
  omega

end TripartiteC7
