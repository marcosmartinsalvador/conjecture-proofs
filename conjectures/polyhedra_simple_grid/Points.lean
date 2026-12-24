import conjectures.polyhedra_simple_grid.Sizes
import conjectures.polyhedra_simple_grid.Round

/-! Section 2 of `PROOF.md`: whole planes, one for each face, such that the three planes of a triangle meet in a whole point
that is strictly inside all other planes (`exists_points`). -/

namespace PolyhedraGrid

open Finset Classical Sphere

variable {V : Type} [Fintype V] {S : Sphere V}

/-- the corners and the origin -/
def wo {R : Type*} [Zero R] (n : V → Fin 3 → R) : Option V → Fin 3 → R := fun o => o.elim (fun _ => 0) n

theorem vol_wo {R : Type*} [CommRing R] (n : V → Fin 3 → R) (x y z w : V) :
    vol (wo n) (some x) (some y) (some z) (some w) = vol n x y z w := rfl

theorem vol_none {R : Type*} [CommRing R] (n : V → Fin 3 → R) (x y z : V) :
    vol (wo n) (some x) (some y) (some z) none = -d3 (n x) (n y) (n z) := by
  unfold vol wo d3 ip; simp only [Option.elim, cr_0, cr_1, cr_2]; ring

theorem vol_eq {R : Type*} [CommRing R] (n : V → Fin 3 → R) (x y z w : V) :
    vol n x y z w = ip (n w) (nu (n x) (n y) (n z) 1 1 1) - d3 (n x) (n y) (n z) := by
  unfold vol d3 nu ip; simp only [cr_0, cr_1, cr_2]; ring

theorem exists_centre [Nonempty V] (hV : 4 ≤ Fintype.card V) {q : V → Fin 3 → ℤ} {R : ℕ}
    (hq : ∀ x k, 0 ≤ q x k ∧ q x k ≤ R) (hv : ∀ x y z w, S.T x y z → w ≠ x → w ≠ y → w ≠ z → 0 < vol q x y z w) :
    ∃ b : V → Fin 3 → ℤ, (∀ x k, |b x k| ≤ Fintype.card V * R) ∧
      ∀ x y z, S.T x y z → ∀ o : Option V, o ≠ some x → o ≠ some y → o ≠ some z → 1 ≤ vol (wo b) (some x) (some y) (some z) o := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (Fintype.card V : ℤ) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  refine ⟨fun x k => N * q x k - ∑ g, q g k, fun x k => ?_, fun x y z hT o h1 h2 h3 => ?_⟩
  · have a1 : 0 ≤ ∑ g, q g k := sum_nonneg fun g _ => (hq g k).1
    have a2 : ∑ g, q g k ≤ N * R := by
      calc _ ≤ ∑ _g : V, (R : ℤ) := sum_le_sum fun g _ => (hq g k).2
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hN]
    have a3 := mul_le_mul_of_nonneg_left (hq x k).2 (by linarith : 0 ≤ N)
    have a4 := mul_nonneg (by linarith : 0 ≤ N) (hq x k).1
    rw [← hN, abs_le]; constructor <;> linarith
  · rcases o with _ | w
    · have hsum : ∑ w, vol q x y z w = -d3 (fun k => q y k - q x k) (fun k => q z k - q x k) (fun k => N * q x k - ∑ g, q g k) := by
        have e : ∀ w, vol q x y z w = ip (cr (fun k => q y k - q x k) (fun k => q z k - q x k)) (q w) -
            ip (cr (fun k => q y k - q x k) (fun k => q z k - q x k)) (q x) := fun w => by unfold vol ip; simp only [cr_0, cr_1, cr_2]; ring
        rw [sum_congr rfl fun w _ => e w, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN]
        unfold d3
        generalize cr (fun k => q y k - q x k) (fun k => q z k - q x k) = c
        unfold ip; rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; ring
      have hpos : 0 < ∑ w, vol q x y z w := by
        obtain ⟨w, hw⟩ : ∃ w, w ∉ ({x, y, z} : Finset V) := by
          by_contra hcon; push Not at hcon
          have := card_le_card (show (univ : Finset V) ⊆ {x, y, z} from fun w _ => hcon w)
          have := card_le_three (a := x) (b := y) (c := z)
          rw [card_univ] at *; omega
        simp only [mem_insert, mem_singleton, not_or] at hw
        refine sum_pos' (fun w _ => ?_) ⟨w, mem_univ _, hv x y z w hT hw.1 hw.2.1 hw.2.2⟩
        by_cases e1 : w = x
        · rw [e1]; unfold vol; exact le_of_eq (by ring)
        by_cases e2 : w = y
        · rw [e2]; unfold vol; exact le_of_eq (by ring)
        by_cases e3 : w = z
        · rw [e3]; unfold vol; exact le_of_eq (by ring)
        exact (hv x y z w hT e1 e2 e3).le
      rw [vol_none]
      have e : -d3 (fun k => N * q x k - ∑ g, q g k) (fun k => N * q y k - ∑ g, q g k) (fun k => N * q z k - ∑ g, q g k) =
          N ^ 2 * ∑ w, vol q x y z w := by
        rw [hsum]; unfold d3 ip; simp only [cr_0, cr_1, cr_2]; ring
      rw [e]; exact Int.add_one_le_iff.2 (mul_pos (by positivity) hpos)
    · rw [vol_wo]
      have e : vol (fun x k => N * q x k - ∑ g, q g k) x y z w = N ^ 3 * vol q x y z w := by unfold vol; ring
      have := hv x y z w hT (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) (fun h => h3 (by rw [h]))
      rw [e]; exact Int.add_one_le_iff.2 (mul_pos (by positivity) this)

theorem exists_points : ∃ C : ℕ, ∀ (V : Type) [Fintype V] (S : Sphere V) (a b c : V) (q : V → Fin 3 → ℤ), 4 ≤ Fintype.card V → S.T a b c →
    (∀ x k, 0 ≤ q x k ∧ q x k ≤ (Fintype.card V : ℤ) ^ 2281) →
    (∀ x y z w, S.T x y z → w ≠ x → w ≠ y → w ≠ z → 0 < vol q x y z w) →
    ∃ (n : V → Fin 3 → ℤ) (d : V → ℤ) (v : V → V → V → Fin 3 → ℤ), ∀ x y z, S.T x y z → d3 (n x) (n y) (n z) ≠ 0 ∧
      ip (n x) (v x y z) = d x ∧ ip (n y) (v x y z) = d y ∧ ip (n z) (v x y z) = d z ∧
      (∀ w, w ≠ x → w ≠ y → w ≠ z → ip (n w) (v x y z) < d w) ∧ ∀ k, |v x y z k| ≤ (Fintype.card V : ℤ) ^ C := by
  obtain ⟨C, hC⟩ := exists_sizes
  refine ⟨C, fun V _ S a b c q hV hT hq hv => ?_⟩
  haveI : Nonempty V := ⟨a⟩
  obtain ⟨Y, B, k, H, K, Z, hK1, hK2, hK3, hK4⟩ := hC _ hV
  obtain ⟨b, hb1, hb2⟩ := exists_centre (S := S) (R := Fintype.card V ^ 2281) hV (by push_cast; exact hq) hv
  generalize hN : Fintype.card V = N at *
  obtain ⟨R, hR⟩ : ∃ R, R = N ^ 2282 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact Nat.one_le_pow _ _ (by omega)
  have hb1' : ∀ x k, |b x k| ≤ (R : ℤ) := fun x k => (hb1 x k).trans (le_of_eq (by
    rw [hR, ← Nat.cast_mul, ← pow_succ']))
  rw [← hR] at hK2 hK3
  obtain ⟨E, hE⟩ : ∃ E, E = shift Y B := ⟨_, rfl⟩
  rw [← hE] at hK2 hK3
  have hE36 : 36 ≤ E := by rw [hE]; unfold shift; omega
  have hEz : (36 : ℤ) + 2 * (216000 * primorial Y : ℕ) * (B : ℤ) ^ 4 = E := by rw [hE]; unfold shift; push_cast; ring
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℤ, S0 = 24 * (6 * (H : ℤ) ^ 3) ^ 6 * H ^ 3 + 1 := ⟨_, rfl⟩
  obtain ⟨n, c, d, I⟩ := exists_all (S := S) (base := fun f k => K * b f k) (S0 := S0) (hN ▸ Z)
    (fun f k => by
      rw [hEz, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ K)]
      have h1 := mul_le_mul_of_nonneg_left (hb1' f k) (by positivity : (0 : ℤ) ≤ K)
      have h2 : ((K * R + E : ℕ) : ℤ) ≤ H := by exact_mod_cast hK2
      push_cast at h2; linarith)
    (fun f k => (Int.natCast_dvd_natCast.2 hK1).mul_right _) hT
  have hNpos : 0 < N := by omega
  have hnear : ∀ f k, |n f k - K * b f k| ≤ E := fun f k => by rw [← hEz]; exact I.near f (mem_univ _) k
  have hnH : ∀ f k, |n f k| ≤ H := fun f k => by
    have h2 := abs_add_le (n f k - K * b f k) (K * b f k); rw [sub_add_cancel, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ K)] at h2
    have h1 := mul_le_mul_of_nonneg_left (hb1' f k) (by positivity : (0 : ℤ) ≤ K)
    have h3 : ((K * R + E : ℕ) : ℤ) ≤ H := by exact_mod_cast hK2
    push_cast at h3; linarith [hnear f k]
  have hH1 : (1 : ℤ) ≤ H := by
    have : 1 ≤ H := by omega
    exact_mod_cast this
  -- the shape
  have hshape : ∀ x y z, S.T x y z → ∀ o : Option V, o ≠ some x → o ≠ some y → o ≠ some z →
      1 ≤ vol (wo n) (some x) (some y) (some z) o := by
    intro x y z hT o h1 h2 h3
    have hb := hb2 x y z hT o h1 h2 h3
    let p' : Option V → Fin 3 → ℝ := fun o k => (K : ℝ) * ((wo b o k : ℤ) : ℝ)
    let q' : Option V → Fin 3 → ℝ := fun o k => ((wo n o k : ℤ) : ℝ)
    have hKpos : (0 : ℝ) < K := by have : 0 < K := by omega
                                   exact_mod_cast this
    have hRpos : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have hK3' : 336 * (E : ℝ) * ((R : ℝ)) ^ 2 < K := by exact_mod_cast hK3
    have hE36' : (36 : ℝ) ≤ E := by exact_mod_cast hE36
    have hER : (E : ℝ) ≤ K * (R : ℝ) := by
      have a1 : (1 : ℝ) ≤ ((R : ℝ)) ^ 2 := one_le_pow₀ hRpos
      have a2 : (E : ℝ) ≤ K := by nlinarith
      nlinarith
    have hvol := vol_near (p := p') (q := q') (R := K * (R : ℝ)) (e := E) hER
      (by
        rintro (_ | f) k
        · show |(K : ℝ) * (((0 : ℤ)) : ℝ)| ≤ _; simp only [Int.cast_zero, mul_zero, abs_zero]; positivity
        · show |(K : ℝ) * ((b f k : ℤ) : ℝ)| ≤ _
          rw [abs_mul, abs_of_pos hKpos]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb1' f k) hKpos.le)
      (by
        rintro (_ | f) k
        · show |(((0 : ℤ)) : ℝ) - (K : ℝ) * (((0 : ℤ)) : ℝ)| ≤ _; simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero]; linarith
        · show |((n f k : ℤ) : ℝ) - (K : ℝ) * ((b f k : ℤ) : ℝ)| ≤ _
          exact_mod_cast hnear f k)
      (some x) (some y) (some z) o
    simp only [p', q'] at hvol
    rw [vol_mul (fun o k => ((wo b o k : ℤ) : ℝ)) (K : ℝ), vol_cast, vol_cast] at hvol
    have hb' : (1 : ℝ) ≤ ((vol (wo b) (some x) (some y) (some z) o : ℤ) : ℝ) := by exact_mod_cast hb
    have a1 : (K : ℝ) ^ 3 * 1 ≤ K ^ 3 * ((vol (wo b) (some x) (some y) (some z) o : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hb' (by positivity)
    have a2 : 336 * ((E : ℝ) * (K * (R : ℝ)) ^ 2) < K ^ 3 := by
      calc _ = 336 * (E : ℝ) * ((R : ℝ)) ^ 2 * K ^ 2 := by ring
        _ < K * K ^ 2 := mul_lt_mul_of_pos_right hK3' (by positivity)
        _ = _ := by ring
    have a3 : (0 : ℝ) < ((vol (wo n) (some x) (some y) (some z) o : ℤ) : ℝ) := by linarith
    exact Int.add_one_le_iff.2 (by exact_mod_cast a3)
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (6 * (H : ℤ) ^ 3) ^ 6 := ⟨_, rfl⟩
  have hM1 : 0 ≤ M := by rw [hM]; positivity
  rw [← hM] at hS0
  have hH3 : (0 : ℤ) ≤ (H : ℤ) ^ 3 := by positivity
  have hS1 : 0 ≤ S0 := by rw [hS0]; positivity
  have hht : ∀ f, 0 ≤ d f - S0 ∧ d f - S0 ≤ M := fun f => by
    have := I.ht f (mem_univ _); rw [← hM] at this; constructor <;> linarith
  have hnu : ∀ x y z (a b c X : ℤ), |a| ≤ X → |b| ≤ X → |c| ≤ X → ∀ k, |nu (n x) (n y) (n z) a b c k| ≤ 6 * (X * H ^ 2) := by
    intro x y z a b c X ha hb hc k
    have hX := (abs_nonneg _).trans ha
    have h1 : ∀ (a : ℤ) (x y : V), |a| ≤ X → |a * cr (n x) (n y) k| ≤ X * (2 * (H * H)) := fun a x y ha => by
      rw [abs_mul]; exact mul_le_mul ha (cr_le (hnH x) (hnH y) k) (abs_nonneg _) hX
    unfold nu
    refine (abs_add_three _ _ _).trans ?_
    have := h1 a y z ha; have := h1 b z x hb; have := h1 c x y hc
    calc _ ≤ X * (2 * (H * H)) + X * (2 * (H * H)) + X * (2 * ((H : ℤ) * H)) := by linarith
      _ = _ := by ring
  have hD6 : ∀ x y z, |d3 (n x) (n y) (n z)| ≤ 6 * H ^ 3 := fun x y z => by
    have := ip_le (cr_le (hnH x) (hnH y)) (hnH z)
    calc _ ≤ _ := this
      _ = _ := by ring
  refine ⟨n, fun f => 216000 * d f, fun x y z k => 216000 * nu (n x) (n y) (n z) (d x) (d y) (d z) k / d3 (n x) (n y) (n z), fun x y z hT => ?_⟩
  have hD : d3 (n x) (n y) (n z) < 0 := by
    have := hshape x y z hT none (by simp) (by simp) (by simp); rw [vol_none] at this; linarith
  have hw := I.whole x (mem_univ _) y (mem_univ _) z (mem_univ _) hT
  have hip : ∀ u : Fin 3 → ℤ, d3 (n x) (n y) (n z) * ip u (fun k => 216000 * nu (n x) (n y) (n z) (d x) (d y) (d z) k / d3 (n x) (n y) (n z)) =
      216000 * ip u (nu (n x) (n y) (n z) (d x) (d y) (d z)) := by
    intro u
    have h0 := Int.mul_ediv_cancel' (hw 0); have h1 := Int.mul_ediv_cancel' (hw 1); have h2 := Int.mul_ediv_cancel' (hw 2)
    unfold ip; simp only []
    linear_combination u 0 * h0 + u 1 * h1 + u 2 * h2
  refine ⟨hD.ne, ?_, ?_, ?_, fun w h1 h2 h3 => ?_, fun k => ?_⟩
  · refine mul_left_cancel₀ hD.ne ?_; rw [hip, ip_nu_1]; ring
  · refine mul_left_cancel₀ hD.ne ?_; rw [hip, ip_nu_2]; ring
  · refine mul_left_cancel₀ hD.ne ?_; rw [hip, ip_nu_3]; ring
  · have hvw := hshape x y z hT (some w) (by simpa using h1) (by simpa using h2) (by simpa using h3)
    rw [vol_wo, vol_eq] at hvw
    have e1 : ip (n w) (nu (n x) (n y) (n z) (d x) (d y) (d z)) - d3 (n x) (n y) (n z) * d w =
        S0 * (ip (n w) (nu (n x) (n y) (n z) 1 1 1) - d3 (n x) (n y) (n z)) +
        (ip (n w) (nu (n x) (n y) (n z) (d x - S0) (d y - S0) (d z - S0)) - d3 (n x) (n y) (n z) * (d w - S0)) := by
      unfold ip nu; ring
    have hab : ∀ f, |d f - S0| ≤ M := fun f => by rw [abs_of_nonneg (hht f).1]; exact (hht f).2
    have a1 := ip_le (hnH w) (hnu x y z _ _ _ M (hab x) (hab y) (hab z))
    have a2 : |d3 (n x) (n y) (n z) * (d w - S0)| ≤ 6 * H ^ 3 * M := by
      rw [abs_mul]; exact mul_le_mul (hD6 x y z) (hab w) (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left hvw hS1
    have a4 : 3 * ((H : ℤ) * (6 * (M * H ^ 2))) = 18 * M * H ^ 3 := by ring
    have a5 : 0 < ip (n w) (nu (n x) (n y) (n z) (d x) (d y) (d z)) - d3 (n x) (n y) (n z) * d w := by
      rw [e1]; rw [a4] at a1
      have b1 := (abs_le.1 a1).1; have b2 := (abs_le.1 a2).2
      have b3 : 6 * (H : ℤ) ^ 3 * M = 6 * M * H ^ 3 := by ring
      have b4 : S0 = 18 * M * (H : ℤ) ^ 3 + 6 * M * H ^ 3 + 1 := by rw [hS0]; ring
      linarith
    have a6 : d3 (n x) (n y) (n z) * (216000 * d w) <
        d3 (n x) (n y) (n z) * ip (n w) (fun k => 216000 * nu (n x) (n y) (n z) (d x) (d y) (d z) k / d3 (n x) (n y) (n z)) := by
      rw [hip]; linarith
    exact (mul_lt_mul_left_of_neg hD).1 a6
  · beta_reduce
    have hd : ∀ f, |d f| ≤ 26 * (M * H ^ 3) := fun f => by
      have h1 := hht f
      have h2 : (1 : ℤ) ≤ H ^ 3 := one_le_pow₀ hH1
      have h3 : M * 1 ≤ M * H ^ 3 := mul_le_mul_of_nonneg_left h2 hM1
      have h4 : (1 : ℤ) ≤ M := by rw [hM]; exact one_le_pow₀ (by linarith)
      have h5 : S0 = 24 * (M * (H : ℤ) ^ 3) + 1 := by rw [hS0]; ring
      rw [abs_of_nonneg (by linarith)]; linarith
    have h1 := hnu x y z _ _ _ _ (hd x) (hd y) (hd z) k
    have h2 := Int.mul_ediv_cancel' (hw k)
    generalize 216000 * nu (n x) (n y) (n z) (d x) (d y) (d z) k / d3 (n x) (n y) (n z) = r at *
    have h3 : |r| ≤ |d3 (n x) (n y) (n z) * r| := by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hD.ne)
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 216000)] at h3
    have h4 : ((216000 * (6 * 26) * (6 * H ^ 3) ^ 6 * H ^ 5 : ℕ) : ℤ) ≤ ((N ^ C : ℕ) : ℤ) := Int.ofNat_le.2 hK4
    push_cast at h4
    rw [← hM] at h4
    calc |r| ≤ 216000 * (6 * (26 * (M * H ^ 3) * H ^ 2)) := by linarith
      _ = 216000 * (6 * 26) * M * H ^ 5 := by ring
      _ ≤ _ := h4

end PolyhedraGrid
