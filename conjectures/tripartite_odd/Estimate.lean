import conjectures.tripartite_odd.BulkLegal

/-!
# The size of the correction vector (PROOF.md, section 7)

On each ordered pair of parts, the entries of `Ebulk` are a constant (the packets and the
rounded products of sizes) plus a small part (the rounding of the weights, the mixed words).
For numbers `f` with sum `S` and any constant `c`, `∑ |f| ≤ |S| + 2 ∑ |f - c|`; the totals `S`
are known from legality and `bulk_tot`.
-/

open Finset

namespace TripartiteOdd

variable {k r s t : ℕ} {wY : Lab (k + 1) → ℕ → Lab (k + 1)} {wZ : ℕ → Lab (k + 1)}
  {v₀ : Lab (k + 1)}

private theorem est_count (k : ℕ) (i : Fin 3) :
    ∑ x : Lab (k + 1), (if lp x = i then (1 : ℤ) else 0) = (gK k : ℤ) := by
  rw [Fintype.sum_prod_type]
  have hl : ∀ (a : Ty) (c : ZMod (k + 1)), lp ((a, c) : Lab (k + 1)) = tp a := fun _ _ => rfl
  simp only [hl, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have : ∑ a : Ty, (if tp a = i then (1 : ℤ) else 0) = 4 := by
    fin_cases i <;> decide
  rw [← Finset.mul_sum, this, gK]
  push_cast; ring

private def est_A {k : ℕ} (G : Lab (k + 1) → Lab (k + 1) → ℤ) (i j : Fin 3) : ℤ :=
  ∑ x, ∑ y, if lp x = i ∧ lp y = j then |G x y| else 0

private theorem est_split {k : ℕ} (G : Lab (k + 1) → Lab (k + 1) → ℤ)
    (hG : ∀ x y, lp x = lp y → G x y = 0) :
    (nrm G : ℤ) = est_A G 0 1 + est_A G 0 2 + est_A G 1 0 + est_A G 1 2 + est_A G 2 0 +
      est_A G 2 1 := by
  unfold nrm est_A
  push_cast
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  have hz := hG x y
  generalize lp x = a at *
  generalize lp y = b at *
  fin_cases a <;> fin_cases b <;> simp_all

private theorem est_pair {k : ℕ} (G M : Lab (k + 1) → Lab (k + 1) → ℤ) (i j : Fin 3) (c B : ℤ)
    (hB : ∀ x y, lp x = i → lp y = j → |G x y - c| ≤ B + |M x y|) :
    est_A G i j ≤ |totS i j G| + 2 * (B * (gK k : ℤ) ^ 2) + 2 * est_A M i j := by
  have hN : ∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
      (if lp x = i ∧ lp y = j then (1 : ℤ) else 0) = (gK k : ℤ) ^ 2 := by
    have : ∀ x y : Lab (k + 1), (if lp x = i ∧ lp y = j then (1 : ℤ) else 0) =
        (if lp x = i then (1 : ℤ) else 0) * (if lp y = j then (1 : ℤ) else 0) := by
      intro x y; by_cases h1 : lp x = i <;> by_cases h2 : lp y = j <;> simp [h1, h2]
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, est_count]
    ring
  have hconst : ∀ a : ℤ, ∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
      (if lp x = i ∧ lp y = j then a else 0) = a * (gK k : ℤ) ^ 2 := by
    intro a
    rw [← hN, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  have hadd : ∀ f g : Lab (k + 1) → Lab (k + 1) → ℤ, ∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
      (if lp x = i ∧ lp y = j then f x y + g x y else 0) =
      (∑ x : Lab (k + 1), ∑ y : Lab (k + 1), (if lp x = i ∧ lp y = j then f x y else 0)) +
      ∑ x : Lab (k + 1), ∑ y : Lab (k + 1), (if lp x = i ∧ lp y = j then g x y else 0) := by
    intro f g
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  have hmono : ∀ f g : Lab (k + 1) → Lab (k + 1) → ℤ,
      (∀ x y, lp x = i → lp y = j → f x y ≤ g x y) →
      ∑ x : Lab (k + 1), ∑ y : Lab (k + 1), (if lp x = i ∧ lp y = j then f x y else 0) ≤
      ∑ x : Lab (k + 1), ∑ y : Lab (k + 1), (if lp x = i ∧ lp y = j then g x y else 0) := by
    intro f g hfg
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
    split_ifs with h
    · exact hfg x y h.1 h.2
    · exact le_refl _
  unfold est_A totS
  have h1 := hmono (fun x y => |G x y|) (fun x y => |c| + |G x y - c|)
    (fun x y _ _ => by have := abs_sub_abs_le_abs_sub (G x y) c; linarith)
  rw [hadd (fun _ _ => |c|) (fun x y => |G x y - c|), hconst] at h1
  have h2 := hmono (fun x y => |G x y - c|) (fun x y => B + |M x y|) (fun x y hx hy => hB x y hx hy)
  rw [hadd (fun _ _ => B) (fun x y => |M x y|), hconst] at h2
  have h3 := hmono (fun x y => G x y - c) (fun x y => |G x y - c|) (fun x y _ _ => le_abs_self _)
  have h4 := hmono (fun x y => -|G x y - c|) (fun x y => G x y - c)
    (fun x y _ _ => neg_abs_le _)
  have h5 : ∀ f : Lab (k + 1) → Lab (k + 1) → ℤ, ∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
      (if lp x = i ∧ lp y = j then -f x y else 0) =
      -∑ x : Lab (k + 1), ∑ y : Lab (k + 1), (if lp x = i ∧ lp y = j then f x y else 0) := by
    intro f
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  rw [h5] at h4
  have h6 := hadd (fun _ _ => c) (fun x y => G x y - c)
  rw [hconst] at h6
  simp only [add_sub_cancel] at h6
  have hg : (0 : ℤ) ≤ (gK k : ℤ) ^ 2 := by positivity
  have h7 : |c| * (gK k : ℤ) ^ 2 = |c * (gK k : ℤ) ^ 2| := by
    rw [abs_mul, abs_of_nonneg hg]
  rw [h7] at h1
  have hS1 := le_abs_self (∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
    (if lp x = i ∧ lp y = j then G x y else 0))
  have hS2 := neg_abs_le (∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
    (if lp x = i ∧ lp y = j then G x y else 0))
  have h8 : |c * (gK k : ℤ) ^ 2| ≤ |∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
      (if lp x = i ∧ lp y = j then G x y else 0)| + ∑ x : Lab (k + 1), ∑ y : Lab (k + 1),
      (if lp x = i ∧ lp y = j then |G x y - c| else 0) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem est_sym {k : ℕ} (G : Lab (k + 1) → Lab (k + 1) → ℤ) (hs : ∀ x y, G x y = G y x)
    (i j : Fin 3) : totS j i G = totS i j G := by
  unfold totS
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [hs y x]
  by_cases h1 : lp x = i <;> by_cases h2 : lp y = j <;> simp [h1, h2]

private theorem est_arow {k : ℕ} (G : Lab (k + 1) → Lab (k + 1) → ℤ)
    (ha : ∀ x, lp x = 0 →
      ∑ y, (if lp y = 1 then G x y else 0) = ∑ y, (if lp y = 2 then G x y else 0)) :
    totS 0 2 G = totS 0 1 G := by
  unfold totS
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : lp x = 0
  · simp only [hx, true_and]
    exact (ha x hx).symm
  · simp [hx]

private def est_p (i j : Fin 3) : Fin 3 := ⟨(6 - i.val - j.val) % 3, Nat.mod_lt _ (by norm_num)⟩

private theorem est_Uv {m : ℕ} (c : Fin 3 → ℕ) (x y : Lab m) (hxy : lp x ≠ lp y) :
    Uv c x y = (c (est_p (lp x) (lp y)) : ℤ) := by
  unfold Uv; simp only [hxy, ite_false]; rfl

private theorem est_hB (h : Hyp k r s t) (i j : Fin 3) (hij : i ≠ j) (x y : Lab (k + 1))
    (hx : lp x = i) (hy : lp y = j) :
    |Ebulk k r s t wY wZ v₀ x y -
      (((![r, s, t] i / gK k * (![r, s, t] j / gK k) : ℕ) : ℤ) -
        ((bK k r s t : ℤ) * cB k (est_p i j) + (cK k r s t : ℤ) * cC k (est_p i j) +
          (JK k r s t : ℤ) * cA k (est_p i j)))| ≤
      ((2 * (![r, s, t] i / gK k) + 2 * (![r, s, t] j / gK k) + 4 : ℕ) : ℤ) +
        |Mmix k r s t wY wZ v₀ x y| := by
  subst hx hy
  have hn := Dw_near k r s t (by have := h.hk; omega) x y hij
  have hn' : |Dw k r s t x y - ((![r, s, t] (lp x) / gK k * (![r, s, t] (lp y) / gK k) : ℕ) : ℤ)|
      ≤ ((2 * (![r, s, t] (lp x) / gK k) + 2 * (![r, s, t] (lp y) / gK k) + 4 : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hn
  unfold Ebulk
  rw [est_Uv _ x y hij, est_Uv _ x y hij, est_Uv _ x y hij]
  have he : Dw k r s t x y - (bK k r s t : ℤ) * (cB k (est_p (lp x) (lp y)) : ℤ) -
      (cK k r s t : ℤ) * (cC k (est_p (lp x) (lp y)) : ℤ) - Mmix k r s t wY wZ v₀ x y -
      (JK k r s t : ℤ) * (cA k (est_p (lp x) (lp y)) : ℤ) -
      (((![r, s, t] (lp x) / gK k * (![r, s, t] (lp y) / gK k) : ℕ) : ℤ) -
        ((bK k r s t : ℤ) * cB k (est_p (lp x) (lp y)) +
          (cK k r s t : ℤ) * cC k (est_p (lp x) (lp y)) +
          (JK k r s t : ℤ) * cA k (est_p (lp x) (lp y)))) =
      (Dw k r s t x y - ((![r, s, t] (lp x) / gK k * (![r, s, t] (lp y) / gK k) : ℕ) : ℤ)) -
        Mmix k r s t wY wZ v₀ x y := by ring
  rw [he]
  have := abs_sub (Dw k r s t x y -
    ((![r, s, t] (lp x) / gK k * (![r, s, t] (lp y) / gK k) : ℕ) : ℤ)) (Mmix k r s t wY wZ v₀ x y)
  linarith

private theorem est_Bb (k u v : ℕ) :
    2 * (((2 * (u / gK k) + 2 * (v / gK k) + 4 : ℕ) : ℤ) * (gK k : ℤ) ^ 2) ≤
      4 * (gK k : ℤ) * u + 4 * (gK k : ℤ) * v + 8 * (gK k : ℤ) ^ 2 := by
  have hu : (gK k : ℤ) * ((u / gK k : ℕ) : ℤ) ≤ u := by exact_mod_cast Nat.mul_div_le u (gK k)
  have hv : (gK k : ℤ) * ((v / gK k : ℕ) : ℤ) ≤ v := by exact_mod_cast Nat.mul_div_le v (gK k)
  have hg : (0 : ℤ) ≤ gK k := by positivity
  have h1 := mul_le_mul_of_nonneg_left hu hg
  have h2 := mul_le_mul_of_nonneg_left hv hg
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

theorem bulk_nrm (h : Hyp k r s t) (hv₀ : lp v₀ = 0)
    (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v)) (hZ : Mixed k v₀ (-2) 3 1 wZ) :
    nrm (Ebulk k r s t wY wZ v₀) ≤
      2 * (2 * k + 1) * HK k + 16 * gK k * (r + s + t) + 48 * gK k ^ 2 +
        4 * (2 * k + 1) * TK k r s t := by
  have hk := h.hk
  have hL := bulk_legal h hv₀ hY hZ
  have hq := bulk_tot h hv₀ hY hZ
  have hMn : (nrm (Mmix k r s t wY wZ v₀) : ℤ) ≤ 2 * (2 * (k : ℤ) + 1) * (TK k r s t : ℤ) := by
    exact_mod_cast mmix_nrm h
  have hsE := est_split _ hL.supp
  have hsM := est_split _ (fun x y hxy => mmix_supp (r := r) (s := s) (t := t) hv₀ hY hZ x y hxy)
  have P : ∀ i j : Fin 3, i ≠ j →
      est_A (Ebulk k r s t wY wZ v₀) i j ≤ |totS i j (Ebulk k r s t wY wZ v₀)| +
        (4 * (gK k : ℤ) * (![r, s, t] i : ℕ) + 4 * (gK k : ℤ) * (![r, s, t] j : ℕ) +
          8 * (gK k : ℤ) ^ 2) + 2 * est_A (Mmix k r s t wY wZ v₀) i j := by
    intro i j hij
    have := est_pair (Ebulk k r s t wY wZ v₀) (Mmix k r s t wY wZ v₀) i j _ _
      (fun x y hx hy => est_hB (wY := wY) (wZ := wZ) (v₀ := v₀) h i j hij x y hx hy)
    have := est_Bb k (![r, s, t] i) (![r, s, t] j)
    linarith
  have P01 := P 0 1 (by decide)
  have P02 := P 0 2 (by decide)
  have P10 := P 1 0 (by decide)
  have P12 := P 1 2 (by decide)
  have P20 := P 2 0 (by decide)
  have P21 := P 2 1 (by decide)
  have e0 : (![r, s, t] 0 : ℕ) = r := rfl
  have e1 : (![r, s, t] 1 : ℕ) = s := rfl
  have e2 : (![r, s, t] 2 : ℕ) = t := rfl
  simp only [e0, e1, e2] at P01 P02 P10 P12 P20 P21
  -- the totals
  have s10 := est_sym _ hL.sym 0 1
  have s20 := est_sym _ hL.sym 0 2
  have s21 := est_sym _ hL.sym 1 2
  have a02 := est_arow _ hL.arow
  have g12 : totS 1 2 (Ebulk k r s t wY wZ v₀) =
      (2 * (k : ℤ) - 1) * totS 0 1 (Ebulk k r s t wY wZ v₀) := hL.glob
  have hJ : JK k r s t = N2K k r s t / HK k := rfl
  have hH : 0 < HK k := by unfold HK; positivity
  have hdm : (N2K k r s t / HK k) * HK k + N2K k r s t % HK k = N2K k r s t :=
    Nat.div_add_mod' _ _
  have hml := Nat.mod_lt (N2K k r s t) hH
  have hdmZ : ((N2K k r s t / HK k : ℕ) : ℤ) * (HK k : ℤ) + ((N2K k r s t % HK k : ℕ) : ℤ) =
      (N2K k r s t : ℤ) := by exact_mod_cast hdm
  have hmlZ : ((N2K k r s t % HK k : ℕ) : ℤ) < (HK k : ℤ) := by exact_mod_cast hml
  have hm0 : (0 : ℤ) ≤ ((N2K k r s t % HK k : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [hJ] at hq
  rw [s10] at P10
  rw [s20, a02] at P20
  rw [a02] at P02
  rw [s21, g12] at P21
  rw [g12] at P12
  clear P s10 s20 s21 a02 g12 hJ hdm hml
  generalize totS 0 1 (Ebulk k r s t wY wZ v₀) = q at *
  have hq0 : 0 ≤ q := by linarith
  have hqH : q ≤ HK k := by linarith
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hk2 : (0 : ℤ) ≤ 2 * (k : ℤ) - 1 := by linarith
  rw [abs_of_nonneg (mul_nonneg hk2 hq0)] at P12 P21
  rw [abs_of_nonneg hq0] at P01 P02 P10 P20
  have hkq := mul_le_mul_of_nonneg_left hqH (Nat.cast_nonneg (α := ℤ) k)
  generalize est_A (Ebulk k r s t wY wZ v₀) 0 1 = A1 at *
  generalize est_A (Ebulk k r s t wY wZ v₀) 0 2 = A2 at *
  generalize est_A (Ebulk k r s t wY wZ v₀) 1 0 = A3 at *
  generalize est_A (Ebulk k r s t wY wZ v₀) 1 2 = A4 at *
  generalize est_A (Ebulk k r s t wY wZ v₀) 2 0 = A5 at *
  generalize est_A (Ebulk k r s t wY wZ v₀) 2 1 = A6 at *
  generalize est_A (Mmix k r s t wY wZ v₀) 0 1 = B1 at *
  generalize est_A (Mmix k r s t wY wZ v₀) 0 2 = B2 at *
  generalize est_A (Mmix k r s t wY wZ v₀) 1 0 = B3 at *
  generalize est_A (Mmix k r s t wY wZ v₀) 1 2 = B4 at *
  generalize est_A (Mmix k r s t wY wZ v₀) 2 0 = B5 at *
  generalize est_A (Mmix k r s t wY wZ v₀) 2 1 = B6 at *
  zify
  linarith

end TripartiteOdd
