import conjectures.queue_by_stack.Ent6

/-!
# Section 3, third line of (3), part 1: the reflected prefix given a finer prefix

`N = X_a ∘ R_s` with `R_s x = s - x`. On each fibre of `X_{a+u}` (an interval of `2^(m-a-u)`
consecutive residues) `N` takes at most two values, and two values on at most `2^a` fibres
(the cuts of `N` are the `2^a` points `x` with `s - x ≡ 0 mod 2^(m-a)`). Hence
`H(N | X_{a+u}) ≤ 2^{-u}`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4 Ent5

noncomputable section

namespace S3c1

variable {m : ℕ}

/-- `(s - y).val = (s.val + (2^m - y.val)) mod 2^m`. -/
private theorem val_refl (s y : Pt m) :
    (refl s y).val = (s.val + (2 ^ m - y.val)) % 2 ^ m := by
  have hy : y.val ≤ 2 ^ m := (ZMod.val_lt y).le
  have : refl s y = (((s.val + (2 ^ m - y.val)) : ℕ) : Pt m) := by
    unfold refl
    rw [Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  rw [this, ZMod.val_natCast]

/-- `X_a (s - y) = ⌊(s.val + 2^m - y.val) / 2^(m-a)⌋ mod 2^a`. -/
private theorem Xb_refl {a : ℕ} (ha : a ≤ m) (s y : Pt m) :
    Xb a (refl s y) = (s.val + (2 ^ m - y.val)) / 2 ^ (m - a) % 2 ^ a := by
  have hn : 2 ^ (m - a) * 2 ^ a = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel ha]
  have h := Nat.mod_mul_right_div_self (s.val + (2 ^ m - y.val)) (2 ^ (m - a)) (2 ^ a)
  rw [hn] at h
  unfold Xb
  rw [val_refl, h]

/-- Subtracting less than `W` lowers the quotient by at most one. -/
private theorem div_sub_cases {σ i W : ℕ} (hW : 0 < W) (hi : i < W) (hiσ : i ≤ σ) :
    (σ - i) / W = σ / W ∨ (σ - i) / W = σ / W - 1 := by
  have h1 : (σ - i) / W ≤ σ / W := Nat.div_le_div_right (Nat.sub_le _ _)
  have h2 : σ / W ≤ (σ - i) / W + 1 := by
    rw [← Nat.add_div_right _ hW]
    exact Nat.div_le_div_right (by omega)
  generalize (σ - i) / W = p at *
  generalize σ / W = q at *
  omega

/-- Subtracting at most the remainder keeps the quotient. -/
private theorem div_sub_eq {σ i W : ℕ} (hW : 0 < W) (hi : i ≤ σ % W) :
    (σ - i) / W = σ / W := by
  have hσ := Nat.mod_add_div σ W
  have hlt := Nat.mod_lt σ hW
  rw [show σ - i = (σ % W - i) + W * (σ / W) by omega, Nat.add_mul_div_left _ _ hW,
    Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt), zero_add]

/-- Description of the points of the fibre of `X_{a+u}` through `x`. -/
private theorem fibre_val {a u : ℕ} (hau : a + u ≤ m) (s x y : Pt m)
    (hy : Xb (a + u) y = Xb (a + u) x) {w σ : ℕ} (hw_def : w = 2 ^ (m - (a + u)))
    (hσ : σ = s.val + (2 ^ m - x.val / w * w)) :
    y.val % w < w ∧ y.val % w ≤ σ ∧
      Xb a (refl s y) = (σ - y.val % w) / 2 ^ (m - a) % 2 ^ a := by
  subst hσ hw_def
  set w := 2 ^ (m - (a + u))
  have hw : 0 < w := by positivity
  have hyv : y.val / w = x.val / w := hy
  have hylt : y.val < 2 ^ m := ZMod.val_lt y
  have hdec := Nat.div_add_mod y.val w
  rw [hyv] at hdec
  refine ⟨Nat.mod_lt _ hw, ?_, ?_⟩
  · have : x.val / w * w = w * (x.val / w) := Nat.mul_comm _ _
    omega
  · rw [Xb_refl (by omega)]
    congr 2
    have : x.val / w * w = w * (x.val / w) := Nat.mul_comm _ _
    omega

theorem nvals_refl_le_two {a u : ℕ} (hau : a + u ≤ m) (s x : Pt m) :
    nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x ≤ 2 := by
  set w := 2 ^ (m - (a + u)) with hw_def
  set W := 2 ^ (m - a) with hW_def
  set σ := s.val + (2 ^ m - x.val / w * w) with hσ
  have hW : 0 < W := by positivity
  have hwW : w ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold nvals
  have hsub : (univ.filter fun y => Xb (a + u) y = Xb (a + u) x).image
      (fun y => Xb a (refl s y)) ⊆ {σ / W % 2 ^ a, (σ / W - 1) % 2 ^ a} := by
    intro v hv
    simp only [mem_image, mem_filter, mem_univ, true_and] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨h1, h2, h3⟩ := fibre_val hau s x y hy hw_def hσ
    rw [h3]
    rcases div_sub_cases hW (lt_of_lt_of_le h1 hwW) h2 with h | h <;> rw [h] <;> simp
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- A split fibre has `σ mod W < w`. -/
private theorem split_mod_lt {a u : ℕ} (hau : a + u ≤ m) (s x : Pt m)
    (h2 : 2 ≤ nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x) :
    (s.val + (2 ^ m - x.val / 2 ^ (m - (a + u)) * 2 ^ (m - (a + u)))) % 2 ^ (m - a) <
      2 ^ (m - (a + u)) := by
  by_contra hc
  push Not at hc
  set w := 2 ^ (m - (a + u)) with hw_def
  set W := 2 ^ (m - a) with hW_def
  set σ := s.val + (2 ^ m - x.val / w * w) with hσ
  have hW : 0 < W := by positivity
  have hsub : (univ.filter fun y => Xb (a + u) y = Xb (a + u) x).image
      (fun y => Xb a (refl s y)) ⊆ {σ / W % 2 ^ a} := by
    intro v hv
    simp only [mem_image, mem_filter, mem_univ, true_and] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨h1, -, h3⟩ := fibre_val hau s x y hy hw_def hσ
    rw [h3, div_sub_eq hW (by omega)]
    simp
  have := (card_le_card hsub).trans_eq (card_singleton _)
  unfold nvals at h2
  omega

/-- A split fibre lies in one residue class of `X_{a+u}` modulo `2^u`. -/
private theorem split_class {a u : ℕ} (hau : a + u ≤ m) (s x : Pt m)
    (h2 : 2 ≤ nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x) :
    x.val / 2 ^ (m - (a + u)) % 2 ^ u = s.val % 2 ^ (m - a) / 2 ^ (m - (a + u)) := by
  have hr := split_mod_lt hau s x h2
  set w := 2 ^ (m - (a + u)) with hw_def
  set W := 2 ^ (m - a) with hW_def
  obtain ⟨q, hq⟩ : ∃ q, q = x.val / w := ⟨_, rfl⟩
  rw [← hq] at hr ⊢
  have hw : 0 < w := by positivity
  have hWw : W = 2 ^ u * w := by
    rw [hW_def, hw_def, ← pow_add]; congr 1; omega
  have hnW : 2 ^ m = W * 2 ^ a := by
    rw [hW_def, ← pow_add]; congr 1; omega
  have hqw : q * w ≤ 2 ^ m := by
    have := Nat.div_mul_le_self x.val w
    rw [← hq] at this
    have := ZMod.val_lt x
    omega
  set l := q % 2 ^ u with hl
  set h := q / 2 ^ u with hh
  have hql : q = 2 ^ u * h + l := (Nat.div_add_mod q (2 ^ u)).symm
  have hl_lt : l < 2 ^ u := Nat.mod_lt _ (by positivity)
  have hlw : l * w + w ≤ W := by
    rw [hWw, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl_lt
  have hqw' : q * w = W * h + l * w := by rw [hql, hWw]; ring
  set σ := s.val + (2 ^ m - q * w) with hσ
  set r := σ % W with hr_def
  have hσd := Nat.mod_add_div σ W
  -- `r + l w ≡ s.val (mod W)`, both sides below `W`
  have hkey : s.val % W = r + l * w := by
    have e : s.val + W * 2 ^ a = (r + l * w) + W * (σ / W + h) := by
      rw [mul_add]; omega
    have := congrArg (· % W) e
    simp only [Nat.add_mul_mod_self_left] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [hkey, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hr, zero_add]

theorem card_split_le {a u : ℕ} (hau : a + u ≤ m) (s : Pt m) :
    (univ.filter fun x => 2 ≤ nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x).card ≤
      2 ^ (m - u) := by
  set w := 2 ^ (m - (a + u)) with hw_def
  set W := 2 ^ (m - a) with hW_def
  set c := s.val % W / w with hc
  have hw : 0 < w := by positivity
  have hWw : W = w * 2 ^ u := by
    rw [hW_def, hw_def, ← pow_add]; congr 1; omega
  have hnW : 2 ^ m = W * 2 ^ a := by
    rw [hW_def, ← pow_add]; congr 1; omega
  have hcard : (range (2 ^ a) ×ˢ range w).card = 2 ^ (m - u) := by
    rw [card_product, card_range, card_range, hw_def, ← pow_add]; congr 1; omega
  rw [← hcard]
  refine card_le_card_of_injOn (fun x : Pt m => (x.val / W, x.val % w)) ?_ ?_
  · intro x _
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨?_, Nat.mod_lt _ hw⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← hnW]
    exact ZMod.val_lt x
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have cx := split_class hau s x hx
    have cy := split_class hau s y hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have dx : x.val / w / 2 ^ u = x.val / W := by rw [Nat.div_div_eq_div_mul, ← hWw]
    have dy : y.val / w / 2 ^ u = y.val / W := by rw [Nat.div_div_eq_div_mul, ← hWw]
    have qx := Nat.div_add_mod (x.val / w) (2 ^ u)
    have qy := Nat.div_add_mod (y.val / w) (2 ^ u)
    have ex := Nat.div_add_mod x.val w
    have ey := Nat.div_add_mod y.val w
    rw [dx, cx] at qx
    rw [dy, cy] at qy
    apply ZMod.val_injective
    have : x.val / w = y.val / w := by rw [← qx, ← qy, h1]
    rw [← ex, ← ey, this, h2]

theorem condEnt_refl_le {a u : ℕ} (hau : a + u ≤ m) (s : Pt m) :
    condEnt (fun y => Xb a (refl s y)) (Xb (a + u)) ≤ (1 / 2 : ℝ) ^ u := by
  refine (condEnt_le_avg_logb_nvals _ _).trans ?_
  have hpt : ∀ x : Pt m,
      Real.logb 2 (nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x : ℝ) ≤
        if 2 ≤ nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x then 1 else 0 := by
    intro x
    have h1 := one_le_nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x
    have h2 := nvals_refl_le_two hau s x
    interval_cases hn : nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x <;> simp
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Pt m))) => hpt x
  rw [Finset.sum_boole] at hsum
  have hc : ((univ.filter fun x => 2 ≤ nvals (fun y => Xb a (refl s y)) (Xb (a + u)) x).card
      : ℝ) ≤ 2 ^ (m - u) := by exact_mod_cast card_split_le hau s
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ hpos]
  have hm : (2 : ℝ) ^ m = 2 ^ (m - u) * 2 ^ u := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc _ ≤ (2 : ℝ) ^ (m - u) := hsum.trans hc
    _ = (1 / 2) ^ u * 2 ^ m := by
      rw [hm, one_div_pow]; field_simp

end S3c1

end

end QueueByStack.Analysis
