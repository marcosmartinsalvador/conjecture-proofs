import conjectures.torus_grid_crossing.Total

/-!
# The four reflections, and the lower bound for abstract systems
-/

namespace TorusGridCrossing

open Finset

variable {m n : ℕ}

/-- The reflection `i ↦ -i`. -/
def Sys.flipX (S : Sys m n) : Sys m n where
  P v := S.P (-v.1, v.2)
  R v := S.R (-v.1 - 1, v.2)
  B v := S.B (-v.1, v.2)
  hR v := by
    have := (S.hR (-v.1 - 1, v.2)).symm
    convert this using 2 <;> ext <;> simp; ring
  hB v := by
    have := S.hB (-v.1, v.2)
    convert this using 2; ext <;> simp
  rb v w := S.rb (-v.1 - 1, v.2) (-w.1, w.2)
  bb v w := S.bb (-v.1, v.2) (-w.1, w.2)
  rr v w := S.rr (-v.1 - 1, v.2) (-w.1 - 1, w.2)
  rb0 _ _ := S.rb0 _ _
  bb0 _ _ := S.bb0 _ _
  rr0 _ _ := S.rr0 _ _
  rb1 v w h1 h2 h3 h4 hz := by
    refine S.rb1 _ _ ?_ ?_ ?_ ?_ hz <;>
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at * <;>
      rintro ⟨a, b⟩
    · exact h3 ⟨by linear_combination -a, b⟩
    · exact h4 ⟨by linear_combination -a, b⟩
    · exact h1 ⟨by linear_combination -a, b⟩
    · exact h2 ⟨by linear_combination -a, b⟩
  bb1 v w h1 h2 h3 hz := by
    refine S.bb1 _ _ ?_ ?_ ?_ hz <;>
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at * <;>
      rintro ⟨a, b⟩
    · exact h1 ⟨by linear_combination -a, b⟩
    · exact h2 ⟨by linear_combination -a, b⟩
    · exact h3 ⟨by linear_combination -a, b⟩
  rr1 v w h1 h2 h3 hz := by
    refine S.rr1 _ _ ?_ ?_ ?_ hz <;>
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at * <;>
      rintro ⟨a, b⟩
    · exact h1 ⟨by linear_combination -a, b⟩
    · exact h3 ⟨by linear_combination -a, b⟩
    · exact h2 ⟨by linear_combination -a, b⟩

/-- The reflection `j ↦ -j`. -/
def Sys.flipY (S : Sys m n) : Sys m n where
  P v := S.P (v.1, -v.2)
  R v := S.R (v.1, -v.2)
  B v := S.B (v.1, -v.2 - 1)
  hR v := by
    have := S.hR (v.1, -v.2)
    convert this using 2; ext <;> simp
  hB v := by
    have := (S.hB (v.1, -v.2 - 1)).symm
    convert this using 2 <;> ext <;> simp; ring
  rb v w := S.rb (v.1, -v.2) (w.1, -w.2 - 1)
  bb v w := S.bb (v.1, -v.2 - 1) (w.1, -w.2 - 1)
  rr v w := S.rr (v.1, -v.2) (w.1, -w.2)
  rb0 _ _ := S.rb0 _ _
  bb0 _ _ := S.bb0 _ _
  rr0 _ _ := S.rr0 _ _
  rb1 v w h1 h2 h3 h4 hz := by
    refine S.rb1 _ _ ?_ ?_ ?_ ?_ hz <;>
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at * <;>
      rintro ⟨a, b⟩
    · exact h2 ⟨a, by linear_combination -b⟩
    · exact h1 ⟨a, by linear_combination -b⟩
    · exact h4 ⟨a, by linear_combination -b⟩
    · exact h3 ⟨a, by linear_combination -b⟩
  bb1 v w h1 h2 h3 hz := by
    refine S.bb1 _ _ ?_ ?_ ?_ hz <;>
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at * <;>
      rintro ⟨a, b⟩
    · exact h1 ⟨a, by linear_combination -b⟩
    · exact h3 ⟨a, by linear_combination -b⟩
    · exact h2 ⟨a, by linear_combination -b⟩
  rr1 v w h1 h2 h3 hz := by
    refine S.rr1 _ _ ?_ ?_ ?_ hz <;>
      simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add] at * <;>
      rintro ⟨a, b⟩
    · exact h1 ⟨a, by linear_combination -b⟩
    · exact h2 ⟨a, by linear_combination -b⟩
    · exact h3 ⟨a, by linear_combination -b⟩

variable [NeZero m] [NeZero n] (S : Sys m n)

/-- Reindexing of a sum over the torus. -/
lemma reindex (e : ZMod m ≃ ZMod m) (e' : ZMod n ≃ ZMod n)
    (f g : ZMod m × ZMod n → ℤ) (h : ∀ v, f v = g (e v.1, e' v.2)) : ∑ v, f v = ∑ v, g v := by
  rw [← Equiv.sum_comp (e.prodCongr e') g]
  exact sum_congr rfl fun v _ => h v

lemma CC_flipX (d : ZMod m) (h : ZMod n) : CC S.flipX d h = CC S (1 - d) h :=
  reindex (Equiv.subLeft (-1)) (Equiv.refl _) _ _ fun v => by
    simp only [Sys.flipX, Equiv.subLeft_apply, Equiv.refl_apply]
    congr 1 <;> ext <;> simp <;> ring

lemma CB_flipX (d : ZMod m) (h : ZMod n) : CB S.flipX d h = CB S (-d) h :=
  reindex (Equiv.neg _) (Equiv.refl _) _ _ fun v => by
    simp only [Sys.flipX, Equiv.neg_apply, Equiv.refl_apply]
    congr 1; ext <;> simp; ring

lemma CR_flipX (d : ZMod m) (h : ZMod n) : CR S.flipX d h = CR S (-d) h :=
  reindex (Equiv.subLeft (-1)) (Equiv.refl _) _ _ fun v => by
    simp only [Sys.flipX, Equiv.subLeft_apply, Equiv.refl_apply]
    congr 1 <;> ext <;> simp <;> ring

lemma CC_flipY (d : ZMod m) (h : ZMod n) : CC S.flipY d h = CC S d (1 - h) :=
  reindex (Equiv.refl _) (Equiv.neg _) _ _ fun v => by
    simp only [Sys.flipY, Equiv.neg_apply, Equiv.refl_apply]
    congr 1; ext <;> simp; ring

lemma CB_flipY (d : ZMod m) (h : ZMod n) : CB S.flipY d h = CB S d (-h) :=
  reindex (Equiv.refl _) (Equiv.subLeft (-1)) _ _ fun v => by
    simp only [Sys.flipY, Equiv.subLeft_apply, Equiv.refl_apply]
    congr 1 <;> ext <;> simp <;> ring

lemma CR_flipY (d : ZMod m) (h : ZMod n) : CR S.flipY d h = CR S d (-h) :=
  reindex (Equiv.refl _) (Equiv.neg _) _ _ fun v => by
    simp only [Sys.flipY, Equiv.neg_apply, Equiv.refl_apply]
    congr 1; ext <;> simp; ring

/-- Moving a reflection from the counts to the weights. -/
lemma move (e : ZMod m ≃ ZMod m) (e' : ZMod n ≃ ZMod n) (he : ∀ d, e (e d) = d)
    (he' : ∀ h, e' (e' h) = h) (K C : ZMod m → ZMod n → ℤ) :
    ∑ d, ∑ h, K d h * C (e d) (e' h) = ∑ d, ∑ h, K (e d) (e' h) * C d h := by
  rw [← Equiv.sum_comp e (fun d => ∑ h, K (e d) (e' h) * C d h)]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp e' (fun h => K (e (e d)) (e' h) * C (e d) h)]
  simp only [he, he']

lemma sum_all (f : ZMod m × ZMod n → ZMod m × ZMod n → ℤ) (e : ZMod n ≃ ZMod n) :
    ∑ d, ∑ h, ∑ v, f v (v + (d, e h)) = ∑ v, ∑ w, f v w := by
  rw [← Fintype.sum_prod_type' (fun d h => ∑ v, f v (v + (d, e h))), sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft v) (f v),
    ← Equiv.sum_comp ((Equiv.refl _).prodCongr e) (fun p => f v (Equiv.addLeft v p))]
  rfl

/-- **The lower bound.** A system on the `m × n` torus with `3 ≤ m ≤ n` has at least
`(m - 2) n` pairs of meeting edges (`bb` and `rr` count every pair twice). -/
theorem lower_bound (hm : 3 ≤ m) (hmn : m ≤ n) :
    2 * ((m - 2) * n : ℤ) ≤
      2 * ∑ v, ∑ w, S.rb v w + ∑ v, ∑ w, S.bb v w + ∑ v, ∑ w, S.rr v w := by
  have hn := hm.trans hmn
  have t1 := total S hm hn
  have t2 := total S.flipX hm hn
  have t3 := total S.flipY hm hn
  have t4 := total S.flipX.flipY hm hn
  simp only [CC_flipX, CB_flipX, CR_flipX, CC_flipY, CB_flipY, CR_flipY] at t2 t3 t4
  let sx : ZMod m ≃ ZMod m := Equiv.subLeft 1
  let sy : ZMod n ≃ ZMod n := Equiv.subLeft 1
  let nx : ZMod m ≃ ZMod m := Equiv.neg _
  let ny : ZMod n ≃ ZMod n := Equiv.neg _
  have hsx : ∀ d, sx (sx d) = d := fun d => by simp [sx]
  have hsy : ∀ d, sy (sy d) = d := fun d => by simp [sy]
  have hnx : ∀ d, nx (nx d) = d := fun d => by simp [nx]
  have hny : ∀ d, ny (ny d) = d := fun d => by simp [ny]
  have i1 : ∀ d : ZMod m, Equiv.refl (ZMod m) (Equiv.refl _ d) = d := fun _ => rfl
  have i2 : ∀ d : ZMod n, Equiv.refl (ZMod n) (Equiv.refl _ d) = d := fun _ => rfl
  have a2 := move sx (Equiv.refl _) hsx i2 KC (CC S)
  have a3 := move (Equiv.refl _) sy i1 hsy KC (CC S)
  have a4 := move sx sy hsx hsy KC (CC S)
  have b2 := move nx (Equiv.refl _) hnx i2 KB (CB S)
  have b3 := move (Equiv.refl _) ny i1 hny KB (CB S)
  have b4 := move nx ny hnx hny KB (CB S)
  have c2 := move nx (Equiv.refl _) hnx i2 KR (CR S)
  have c3 := move (Equiv.refl _) ny i1 hny KR (CR S)
  have c4 := move nx ny hnx hny KR (CR S)
  simp only [sx, sy, nx, ny, Equiv.subLeft_apply, Equiv.neg_apply, Equiv.refl_apply]
    at a2 a3 a4 b2 b3 b4 c2 c3 c4
  rw [a2, b2, c2] at t2
  rw [a3, b3, c3] at t3
  rw [a4, b4, c4] at t4
  have C0 : ∀ d h, 0 ≤ CC S d h := fun d h => sum_nonneg fun v _ => S.rb0 _ _
  have B0 : ∀ d h, 0 ≤ CB S d h := fun d h => sum_nonneg fun v _ => S.bb0 _ _
  have R0 : ∀ d h, 0 ≤ CR S d h := fun d h => sum_nonneg fun v _ => S.rr0 _ _
  have bC : ∑ d, ∑ h, KC d h * CC S d h + ∑ d, ∑ h, KC (1 - d) h * CC S d h +
      ∑ d, ∑ h, KC d (1 - h) * CC S d h + ∑ d, ∑ h, KC (1 - d) (1 - h) * CC S d h ≤
      (4 * (m * (n - 2)) : ℤ) * ∑ d, ∑ h, CC S d h := by
    simp only [← sum_add_distrib, mul_sum, ← add_mul]
    exact sum_le_sum fun d _ => sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_right (KC_bound hm hmn d h) (C0 d h)
  have bB : ∑ d, ∑ h, KB d h * CB S d h + ∑ d, ∑ h, KB (-d) h * CB S d h +
      ∑ d, ∑ h, KB d (-h) * CB S d h + ∑ d, ∑ h, KB (-d) (-h) * CB S d h ≤
      (2 * (m * (n - 2)) : ℤ) * ∑ d, ∑ h, CB S d h := by
    simp only [← sum_add_distrib, mul_sum, ← add_mul]
    exact sum_le_sum fun d _ => sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_right (KB_bound hm hn d h) (B0 d h)
  have bR : ∑ d, ∑ h, KR d h * CR S d h + ∑ d, ∑ h, KR (-d) h * CR S d h +
      ∑ d, ∑ h, KR d (-h) * CR S d h + ∑ d, ∑ h, KR (-d) (-h) * CR S d h ≤
      (2 * (m * (n - 2)) : ℤ) * ∑ d, ∑ h, CR S d h := by
    simp only [← sum_add_distrib, mul_sum, ← add_mul]
    exact sum_le_sum fun d _ => sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_right (KR_bound hm hmn d h) (R0 d h)
  have sC : ∑ d, ∑ h, CC S d h = ∑ v, ∑ w, S.rb v w := sum_all S.rb (Equiv.neg _)
  have sB : ∑ d, ∑ h, CB S d h = ∑ v, ∑ w, S.bb v w := sum_all S.bb (Equiv.refl _)
  have sR : ∑ d, ∑ h, CR S d h = ∑ v, ∑ w, S.rr v w := sum_all S.rr (Equiv.refl _)
  rw [sC] at bC; rw [sB] at bB; rw [sR] at bR
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℤ) < 2 * (m * (n - 2)) := by
    have : (0 : ℤ) < m * (n - 2) := mul_pos (by linarith) (by linarith)
    linarith
  refine le_of_mul_le_mul_left ?_ pos
  linarith

end TorusGridCrossing
