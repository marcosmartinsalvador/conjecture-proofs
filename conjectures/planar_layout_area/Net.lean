import conjectures.planar_layout_area.Gem2
import conjectures.planar_layout_area.Tld3

/-! One battery in each connected part; whole numbers for the heights and the positions of the faces; the parts side by side. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

variable {X : Type*} [Fintype X] (S : Gem X)

namespace Gem

/-- in the same connected part -/
def conn (x y : X) : Prop := Relation.ReflTransGen (fun x y => ∃ k, y = S.m k x) x y

omit [Fintype X] in
theorem conn_symm {x y : X} (h : S.conn x y) : S.conn y x := by
  unfold conn at h
  induction h with
  | refl => exact .refl
  | tail _ h1 ih =>
    obtain ⟨k, rfl⟩ := h1
    exact (Relation.ReflTransGen.single ⟨k, (S.mm k _).symm⟩).trans ih

def cs : Setoid X := ⟨S.conn, fun _ => .refl, S.conn_symm, fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩
/-- the chosen node of the part of `x` -/
def rp (x : X) : X := (Quotient.mk S.cs x).out

omit [Fintype X] in
theorem rp_conn (x : X) : S.conn (S.rp x) x := Quotient.mk_out (s := S.cs) x
omit [Fintype X] in
theorem rp_eq {x y : X} (h : S.conn x y) : S.rp x = S.rp y := congrArg Quotient.out (Quotient.sound (s := S.cs) h)
omit [Fintype X] in
theorem rp_m (k : Fin 3) (x : X) : S.rp (S.m k x) = S.rp x := (S.rp_eq (Relation.ReflTransGen.single ⟨k, rfl⟩)).symm
omit [Fintype X] in
theorem rp_rp (x : X) : S.rp (S.rp x) = S.rp x := S.rp_eq (S.rp_conn x)

/-- the ends of the batteries -/
def bat (x : X) : Prop := x = S.rp x ∨ x = S.m 2 (S.rp x)

omit [Fintype X] in
theorem bat_m (x : X) : S.bat (S.m 2 x) ↔ S.bat x := by
  unfold bat
  rw [S.rp_m]
  constructor
  · rintro (h | h)
    · right; rw [← h, S.mm]
    · left; exact (inv_bij 2).1 h
  · rintro (h | h)
    · right; rw [← h]
    · left; conv_lhs => rw [h, S.mm]

omit [Fintype X] in
theorem dl_m (e : Fin 3 × X) (y : X) : S.dl e (S.m e.1 y) = - S.dl e y := by
  have e1 : S.m e.1 y = e.2 ↔ y = S.m e.1 e.2 := ⟨fun h => by rw [← h, S.mm], fun h => by rw [h, S.mm]⟩
  have e2 : S.m e.1 y = S.m e.1 e.2 ↔ y = e.2 := (inv_bij e.1).1.eq_iff
  unfold dl; simp only [e1, e2]; ring

omit [Fintype X] in
theorem dl_bat {x : X} (h : ¬S.bat x) : S.dl (2, S.rp x) x = 0 := by
  unfold bat at h; push_neg at h
  unfold dl; simp [h.1, h.2]

/-- **The potential.** Every edge carries a current; the edge at a battery less than the battery gives. -/
theorem net_ex : ∃ (c : Fin 3 → X → ℚ) (h : X → ℚ), S.Cd c ∧ (∀ k x, S.df (k, x) h ≠ 0) ∧ (∀ x, S.lap c h x = S.dl (2, S.rp x) x) ∧ ∀ x, x = S.rp x → 0 < S.df (2, x) h ∧ c 2 x * S.df (2, x) h < 1 := by
  obtain ⟨c, hc, H⟩ := live_ex S
  let h : X → ℚ := fun x => S.gr c (2, S.rp x) x
  have h1 : ∀ k x, S.df (k, x) h = S.yy c (2, S.rp x) (k, x) := fun k x => by
    unfold yy df; simp only [h, S.rp_m]
  have h2 : ∀ k x, S.df (k, x) h ≠ 0 := fun k x => by rw [h1]; exact H _ _ (S.rp_conn x) _ _
  have h3 : ∀ x, S.lap c h x = S.dl (2, S.rp x) x := fun x => by
    rw [← gr_lap hc]
    unfold lap; simp only [h, S.rp_m]
  refine ⟨c, h, hc, h2, h3, fun x hx => ?_⟩
  have p : ∀ k, 0 < S.df (k, x) h := fun k => by
    refine lt_of_le_of_ne ?_ (h2 k x).symm
    have := src hc (2, x) k
    rw [h1, ← hx]; exact this
  refine ⟨p 2, ?_⟩
  have h4 := h3 x
  rw [← hx] at h4
  unfold lap dl at h4
  rw [Fin.sum_univ_three, if_pos rfl, if_neg (S.ne _ _).symm] at h4
  have p0 : 0 < c 0 x * (h x - h (S.m 0 x)) := mul_pos (by linarith [hc.lo 0 x]) (p 0)
  have p1 : 0 < c 1 x * (h x - h (S.m 1 x)) := mul_pos (by linarith [hc.lo 1 x]) (p 1)
  change c 2 x * (h x - h (S.m 2 x)) < 1
  linarith

/-- the currents, batteries included, seen from the left side -/
def cur (c : Fin 3 → X → ℚ) (h : X → ℚ) (k : Fin 3) (x : X) : ℚ := S.sg x * (c k x * S.df (k, x) h - if k = 2 then S.dl (2, S.rp x) x else 0)

variable {S}

omit [Fintype X] in
theorem cur_m {c : Fin 3 → X → ℚ} {h : X → ℚ} (hc : S.Cd c) (k : Fin 3) (x : X) : S.cur c h k (S.m k x) = S.cur c h k x := by
  unfold cur
  have h1 := df_swap (S := S) (k, x) h
  simp only at h1
  rw [h1, S.sm, hc.sym, S.rp_m]
  by_cases hk : k = 2
  · subst hk
    have := S.dl_m (2, S.rp x) x
    simp only at this
    rw [if_pos rfl, if_pos rfl, this]; push_cast; ring
  · rw [if_neg hk, if_neg hk]; push_cast; ring

omit [Fintype X] in
theorem cur_sum {c : Fin 3 → X → ℚ} {h : X → ℚ} (h3 : ∀ x, S.lap c h x = S.dl (2, S.rp x) x) (x : X) : S.cur c h 0 x + S.cur c h 1 x + S.cur c h 2 x = 0 := by
  have := h3 x
  unfold lap at this
  rw [Fin.sum_univ_three] at this
  unfold cur df
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  simp only
  linear_combination (S.sg x : ℚ) * this

theorem denom {ι : Type*} [Fintype ι] (f : ι → ℚ) : ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = n * f i := by
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
  refine ⟨k * (f i).num, ?_⟩
  rw [hk]
  have h1 : ((f i).num : ℚ) = f i * (f i).den := (Rat.mul_den_eq_num _).symm
  push_cast; rw [h1]; ring

/-- **The tiled rectangles**, side by side, from the potential and the positions of the faces. -/
theorem tlx_ex {c : Fin 3 → X → ℚ} {h : X → ℚ} {F : Fin 3 → X → ℚ} (hc : S.Cd c) (h2 : ∀ k x, S.df (k, x) h ≠ 0) (h4 : ∀ x, x = S.rp x → 0 < S.df (2, x) h ∧ c 2 x * S.df (2, x) h < 1)
    (inv : ∀ j k x, j ≠ k → F j (S.m k x) = F j x) (hF : ∀ k x, S.cur c h k x = F (k + 2) x - F (k + 1) x) : ∃ (H : X → ℤ) (E : Fin 3 → X → ℤ), S.Tlx H E S.bat := by
  obtain ⟨n, n0, hn⟩ := denom (fun e : Option (Fin 3) × X => match e.1 with | some j => F j e.2 | none => h e.2)
  have hh : ∀ x, ∃ z : ℤ, (z : ℚ) = n * h x := fun x => hn (none, x)
  have hf : ∀ j x, ∃ z : ℤ, (z : ℚ) = n * F j x := fun j x => hn (some j, x)
  choose zh zh1 using hh
  choose zf zf1 using hf
  have nq : (0 : ℚ) < n := by exact_mod_cast n0
  have zinv : ∀ j k x, j ≠ k → zf j (S.m k x) = zf j x := fun j k x hjk => by
    have : (zf j (S.m k x) : ℚ) = zf j x := by rw [zf1, zf1, inv j k x hjk]
    exact_mod_cast this
  obtain ⟨W, hW⟩ : ∃ W : ℤ, ∀ x, |zf 1 x - zf 0 x| < W := by
    refine ⟨∑ x, |zf 1 x - zf 0 x| + 1, fun x => ?_⟩
    have := Finset.single_le_sum (f := fun x => |zf 1 x - zf 0 x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    omega
  let ix : X → ℤ := fun x => ((Fintype.equivFin X x : ℕ) : ℤ)
  have ix2 : ∀ u v, ix u = ix v → u = v := fun u v e => (Fintype.equivFin X).injective (Fin.ext (Int.ofNat.inj e))
  let of : X → ℤ := fun r => W * ix r - min (zf 0 r) (zf 1 r)
  have key : ∀ k x, ((2 * zf (k + 2) x + 2 * of (S.rp x) : ℤ) : ℚ) - ((2 * zf (k + 1) x + 2 * of (S.rp x) : ℤ) : ℚ) = 2 * n * S.cur c h k x := by
    intro k x
    push_cast
    rw [zf1, zf1, hF]; ring
  have kh : ∀ k x, ((2 * zh x : ℤ) : ℚ) - ((2 * zh (S.m k x) : ℤ) : ℚ) = 2 * n * S.df (k, x) h := by
    intro k x
    unfold df
    push_cast
    rw [zh1, zh1]; ring
  have sq1 : ∀ x, (S.sg x : ℚ) * S.sg x = 1 := fun x => by rcases S.s1 x with h | h <;> rw [h] <;> norm_num
  have cn : ∀ k x, ¬(k = 2 ∧ S.bat x) → S.cur c h k x = S.sg x * (c k x * S.df (k, x) h) := by
    intro k x hb
    unfold cur
    by_cases hk : k = 2
    · rw [if_pos hk, S.dl_bat fun h => hb ⟨hk, h⟩, sub_zero]
    · rw [if_neg hk, sub_zero]
  refine ⟨fun x => 2 * zh x, fun j x => 2 * zf j x + 2 * of (S.rp x), ⟨⟨fun j k x hjk => ?_, S.bat_m, fun k x hb => ?_, fun x hb => ?_, fun x y i hx hy h5 h6 => ?_⟩, fun j x => ⟨zf j x + of (S.rp x), by ring⟩, fun k x hb => ?_, fun k x hb => ?_⟩⟩
  · simp only [zinv j k x hjk, S.rp_m]
  · have : (0 : ℚ) < ((S.sg x * ((2 * zf (k + 2) x + 2 * of (S.rp x)) - (2 * zf (k + 1) x + 2 * of (S.rp x))) * (2 * zh x - 2 * zh (S.m k x)) : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_sub, key, kh, cn k x hb]
      have e : (S.sg x : ℚ) * (2 * n * (S.sg x * (c k x * S.df (k, x) h))) * (2 * n * S.df (k, x) h) = (S.sg x * S.sg x) * (4 * n ^ 2 * c k x * S.df (k, x) h ^ 2) := by ring
      rw [e, sq1, one_mul]
      have := hc.lo k x
      have := h2 k x
      positivity
    exact_mod_cast this
  · have : ((S.sg x * ((2 * zf (2 + 2) x + 2 * of (S.rp x)) - (2 * zf (2 + 1) x + 2 * of (S.rp x))) * (2 * zh x - 2 * zh (S.m 2 x)) : ℤ) : ℚ) < 0 := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_sub, key, kh]
      unfold cur
      rw [if_pos rfl]
      have e : ∀ d : ℚ, (S.sg x : ℚ) * (2 * n * (S.sg x * (c 2 x * S.df (2, x) h - d))) * (2 * n * S.df (2, x) h) = (S.sg x * S.sg x) * (4 * n ^ 2 * ((c 2 x * S.df (2, x) h - d) * S.df (2, x) h)) := fun d => by ring
      rw [e, sq1, one_mul]
      have p4 : (0 : ℚ) < 4 * n ^ 2 := by positivity
      refine mul_neg_of_pos_of_neg p4 ?_
      rcases hb with hb | hb
      · obtain ⟨q1, q2⟩ := h4 x hb
        have e2 : S.dl (2, S.rp x) x = 1 := by
          rw [← hb]; unfold dl; rw [if_pos rfl, if_neg (S.ne _ _).symm]; norm_num
        rw [e2]
        exact mul_neg_of_neg_of_pos (by linarith) q1
      · obtain ⟨q1, q2⟩ := h4 (S.rp x) (S.rp_rp x).symm
        have e2 : S.dl (2, S.rp x) x = -1 := by
          have := S.dl_m (2, S.rp x) (S.rp x)
          simp only at this
          rw [← hb] at this
          rw [this]; unfold dl; rw [if_pos rfl, if_neg (S.ne _ _).symm]; norm_num
        have e3 : S.df (2, x) h = - S.df (2, S.rp x) h := by
          have := df_swap (S := S) (2, S.rp x) h
          simp only at this
          rw [← hb] at this; exact this
        have e4 : c 2 x = c 2 (S.rp x) := by conv_lhs => rw [hb, hc.sym]
        rw [e2, e3, e4]
        nlinarith
    exact_mod_cast this
  · -- batteries have no common column
    have bt : ∀ y, S.bat y → ∀ i : ℤ, min (2 * zf (2 + 1) y + 2 * of (S.rp y)) (2 * zf (2 + 2) y + 2 * of (S.rp y)) ≤ i ∧ i < max (2 * zf (2 + 1) y + 2 * of (S.rp y)) (2 * zf (2 + 2) y + 2 * of (S.rp y)) →
        2 * W * ix (S.rp y) ≤ i ∧ i < 2 * W * ix (S.rp y) + 2 * W := by
      intro y hy i hi
      have e0 : zf (2 + 1) y = zf 0 (S.rp y) := by
        rcases hy with hy | hy
        · conv_lhs => rw [hy]
          rfl
        · conv_lhs => rw [hy]
          exact zinv 0 2 _ (by decide)
      have e1 : zf (2 + 2) y = zf 1 (S.rp y) := by
        rcases hy with hy | hy
        · conv_lhs => rw [hy]
          rfl
        · conv_lhs => rw [hy]
          exact zinv 1 2 _ (by decide)
      rw [e0, e1] at hi
      have h7 := hW (S.rp y)
      rw [← max_sub_min_eq_abs] at h7
      simp only [of] at hi
      have e5 : 2 * W * ix (S.rp y) = 2 * (W * ix (S.rp y)) := by ring
      rw [e5]
      generalize W * ix (S.rp y) = w at *
      omega
    obtain ⟨a1, a2⟩ := bt x hx i h5
    obtain ⟨b1, b2⟩ := bt y hy i h6
    have W0 : 0 < W := (abs_nonneg _).trans_lt (hW x)
    have e1 : ix (S.rp x) = ix (S.rp y) := by
      have c1 : ix (S.rp x) < ix (S.rp y) + 1 := by
        by_contra hh
        have : 2 * W * (ix (S.rp y) + 1) ≤ 2 * W * ix (S.rp x) := mul_le_mul_of_nonneg_left (not_lt.1 hh) (by omega)
        linarith
      have c2 : ix (S.rp y) < ix (S.rp x) + 1 := by
        by_contra hh
        have : 2 * W * (ix (S.rp x) + 1) ≤ 2 * W * ix (S.rp y) := mul_le_mul_of_nonneg_left (not_lt.1 hh) (by omega)
        linarith
      omega
    have e2 := ix2 _ _ e1
    unfold bat at hx hy
    rw [← e2] at hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left; rw [hy, ← hx]
    · right; rw [hy, ← hx]
    · right; rw [hx, S.mm]; exact hy
    · left; rw [hy, ← hx]
  · have : |((2 * zh x : ℤ) : ℚ) - ((2 * zh (S.m k x) : ℤ) : ℚ)| ≤ |((2 * zf (k + 2) x + 2 * of (S.rp x) : ℤ) : ℚ) - ((2 * zf (k + 1) x + 2 * of (S.rp x) : ℤ) : ℚ)| := by
      rw [key, kh, cn k x hb, abs_mul (2 * n : ℚ), abs_mul (2 * n : ℚ), abs_mul (S.sg x : ℚ), abs_mul (c k x)]
      have e : |(S.sg x : ℚ)| = 1 := by rcases S.s1 x with h | h <;> rw [h] <;> norm_num
      rw [e, one_mul, abs_of_pos (by linarith [hc.lo k x] : 0 < c k x)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) (hc.lo k x)) (abs_nonneg _)
    exact_mod_cast this
  · have : |((2 * zf (k + 2) x + 2 * of (S.rp x) : ℤ) : ℚ) - ((2 * zf (k + 1) x + 2 * of (S.rp x) : ℤ) : ℚ)| ≤ 2 * |((2 * zh x : ℤ) : ℚ) - ((2 * zh (S.m k x) : ℤ) : ℚ)| := by
      rw [key, kh, cn k x hb, abs_mul (2 * n : ℚ), abs_mul (2 * n : ℚ), abs_mul (S.sg x : ℚ), abs_mul (c k x)]
      have e : |(S.sg x : ℚ)| = 1 := by rcases S.s1 x with h | h <;> rw [h] <;> norm_num
      rw [e, one_mul, abs_of_pos (by linarith [hc.lo k x] : 0 < c k x)]
      have e2 : 2 * (|(2 * n : ℚ)| * |S.df (k, x) h|) = |(2 * n : ℚ)| * (2 * |S.df (k, x) h|) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc.hi k x) (abs_nonneg _)) (abs_nonneg _)
    exact_mod_cast this

end Gem

end PlanarLayout
