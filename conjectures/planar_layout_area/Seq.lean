import conjectures.planar_layout_area.Cen

/-! The chain of cuts around a dense spot `Z`. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0}

theorem Rct.lg_ar {T : Rct} (h : T.Ok) : T.lg ^ 2 ≤ 3 * T.ar ∧ T.ar ≤ T.lg ^ 2 ∧ 0 < T.lg := by
  have h1 := h.wd_pos
  have h2 := h.ht_pos
  have h3 := h.wd_le
  have h4 := h.ht_le
  obtain ⟨k1, k2⟩ := T.wd_lg
  have k3 : 0 < T.lg := by linarith
  refine ⟨?_, ?_, k3⟩
  · unfold Rct.lg Rct.ar
    rcases max_cases T.wd T.ht with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  · unfold Rct.ar; rw [pow_two]; gcongr

theorem Rct.lg_mono {S T : Rct} (hS : S.x0 < S.x1 ∧ S.y0 < S.y1) (h : S.cells ⊆ T.cells) : S.lg ≤ T.lg := by
  have h1 := Rct.mem_cells.1 (h (Rct.ne_cells hS))
  have h2 := Rct.mem_cells.1 (h (x := (S.x1 - 1, S.y1 - 1)) (Rct.mem_cells.2 (by simp only; omega)))
  simp only at h1 h2
  refine max_le_max ?_ ?_
  · unfold Rct.wd; have : S.x1 - S.x0 ≤ T.x1 - T.x0 := by omega
    exact_mod_cast this
  · unfold Rct.ht; have : S.y1 - S.y0 ≤ T.y1 - T.y0 := by omega
    exact_mod_cast this

/-- **A chain** of rectangles `T 0 ⊇ T 1 ⊇ ...` around `Z`; `S t` is what is cut off from `T t` -/
structure Chn (P : Pic G C0) (R Z : Rct) (p : Cell) (k : ℕ) (T S : ℕ → Rct) : Prop where
  t0 : T 0 = R
  ok : ∀ t ≤ k, (T t).Ok ∧ p ∈ (T t).cells ∧ Z.cells ⊆ (T t).cells
  cen : ∀ t < k, Cen P (T t) (T (t + 1)) (S t) p
  lg : ∀ t < k, 24 * Z.lg < (T t).lg
  last : (T k).lg ≤ 24 * Z.lg

theorem chn_ex (hC : 0 ≤ C0) {R Z : Rct} (oR : R.Ok) (oZ : Z.Ok) (hZ : Z.cells ⊆ R.cells) (h4 : 4 ≤ Z.lg) : ∃ p k T S, Chn P R Z p k T S := by
  obtain ⟨p, hp⟩ : ∃ p, p = (Z.x0, Z.y0) := ⟨_, rfl⟩
  have pZ : p ∈ Z.cells := by rw [hp]; exact Rct.ne_cells ⟨oZ.hx, oZ.hy⟩
  have ex : ∀ T : Rct, ∃ q : Rct × Rct, T.Ok ∧ p ∈ T.cells ∧ 96 ≤ T.lg → Cen P T q.1 q.2 p := by
    intro T
    by_cases h : T.Ok ∧ p ∈ T.cells ∧ 96 ≤ T.lg
    · obtain ⟨T1, T2, H⟩ := cen_any (P := P) hC h.1 h.2.1 h.2.2
      exact ⟨(T1, T2), fun _ => H⟩
    · exact ⟨(T, T), fun h' => absurd h' h⟩
  choose nx hnx using ex
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Rct, T = fun t => Nat.rec R (fun _ X => (nx X).1) t := ⟨_, rfl⟩
  have T0 : T 0 = R := by rw [hT]; rfl
  have T1 : ∀ t, T (t + 1) = (nx (T t)).1 := fun t => by rw [hT]
  have step : ∀ t, (∀ s < t, 24 * Z.lg < (T s).lg) → (T t).Ok ∧ p ∈ (T t).cells ∧ Z.cells ⊆ (T t).cells ∧ (T t).ar ≤ (2 / 3) ^ t * R.ar := by
    intro t
    induction t with
    | zero => intro _; rw [T0]; exact ⟨oR, hZ pZ, hZ, by simp⟩
    | succ t ih =>
      intro h
      obtain ⟨h1, h2, h3, h5⟩ := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
      have h6 := h t (Nat.lt_succ_self t)
      have H := hnx (T t) ⟨h1, h2, by linarith⟩
      rw [← T1] at H
      refine ⟨H.ok1, H.p1, H.hit Z pZ h3 (by linarith), H.ar1.trans ?_⟩
      rw [pow_succ]; linarith
  have fin : ∃ t, (T t).lg ≤ 24 * Z.lg := by
    by_contra hh
    push_neg at hh
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / R.ar by have := oR.ar_pos; positivity) (show (2 / 3 : ℝ) < 1 by norm_num)
    obtain ⟨h1, -, -, h5⟩ := step n fun s _ => hh s
    have h6 := h1.ar_pos
    have h7 := oR.ar_pos
    rw [lt_div_iff₀ (by linarith)] at hn
    linarith
  refine ⟨p, Nat.find fin, T, fun t => (nx (T t)).2, T0, fun t ht => ?_, fun t ht => ?_, fun t ht => not_le.1 (Nat.find_min fin ht), Nat.find_spec fin⟩
  · obtain ⟨h1, h2, h3, -⟩ := step t fun s hs => not_le.1 (Nat.find_min fin (lt_of_lt_of_le hs ht))
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := step t fun s hs => not_le.1 (Nat.find_min fin (hs.trans ht))
    have h6 := not_le.1 (Nat.find_min fin ht)
    have H := hnx (T t) ⟨h1, h2, by linarith⟩
    rw [← T1] at H
    exact H

/-- the cells that are cut off -/
def cl (S : ℕ → Rct) (a b : ℕ) : Finset Cell := (Finset.Ico a b).biUnion fun t => (S t).cells

theorem mem_cl {S : ℕ → Rct} {a b : ℕ} {x : Cell} : x ∈ cl S a b ↔ ∃ t, (a ≤ t ∧ t < b) ∧ x ∈ (S t).cells := by simp [cl]

namespace Chn

variable {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} (H : Chn P R Z p k T S)
include H

theorem mono {s t : ℕ} (h : s ≤ t) (ht : t ≤ k) : (T t).cells ⊆ (T s).cells := by
  induction t, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ t h ih =>
    refine Finset.Subset.trans ?_ (ih (by omega))
    rw [← (H.cen t (by omega)).cl]; exact Finset.subset_union_left

theorem S_sub {t : ℕ} (ht : t < k) : (S t).cells ⊆ (T t).cells := by
  rw [← (H.cen t ht).cl]; exact Finset.subset_union_right

theorem S_dj {s t : ℕ} (h : s < t) (ht : t ≤ k) : Disjoint (S s).cells (T t).cells :=
  Finset.disjoint_of_subset_right (H.mono h ht) (H.cen s (by omega)).dj.symm

theorem dj {s t : ℕ} (hs : s < k) (ht : t < k) (h : s ≠ t) : Disjoint (S s).cells (S t).cells := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Finset.disjoint_of_subset_right (H.S_sub ht) (H.S_dj h ht.le)
  · exact (Finset.disjoint_of_subset_right (H.S_sub hs) (H.S_dj h hs.le)).symm

theorem cl_dj {a b : ℕ} (hb : b ≤ k) : Disjoint (cl S a b) (T b).cells := by
  unfold cl
  rw [Finset.disjoint_biUnion_left]
  intro s hs
  obtain ⟨_, h2⟩ := Finset.mem_Ico.1 hs
  exact H.S_dj h2 hb

/-- the parts that are cut off and the rest -/
theorem cl_un {a b : ℕ} (h : a ≤ b) (hb : b ≤ k) : cl S a b ∪ (T b).cells = (T a).cells := by
  induction b, h using Nat.le_induction with
  | base => simp [cl]
  | succ b h ih =>
    rw [← ih (by omega), ← (H.cen b (by omega)).cl]
    unfold cl
    rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.biUnion_insert]
    ext x; simp only [Finset.mem_union]; tauto

theorem ar_le {s t : ℕ} (h : s ≤ t) (ht : t ≤ k) : (T t).ar ≤ (2 / 3) ^ (t - s) * (T s).ar := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    refine (H.cen t (by omega)).ar1.trans ?_
    rw [Nat.succ_sub h, pow_succ]
    linarith [ih (by omega)]

/-- a side of `T t` was cut not long before `t` -/
theorem near (hZ : 4 ≤ Z.lg) {s t : ℕ} (h : s + 20 ≤ t) (ht : t ≤ k) {x y : Cell} (hx : x ∈ (S s).cells) (hy : y ∈ (T t).cells) (st : GridStep x y) : False := by
  have c := H.cen s (by omega)
  have h1 := c.far (T t) (H.ok t ht).2.1 x hx y hy (H.mono (by omega) ht hy) st
  have h2 := H.lg s (by omega)
  obtain ⟨a1, a2, a3⟩ := Rct.lg_ar (H.ok t ht).1
  obtain ⟨b1, b2, b3⟩ := Rct.lg_ar (H.ok s (by omega)).1
  have h3 := H.ar_le (show s ≤ t by omega) ht
  have h4 : ((2 : ℝ) / 3) ^ (t - s) ≤ (2 / 3) ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5 : ((2 : ℝ) / 3) ^ (t - s) * (T s).ar ≤ (2 / 3) ^ 20 * (T s).ar := mul_le_mul_of_nonneg_right h4 (by linarith [(H.ok s (by omega)).1.ar_pos])
  have h6 : (T s).lg / 32 ≤ (T t).lg := by linarith
  have h7 : ((T s).lg / 32) ^ 2 ≤ (T t).lg ^ 2 := by gcongr
  have h8 : (T t).lg ^ 2 ≤ 3 * ((2 / 3) ^ 20 * (T s).lg ^ 2) := by linarith
  have h9 : 0 < (T s).lg ^ 2 := by positivity
  norm_num at h8
  linarith

/-- the steps into `T t` cross one of the last lines -/
theorem bt_le (hZ : 4 ≤ Z.lg) {a t : ℕ} (ht : t ≤ k) : P.bt (cl S a t) (T t).cells ≤ ∑ s ∈ Finset.Ico (t - 20) t, P.bt (S s).cells (T (s + 1)).cells := by
  refine (Finset.card_le_card fun q hq => ?_).trans Finset.card_biUnion_le
  obtain ⟨e, x, y⟩ := q
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
  obtain ⟨s, ⟨s1, s2⟩, h4⟩ := mem_cl.1 h2
  simp only at h3 h4
  have h5 : t < s + 20 := by
    by_contra hh
    exact H.near hZ (not_lt.1 hh) ht h4 h3 (P.step _ _ _ h1)
  exact Finset.mem_biUnion.2 ⟨s, Finset.mem_Ico.2 ⟨by omega, s2⟩, Finset.mem_filter.2 ⟨h1, h4, H.mono s2 ht h3⟩⟩

/-- **Breaking a train.** -/
theorem brk (hZ : 4 ≤ Z.lg) {a b t : ℕ} (h1 : a ≤ t) (h2 : t < b) (hb : b ≤ k) :
    P.X (cl S a t) + P.X (S t).cells + P.X (cl S (t + 1) b) ≤ P.X (cl S a b) + 2 * ∑ s ∈ Finset.Ico (t - 20) (t + 1), P.bt (S s).cells (T (s + 1)).cells := by
  have e1 : cl S a b = cl S a t ∪ ((S t).cells ∪ cl S (t + 1) b) := by
    ext x; simp only [Finset.mem_union, mem_cl]
    constructor
    · rintro ⟨s, ⟨a1, a2⟩, h⟩
      rcases lt_trichotomy s t with h3 | h3 | h3
      · exact Or.inl ⟨s, ⟨a1, h3⟩, h⟩
      · subst h3; exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨s, ⟨h3, a2⟩, h⟩)
    · rintro (⟨s, ⟨a1, a2⟩, h⟩ | h | ⟨s, ⟨a1, a2⟩, h⟩)
      · exact ⟨s, ⟨a1, by omega⟩, h⟩
      · exact ⟨t, ⟨h1, h2⟩, h⟩
      · exact ⟨s, ⟨by omega, a2⟩, h⟩
  have s2 : cl S (t + 1) b ⊆ (T (t + 1)).cells := by
    intro x hx
    obtain ⟨s, ⟨a1, a2⟩, h⟩ := mem_cl.1 hx
    exact H.mono a1 (by omega) (H.S_sub (by omega) h)
  have s1 : (S t).cells ∪ cl S (t + 1) b ⊆ (T t).cells := Finset.union_subset (H.S_sub (by omega)) (s2.trans (H.mono (by omega) (by omega)))
  have d1 : Disjoint (cl S a t) ((S t).cells ∪ cl S (t + 1) b) := Finset.disjoint_of_subset_right s1 (H.cl_dj (by omega))
  have d2 : Disjoint (S t).cells (cl S (t + 1) b) := Finset.disjoint_of_subset_right s2 (H.S_dj (Nat.lt_succ_self t) (by omega))
  have x1 := P.X_two d1
  have x2 := P.X_two d2
  have x3 := (P.bt_mono (Finset.Subset.refl (cl S a t)) s1).trans (H.bt_le hZ (a := a) (show t ≤ k by omega))
  have x4 := P.bt_mono (Finset.Subset.refl (S t).cells) s2
  rw [← e1] at x1
  rw [Finset.sum_Ico_succ_top (by omega)]
  omega

end Chn

end PlanarLayout
