import conjectures.planar_layout_area.Own

/-! The cells of a tile are cut in small rectangles, the tasks. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq}

/-- no element of `L` lies between `u` and `v` -/
def Gp (L : Finset ℤ) (u v : ℤ) : Prop := u < v ∧ ∀ a ∈ L, a ≤ u ∨ v ≤ a

theorem gap (L : Finset ℤ) {a0 a1 t : ℤ} (h0 : a0 ∈ L) (h1 : a1 ∈ L) (h2 : a0 ≤ t) (h3 : t < a1) : ∃ u ∈ L, ∃ v ∈ L, Gp L u v ∧ u ≤ t ∧ t < v := by
  have n1 : (L.filter fun a => a ≤ t).Nonempty := ⟨a0, Finset.mem_filter.2 ⟨h0, h2⟩⟩
  have n2 : (L.filter fun a => t < a).Nonempty := ⟨a1, Finset.mem_filter.2 ⟨h1, h3⟩⟩
  have m1 := Finset.mem_filter.1 (Finset.max'_mem _ n1)
  have m2 := Finset.mem_filter.1 (Finset.min'_mem _ n2)
  refine ⟨_, m1.1, _, m2.1, ⟨lt_of_le_of_lt m1.2 m2.2, fun a ha => ?_⟩, m1.2, m2.2⟩
  by_cases h : a ≤ t
  · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ha, h⟩))
  · exact Or.inr (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ha, not_le.1 h⟩))

theorem Gp.uniq {L : Finset ℤ} {u v u' v' t : ℤ} (h : Gp L u v) (h' : Gp L u' v') (hu : u ∈ L) (hv : v ∈ L) (hu' : u' ∈ L) (hv' : v' ∈ L) (t1 : u ≤ t ∧ t < v) (t2 : u' ≤ t ∧ t < v') : u = u' ∧ v = v' := by
  have a1 := h.2 _ hu'; have a2 := h.2 _ hv'; have a3 := h'.2 _ hu; have a4 := h'.2 _ hv
  omega

/-- a partition of the parts -/
theorem Part.bind {Z : Finset Cell} {F : Finset Rct} (h : Part Z F) {f : Rct → Finset Rct} (hf : ∀ T ∈ F, Part T.cells (f T)) : Part Z (F.biUnion f) ∧ ∀ q : Rct → ℝ, ∑ S ∈ F.biUnion f, q S = ∑ T ∈ F, ∑ S ∈ f T, q S := by
  have dj : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (f T) (f T') := fun T hT T' hT' hne => Part.fdisj (hf T hT) (hf T' hT') (h.dj T hT T' hT' hne)
  refine ⟨⟨?_, ?_, ?_⟩, fun q => Finset.sum_biUnion fun T hT T' hT' hne => dj T hT T' hT' hne⟩
  · rw [← h.un, Finset.biUnion_biUnion]
    exact Finset.biUnion_congr rfl fun T hT => (hf T hT).un
  · intro S hS S' hS' hne
    obtain ⟨T, hT, hS⟩ := Finset.mem_biUnion.1 hS
    obtain ⟨T', hT', hS'⟩ := Finset.mem_biUnion.1 hS'
    by_cases e : T = T'
    · subst e; exact (hf T hT).dj S hS S' hS' hne
    · exact Finset.disjoint_of_subset_left ((hf T hT).sub hS) (Finset.disjoint_of_subset_right ((hf T' hT').sub hS') (h.dj T hT T' hT' e))
  · intro S hS
    obtain ⟨T, hT, hS⟩ := Finset.mem_biUnion.1 hS
    exact (hf T hT).ne S hS

variable [Fintype (Tl l g B)]

/-- the tiles whose boxes meet the box of `W` -/
def nb (bx : Tl l g B → Rct) (W : Tl l g B) : Finset (Tl l g B) := Finset.univ.filter fun V => ∃ x, x ∈ (bx V).cells ∧ x ∈ (bx W).cells

/-- the lines near `W` -/
def lx (bx : Tl l g B → Rct) (W : Tl l g B) : Finset ℤ := (nb bx W).image (fun V => (bx V).x0) ∪ (nb bx W).image fun V => (bx V).x1
def ly (bx : Tl l g B → Rct) (W : Tl l g B) : Finset ℤ := (nb bx W).image (fun V => (bx V).y0) ∪ (nb bx W).image fun V => (bx V).y1

theorem mem_lx {bx : Tl l g B → Rct} {W : Tl l g B} {a : ℤ} : a ∈ lx bx W ↔ ∃ V ∈ nb bx W, a = (bx V).x0 ∨ a = (bx V).x1 := by
  unfold lx; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩)
    · exact ⟨V, hV, Or.inl rfl⟩
    · exact ⟨V, hV, Or.inr rfl⟩
  · rintro ⟨V, hV, rfl | rfl⟩
    · exact Or.inl ⟨V, hV, rfl⟩
    · exact Or.inr ⟨V, hV, rfl⟩

theorem mem_ly {bx : Tl l g B → Rct} {W : Tl l g B} {a : ℤ} : a ∈ ly bx W ↔ ∃ V ∈ nb bx W, a = (bx V).y0 ∨ a = (bx V).y1 := by
  unfold ly; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩)
    · exact ⟨V, hV, Or.inl rfl⟩
    · exact ⟨V, hV, Or.inr rfl⟩
  · rintro ⟨V, hV, rfl | rfl⟩
    · exact Or.inl ⟨V, hV, rfl⟩
    · exact Or.inr ⟨V, hV, rfl⟩

omit [Fintype (Tl l g B)] in
/-- lines of two tiles with comparable sides -/
theorem sep2 (hl : 0 < l) {m : ℕ} (hm : 14 ≤ m) {x0 x1 : ℤ} (hx : x0 < x1) {W V V' : Dq} (h1 : W.sd l ≤ 2 * V.sd l ∧ V.sd l ≤ 2 * W.sd l) (h2 : W.sd l ≤ 2 * V'.sd l ∧ V'.sd l ≤ 2 * W.sd l) {i k i' k' : ℕ} (hi : i < 2 ^ V.j) (hi' : i' < 2 ^ V'.j)
    (hk : |(k : ℝ) * V.sd l - k' * V'.sd l| < 4 * W.sd l) {r r' : Bool} {a a' : ℤ} (h : Zn l m x0 x1 (V.sd l) i k (2 ^ V.j) r a) (h' : Zn l m x0 x1 (V'.sd l) i' k' (2 ^ V'.j) r' a') :
    a = a' ∨ (V.j = V'.j ∧ i = i' ∧ k = k' ∧ r = r') ∨ W.sd l / 2 / 2 ^ m ≤ |ps l x0 x1 a - ps l x0 x1 a'| := by
  have w0 := W.sd_pos hl
  have key : ∀ V : Dq, W.sd l ≤ 2 * V.sd l → V.sd l ≤ 2 * W.sd l → V.j ≤ W.j + 1 ∧ W.j ≤ V.j + 1 := by
    intro V h1 h2
    have p : ∀ A B : Dq, A.sd l ≤ 2 * B.sd l → B.j ≤ A.j + 1 := by
      intro A B h1
      unfold sd at h1
      have e : 2 * (l / 2 ^ B.j) = l / (2 ^ B.j / 2) := by field_simp
      rw [e, div_le_div_iff_of_pos_left hl (by positivity) (by positivity), div_le_iff₀ (by norm_num), ← pow_succ] at h1
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    exact ⟨p _ _ h1, p _ _ h2⟩
  obtain ⟨j1, j2⟩ := key V h1.1 h1.2
  obtain ⟨j3, j4⟩ := key V' h2.1 h2.2
  have es : ∀ V : Dq, V.j ≤ W.j + 1 → V.sd l = 2 ^ (W.j + 1 - V.j) * (W.sd l / 2) := by
    intro V hV
    unfold sd
    have : (2 : ℝ) ^ (W.j + 1) = 2 ^ (W.j + 1 - V.j) * 2 ^ V.j := by rw [← pow_add]; congr 1; omega
    rw [div_div, ← pow_succ, this]; field_simp
  have eN : ∀ V : Dq, V.j ≤ W.j + 1 → 2 ^ V.j * 2 ^ (W.j + 1 - V.j) = 2 ^ (W.j + 1) := by
    intro V hV; rw [← pow_add]; congr 1; omega
  have hN : ((2 ^ (W.j + 1) : ℕ) : ℝ) * (W.sd l / 2) = l := by unfold sd; push_cast; rw [pow_succ]; field_simp
  rw [es V j1] at h
  rw [es V' j3] at h'
  have hk2 : W.j + 1 - V.j = W.j + 1 - V'.j → k < k' + 8 ∧ k' < k + 8 := by
    intro e
    have e2 : V.sd l = V'.sd l := by rw [es V j1, es V' j3, e]
    have v0 := V.sd_pos hl
    rw [← e2, ← sub_mul, abs_mul, abs_of_pos v0] at hk
    have h5 : |(k : ℝ) - k'| < 8 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.1 hh) v0.le
      linarith [h1.1]
    rw [abs_lt] at h5
    constructor
    · have : (k : ℝ) < ((k' + 8 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (k' : ℝ) < ((k + 8 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  rcases Zn.sep (by positivity) hm hx (eN V j1) (eN V' j3) hN hi hi' (by omega) (by omega) hk2 h h' with h3 | ⟨h3, h4, h5, h6⟩ | h3
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨by omega, h4, h5, h6⟩)
  · exact Or.inr (Or.inr h3)

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx)
include S H

/-- the data of a tile whose box meets the box of `W` -/
theorem nb_near {W V : Tl l g B} (h : V ∈ nb bx W) : (W.1.sd l ≤ 2 * V.1.sd l ∧ V.1.sd l ≤ 2 * W.1.sd l) ∧ V ∈ nt W 3 ∧
    (V.1.X l ≤ W.1.X l + W.1.sd l + W.1.sd l / 10 ∧ W.1.X l ≤ V.1.X l + V.1.sd l + W.1.sd l / 10) ∧ V.1.Y l ≤ W.1.Y l + W.1.sd l + W.1.sd l / 10 ∧ W.1.Y l ≤ V.1.Y l + V.1.sd l + W.1.sd l / 10 := by
  obtain ⟨-, x, h1, h2⟩ := Finset.mem_filter.1 h
  have w0 := W.1.sd_pos S.l0
  have v0 := V.1.sd_pos S.l0
  have uw := unit_le S.hm w0
  have uv := unit_le S.hm v0
  obtain ⟨p, p1, p2⟩ := H.close S W h2
  obtain ⟨a1, a2, a3⟩ := H.nt_box S p1 h1 (by linarith)
  obtain ⟨-, b1, b2⟩ := H.inw S V h1
  obtain ⟨-, c1, c2⟩ := H.inw S W h2
  exact ⟨⟨a2, a3⟩, a1, ⟨by linarith [b1.1, c1.2], by linarith [b1.2, c1.1]⟩, by linarith [b2.1, c2.2], by linarith [b2.2, c2.1]⟩

omit S H in
theorem self_nb (hne : (bx W).x0 < (bx W).x1 ∧ (bx W).y0 < (bx W).y1) : W ∈ nb bx W := Finset.mem_filter.2 ⟨Finset.mem_univ _, _, Rct.ne_cells hne, Rct.ne_cells hne⟩

theorem sepx {W : Tl l g B} {a a' : ℤ} (h : a ∈ lx bx W) (h' : a' ∈ lx bx W) (hlt : a < a') : W.1.sd l / 2 / 2 ^ m ≤ ps l R.x0 R.x1 a' - ps l R.x0 R.x1 a := by
  obtain ⟨V, hV, ha⟩ := mem_lx.1 h
  obtain ⟨V', hV', ha'⟩ := mem_lx.1 h'
  have w0 := W.1.sd_pos S.l0
  have n1 := H.nb_near S hV
  have n2 := H.nb_near S hV'
  have za : ∃ r, Zn l m R.x0 R.x1 (V.1.sd l) V.1.i V.1.k (2 ^ V.1.j) r a ∧ a = if r then (bx V).x1 else (bx V).x0 := by
    rcases ha with rfl | rfl
    · exact ⟨false, (H.zx V).1, rfl⟩
    · exact ⟨true, (H.zx V).2, rfl⟩
  have za' : ∃ r, Zn l m R.x0 R.x1 (V'.1.sd l) V'.1.i V'.1.k (2 ^ V'.1.j) r a' ∧ a' = if r then (bx V').x1 else (bx V').x0 := by
    rcases ha' with rfl | rfl
    · exact ⟨false, (H.zx V').1, rfl⟩
    · exact ⟨true, (H.zx V').2, rfl⟩
  obtain ⟨r, z1, e1⟩ := za
  obtain ⟨r', z2, e2⟩ := za'
  have hY : |(V.1.k : ℝ) * V.1.sd l - V'.1.k * V'.1.sd l| < 4 * W.1.sd l := by
    have q1 := n1.2.2.2; have q2 := n2.2.2.2; have q3 := n1.1.2; have q4 := n2.1.2
    unfold Y at q1 q2
    rw [abs_lt]; constructor <;> linarith
  rcases sep2 S.l0 S.hm S.ok.hx n1.1 n2.1 (V.ins S.T).1 (V'.ins S.T).1 hY z1 z2 with h3 | ⟨h3, h4, h5, h6⟩ | h3
  · omega
  · have : V = V' := Subtype.ext (Dq.ext h3 h4 h5)
    rw [e1, e2, this, h6] at hlt; exact absurd hlt (lt_irrefl _)
  · have := (ps_lt S.l0 S.ok.hx).2 hlt
    rwa [abs_sub_comm, abs_of_pos (by linarith)] at h3

theorem sepy {W : Tl l g B} {a a' : ℤ} (h : a ∈ ly bx W) (h' : a' ∈ ly bx W) (hlt : a < a') : W.1.sd l / 2 / 2 ^ m ≤ ps l R.y0 R.y1 a' - ps l R.y0 R.y1 a := by
  obtain ⟨V, hV, ha⟩ := mem_ly.1 h
  obtain ⟨V', hV', ha'⟩ := mem_ly.1 h'
  have w0 := W.1.sd_pos S.l0
  have n1 := H.nb_near S hV
  have n2 := H.nb_near S hV'
  have za : ∃ r, Zn l m R.y0 R.y1 (V.1.sd l) V.1.k V.1.i (2 ^ V.1.j) r a ∧ a = if r then (bx V).y1 else (bx V).y0 := by
    rcases ha with rfl | rfl
    · exact ⟨false, (H.zy V).1, rfl⟩
    · exact ⟨true, (H.zy V).2, rfl⟩
  have za' : ∃ r, Zn l m R.y0 R.y1 (V'.1.sd l) V'.1.k V'.1.i (2 ^ V'.1.j) r a' ∧ a' = if r then (bx V').y1 else (bx V').y0 := by
    rcases ha' with rfl | rfl
    · exact ⟨false, (H.zy V').1, rfl⟩
    · exact ⟨true, (H.zy V').2, rfl⟩
  obtain ⟨r, z1, e1⟩ := za
  obtain ⟨r', z2, e2⟩ := za'
  have hX : |(V.1.i : ℝ) * V.1.sd l - V'.1.i * V'.1.sd l| < 4 * W.1.sd l := by
    have q1 := n1.2.2.1; have q2 := n2.2.2.1; have q3 := n1.1.2; have q4 := n2.1.2
    unfold X at q1 q2
    rw [abs_lt]; constructor <;> linarith
  rcases sep2 S.l0 S.hm S.ok.hy n1.1 n2.1 (V.ins S.T).2 (V'.ins S.T).2 hX z1 z2 with h3 | ⟨h3, h4, h5, h6⟩ | h3
  · omega
  · have : V = V' := Subtype.ext (Dq.ext h3 h5 h4)
    rw [e1, e2, this, h6] at hlt; exact absurd hlt (lt_irrefl _)
  · have := (ps_lt S.l0 S.ok.hy).2 hlt
    rwa [abs_sub_comm, abs_of_pos (by linarith)] at h3

theorem lines_card (W : Tl l g B) : (lx bx W).card ≤ 128 ∧ (ly bx W).card ≤ 128 := by
  have h1 : (nb bx W).card ≤ 64 := (Finset.card_le_card fun V hV => (H.nb_near S hV).2.1).trans (nt_card S.T W 3)
  constructor <;> refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by omega))

end Bxs

end PlanarLayout
