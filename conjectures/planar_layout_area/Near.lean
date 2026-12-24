import conjectures.planar_layout_area.Boxes

/-! Tiles near a tile, the owner of a cell, steps between different owners. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq}

/-- a point of the square near a point of the window -/
theorem clamp {l : ℝ} (hl : 0 < l) (Q : Dq) {p : ℝ × ℝ} {d : ℝ} (hd : 0 ≤ d) (h1 : Q.X l - d ≤ p.1 ∧ p.1 < Q.X l + Q.sd l + d) (h2 : Q.Y l - d ≤ p.2 ∧ p.2 < Q.Y l + Q.sd l + d) : ∃ q, Q.Mem l q ∧ pd q p ≤ d := by
  have s0 := Q.sd_pos hl
  have key : ∀ x y : ℝ, x - d ≤ y → y < x + Q.sd l + d → ∃ z, (x ≤ z ∧ z < x + Q.sd l) ∧ |z - y| ≤ d := by
    intro x y a1 a2
    by_cases c1 : y < x
    · exact ⟨x, ⟨le_rfl, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · by_cases c2 : y < x + Q.sd l
      · exact ⟨y, ⟨not_lt.1 c1, c2⟩, by rw [sub_self, abs_zero]; exact hd⟩
      · refine ⟨max x (y - d), ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩, abs_le.2 ⟨?_, ?_⟩⟩
        · linarith [le_max_right x (y - d)]
        · have : max x (y - d) ≤ y := max_le (not_lt.1 c1) (by linarith)
          linarith
  obtain ⟨a, a1, a2⟩ := key _ _ h1.1 h1.2
  obtain ⟨b, b1, b2⟩ := key _ _ h2.1 h2.2
  exact ⟨(a, b), ⟨a1, b1⟩, max_le a2 b2⟩

/-- the tiles that meet the window with `r` half sides around `W` -/
def nt [Fintype (Tl l g B)] (W : Tl l g B) (r : ℕ) : Finset (Tl l g B) := Finset.univ.filter fun V => ∃ U ∈ wins W.1 1 r, V.1.Mem l (U.X l, U.Y l)

theorem nt_card [Fintype (Tl l g B)] (T : Til l g B) (W : Tl l g B) (r : ℕ) : (nt W r).card ≤ (2 + 2 * r) ^ 2 := by
  refine le_trans ?_ (by simpa using wins_card W.1 1 r)
  have h : ∀ V ∈ nt W r, ∃ U ∈ wins W.1 1 r, V.1.Mem l (U.X l, U.Y l) := fun V hV => (Finset.mem_filter.1 hV).2
  haveI : Nonempty Dq := ⟨⟨0, 0, 0⟩⟩
  choose! f hf using h
  refine Finset.card_le_card_of_injOn f (fun V hV => (hf V hV).1) fun V hV V' hV' h => ?_
  have h1 := (hf V hV).2
  have h2 := (hf V' hV').2
  rw [h] at h1
  exact V.uniq T h1 h2

theorem pd_comm (p q : ℝ × ℝ) : pd p q = pd q p := by unfold pd; rw [abs_sub_comm, abs_sub_comm p.2]

theorem pd_tri (p q r : ℝ × ℝ) : pd p r ≤ pd p q + pd q r := by
  have h1 := abs_sub_le p.1 q.1 r.1
  have h2 := abs_sub_le p.2 q.2 r.2
  unfold pd
  refine max_le ?_ ?_
  · exact h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem pd_nonneg (p q : ℝ × ℝ) : 0 ≤ pd p q := (abs_nonneg _).trans (le_max_left _ _)

/-- tiles with near points have comparable sides -/
theorem Til.cmp (T : Til l g B) {W V : Tl l g B} {p q : ℝ × ℝ} (hp : W.1.Mem l p) (hq : V.1.Mem l q) (h : pd p q ≤ 3 / 2 * W.1.sd l + 1 / 2 * V.1.sd l) : W.1.sd l ≤ 2 * V.1.sd l ∧ V.1.sd l ≤ 2 * W.1.sd l := by
  obtain ⟨h1, h2⟩ := W.mem T hp
  obtain ⟨h3, h4⟩ := V.mem T hq
  have w0 := W.1.sd_pos T.hl
  have v0 := V.1.sd_pos T.hl
  have a1 : pd p q ≤ 4 * W.1.sd l → W.1.sd l ≤ 2 * V.1.sd l := fun h5 => by
    have := T.comp h1 h3 (by rw [h2]; exact h5)
    rwa [h2, h4] at this
  have a2 : pd p q ≤ 4 * V.1.sd l → V.1.sd l ≤ 2 * W.1.sd l := fun h5 => by
    have := T.comp h3 h1 (by rw [h4, pd_comm]; exact h5)
    rwa [h2, h4] at this
  by_cases c : V.1.sd l ≤ 2 * W.1.sd l
  · have := a1 (by linarith)
    exact ⟨this, c⟩
  · exact absurd (a2 (by linarith)) c

/-- a tile with a point in the window -/
theorem nt_of [Fintype (Tl l g B)] (T : Til l g B) {W V : Tl l g B} {p q : ℝ × ℝ} (hp : W.1.Mem l p) (hq : V.1.Mem l q) (h : pd p q ≤ 3 / 2 * W.1.sd l) : V ∈ nt W 3 := by
  have w0 := W.1.sd_pos T.hl
  have v0 := V.1.sd_pos T.hl
  obtain ⟨h1, -⟩ := T.cmp hp hq (by linarith)
  have hj : V.1.j ≤ W.1.j + 1 := by
    unfold sd at h1
    have e : 2 * (l / 2 ^ V.1.j) = l / (2 ^ V.1.j / 2) := by field_simp
    rw [e, div_le_div_iff_of_pos_left T.hl (by positivity) (by positivity), div_le_iff₀ (by norm_num), ← pow_succ] at h1
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  have hi := (V.mem T hq).1
  have d1 := (abs_le.1 ((le_max_left _ _).trans h : |p.1 - q.1| ≤ _))
  have d2 := (abs_le.1 ((le_max_right _ _).trans h : |p.2 - q.2| ≤ _))
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hp
  have hU : at' l (W.1.j + 1) q ∈ wins W.1 1 3 := wins_mem T.hl hi (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, _, hU, ?_⟩
  have hc := corner_mem T.hl (at' l (W.1.j + 1) q)
  have h3 := at_anc T.hl hj (hc.at T.hl)
  have hn := hc.nn T.hl
  rw [mem_iff T.hl hn.1 hn.2]
  refine Eq.trans h3 (hq.at T.hl)

variable [Fintype (Tl l g B)]

/-- the boxes that contain a cell -/
def bs (bx : Tl l g B → Rct) (x : Cell) : Finset (Tl l g B) := Finset.univ.filter fun V => x ∈ (bx V).cells

/-- the first tile of a set -/
def pick (F : Finset (Tl l g B)) : Option (Tl l g B) := if h : F.Nonempty then some (Classical.choose (F.exists_min_image (Fintype.equivFin (Tl l g B)) h)) else none

/-- **The owner** of a cell: the first tile whose box contains it -/
def own (bx : Tl l g B → Rct) (x : Cell) : Option (Tl l g B) := pick (bs bx x)

theorem own_spec {bx : Tl l g B → Rct} {x : Cell} {V : Tl l g B} (h : own bx x = some V) : x ∈ (bx V).cells ∧ ∀ V', x ∈ (bx V').cells → Fintype.equivFin (Tl l g B) V ≤ Fintype.equivFin (Tl l g B) V' := by
  unfold own pick at h
  split_ifs at h with h1
  have h2 := Classical.choose_spec ((bs bx x).exists_min_image (Fintype.equivFin (Tl l g B)) h1)
  rw [Option.some.inj h] at h2
  exact ⟨(Finset.mem_filter.1 h2.1).2, fun V' hV' => h2.2 V' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hV'⟩)⟩

theorem own_congr {bx : Tl l g B → Rct} {x y : Cell} (h : ∀ V, x ∈ (bx V).cells ↔ y ∈ (bx V).cells) : own bx x = own bx y :=
  congrArg pick (Finset.filter_congr fun V _ => h V)

theorem own_ex {bx : Tl l g B → Rct} {x : Cell} {V : Tl l g B} (h : x ∈ (bx V).cells) : ∃ V', own bx x = some V' := by
  have : (bs bx x).Nonempty := ⟨V, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  unfold own pick; rw [dif_pos this]; exact ⟨_, rfl⟩

theorem own_only {bx : Tl l g B → Rct} {x : Cell} {V : Tl l g B} (h : x ∈ (bx V).cells) (h' : ∀ V', x ∈ (bx V').cells → V' = V) : own bx x = some V := by
  obtain ⟨V', hV'⟩ := own_ex h
  rw [hV', h' V' (own_spec hV').1]

theorem own_step {bx : Tl l g B → Rct} {x y : Cell} {V V' : Tl l g B} (h : own bx x = some V) (h' : own bx y = some V') (hne : V ≠ V') : y ∉ (bx V).cells ∨ x ∉ (bx V').cells := by
  by_contra hh
  push Not at hh
  exact hne ((Fintype.equivFin _).injective (le_antisymm ((own_spec h).2 V' hh.2) ((own_spec h').2 V hh.1)))

omit [Fintype (Tl l g B)] in
/-- the steps that leave a rectangle and stay in `R` -/
def Xi (P : Pic G C0) (R : Rct) (T : Finset Cell) : Finset (Sym2 N × Cell × Cell) := P.St.filter fun t => t.2.1 ∈ T ∧ t.2.2 ∉ T ∧ t.2.2 ∈ R.cells

omit [Fintype (Tl l g B)] in
theorem Xi_X (T : Finset Cell) : (P.X T : ℝ) ≤ (Xi P R T).card + (∑ x ∈ T, xb P R x : ℕ) := by
  have h1 : (P.St.filter fun t => t.2.1 ∈ T ∧ t.2.2 ∉ T) ⊆ Xi P R T ∪ T.biUnion fun x => P.St.filter fun t => t.2.1 = x ∧ t.2.2 ∉ R.cells := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    by_cases h : t.2.2 ∈ R.cells
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h3, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h2, Finset.mem_filter.2 ⟨h1, rfl, h⟩⟩)
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  unfold Pic.X xb
  exact_mod_cast h2

omit [Fintype (Tl l g B)] in
/-- the steps over the vertical sides -/
theorem Xi_ver {T : Rct} (hT : T.cells ⊆ R.cells) {Λ : ℝ} (hΛ : 0 ≤ Λ) (h1 : (∃ x ∈ R.cells, x.1 = T.x0 - 1) → (P.vx (T.x0 - 1) T.y0 T.y1 : ℝ) ≤ Λ) (h2 : (∃ x ∈ R.cells, x.1 = T.x1) → (P.vx (T.x1 - 1) T.y0 T.y1 : ℝ) ≤ Λ) :
    (((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2).card : ℝ) ≤ 2 * Λ := by
  have e1 : (((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2 ∧ t.2.2.1 = t.2.1.1 + 1).card : ℝ) ≤ Λ := by
    by_cases h : ∃ x ∈ R.cells, x.1 = T.x1
    · refine le_trans ?_ (h2 h)
      unfold Pic.vx
      refine Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)
      obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ht
      obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 a1
      rw [Rct.mem_cells] at b2 b3
      exact Finset.mem_filter.2 ⟨b1, by omega, by omega, b2.2⟩
    · rw [Finset.card_eq_zero.2]
      · simpa using hΛ
      · refine Finset.eq_empty_of_forall_notMem fun t ht => h ?_
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ht
        obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 a1
        rw [Rct.mem_cells] at b2 b3
        exact ⟨t.2.2, b4, by omega⟩
  have e2 : (((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2 ∧ t.2.1.1 = t.2.2.1 + 1).card : ℝ) ≤ Λ := by
    by_cases h : ∃ x ∈ R.cells, x.1 = T.x0 - 1
    · refine le_trans ?_ (h1 h)
      unfold Pic.vx
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2, t.2.1)) (fun t ht => ?_) ?_)
      · obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ht
        obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 a1
        rw [Rct.mem_cells] at b2 b3
        exact Finset.mem_filter.2 ⟨P.symm _ _ _ b1, by simp only; omega, by simp only; omega, by simp only; omega⟩
      · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2.2, h.2.1⟩
    · rw [Finset.card_eq_zero.2]
      · simpa using hΛ
      · refine Finset.eq_empty_of_forall_notMem fun t ht => h ?_
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ht
        obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 a1
        rw [Rct.mem_cells] at b2 b3
        exact ⟨t.2.2, b4, by omega⟩
  have h3 : ((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2) ⊆ ((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2 ∧ t.2.2.1 = t.2.1.1 + 1) ∪ ((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2 ∧ t.2.1.1 = t.2.2.1 + 1) := by
    intro t ht
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ht
    have a2' : t.2.1.2 = t.2.2.2 := a2
    have : GridStep t.2.1 t.2.2 := P.step t.1 _ _ (Finset.mem_filter.1 a1).1
    unfold GridStep at this
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have h4 : t.2.2.1 = t.2.1.1 + 1 ∨ t.2.1.1 = t.2.2.1 + 1 := by omega
    rcases h4 with h4 | h4
    · exact Or.inl ⟨a1, a2, h4⟩
    · exact Or.inr ⟨a1, a2, h4⟩
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  have h5 : (((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2).card : ℝ) ≤ (((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2 ∧ t.2.2.1 = t.2.1.1 + 1).card : ℝ) + ((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2 ∧ t.2.1.1 = t.2.2.1 + 1).card := by exact_mod_cast h4
  linarith

omit [Fintype (Tl l g B)] in
/-- the steps over the four sides -/
theorem Xi_le {T : Rct} (hT : T.cells ⊆ R.cells) {Λ : ℝ} (hΛ : 0 ≤ Λ) (h1 : (∃ x ∈ R.cells, x.1 = T.x0 - 1) → (P.vx (T.x0 - 1) T.y0 T.y1 : ℝ) ≤ Λ) (h2 : (∃ x ∈ R.cells, x.1 = T.x1) → (P.vx (T.x1 - 1) T.y0 T.y1 : ℝ) ≤ Λ)
    (h3 : (∃ x ∈ R.cells, x.2 = T.y0 - 1) → (P.swap.vx (T.y0 - 1) T.x0 T.x1 : ℝ) ≤ Λ) (h4 : (∃ x ∈ R.cells, x.2 = T.y1) → (P.swap.vx (T.y1 - 1) T.x0 T.x1 : ℝ) ≤ Λ) :
    ((Xi P R T.cells).card : ℝ) ≤ 4 * Λ := by
  have a1 := Xi_ver (P := P) hT hΛ h1 h2
  have a2 := Xi_ver (P := P.swap) (R := R.swap) (T := T.swap) (by
    intro x hx
    have h5 : x.swap ∈ T.cells := by rw [Rct.mem_cells] at hx ⊢; exact ⟨hx.2, hx.1⟩
    have h6 := hT h5
    rw [Rct.mem_cells] at h6 ⊢; exact ⟨h6.2, h6.1⟩) hΛ
    (by rintro ⟨x, hx, e⟩; exact h3 ⟨x.swap, by rw [Rct.mem_cells] at hx ⊢; exact ⟨hx.2, hx.1⟩, e⟩)
    (by rintro ⟨x, hx, e⟩; exact h4 ⟨x.swap, by rw [Rct.mem_cells] at hx ⊢; exact ⟨hx.2, hx.1⟩, e⟩)
  have a3 : ((Xi P R T.cells).filter fun t => ¬ t.2.1.2 = t.2.2.2).card ≤ ((Xi P.swap R.swap T.swap.cells).filter fun t => t.2.1.2 = t.2.2.2).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1.swap, t.2.2.swap)) (fun t ht => ?_) ?_
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ht
      obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 a1
      have a2' : ¬ t.2.1.2 = t.2.2.2 := a2
      have b5 : GridStep t.2.1 t.2.2 := P.step t.1 _ _ b1
      unfold GridStep at b5
      have ms : ∀ (U : Rct) (x : Cell), x.swap ∈ U.swap.cells ↔ x ∈ U.cells := by
        intro U x; rw [Rct.mem_cells, Rct.mem_cells]; exact and_comm
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨t, b1, rfl⟩, (ms _ _).2 b2, fun h => b3 ((ms _ _).1 h), (ms _ _).2 b4⟩, ?_⟩
      show t.2.1.1 = t.2.2.1; omega
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, Prod.swap_injective h.2.1, Prod.swap_injective h.2.2⟩
  have a4 := Finset.card_filter_add_card_filter_not (s := Xi P R T.cells) (fun t => t.2.1.2 = t.2.2.2)
  have a5 : ((Xi P R T.cells).card : ℝ) = ((Xi P R T.cells).filter fun t => t.2.1.2 = t.2.2.2).card + ((Xi P R T.cells).filter fun t => ¬ t.2.1.2 = t.2.2.2).card := by exact_mod_cast a4.symm
  have a6 : (((Xi P R T.cells).filter fun t => ¬ t.2.1.2 = t.2.2.2).card : ℝ) ≤ 2 * Λ := (Nat.cast_le.2 a3).trans a2
  linarith

end PlanarLayout
