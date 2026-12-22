import conjectures.stanley_lmn_scd.Fl

/-!
# Token configurations, written without the last row
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

/-- add the last row so that the sum is `i` -/
def tl (i : ℕ) (y : Fin (f + 2) → ℕ) : Fin (f + 3) → ℕ := Fin.snoc y (i - ∑ a, y a)

/-- the last of the short rows -/
abbrev sL (f : ℕ) : Fin (f + 2) := Fin.last (f + 1)
/-- the short row number `f` -/
def s2 (f : ℕ) : Fin (f + 2) := ⟨f, by omega⟩

theorem tl_cast (i : ℕ) (y : Fin (f + 2) → ℕ) (a : Fin (f + 2)) : tl i y a.castSucc = y a := by
  simp [tl]

theorem tl_last (i : ℕ) (y : Fin (f + 2) → ℕ) : tl i y (rL f) = i - ∑ a, y a := by
  simp [tl, rL]

theorem r1_cast : r1 f = (sL f).castSucc := rfl
theorem r2_cast : r2 f = (s2 f).castSucc := rfl

theorem tl_r1 (i : ℕ) (y : Fin (f + 2) → ℕ) : tl i y (r1 f) = y (sL f) := by rw [r1_cast, tl_cast]
theorem tl_r2 (i : ℕ) (y : Fin (f + 2) → ℕ) : tl i y (r2 f) = y (s2 f) := by rw [r2_cast, tl_cast]

theorem tl_ext {x x' : Fin (f + 3) → ℕ} (h : ∀ a : Fin (f + 2), x a.castSucc = x' a.castSucc)
    (hl : x (rL f) = x' (rL f)) : x = x' := by
  funext a
  refine Fin.lastCases ?_ ?_ a
  · exact hl
  · exact h

theorem tl_inj {i : ℕ} {y y' : Fin (f + 2) → ℕ} (h : tl i y = tl i y') : y = y' := by
  funext a
  have := congrFun h a.castSucc
  rwa [tl_cast, tl_cast] at this

theorem tl_mem {n i : ℕ} {y : Fin (f + 2) → ℕ} (hy : Monotone y) (h : (∑ a, y a) + y (sL f) ≤ i)
    (hi : i ≤ n) : tl i y ∈ srt n (f + 3) (i : ℤ) := by
  have hs : ∑ a, tl i y a = i := by
    rw [Fin.sum_univ_castSucc]
    simp only [tl_cast]
    have := tl_last i y
    simp only [rL] at this
    rw [this]; omega
  refine mem_srt.2 ⟨fun a => ?_, by exact_mod_cast hs, ?_⟩
  · have : tl i y a ≤ ∑ a, tl i y a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  · intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast a =>
        rw [tl_cast, show tl i y (Fin.last (f + 2)) = i - ∑ a, y a from tl_last i y]
        have := hy (Fin.le_last a)
        simp only [sL] at h; omega
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [tl_cast, tl_cast]; exact hy hab

theorem dn_tl {i : ℕ} {y : Fin (f + 2) → ℕ} : dn (tl (i + 1) y) (rL f) = tl i y := by
  apply tl_ext
  · intro a; rw [dn_ne _ (Fin.castSucc_lt_last a).ne, tl_cast, tl_cast]
  · rw [dn_self, tl_last, tl_last]; omega

theorem ad_tl {i : ℕ} {y : Fin (f + 2) → ℕ} (h : ∑ a, y a ≤ i) : ad (tl i y) (rL f) = tl (i + 1) y := by
  apply tl_ext
  · intro a; rw [ad_ne _ (Fin.castSucc_lt_last a).ne, tl_cast, tl_cast]
  · rw [ad_self, tl_last, tl_last]; omega

theorem tl_le {i : ℕ} {y x : Fin (f + 2) → ℕ} (h : y ≤ x) (hs : ∑ a, x a ≤ (∑ a, y a) + 1) :
    tl i y ≤ tl (i + 1) x := by
  intro a
  refine Fin.lastCases ?_ (fun a => ?_) a
  · have h1 : tl i y (Fin.last (f + 2)) = i - ∑ a, y a := tl_last i y
    have h2 : tl (i + 1) x (Fin.last (f + 2)) = i + 1 - ∑ a, x a := tl_last (i + 1) x
    have h3 : i - ∑ a, y a ≤ i + 1 - ∑ a, x a := by omega
    rw [h1, h2]; exact h3
  · rw [tl_cast, tl_cast]; exact h a

/-- `C → D` is a harmless change of the set of positions (short coordinates): at most one token is
active, going from `x` to `y`. -/
def CL (f M : ℕ) (C D : Finset (Fin (f + 2) → ℕ)) : Prop :=
  C = D ∨ ∃ x ∈ C, ∃ y ∈ D, (∀ x' ∈ C, x' ≠ x → x' ∈ D) ∧ (∀ y' ∈ D, y' ≠ y → y' ∈ C) ∧
    (∀ t, 1 ≤ t → t ≤ M + 1 → ∀ x' ∈ C, (∀ a, a ≠ sL f → x' a = x a) → x' (sL f) ≠ x (sL f) + t) ∧
    (∀ b < s2 f, y b + (M + 2) ≤ y (s2 f)) ∧ M + 2 ≤ y (s2 f) ∧
    (∀ t, 1 ≤ t → t ≤ M + 1 → ∀ y' ∈ D, (∀ a, a ≠ s2 f → y' a = y a) → y' (s2 f) ≠ y (s2 f) - t)

/-- enough room for the last row -/
def Room (M i : ℕ) (y : Fin (f + 2) → ℕ) : Prop := Monotone y ∧ (∑ a, y a) + y (sL f) + (3 * M + 3) ≤ i

theorem cl_leg0 {M i : ℕ} {C D : Finset (Fin (f + 2) → ℕ)} (h : CL f M C D)
    (hC : ∀ x ∈ C, Room M (i + 1) x) (hD : ∀ y ∈ D, Room M i y) :
    Leg0 f M i (C.image (tl (i + 1))) (D.image (tl i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := hC x hx
    exact tl_mem this.1 (by have := this.2; omega) le_rfl
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := hD x hx
    exact tl_mem this.1 (by have := this.2; omega) (Nat.le_succ i)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := (hD x hx).2
    rw [tl_r1, tl_last]; omega
  · rcases h with rfl | ⟨x, hx, y, hy, h1, h2, h3, h4, h5, h6⟩
    · left
      constructor
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        rw [dn_tl]; exact mem_image_of_mem _ hx
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        rw [ad_tl (by have := (hD x hx).2; omega)]; exact mem_image_of_mem _ hx
    · right
      refine ⟨tl (i + 1) x, tl i y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz hne
        obtain ⟨x', hx', rfl⟩ := mem_image.1 hz
        rw [dn_tl]
        exact mem_image_of_mem _ (h1 x' hx' fun h => hne (by rw [h]))
      · intro z hz hne
        obtain ⟨x', hx', rfl⟩ := mem_image.1 hz
        rw [ad_tl (by have := (hD x' hx').2; omega)]
        exact mem_image_of_mem _ (h2 x' hx' fun h => hne (by rw [h]))
      · have := (hC x hx).2
        rw [tl_r1, tl_last]; omega
      · intro t ht1 ht2 hz
        obtain ⟨x', hx', he⟩ := mem_image.1 hz
        refine h3 t ht1 ht2 x' hx' ?_ ?_
        · intro a ha
          have := congrFun he a.castSucc
          have e1 : a.castSucc ≠ r1 f := fun h => ha (Fin.castSucc_injective _ (h.trans r1_cast))
          have e2 : a.castSucc ≠ rL f := (Fin.castSucc_lt_last a).ne
          simpa only [upl, tl_cast, e1, e2, ite_false] using this
        · have := congrFun he (r1 f)
          simpa only [upl, tl_r1, ite_true] using this
      · intro b hb
        have hb' : b.val < f := hb
        have hbe : b = (⟨b.val, by omega⟩ : Fin (f + 2)).castSucc := rfl
        rw [hbe, tl_cast, tl_r2]
        exact h4 _ hb'
      · rw [tl_r2]; exact h5
      · intro t ht1 ht2 hz
        obtain ⟨x', hx', he⟩ := mem_image.1 hz
        refine h6 t ht1 ht2 x' hx' ?_ ?_
        · intro a ha
          have := congrFun he a.castSucc
          have e1 : a.castSucc ≠ r2 f := fun h => ha (Fin.castSucc_injective _ (h.trans r2_cast))
          have e2 : a.castSucc ≠ rL f := (Fin.castSucc_lt_last a).ne
          simpa only [dol, tl_cast, e1, e2, ite_false] using this
        · have := congrFun he (r2 f)
          simpa only [dol, tl_r2, ite_true] using this

variable {ι : Type*} [Fintype ι]

/-- states with tokens at a configuration -/
def Fc (n i : ℕ) (c c' : ι → Fin (f + 2) → ℕ) (S : Set (Equiv.Perm ι)) : Prop :=
  ∃ (h : ∀ o, tl i (c o) ∈ srt n (f + 3) (i : ℤ)) (h' : ∀ o, tl i (c' o) ∈ srt n (f + 3) (i : ℤ)),
    Fl (f + 3) n i (fun o => ⟨tl i (c o), h o⟩) (fun o => ⟨tl i (c' o), h' o⟩) S

theorem spt_congr {v v' q i : ℕ} (h : i + 1 ≤ v) (h' : i + 1 ≤ v') {X Y X' Y' : Finset (Fin q → ℕ)}
    (H : SPt v q i X Y X' Y') : SPt v' q i X Y X' Y' := by
  intro A hA hAY G hG hGX
  unfold Ineq
  rw [upS_eq (v := v') (v' := v) (by omega) (by omega), loS_eq h' h]
  rw [srt_eq (v := v') (v' := v) (by omega) (by omega)] at hA
  rw [srt_eq h' h] at hG
  exact H A hA hAY G hG hGX

theorem pos_tl {n i : ℕ} (c : ι → Fin (f + 2) → ℕ) (h : ∀ o, tl i (c o) ∈ srt n (f + 3) (i : ℤ)) :
    pos (m := f + 3) (n := n) (i := i) (fun o => ⟨tl i (c o), h o⟩) = (univ.image c).image (tl i) := by
  rw [pos, image_image]; rfl

/-- one move of a configuration (short coordinates) -/
def Mv (c d : ι → Fin (f + 2) → ℕ) : Prop := ∀ o, d o ≤ c o ∧ ∑ a, c o a ≤ (∑ a, d o a) + 1

/-- the statement of one step of configurations -/
def FS (f : ℕ) (ι : Type*) [Fintype ι] (M k₀ : ℕ) : Prop := ∀ i ≥ k₀, ∀ n ≥ i + 1,
    ∀ (c c' d d' : ι → Fin (f + 2) → ℕ) (S G : Set (Equiv.Perm ι)), S.Nonempty →
    Fc n (i + 1) c c' S → Function.Injective d → Function.Injective d' →
    (∀ o, Room M (i + 1) (c o)) → (∀ o, Room M (i + 1) (c' o)) →
    (∀ o, Room M i (d o)) → (∀ o, Room M i (d' o)) →
    (∀ γ ∈ G, Mv c (d ∘ γ)) → Mv c' d' →
    CL f M (univ.image c) (univ.image d) → CL f M (univ.image c') (univ.image d') →
    Fc n i d d' {τ | ∃ σ ∈ S, ∃ γ ∈ G, τ = σ * γ⁻¹}

/-- **One step of configurations.** -/
theorem fc_step (f : ℕ) (hf : 2 ≤ f) (ι : Type*) [Fintype ι] : ∃ M k₀ : ℕ, FS f ι M k₀ := by
  obtain ⟨M, k0, H⟩ := legs f hf (Fintype.card ι)
  refine ⟨M, k0, fun i hi n hn c c' d d' S G hS h hd hd' rc rc' rd rd' mv mv' cl cl' => ?_⟩
  obtain ⟨hc, hc', hFl⟩ := h
  have md : ∀ o, tl i (d o) ∈ srt n (f + 3) (i : ℤ) := fun o =>
    tl_mem (rd o).1 (by have := (rd o).2; omega) (by omega)
  have md' : ∀ o, tl i (d' o) ∈ srt n (f + 3) (i : ℤ) := fun o =>
    tl_mem (rd' o).1 (by have := (rd' o).2; omega) (by omega)
  have ij : ∀ (e : ι → Fin (f + 2) → ℕ) (j : ℕ) (h : ∀ o, tl j (e o) ∈ srt n (f + 3) (j : ℤ)),
      Function.Injective e → Function.Injective (fun o => (⟨tl j (e o), h o⟩ : Sl n (f + 3) j)) :=
    fun e j h he o o' hh => he (tl_inj (congrArg Subtype.val hh))
  have all : ∀ (e : ι → Fin (f + 2) → ℕ) (j : ℕ), (∀ o, Room M j (e o)) →
      ∀ x ∈ univ.image e, Room M j x := by
    intro e j h x hx
    obtain ⟨o, -, rfl⟩ := mem_image.1 hx
    exact h o
  refine ⟨md, md', fl_step (by nlinarith) hS hFl (ij d i md hd) (ij d' i md' hd') ?_ ?_ ?_⟩
  · intro γ hγ o
    exact tl_le (mv γ hγ o).1 (mv γ hγ o).2
  · intro o
    exact tl_le (mv' o).1 (mv' o).2
  · have c1 := card_pos' (ij d i md hd)
    have c2 := card_pos' (ij d' i md' hd')
    have c3 := card_pos' hFl.1
    have c4 := card_pos' hFl.2.1
    refine spt_congr le_rfl hn (H i hi _ _ _ _ ?_ ?_ c3 c4 c1 c2)
    · rw [pos_tl, pos_tl]
      exact cl_leg0 cl (all c _ rc) (all d _ rd)
    · rw [pos_tl, pos_tl]
      exact cl_leg0 cl' (all c' _ rc') (all d' _ rd')

/-- Available at all high levels, for large `n`. -/
def Gd (c c' : ι → Fin (f + 2) → ℕ) (S : Set (Equiv.Perm ι)) : Prop :=
  ∃ I : ℕ, ∀ i ≥ I, ∃ N : ℕ, ∀ n ≥ N, Fc n i c c' S

theorem gd_step {f : ℕ} {ι : Type*} [Fintype ι] {M k0 : ℕ} (H : FS f ι M k0) :
    ∀ (c c' d d' : ι → Fin (f + 2) → ℕ) (S G : Set (Equiv.Perm ι)), S.Nonempty →
    Gd c c' S → Function.Injective d → Function.Injective d' →
    (∀ o, Monotone (c o)) → (∀ o, Monotone (c' o)) → (∀ o, Monotone (d o)) → (∀ o, Monotone (d' o)) →
    (∀ γ ∈ G, Mv c (d ∘ γ)) → Mv c' d' →
    CL f M (univ.image c) (univ.image d) → CL f M (univ.image c') (univ.image d') →
    Gd d d' {τ | ∃ σ ∈ S, ∃ γ ∈ G, τ = σ * γ⁻¹} := by
  intro c c' d d' S G hS h hd hd' mc mc' md md' mv mv' cl cl'
  obtain ⟨I, hI⟩ := h
  have room : ∀ e : ι → Fin (f + 2) → ℕ, (∀ o, Monotone (e o)) → ∃ J, ∀ i ≥ J, ∀ o, Room M i (e o) := by
    intro e he
    refine ⟨∑ o, ((∑ a, e o a) + e o (sL f)) + (3 * M + 3), fun i hi o => ⟨he o, ?_⟩⟩
    have : (∑ a, e o a) + e o (sL f) ≤ ∑ o, ((∑ a, e o a) + e o (sL f)) :=
      single_le_sum (f := fun o => (∑ a, e o a) + e o (sL f)) (fun _ _ => Nat.zero_le _) (mem_univ o)
    omega
  obtain ⟨J1, h1⟩ := room c mc
  obtain ⟨J2, h2⟩ := room c' mc'
  obtain ⟨J3, h3⟩ := room d md
  obtain ⟨J4, h4⟩ := room d' md'
  refine ⟨k0 + I + J1 + J2 + J3 + J4, fun i hi => ?_⟩
  obtain ⟨N, hN⟩ := hI (i + 1) (by omega)
  exact ⟨N + i + 1, fun n hn => H i (by omega) n (by omega) c c' d d' S G hS (hN n (by omega)) hd hd'
    (h1 _ (by omega)) (h2 _ (by omega)) (h3 _ (by omega)) (h4 _ (by omega)) mv mv' cl cl'⟩

end StanleyLmn
