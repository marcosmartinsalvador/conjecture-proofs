import conjectures.stanley_lmn_scd.ModeOne

/-!
# Packing the tokens into the corner
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

/-- short-coordinate form of `Leg1` -/
def CL1 (f : ℕ) (C D : Finset (Fin (f + 2) → ℕ)) : Prop :=
  (∃ x y : Fin (f + 2) → ℕ, (∀ x' ∈ C, x' ≠ x → x' ∈ D) ∧ (∀ y' ∈ D, y' ≠ y → y' ∈ C) ∧
    x (s2 f) < x (sL f) ∧ (∀ w ∈ C, (∀ b < sL f, w b = x b) → w (sL f) ≤ x (sL f)) ∧
    ∀ w ∈ C, (∀ b < s2 f, w b = x b) → w (s2 f) = x (s2 f) + 1 → w (sL f) < x (sL f)) ∧
  ∀ p : Fin (f + 2) → ℕ, Monotone p → p ∉ D → ad p (sL f) ∈ C → p (s2 f) < p (sL f) ∧ ad p (s2 f) ∉ C

theorem shr_ad (p : Fin (f + 3) → ℕ) (b : Fin (f + 2)) : shr (ad p b.castSucc) = ad (shr p) b := by
  funext a
  by_cases h : a = b
  · subst h; rw [ad_self]; exact ad_self _ _
  · rw [ad_ne _ h]
    exact ad_ne _ fun h' => h (Fin.castSucc_injective _ h')

theorem shr_tl (i : ℕ) (y : Fin (f + 2) → ℕ) : shr (tl i y) = y := by
  funext a; exact tl_cast i y a

theorem cl1_leg1 {M i : ℕ} {C D : Finset (Fin (f + 2) → ℕ)} (h : CL1 f C D)
    (hC : ∀ x ∈ C, Room M (i + 1) x) (hD : ∀ y ∈ D, Room M i y) :
    Leg1 f M i (C.image (tl (i + 1))) (D.image (tl i)) := by
  obtain ⟨⟨x, y, h1, h2, h3, h4, h5⟩, h6⟩ := h
  have tsub : ∀ {j v : ℕ} {E : Finset (Fin (f + 2) → ℕ)}, (∀ x ∈ E, Room M j x) → j ≤ v →
      E.image (tl j) ⊆ srt v (f + 3) (j : ℤ) := by
    intro j v E hE hj z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := hE x hx
    exact tl_mem this.1 (by have := this.2; omega) hj
  refine ⟨tsub hC le_rfl, tsub hD (Nat.le_succ i), ?_, ?_, ⟨tl (i + 1) x, tl i y, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := (hC x hx).2
    rw [tl_r1, tl_last]; omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := (hD x hx).2
    rw [tl_r1, tl_last]; omega
  · intro z hz hne
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hz
    rw [dn_tl]
    exact mem_image_of_mem _ (h1 x' hx' fun h => hne (by rw [h]))
  · intro z hz hne
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hz
    rw [ad_tl (by have := (hD x' hx').2; omega)]
    exact mem_image_of_mem _ (h2 x' hx' fun h => hne (by rw [h]))
  · rw [tl_r1, tl_r2]; exact h3
  · intro w hw hh
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hw
    rw [tl_r1, tl_r1]
    refine h4 x' hx' fun b hb => ?_
    have := hh b.castSucc hb
    rwa [tl_cast, tl_cast] at this
  · intro w hw hh hh2
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hw
    rw [tl_r2, tl_r2] at hh2
    rw [tl_r1, tl_r1]
    refine h5 x' hx' (fun b hb => ?_) hh2
    have := hh b.castSucc hb
    rwa [tl_cast, tl_cast] at this
  · intro p hp hpD hpC
    have e := tl_shr hp
    obtain ⟨c, hc, he⟩ := mem_image.1 hpC
    have hc' : c = ad (shr p) (sL f) := by
      rw [← shr_tl (i + 1) c, he]; exact shr_ad p (sL f)
    have h7 := h6 (shr p) (fun a b hab => (mem_srt.1 hp).2.2 (Fin.castSucc_le_castSucc_iff.2 hab))
      (fun h => hpD (mem_image.2 ⟨_, h, e⟩)) (hc' ▸ hc)
    refine ⟨h7.1, fun h => h7.2 ?_⟩
    obtain ⟨c', hc1, he1⟩ := mem_image.1 h
    have : c' = ad (shr p) (s2 f) := by
      rw [← shr_tl (i + 1) c', he1]; exact shr_ad p (s2 f)
    exact this ▸ hc1

section

variable {ι : Type*} [Fintype ι]

theorem fc_step1 (f : ℕ) (hf : 2 ≤ f) (ι : Type*) [Fintype ι] : ∃ M k₀ : ℕ, ∀ i ≥ k₀, ¬ (f + 3) ∣ i →
    ∀ n ≥ i + 1, ∀ (c c' d d' : ι → Fin (f + 2) → ℕ) (S : Set (Equiv.Perm ι)), S.Nonempty →
    Fc n (i + 1) c c' S → Function.Injective d → Function.Injective d' →
    (∀ o, Room M (i + 1) (c o)) → (∀ o, Room M (i + 1) (c' o)) →
    (∀ o, Room M i (d o)) → (∀ o, Room M i (d' o)) → Mv c d → Mv c' d' →
    CL1 f (univ.image c) (univ.image d) → CL1 f (univ.image c') (univ.image d') → Fc n i d d' S := by
  obtain ⟨M, k0, H⟩ := legs1 f hf (Fintype.card ι)
  refine ⟨M, k0, fun i hi hdv n hn c c' d d' S hS h hd hd' rc rc' rd rd' mv mv' cl cl' => ?_⟩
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
  have key : Fl (f + 3) n i (fun o => ⟨tl i (d o), md o⟩) (fun o => ⟨tl i (d' o), md' o⟩)
      {τ | ∃ σ ∈ S, ∃ γ ∈ ({1} : Set (Equiv.Perm ι)), τ = σ * γ⁻¹} := by
    refine fl_step (by nlinarith) hS hFl (ij d i md hd) (ij d' i md' hd') ?_ ?_ ?_
    · intro γ hγ o
      rw [Set.mem_singleton_iff.1 hγ]
      exact tl_le (mv o).1 (mv o).2
    · intro o
      exact tl_le (mv' o).1 (mv' o).2
    · have c1 := card_pos' (ij d i md hd)
      have c2 := card_pos' (ij d' i md' hd')
      have c3 := card_pos' hFl.1
      have c4 := card_pos' hFl.2.1
      refine spt_congr le_rfl hn (H i hi hdv _ _ _ _ ?_ ?_ c3 c4 c1 c2)
      · rw [pos_tl, pos_tl]
        exact cl1_leg1 cl (all c _ rc) (all d _ rd)
      · rw [pos_tl, pos_tl]
        exact cl1_leg1 cl' (all c' _ rc') (all d' _ rd')
  rw [set_one] at key
  exact ⟨md, md', key⟩

theorem gd_step1 (hf : 2 ≤ f) {c c' d d' : ι → Fin (f + 2) → ℕ} {S : Set (Equiv.Perm ι)} (hS : S.Nonempty)
    (h : Gd c c' S) (hd : Function.Injective d) (hd' : Function.Injective d')
    (mc : ∀ o, Monotone (c o)) (mc' : ∀ o, Monotone (c' o)) (md : ∀ o, Monotone (d o))
    (md' : ∀ o, Monotone (d' o)) (mv : Mv c d) (mv' : Mv c' d')
    (cl : CL1 f (univ.image c) (univ.image d)) (cl' : CL1 f (univ.image c') (univ.image d')) :
    Gd d d' S := by
  obtain ⟨M, k0, H⟩ := fc_step1 f hf ι
  obtain ⟨M0, k1, H0⟩ := fc_step f hf ι
  obtain ⟨I, hI⟩ := h
  obtain ⟨J1, h1⟩ := room_ev M mc
  obtain ⟨J2, h2⟩ := room_ev M mc'
  obtain ⟨J3, h3⟩ := room_ev M md
  obtain ⟨J4, h4⟩ := room_ev M md'
  obtain ⟨J5, h5⟩ := room_ev M0 md
  obtain ⟨J6, h6⟩ := room_ev M0 md'
  refine ⟨k0 + k1 + I + J1 + J2 + J3 + J4 + J5 + J6, fun i hi => ?_⟩
  by_cases hdv : (f + 3) ∣ i
  · have hdv' : ¬ (f + 3) ∣ (i + 1) := fun h => by
      have := (Nat.dvd_add_right hdv).1 h
      have := Nat.le_of_dvd one_pos this
      omega
    obtain ⟨N, hN⟩ := hI (i + 2) (by omega)
    refine ⟨N + i + 2, fun n hn => ?_⟩
    have h7 := H (i + 1) (by omega) hdv' n (by omega) c c' d d' S hS (hN n (by omega)) hd hd'
      (h1 _ (by omega)) (h2 _ (by omega)) (h3 _ (by omega)) (h4 _ (by omega)) mv mv' cl cl'
    exact fc_ok H0 (by omega) (by omega) hS h7 (h5 _ (by omega)) (h6 _ (by omega)) (h5 _ (by omega))
      (h6 _ (by omega)) (ok_refl hd md) (ok_refl hd' md')
  · obtain ⟨N, hN⟩ := hI (i + 1) (by omega)
    refine ⟨N + i + 1, fun n hn => ?_⟩
    exact H i (by omega) hdv n (by omega) c c' d d' S hS (hN n (by omega)) hd hd'
      (h1 _ (by omega)) (h2 _ (by omega)) (h3 _ (by omega)) (h4 _ (by omega)) mv mv' cl cl'

end

/-- on the way from `w` to `t`, row by row -/
def Bt (t w y : Fin (f + 2) → ℕ) (j : Fin (f + 2)) : Prop :=
  (∀ k < j, y k = t k) ∧ (∀ k, j < k → y k = w k) ∧ t j ≤ y j ∧ y j ≤ w j

theorem bt_norm {t w y : Fin (f + 2) → ℕ} (htw : ∀ k, t k < w k) {j : Fin (f + 2)} (h : Bt t w y j)
    (hne : y ≠ t) : ∃ j, Bt t w y j ∧ t j < y j := by
  rcases h.2.2.1.eq_or_lt with h0 | h0
  · have hj : j.val < f + 1 := by
      by_contra hcon
      refine hne (funext fun k => ?_)
      have : k ≤ j := by
        show k.val ≤ j.val
        have := k.isLt; omega
      rcases this.eq_or_lt with rfl | hk
      · exact h0.symm
      · exact h.1 k hk
    let j' : Fin (f + 2) := ⟨j.val + 1, by omega⟩
    have hjj : j < j' := show j.val < j.val + 1 by omega
    have e : y j' = w j' := h.2.1 j' hjj
    refine ⟨j', ⟨fun k hk => ?_, fun k hk => h.2.1 k (hjj.trans hk), by rw [e]; exact (htw _).le, e.le⟩,
      by rw [e]; exact htw _⟩
    have : k ≤ j := by
      show k.val ≤ j.val
      have h1 : k.val < j.val + 1 := hk
      omega
    rcases this.eq_or_lt with rfl | hk
    · exact h0.symm
    · exact h.1 k hk
  · exact ⟨j, h, h0⟩

theorem bt_mono {t w y : Fin (f + 2) → ℕ} (htw : ∀ k, t k ≤ w k) (ht : Monotone t) (hw : Monotone w)
    {j : Fin (f + 2)} (h : Bt t w y j) : Monotone y := by
  intro k l hkl
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : t l ≤ y l := by
    rcases lt_trichotomy l j with h | rfl | h
    · exact (h1 l h).ge
    · exact h3
    · rw [h2 l h]; exact htw l
  rcases lt_trichotomy k j with h | rfl | h
  · rw [h1 k h]; exact (ht hkl).trans hl
  · rcases hkl.eq_or_lt with rfl | h5
    · exact le_rfl
    · rw [h2 l h5]; exact h4.trans (hw hkl)
  · rw [h2 k h, h2 l (h.trans_le hkl)]; exact hw hkl

end StanleyLmn
