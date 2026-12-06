import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs
import conjectures.tilted_r_polynomial_comparison.GaleSort
import conjectures.tilted_r_polynomial_comparison.Gale
import conjectures.tilted_r_polynomial_comparison.PtSupport
import conjectures.tilted_r_polynomial_comparison.PtKeys
import conjectures.tilted_r_polynomial_comparison.PtTilted

/-!
# The point count: cells, and the variety as an intersection of two cells

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtCells".
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

theorem mem_vanishOn_iff {S : Set (Fin n)} {c : Fin n → K} :
    c ∈ vanishOn K S ↔ ∀ e ∈ S, c e = 0 := Iff.rfl

theorem mem_vanishOn_pre_iff {w : Perm n} {k : ℕ} {c : Fin n → K} :
    c ∈ vanishOn K (↑(pre w k) : Set (Fin n)) ↔ ∀ j : Fin n, j.val < k → c (w j) = 0 := by
  rw [mem_vanishOn_iff]
  constructor
  · intro h j hj
    exact h (w j) (Finset.mem_coe.2 ((mem_pre w (w j) k).2 (by simpa using hj)))
  · intro h e he
    have he' : (w.symm e).val < k := (mem_pre w e k).1 (Finset.mem_coe.1 he)
    have := h (w.symm e) he'
    simpa using this

theorem line_eq_span {V : Flags K n} (hV : IsFlag V) (k : Fin n) (S : Set (Fin n))
    (hbot : V k.castSucc ⊓ vanishOn K S = ⊥) {c : Fin n → K}
    (hc : c ∈ V k.succ ⊓ vanishOn K S) (hc0 : c ≠ 0) :
    V k.succ ⊓ vanishOn K S = K ∙ c := by
  have hle : V k.castSucc ≤ V k.succ := hV.1 (Fin.castSucc_le_succ k)
  have hinf : (V k.succ ⊓ vanishOn K S) ⊓ V k.castSucc = ⊥ := by
    rw [← hbot]
    ext x
    simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨hle h3, h2⟩, h3⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V k.succ ⊓ vanishOn K S) (V k.castSucc)
  have h2 : Module.finrank K ↥((V k.succ ⊓ vanishOn K S) ⊔ V k.castSucc) ≤
      Module.finrank K ↥(V k.succ) := Submodule.finrank_mono (sup_le inf_le_left hle)
  rw [hinf, finrank_bot, hV.2] at h1
  rw [hV.2] at h2
  simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
  have hspan : K ∙ c ≤ V k.succ ⊓ vanishOn K S := (Submodule.span_singleton_le_iff_mem _ _).2 hc
  have h3 := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hc0] at h3
  exact (Submodule.eq_of_le_of_finrank_eq hspan (by rw [finrank_span_singleton hc0]; omega)).symm

theorem cell_bot_aux (κ : Fin n → Fin n → ℕ) {w : Perm n} {V : Flags K n}
    (hV : V ∈ Cell κ w) : ∀ (k : ℕ) (hk : k < n + 1),
    V ⟨k, hk⟩ ⊓ vanishOn K (↑(pre w k) : Set (Fin n)) = ⊥ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 := hV.1.2 ⟨0, hk⟩
    simp only at h0
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0, bot_inf_eq]
  | succ k ih =>
    intro hk
    have hkn : k < n := by omega
    obtain ⟨c, hcV, hcz, hct⟩ := hV.2 ⟨k, hkn⟩
    have hbot := ih (by omega)
    have hc : c ∈ V (Fin.succ ⟨k, hkn⟩) ⊓ vanishOn K (↑(pre w k) : Set (Fin n)) :=
      Submodule.mem_inf.2 ⟨hcV, mem_vanishOn_pre_iff.2 (fun j hj => hcz j hj)⟩
    have hc0 : c ≠ 0 := fun h => hct.1 (by simp [h])
    have hL := line_eq_span hV.1 ⟨k, hkn⟩ _ hbot hc hc0
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxV, hxz⟩ := Submodule.mem_inf.1 hx
    rw [mem_vanishOn_pre_iff] at hxz
    have hx' : x ∈ V (Fin.succ ⟨k, hkn⟩) ⊓ vanishOn K (↑(pre w k) : Set (Fin n)) :=
      Submodule.mem_inf.2 ⟨hxV, mem_vanishOn_pre_iff.2 (fun j hj => hxz j (by omega))⟩
    rw [hL] at hx'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    have h1 : (t • c) (w ⟨k, hkn⟩) = 0 := hxz ⟨k, hkn⟩ (by simp)
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with ht | ht
    · simp [ht]
    · exact absurd ht hct.1

theorem cell_vanish_bot (κ : Fin n → Fin n → ℕ) {w : Perm n} {V : Flags K n}
    (hV : V ∈ Cell κ w) (k : Fin (n + 1)) :
    V k ⊓ vanishOn K (↑(pre w k.val) : Set (Fin n)) = ⊥ :=
  cell_bot_aux κ hV k.val k.isLt

theorem cell_line_eq (κ : Fin n → Fin n → ℕ) {w : Perm n} {V : Flags K n}
    (hV : V ∈ Cell κ w) (k : Fin n) {c : Fin n → K} (hcV : c ∈ V k.succ)
    (hcz : ∀ j : Fin n, j < k → c (w j) = 0) (hc0 : c ≠ 0) :
    V k.succ ⊓ vanishOn K (↑(pre w k.val) : Set (Fin n)) = K ∙ c :=
  line_eq_span hV.1 k _ (cell_vanish_bot κ hV k.castSucc)
    (Submodule.mem_inf.2 ⟨hcV, mem_vanishOn_pre_iff.2 (fun j hj => hcz j hj)⟩) hc0

theorem cell_vanish_line (κ : Fin n → Fin n → ℕ) {w : Perm n} {V : Flags K n}
    (hV : V ∈ Cell κ w) (k : Fin n) :
    Module.finrank K ↥(V k.succ ⊓ vanishOn K (↑(pre w k.val) : Set (Fin n))) = 1 := by
  obtain ⟨c, hcV, hcz, hct⟩ := hV.2 k
  have hc0 : c ≠ 0 := fun h => hct.1 (by simp [h])
  rw [cell_line_eq κ hV k hcV hcz hc0, finrank_span_singleton hc0]

theorem isTop_of_smul {κ : Fin n → ℕ} {c : Fin n → K} {p : Fin n} {t : K} (ht : t ≠ 0)
    (h : IsTop κ (t • c) p) : IsTop κ c p := by
  refine ⟨fun h0 => h.1 (by simp [h0]), fun e he => ?_⟩
  have h1 := h.2 e he
  rw [Pi.smul_apply, smul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 ht
  · exact h2

theorem cell_disjoint (κ : Fin n → Fin n → ℕ) (hκ : ∀ k, Function.Injective (κ k))
    {w w' : Perm n} {V : Flags K n} (h : V ∈ Cell κ w) (h' : V ∈ Cell κ w') : w = w' := by
  have key : ∀ k : ℕ, ∀ hk : k < n, w ⟨k, hk⟩ = w' ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro hk
    have hpre : pre w k = pre w' k := by
      unfold pre
      apply Finset.image_congr
      intro j hj
      have hj' : j.val < k := by simpa using hj
      exact ih j.val hj' j.isLt
    obtain ⟨c, hcV, hcz, hct⟩ := h.2 ⟨k, hk⟩
    obtain ⟨c', hcV', hcz', hct'⟩ := h'.2 ⟨k, hk⟩
    have hc0 : c ≠ 0 := fun h0 => hct.1 (by simp [h0])
    have hL := cell_line_eq κ h ⟨k, hk⟩ hcV hcz hc0
    have hpre' : pre w (⟨k, hk⟩ : Fin n).val = pre w' k := hpre
    have hc'mem : c' ∈ V (Fin.succ ⟨k, hk⟩) ⊓
        vanishOn K (↑(pre w (⟨k, hk⟩ : Fin n).val) : Set (Fin n)) := by
      refine Submodule.mem_inf.2 ⟨hcV', ?_⟩
      rw [hpre']
      exact mem_vanishOn_pre_iff.2 (fun j hj => hcz' j hj)
    rw [hL] at hc'mem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hc'mem
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hct'.1
      rw [← ht]
      simp
    rw [← ht] at hct'
    exact isTop_unique (hκ _) hct (isTop_of_smul ht0 hct')
  exact Equiv.ext fun i => key i.val i.isLt

theorem pc_rankOn_le_card (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    rankOn S W ≤ S.card := by
  unfold rankOn
  calc _ ≤ Module.finrank K ({x // x ∈ S} → K) := Submodule.finrank_le _
    _ = S.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem witness_of_topSupp {κ : Fin n → ℕ} (hκ : Function.Injective κ) {w : Perm n}
    {V : Flags K n} (hV : IsFlag V) (k : Fin n)
    (hT : topSupp κ (V k.succ) = (↑(pre w (k.val + 1)) : Set (Fin n))) :
    ∃ c ∈ V k.succ, (∀ j : Fin n, j < k → c (w j) = 0) ∧ IsTop κ c (w k) := by
  have hr := rankOn_add_finrank (pre w k.val) (V k.succ)
  have hle := pc_rankOn_le_card (K := K) (pre w k.val) (V k.succ)
  rw [card_pre, hV.2] at *
  simp only [Fin.val_succ] at hr
  have hpos : 0 < Module.finrank K ↥(V k.succ ⊓ vanishOn K (↑(pre w k.val) : Set (Fin n))) := by
    omega
  have hne : V k.succ ⊓ vanishOn K (↑(pre w k.val) : Set (Fin n)) ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hpos
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hcV, hcz⟩ := Submodule.mem_inf.1 hc
  obtain ⟨p, hp⟩ := exists_isTop hκ hc0
  have hpT : p ∈ topSupp κ (V k.succ) := ⟨c, hcV, hp⟩
  rw [hT, Finset.mem_coe, pre_succ, mem_insert] at hpT
  rcases hpT with rfl | hpk
  · exact ⟨c, hcV, fun j hj => (mem_vanishOn_pre_iff.1 hcz) j hj, hp⟩
  · exact absurd (hcz p (Finset.mem_coe.2 hpk)) hp.1

theorem openTilted_subset_cells (u v : Perm n) (a : Fin n → Fin n) :
    openTilted K u v a ⊆ XCell K a v ∩ OCell K a u := by
  intro V hV
  obtain ⟨hF, hS⟩ := (mem_openTilted_iff u v a V).1 hV
  exact ⟨⟨hF, fun k => witness_of_topSupp (keyR_injective (a k)) hF k (hS k).2⟩,
    ⟨hF, fun k => witness_of_topSupp (revKey_injective (a k)) hF k (hS k).1⟩⟩

theorem topSupp_eq_pre {κ : Fin n → ℕ} (hκ : Function.Injective κ) {w : Perm n}
    {W : Submodule K (Fin n → K)} (m : Fin n) (hW : Module.finrank K W = m.val + 1)
    (hsub : (↑(pre w (m.val + 1)) : Set (Fin n)) ⊆ topSupp κ W) :
    topSupp κ W = (↑(pre w (m.val + 1)) : Set (Fin n)) := by
  symm
  apply Set.eq_of_subset_of_ncard_le hsub
  · rw [ncard_topSupp κ hκ W, hW, Set.ncard_coe_finset, card_pre]
    have := m.isLt
    omega

theorem cells_subset_openTilted (u v : Perm n) (a : Fin n → Fin n)
    (hsim : ∀ (k : Fin n) (h : k.val + 1 < n),
      (pre u (k.val + 1) ∩ cycIco (a k) (a ⟨k.val + 1, h⟩)).card =
      (pre v (k.val + 1) ∩ cycIco (a k) (a ⟨k.val + 1, h⟩)).card) :
    XCell K a v ∩ OCell K a u ⊆ openTilted K u v a := by
  rintro V ⟨hX, hO⟩
  have hF := hX.1
  rw [mem_openTilted_iff]
  refine ⟨hF, ?_⟩
  have key : ∀ k : ℕ, ∀ hk : k < n,
      minSupp (a ⟨k, hk⟩) (V (Fin.succ ⟨k, hk⟩)) = (↑(pre u (k + 1)) : Set (Fin n)) ∧
      maxSupp (a ⟨k, hk⟩) (V (Fin.succ ⟨k, hk⟩)) = (↑(pre v (k + 1)) : Set (Fin n)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨c, hcV, _, hct⟩ := hX.2 ⟨0, hk⟩
      obtain ⟨d, hdV, _, hdt⟩ := hO.2 ⟨0, hk⟩
      constructor
      · apply topSupp_eq_pre (revKey_injective _) ⟨0, hk⟩ (hF.2 _)
        intro x hx
        rw [Finset.mem_coe, pre_succ, pre_zero, mem_insert] at hx
        rcases hx with rfl | hx
        · exact ⟨d, hdV, hdt⟩
        · simp at hx
      · apply topSupp_eq_pre (keyR_injective _) ⟨0, hk⟩ (hF.2 _)
        intro x hx
        rw [Finset.mem_coe, pre_succ, pre_zero, mem_insert] at hx
        rcases hx with rfl | hx
        · exact ⟨c, hcV, hct⟩
        · simp at hx
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      obtain ⟨h1, h2⟩ := ih hk'
      have hT := supp_transfer h1 h2 (hsim ⟨k, hk'⟩ hk)
      have hmono : V (Fin.succ ⟨k, hk'⟩) ≤ V (Fin.succ ⟨k + 1, hk⟩) := by
        apply hF.1
        rw [Fin.le_def]
        simp
      obtain ⟨c, hcV, _, hct⟩ := hX.2 ⟨k + 1, hk⟩
      obtain ⟨d, hdV, _, hdt⟩ := hO.2 ⟨k + 1, hk⟩
      constructor
      · apply topSupp_eq_pre (revKey_injective _) ⟨k + 1, hk⟩ (hF.2 _)
        intro x hx
        rw [Finset.mem_coe, pre_succ, mem_insert] at hx
        rcases hx with rfl | hx
        · exact ⟨d, hdV, hdt⟩
        · exact topSupp_mono hmono (by rw [← minSupp, hT.1]; exact Finset.mem_coe.2 hx)
      · apply topSupp_eq_pre (keyR_injective _) ⟨k + 1, hk⟩ (hF.2 _)
        intro x hx
        rw [Finset.mem_coe, pre_succ, mem_insert] at hx
        rcases hx with rfl | hx
        · exact ⟨c, hcV, hct⟩
        · exact topSupp_mono hmono (by rw [← maxSupp, hT.2]; exact Finset.mem_coe.2 hx)
  intro k
  exact key k.val k.isLt

end TiltedCore
