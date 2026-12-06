import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs

/-!
# The point count: tops of vectors and ranks of projections

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtSupport".
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

theorem topSupp_mono {κ : Fin n → ℕ} {W W' : Submodule K (Fin n → K)} (h : W ≤ W') :
    topSupp κ W ⊆ topSupp κ W' := by
  rintro p ⟨c, hc, ht⟩
  exact ⟨c, h hc, ht⟩

theorem exists_isTop {κ : Fin n → ℕ} (hκ : Function.Injective κ) {c : Fin n → K} (hc : c ≠ 0) :
    ∃ p, IsTop κ c p := by
  classical
  have hne : (Finset.univ.filter (fun e => c e ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hc (funext fun e => by simpa using h (Finset.mem_univ e))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ κ hne
  refine ⟨p, (Finset.mem_filter.1 hp).2, fun e he => ?_⟩
  by_contra h'
  have := hmax e (Finset.mem_filter.2 ⟨Finset.mem_univ e, h'⟩)
  omega

theorem isTop_unique {κ : Fin n → ℕ} (hκ : Function.Injective κ) {c : Fin n → K} {p p' : Fin n}
    (h : IsTop κ c p) (h' : IsTop κ c p') : p = p' := by
  by_contra hne
  have hk : κ p ≠ κ p' := fun e => hne (hκ e)
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
  · exact h'.1 (h.2 _ hlt)
  · exact h.1 (h'.2 _ hlt)

/-- The projection onto the coordinates of `S`. -/
noncomputable def projOn (S : Finset (Fin n)) : (Fin n → K) →ₗ[K] ({x // x ∈ S} → K) :=
  LinearMap.funLeft K K (fun s : {x // x ∈ S} => s.1)

theorem rankOn_eq (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    rankOn S W = Module.finrank K (W.map (projOn (K := K) S)) := rfl

theorem ker_projOn (S : Finset (Fin n)) :
    LinearMap.ker (projOn (K := K) S) = vanishOn K (↑S : Set (Fin n)) := by
  ext c
  simp only [LinearMap.mem_ker, projOn]
  constructor
  · intro h e he
    have := congrFun h ⟨e, he⟩
    simpa [LinearMap.funLeft_apply] using this
  · intro h
    funext s
    simp [LinearMap.funLeft_apply, h s.1 s.2]

theorem rankOn_add_finrank' (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    rankOn S W + Module.finrank K ↥(W ⊓ vanishOn K (↑S : Set (Fin n))) = Module.finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker ((projOn (K := K) S).domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_projOn,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

theorem rankOn_le_card (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    rankOn S W ≤ S.card := by
  rw [rankOn_eq]
  calc _ ≤ Module.finrank K ({x // x ∈ S} → K) := Submodule.finrank_le _
    _ = S.card := by simp

theorem topSupp_inf_vanishOn_eq (κ : Fin n → ℕ) (hκ : Function.Injective κ) (S : Finset (Fin n))
    (hS : ∀ e ∈ S, ∀ e' : Fin n, κ e < κ e' → e' ∈ S) (W : Submodule K (Fin n → K)) :
    topSupp κ (W ⊓ vanishOn K (↑S : Set (Fin n))) = topSupp κ W \ (↑S : Set (Fin n)) := by
  ext q
  constructor
  · rintro ⟨c, hc, ht⟩
    refine ⟨⟨c, hc.1, ht⟩, fun hq => ht.1 (hc.2 q hq)⟩
  · rintro ⟨⟨c, hc, ht⟩, hq⟩
    refine ⟨c, ⟨hc, fun e he => ?_⟩, ht⟩
    have hne : e ≠ q := fun h => hq (h ▸ he)
    have hk : κ e ≠ κ q := fun h => hne (hκ h)
    rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
    · exact absurd (hS e he q hlt) hq
    · exact ht.2 e hlt

theorem ncard_topSupp (κ : Fin n → ℕ) (hκ : Function.Injective κ)
    (W : Submodule K (Fin n → K)) : (topSupp κ W).ncard = Module.finrank K W := by
  classical
  induction h : Module.finrank K W generalizing W with
  | zero =>
    rw [Submodule.finrank_eq_zero] at h
    subst h
    rw [Set.ncard_eq_zero]
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨c, hc, ht⟩
    rw [Submodule.mem_bot] at hc
    exact ht.1 (by simp [hc])
  | succ d ih =>
    have hW : W ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at h; omega
    obtain ⟨c0, hc0, hc0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨p, hp⟩ := exists_isTop hκ hc0ne
    have hr : rankOn {p} W = 1 := by
      apply le_antisymm
      · simpa using rankOn_le_card (K := K) {p} W
      · rw [Nat.one_le_iff_ne_zero, rankOn_eq, Ne, Submodule.finrank_eq_zero]
        intro hb
        have hm : projOn (K := K) {p} c0 ∈ W.map (projOn {p}) := Submodule.mem_map_of_mem hc0
        rw [hb, Submodule.mem_bot] at hm
        have := congrFun hm ⟨p, by simp⟩
        exact hp.1 (by simpa [projOn, LinearMap.funLeft_apply] using this)
    have hd : Module.finrank K ↥(W ⊓ vanishOn K (↑({p} : Finset (Fin n)) : Set (Fin n))) = d := by
      have := rankOn_add_finrank' {p} W; omega
    have hsupp : topSupp κ (W ⊓ vanishOn K (↑({p} : Finset (Fin n)) : Set (Fin n))) = topSupp κ W \ {p} := by
      ext q
      constructor
      · rintro ⟨c, hc, ht⟩
        refine ⟨⟨c, hc.1, ht⟩, fun hq => ?_⟩
        rw [Set.mem_singleton_iff] at hq
        subst hq
        exact ht.1 (hc.2 q (by simp))
      · rintro ⟨⟨c, hc, ht⟩, hq⟩
        rw [Set.mem_singleton_iff] at hq
        have hk : κ q ≠ κ p := fun h => hq (hκ h)
        rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
        · refine ⟨c, ⟨hc, fun e he => ?_⟩, ht⟩
          have : e = p := by simpa using he
          subst this
          exact ht.2 _ hlt
        · refine ⟨c - (c p / c0 p) • c0, ⟨W.sub_mem hc (W.smul_mem _ hc0), fun e he => ?_⟩, ?_, ?_⟩
          · have : e = p := by simpa using he
            subst this
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [div_mul_cancel₀ _ hp.1, sub_self]
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [hp.2 q hlt, mul_zero, sub_zero]
            exact ht.1
          · intro e he
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [ht.2 e he, hp.2 e (lt_trans hlt he), mul_zero, sub_zero]
    have hpm : p ∈ topSupp κ W := ⟨c0, hc0, hp⟩
    rw [← Set.ncard_sdiff_singleton_add_one hpm, ← hsupp, ih _ hd]

theorem rankOn_add_finrank (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    rankOn S W + Module.finrank K ↥(W ⊓ vanishOn K (↑S : Set (Fin n))) = Module.finrank K W :=
  rankOn_add_finrank' S W

theorem rankOn_upper (κ : Fin n → ℕ) (hκ : Function.Injective κ) (S : Finset (Fin n))
    (hS : ∀ e ∈ S, ∀ e' : Fin n, κ e < κ e' → e' ∈ S) (W : Submodule K (Fin n → K)) :
    rankOn S W = (topSupp κ W ∩ (↑S : Set (Fin n))).ncard := by
  have h1 := rankOn_add_finrank S W
  have h2 := ncard_topSupp κ hκ W
  have h3 := ncard_topSupp κ hκ (W ⊓ vanishOn K (↑S : Set (Fin n)))
  rw [topSupp_inf_vanishOn_eq κ hκ S hS W] at h3
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (topSupp κ W) (↑S : Set (Fin n))
  omega

theorem rankOn_mono (S : Finset (Fin n)) {W W' : Submodule K (Fin n → K)} (h : W ≤ W') :
    rankOn S W ≤ rankOn S W' := by
  rw [rankOn_eq, rankOn_eq]
  exact Submodule.finrank_mono (Submodule.map_mono h)

theorem vanishOn_inf_compl (S : Finset (Fin n)) :
    vanishOn K (↑S : Set (Fin n)) ⊓ vanishOn K (↑(Sᶜ) : Set (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  funext e
  by_cases he : e ∈ S
  · exact h1 e he
  · exact h2 e (by simpa using he)

theorem finrank_inf_vanishOn_le (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    Module.finrank K ↥(W ⊓ vanishOn K (↑S : Set (Fin n))) ≤ rankOn Sᶜ W := by
  have h := rankOn_add_finrank Sᶜ (W ⊓ vanishOn K (↑S : Set (Fin n)))
  rw [inf_assoc, vanishOn_inf_compl, inf_bot_eq, finrank_bot] at h
  have := rankOn_mono Sᶜ (inf_le_left : W ⊓ vanishOn K (↑S : Set (Fin n)) ≤ W)
  omega

theorem finrank_le_rankOn_add_compl (S : Finset (Fin n)) (W : Submodule K (Fin n → K)) :
    Module.finrank K W ≤ rankOn S W + rankOn Sᶜ W := by
  have h1 := rankOn_add_finrank S W
  have h2 := finrank_inf_vanishOn_le S W
  omega

theorem restrict_mem_of_split (S : Finset (Fin n)) (W : Submodule K (Fin n → K))
    (hsplit : rankOn S W + rankOn Sᶜ W = Module.finrank K W) {c : Fin n → K} (hc : c ∈ W) :
    (fun e => if e ∈ S then c e else 0) ∈ W := by
  classical
  have h1 := rankOn_add_finrank S W
  have h2 := rankOn_add_finrank Sᶜ (W ⊓ vanishOn K (↑S : Set (Fin n)))
  rw [inf_assoc, vanishOn_inf_compl, inf_bot_eq, finrank_bot] at h2
  have heq : (W ⊓ vanishOn K (↑S : Set (Fin n))).map (projOn (K := K) Sᶜ) = W.map (projOn Sᶜ) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono inf_le_left)
    rw [← rankOn_eq, ← rankOn_eq]
    omega
  have hm : projOn (K := K) Sᶜ c ∈ (W ⊓ vanishOn K (↑S : Set (Fin n))).map (projOn Sᶜ) := heq ▸ Submodule.mem_map_of_mem hc
  obtain ⟨d, hd, hdc⟩ := hm
  have hdW : d ∈ W := hd.1
  have hdS : ∀ e ∈ S, d e = 0 := fun e he => hd.2 e he
  have key : (fun e => if e ∈ S then c e else 0) = c - d := by
    funext e
    by_cases he : e ∈ S
    · simp [he, hdS e he]
    · have := congrFun hdc ⟨e, by simpa using he⟩
      simp only [projOn, LinearMap.funLeft_apply] at this
      simp [he, this]
  rw [key]
  exact W.sub_mem hc hdW

theorem topSupp_congr_of_split (κ κ' : Fin n → ℕ) (S : Finset (Fin n))
    (W : Submodule K (Fin n → K))
    (hsplit : rankOn S W + rankOn Sᶜ W = Module.finrank K W)
    (hin : ∀ e ∈ S, ∀ e' ∈ S, (κ e < κ e' ↔ κ' e < κ' e'))
    (hout : ∀ e ∉ S, ∀ e' ∉ S, (κ e < κ e' ↔ κ' e < κ' e')) :
    topSupp κ W = topSupp κ' W := by
  classical
  have sub : ∀ κ κ' : Fin n → ℕ,
      (∀ e ∈ S, ∀ e' ∈ S, (κ e < κ e' → κ' e < κ' e')) →
      (∀ e ∉ S, ∀ e' ∉ S, (κ e < κ e' → κ' e < κ' e')) →
      topSupp κ' W ⊆ topSupp κ W := by
    intro κ κ' hin hout p ⟨c, hc, ht⟩
    have hr := restrict_mem_of_split S W hsplit hc
    by_cases hp : p ∈ S
    · refine ⟨_, hr, ?_, fun e he => ?_⟩
      · simpa [hp] using ht.1
      · by_cases heS : e ∈ S
        · simp only [heS, ite_true]
          exact ht.2 e (hin p hp e heS he)
        · simp [heS]
    · refine ⟨c - fun e => if e ∈ S then c e else 0, W.sub_mem hc hr, ?_, fun e he => ?_⟩
      · simpa [hp] using ht.1
      · by_cases heS : e ∈ S
        · simp [heS]
        · simp only [Pi.sub_apply, heS, ite_false, sub_zero]
          exact ht.2 e (hout p hp e heS he)
  apply Set.Subset.antisymm
  · exact sub κ' κ (fun e he e' he' => (hin e he e' he').2)
      (fun e he e' he' => (hout e he e' he').2)
  · exact sub κ κ' (fun e he e' he' => (hin e he e' he').1)
      (fun e he e' he' => (hout e he e' he').1)

theorem topSupp_vanishOn_compl (κ : Fin n → ℕ) (A : Set (Fin n)) :
    topSupp κ (vanishOn K Aᶜ) = A := by
  classical
  ext p
  constructor
  · rintro ⟨c, hc, ht⟩
    by_contra hp
    exact ht.1 (hc p hp)
  · intro hp
    refine ⟨Pi.single p 1, fun e he => ?_, by simp, fun e he => ?_⟩
    · have : e ≠ p := fun h => he (h ▸ hp)
      simp [this]
    · have : e ≠ p := by rintro rfl; omega
      simp [this]

theorem finrank_vanishOn_compl (A : Finset (Fin n)) :
    Module.finrank K ↥(vanishOn K ((↑A : Set (Fin n))ᶜ)) = A.card := by
  rw [← ncard_topSupp (fun x : Fin n => x.val) Fin.val_injective, topSupp_vanishOn_compl,
    Set.ncard_coe_finset]

end TiltedCore
