import conjectures.semidegree_short_cycles.Tournament
import Mathlib.Combinatorics.Hall.Basic

/-! The main lemma for every saturated extension, by induction on the number of non-adjacent pairs. -/

namespace KN

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An oriented relation that contains `G^j`. -/
def Ext (G : V → Finset V) (j : ℕ) (H : V → Finset V) : Prop :=
  (∀ v, pw G j v ⊆ H v) ∧ Oriented H

/-- Adding arcs at one vertex, keeping `H` oriented, never lowers the potential. -/
def Sat (G : V → Finset V) (j : ℕ) (H : V → Finset V) : Prop :=
  ∀ u T, H u ⊆ T → (∀ y ∈ T, u ∈ H y → y = u) → f G j (H u) ≤ f G j T

/-- The non-adjacent pairs. -/
def non (H : V → Finset V) : Finset (V × V) :=
  Finset.univ.filter fun p => p.2 ∉ H p.1 ∧ p.1 ∉ H p.2

/-- (a): in the interval between the two residuals the smaller one has the least potential. -/
theorem interval {G : V → Finset V} {j : ℕ} {A H H' : V → Finset V} (hS : Sat G j H)
    (hHH : ∀ v, H v ⊆ H' v) (hO : Oriented H') (x : V) :
    ∀ n : ℕ, ∀ T : Finset V, T.card = n → res A H x ⊆ T → T ⊆ res A H' x →
      f G j (res A H x) ≤ f G j T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn h1 h2
    by_cases h : ∀ y, x ∈ A y → T ⊆ H y
    · have : T = res A H x :=
        Finset.Subset.antisymm (fun w hw => mem_res.2 fun y hy => h y hy hw) h1
      rw [this]
    · push Not at h
      obtain ⟨y, hy, hTy⟩ := h
      have hlt : (T ∩ H y).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hTy fun w hw => ?_⟩
        exact (Finset.mem_inter.1 (h hw)).2
      have h3 := ih _ hlt (T ∩ H y) rfl (Finset.subset_inter h1 (res_sub hy))
        (Finset.inter_subset_left.trans h2)
      have h4 := f_submod G j T (H y)
      have h5 := hS y (T ∪ H y) Finset.subset_union_right (by
        intro w hw hyw
        have hw' : w ∈ H' y := by
          rcases Finset.mem_union.1 hw with hw | hw
          · exact res_sub hy (h2 hw)
          · exact hHH y hw
        exact (hO y w hw' (hHH w hyw)).symm)
      linarith

/-- Hall's theorem: every non-neighbour of `z` gets `j` partners, all different. -/
theorem partners {G : V → Finset V} {j : ℕ} {H : V → Finset V} (hS : Sat G j H)
    (hO : Oriented H) (z : V) (U : Finset V) (hU : ∀ u ∈ U, u ∉ H z ∧ z ∉ H u) :
    ∃ e : U × Fin j → Fin j × V, Function.Injective e ∧
      ∀ p, (e p).2 ∈ pw G ((e p).1 + 1) p.1 ∧ (e p).2 ∉ im (pw G ((e p).1 + 1)) (H z) := by
  classical
  let t : U × Fin j → Finset (Fin j × V) := fun p =>
    Finset.univ.filter fun q => q.2 ∈ pw G (q.1 + 1) p.1 ∧ q.2 ∉ im (pw G (q.1 + 1)) (H z)
  have hall : ∀ S : Finset (U × Fin j), S.card ≤ (S.biUnion t).card := by
    intro S
    let S0 : Finset V := S.image fun p => (p.1 : V)
    have hS0 : ∀ u ∈ S0, u ∈ U := by
      intro u hu
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hu
      exact p.1.2
    have h1 : S.card ≤ S0.card * j := by
      have : S.card ≤ (S0 ×ˢ (Finset.univ : Finset (Fin j))).card := by
        refine Finset.card_le_card_of_injOn (fun p => ((p.1 : V), p.2)) ?_ ?_
        · intro p hp
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
          exact Finset.mem_image.2 ⟨p, hp, rfl⟩
        · rintro ⟨p1, p2⟩ - ⟨q1, q2⟩ - h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext h.1) h.2
      simpa [Finset.card_product] using this
    let W : Finset (Σ _ : Fin j, V) :=
      Finset.univ.sigma fun i : Fin j => im (pw G (i + 1)) S0 \ im (pw G (i + 1)) (H z)
    have h2 : W.card ≤ (S.biUnion t).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
      · intro p hp
        have hp := (Finset.mem_sigma.1 hp).2
        obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
        obtain ⟨u, hu, hpu⟩ := mem_im.1 hp1
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2
          ⟨q, hq, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpu, hp2⟩⟩)
      · rintro ⟨a, b⟩ - ⟨c, d⟩ - h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    have h3 := hS z (H z ∪ S0) Finset.subset_union_left (by
      intro y hy hzy
      rcases Finset.mem_union.1 hy with h | h
      · exact hO _ _ hzy h
      · exact absurd hzy (hU y (hS0 y h)).2)
    have hdisj : Disjoint (H z) S0 := by
      rw [Finset.disjoint_left]
      exact fun y hy hy' => (hU y (hS0 y hy')).1 hy
    have h4 : (S0.card : ℤ) * j ≤ W.card := by
      have h5 : (W.card : ℤ) = ∑ i ∈ Finset.range j,
          (((im (pw G (i + 1)) S0 \ im (pw G (i + 1)) (H z)).card : ℤ)) := by
        rw [Finset.sum_range, Finset.card_sigma]
        push_cast
        rfl
      have h6 : f G j (H z ∪ S0) - f G j (H z) = ∑ i ∈ Finset.range j,
          (((im (pw G (i + 1)) S0 \ im (pw G (i + 1)) (H z)).card : ℤ) - S0.card) := by
        unfold f
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have a1 := Finset.card_union_of_disjoint hdisj
        have a2 := Finset.card_sdiff_add_card (im (pw G (i + 1)) S0) (im (pw G (i + 1)) (H z))
        rw [im_union, Finset.union_comm (im (pw G (i + 1)) (H z))]
        zify at a1 a2
        rw [a1]
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h6
      rw [h5]
      linarith
    zify at h1 h2 ⊢
    linarith
  obtain ⟨e, he, he'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  exact ⟨e, he, fun p => (Finset.mem_filter.1 (he' p)).2⟩

/-- Main lemma. -/
theorem main {G : V → Finset V} {j : ℕ} (hG : ∀ v, v ∈ G v) :
    ∀ n : ℕ, ∀ H : V → Finset V, (non H).card = n → Ext G j H → Sat G j H →
      ∑ t ∈ Finset.range j, Phi G j (res (pw G (t + 1)) H) ≤ j * Phi G j H := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn hE hS
    have hrefl : ∀ v, v ∈ H v := fun v => hE.1 v (self_mem_pw hG j v)
    by_cases hT : ∀ u v, v ∈ H u ∨ u ∈ H v
    · exact main_tour hG hE.1 hE.2 hT
    push Not at hT
    obtain ⟨z, u0, hu0, hu0'⟩ := hT
    let U : Finset V := Finset.univ.filter fun u => u ∉ H z ∧ z ∉ H u
    have memU : ∀ u, u ∈ U ↔ u ∉ H z ∧ z ∉ H u := fun u => by simp [U]
    let C : Finset (V → Finset V) := Finset.univ.filter fun K =>
      Ext G j K ∧ (∀ v, v ∉ U → K v = H v) ∧ (∀ u ∈ U, insert z (H u) ⊆ K u)
    have hC : C.Nonempty := by
      refine ⟨fun u => if u ∈ U then insert z (H u) else H u,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun v => ?_, ?_⟩, fun v hv => by simp [hv],
          fun u hu => by simp [hu]⟩⟩
      · refine (hE.1 v).trans ?_
        dsimp only
        split_ifs
        · exact Finset.subset_insert _ _
        · exact subset_rfl
      · intro a b hb ha
        have key : ∀ a b, b ∈ (if a ∈ U then insert z (H a) else H a) →
            b ∈ H a ∨ (a ∈ U ∧ b = z) := by
          intro a b h
          split_ifs at h with hU
          · rcases Finset.mem_insert.1 h with h | h
            · exact Or.inr ⟨hU, h⟩
            · exact Or.inl h
          · exact Or.inl h
        rcases key a b hb with h1 | ⟨h1, h1'⟩ <;> rcases key b a ha with h2 | ⟨h2, h2'⟩
        · exact hE.2 a b h1 h2
        · subst h2'
          exact absurd h1 ((memU b).1 h2).1
        · subst h1'
          exact absurd h2 ((memU a).1 h1).1
        · rw [h1', h2']
    obtain ⟨H', hH'C, hmin⟩ := Finset.exists_min_image C (Phi G j) hC
    obtain ⟨-, hE', hout, hin⟩ := Finset.mem_filter.1 hH'C
    have hHH : ∀ v, H v ⊆ H' v := by
      intro v
      by_cases hv : v ∈ U
      · exact (Finset.subset_insert _ _).trans (hin v hv)
      · rw [hout v hv]
    have hzU : ∀ u ∈ U, z ∈ H' u := fun u hu => hin u hu (Finset.mem_insert_self _ _)
    -- changing one row in `U`
    have hrow : ∀ u ∈ U, ∀ T, insert z (H u) ⊆ T → (∀ y ∈ T, u ∈ H' y → y = u) →
        f G j (H' u) ≤ f G j T := by
      intro u hu T hT1 hT2
      have hmem : Function.update H' u T ∈ C := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun v => ?_, ?_⟩, fun v hv => ?_,
          fun v hv => ?_⟩
        · by_cases h : v = u
          · subst h
            rw [Function.update_self]
            exact (hE.1 v).trans ((Finset.subset_insert _ _).trans hT1)
          · rw [Function.update_of_ne h]
            exact hE'.1 v
        · intro a b hb ha
          by_cases h1 : a = u
          · by_cases h2 : b = u
            · rw [h1, h2]
            · rw [h1] at ha hb ⊢
              rw [Function.update_self] at hb
              rw [Function.update_of_ne h2] at ha
              exact (hT2 b hb ha).symm
          · by_cases h2 : b = u
            · rw [h2] at ha hb ⊢
              rw [Function.update_self] at ha
              rw [Function.update_of_ne h1] at hb
              exact hT2 a ha hb
            · rw [Function.update_of_ne h1] at hb
              rw [Function.update_of_ne h2] at ha
              exact hE'.2 a b hb ha
        · have h : v ≠ u := fun h => hv (h ▸ hu)
          rw [Function.update_of_ne h]
          exact hout v hv
        · by_cases h : v = u
          · subst h
            rwa [Function.update_self]
          · rw [Function.update_of_ne h]
            exact hin v hv
      have h1 := hmin _ hmem
      unfold Phi at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ (fun v => f G j (Function.update H' u T v)) (Finset.mem_univ u)]
        at h1
      have h2 : ∑ v ∈ Finset.univ.erase u, f G j (Function.update H' u T v) =
          ∑ v ∈ Finset.univ.erase u, f G j (H' v) :=
        Finset.sum_congr rfl fun v hv => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
      rw [h2, Function.update_self] at h1
      linarith
    have hS' : Sat G j H' := by
      intro u T hT1 hT2
      by_cases hu : u ∈ U
      · exact hrow u hu T ((hin u hu).trans hT1) hT2
      · rw [hout u hu] at hT1 ⊢
        exact hS u T hT1 fun y hy h => hT2 y hy (hHH y h)
    have hlt : (non H').card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun p hp => ?_, fun h => ?_⟩
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h1 (hHH _ h), fun h => h2 (hHH _ h)⟩
      · have h1 : (z, u0) ∈ non H := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu0, hu0'⟩
        exact (Finset.mem_filter.1 (h h1)).2.2 (hzU u0 ((memU u0).2 ⟨hu0, hu0'⟩))
    have hIH := ih _ hlt H' rfl hE' hS'
    -- the residuals
    let R : ℕ → V → Finset V := fun t => res (pw G (t + 1)) H
    let R' : ℕ → V → Finset V := fun t => res (pw G (t + 1)) H'
    have hRR : ∀ t x, R t x ⊆ R' t x := fun t x y hy =>
      mem_res.2 fun u hu => hHH u (mem_res.1 hy u hu)
    have hnonneg : ∀ t x, 0 ≤ f G j (R' t x) - f G j (R t x) := fun t x => by
      have := interval (A := pw G (t + 1)) hS hHH hE'.2 x _ _ rfl (hRR t x) subset_rfl
      simp only [R, R']
      linarith
    obtain ⟨e, he, hpart⟩ := partners hS hE.2 z U fun u hu => (memU u).1 hu
    have hgain : ∀ p : U × Fin j, f G j (H' p.1) - f G j (H p.1) ≤
        f G j (R' (e p).1 (e p).2) - f G j (R (e p).1 (e p).2) := by
      intro p
      obtain ⟨h1, h2⟩ := hpart p
      set s : ℕ := ((e p).1 : ℕ)
      set x : V := (e p).2
      have hz : z ∈ R' s x := by
        refine mem_res.2 fun y hy => ?_
        have hyz : y ∉ H z := fun h => h2 (mem_im.2 ⟨y, h, hy⟩)
        by_cases h : z ∈ H y
        · exact hHH y h
        · exact hzU y ((memU y).2 ⟨hyz, h⟩)
      have h3 := interval (A := pw G (s + 1)) hS hHH hE'.2 x _ (R' s x ∩ H p.1) rfl
        (Finset.subset_inter (hRR s x) (res_sub h1)) Finset.inter_subset_left
      have hsub : R' s x ∪ H p.1 ⊆ H' p.1 := Finset.union_subset (res_sub h1) (hHH _)
      have h4 := hrow p.1 p.1.2 (R' s x ∪ H p.1)
        (Finset.insert_subset (Finset.mem_union_left _ hz) Finset.subset_union_right)
        (fun y hy hy' => (hE'.2 _ _ (hsub hy) hy').symm)
      have h5 := f_submod G j (R' s x) (H p.1)
      simp only [R] at h3 ⊢
      linarith
    have hsum : (j : ℤ) * (Phi G j H' - Phi G j H) ≤
        ∑ t ∈ Finset.range j, (Phi G j (R' t) - Phi G j (R t)) := by
      have h1 : Phi G j H' - Phi G j H = ∑ u : U, (f G j (H' u) - f G j (H u)) := by
        unfold Phi
        rw [← Finset.sum_sub_distrib]
        have h := Finset.sum_coe_sort U (fun u => f G j (H' u) - f G j (H u))
        refine Eq.trans ?_ h.symm
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        rw [hout v hv, sub_self]
      have h2 : (j : ℤ) * (Phi G j H' - Phi G j H) =
          ∑ p : U × Fin j, (f G j (H' p.1) - f G j (H p.1)) := by
        rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : ∑ t ∈ Finset.range j, (Phi G j (R' t) - Phi G j (R t)) =
          ∑ q : Fin j × V, (f G j (R' q.1 q.2) - f G j (R q.1 q.2)) := by
        rw [Fintype.sum_prod_type, Finset.sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold Phi
        rw [Finset.sum_sub_distrib]
      rw [h2, h3]
      calc _ ≤ ∑ p : U × Fin j, (f G j (R' (e p).1 (e p).2) - f G j (R (e p).1 (e p).2)) :=
            Finset.sum_le_sum fun p _ => hgain p
        _ = ∑ q ∈ Finset.univ.image e, (f G j (R' q.1 q.2) - f G j (R q.1 q.2)) :=
            (Finset.sum_image (f := fun q : Fin j × V => f G j (R' q.1 q.2) - f G j (R q.1 q.2))
              fun a _ b _ h => he h).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun q _ _ => hnonneg _ _
    rw [Finset.sum_sub_distrib] at hsum
    simp only [R, R'] at hsum
    linarith

end KN
