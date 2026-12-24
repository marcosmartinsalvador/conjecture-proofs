import conjectures.semidegree_short_cycles.Main
import conjectures.semidegree_short_cycles.Reduction

/-! The theorem for reflexive relations. -/

namespace KN

/-- No relation satisfies the strict inequality for all sets. -/
theorem no_sets {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : V → Finset V} {j : ℕ}
    (hj : 1 ≤ j) (hG : ∀ v, v ∈ G v) (hO : Oriented (pw G j)) (hin : ∀ v, ∃ u, u ≠ v ∧ v ∈ G u)
    (hsets : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      ((im (pw G (j + 1)) X).card : ℤ) - (im G X).card <
        j * (((im G X).card : ℤ) - X.card)) : False := by
  classical
  have hdec : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → f G j (im G X) < f G j X := by
    intro X h1 h2
    have := hsets X h1 h2
    rw [f_step]
    linarith
  let C : Finset (V → Finset V) := Finset.univ.filter fun K => Ext G j K
  have hC : C.Nonempty :=
    ⟨pw G j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => subset_rfl, hO⟩⟩
  obtain ⟨H, hHC, hmin⟩ := Finset.exists_min_image C (Phi G j) hC
  have hE : Ext G j H := (Finset.mem_filter.1 hHC).2
  have hmin' : ∀ K, Ext G j K → Phi G j H ≤ Phi G j K := fun K hK =>
    hmin K (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩)
  have hS : Sat G j H := by
    intro u T hT1 hT2
    have h1 := hmin' (Function.update H u T) ⟨fun v => by
        by_cases h : v = u
        · subst h
          rw [Function.update_self]
          exact (hE.1 v).trans hT1
        · rw [Function.update_of_ne h]
          exact hE.1 v, by
        intro a b hb ha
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
            exact hE.2 a b hb ha⟩
    unfold Phi at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ (fun v => f G j (Function.update H u T v)) (Finset.mem_univ u)] at h1
    have h2 : ∑ v ∈ Finset.univ.erase u, f G j (Function.update H u T v) =
        ∑ v ∈ Finset.univ.erase u, f G j (H v) :=
      Finset.sum_congr rfl fun v hv => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [h2, Function.update_self] at h1
    linarith
  have hM := main hG _ H rfl hE hS
  -- the new extension `R^t G^t`
  have hnew : ∀ t ∈ Finset.range j,
      Phi G j H < Phi G j (res (pw G (t + 1)) H) := by
    intro t ht
    have ht : t + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_range.1 ht)
    set R := res (pw G (t + 1)) H with hR
    have hsubt : ∀ v, pw G (t + 1) v ⊆ H v := fun v => (pw_mono hG ht v).trans (hE.1 v)
    have hK : Ext G j (fun v => im (pw G (t + 1)) (R v)) := by
      constructor
      · intro v y hy
        have hj' : j = (j - (t + 1)) + (t + 1) := by omega
        rw [hj', mem_pw_add] at hy
        obtain ⟨x, hx, hy⟩ := hy
        refine mem_im.2 ⟨x, mem_res.2 fun u hu => hE.1 u ?_, hy⟩
        rw [hj', add_comm, mem_pw_add]
        exact ⟨v, hu, hx⟩
      · intro x y hy hx
        obtain ⟨a, ha, hay⟩ := mem_im.1 hy
        obtain ⟨b, hb, hbx⟩ := mem_im.1 hx
        have hab : a = b := hE.2 a b (mem_res.1 hb a hay) (mem_res.1 ha b hbx)
        subst hab
        have h1 : a = y := hE.2 a y (hsubt _ hay) (res_sub (self_mem_pw hG _ _) hb)
        have h2 : a = x := hE.2 a x (hsubt _ hbx) (res_sub (self_mem_pw hG _ _) ha)
        exact h2.symm.trans h1
    refine (hmin' _ hK).trans_lt ?_
    have hrow : ∀ v, ∀ i ≤ t, f G j (im (pw G (i + 1)) (R v)) < f G j (R v) := by
      intro v
      obtain ⟨u, huv, hu⟩ := hin v
      have hne : ∀ i ≤ t, (im (pw G i) (R v)).Nonempty ∧ im (pw G i) (R v) ≠ Finset.univ := by
        intro i hi
        refine ⟨⟨v, subset_im_pw hG _ _ (self_mem_res hsubt v)⟩, fun h => huv ?_⟩
        have h1 : u ∈ im (pw G (t + 1)) (R v) := by
          have : u ∈ im (pw G i) (R v) := h ▸ Finset.mem_univ u
          obtain ⟨x, hx, hxu⟩ := mem_im.1 this
          exact mem_im.2 ⟨x, hx, pw_mono hG (by omega) x hxu⟩
        have h2 : v ∈ im (pw G (t + 1)) (R u) := by
          refine hK.1 u (pw_mono hG (by omega : 1 ≤ j) u ?_)
          rwa [pw_one]
        exact hK.2 u v h2 h1
      intro i
      induction i with
      | zero =>
        intro _
        have h := hdec (R v) (by simpa [im_pw_zero] using (hne 0 (Nat.zero_le _)).1)
          (by simpa [im_pw_zero] using (hne 0 (Nat.zero_le _)).2)
        rwa [← im_im_pw, im_pw_zero]
      | succ i ih =>
        intro hi
        have h := hdec _ (hne (i + 1) hi).1 (hne (i + 1) hi).2
        rw [← im_im_pw]
        exact h.trans (ih (by omega))
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hrow v t le_rfl
  have h1 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega : j ≠ 0)) hnew
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  linarith

/-- Restriction to a closed set. -/
theorem pw_subtype {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V} {S : Finset V}
    (hS : im G S ⊆ S) (s : ℕ) (v : S) :
    pw (fun w : S => (G w).subtype (· ∈ S)) s v = (pw G s v).subtype (· ∈ S) ∧
      pw G s v ⊆ S := by
  induction s with
  | zero =>
    refine ⟨?_, by simp [pw]⟩
    ext y
    simp only [pw, Finset.mem_singleton, Finset.mem_subtype]
    exact Subtype.ext_iff
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, fun y hy => ?_⟩
    · ext y
      simp only [pw, mem_im, h1, Finset.mem_subtype]
      constructor
      · rintro ⟨x, hx, hy⟩
        exact ⟨x, hx, hy⟩
      · rintro ⟨x, hx, hy⟩
        exact ⟨⟨x, h2 hx⟩, hx, hy⟩
    · obtain ⟨x, hx, hy⟩ := mem_im.1 hy
      exact hS (mem_im.2 ⟨x, h2 hx, hy⟩)

/-- The k-th neighbourhood theorem for reflexive relations, `k = j + 1`. -/
theorem not_fails {j : ℕ} (hj : 1 ≤ j) : ∀ n m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    [Nonempty V] (G : V → Finset V), Fintype.card V = n → arcs G = m → (∀ v, v ∈ G v) →
    Oriented (pw G j) → ¬ Fails G j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro V _ _ _ G hn hm hG hO hF
      -- strong connectivity
      have hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (im G S \ S).Nonempty := by
        intro S hS1 hS2
        by_contra h
        have hcl : im G S ⊆ S := by
          rw [Finset.not_nonempty_iff_eq_empty] at h
          exact Finset.sdiff_eq_empty_iff_subset.1 h
        have : Nonempty S := hS1.to_subtype
        have hlt : Fintype.card S < n := by
          rw [← hn, Fintype.card_coe, ← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS2)
        refine ihn _ hlt _ S (fun w : S => (G w).subtype (· ∈ S)) rfl rfl
          (fun v => Finset.mem_subtype.2 (hG v)) ?_ ?_
        · intro u v h1 h2
          rw [(pw_subtype hcl j _).1, Finset.mem_subtype] at h1 h2
          exact Subtype.ext (hO _ _ h1 h2)
        · intro v
          have hc : ∀ T : Finset V, T ⊆ S → (T.subtype (· ∈ S)).card = T.card := by
            intro T hT
            rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hT hx]
          have h1 : G v ⊆ S := by
            have := (pw_subtype hcl 1 v).2
            rwa [pw_one] at this
          have h2 := hF v
          rw [(pw_subtype hcl (j + 1) v).1, hc _ (pw_subtype hcl (j + 1) v).2]
          dsimp only
          rw [hc _ h1]
          exact h2
      have hmin : ∀ G' : V → Finset V, (∀ v, v ∈ G' v) → (∀ v, G' v ⊆ G v) →
          arcs G' < arcs G → ¬ Fails G' j := by
        intro G' h1 h2 h3
        refine ihm _ (hm ▸ h3) V G' hn rfl h1 fun u v h h' => hO u v ?_ ?_
        · exact pw_le h2 j u h
        · exact pw_le h2 j v h'
      have hcard : ∀ v : V, Finset.univ.erase v ≠ ∅ := by
        intro v h
        have h1 : ∀ T : Finset V, v ∈ T → T = {v} := by
          intro T hT
          ext x
          have hx : x = v := by
            by_contra hne
            have : x ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
            rw [h] at this
            simp at this
          simp [hx, hT]
        have h2 := hF v
        rw [h1 _ (hG v), h1 _ (self_mem_pw hG (j + 1) v)] at h2
        simp at h2
      refine no_sets hj hG hO (fun v => ?_) fun X h1 h2 => sets hG hF hmin (hconn X h1 h2)
      obtain ⟨y, hy⟩ := hconn (Finset.univ.erase v) (Finset.nonempty_iff_ne_empty.2 (hcard v))
        (fun h => by
          have := h ▸ Finset.mem_univ v
          simp at this)
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨u, hu, huy⟩ := mem_im.1 hy1
      have : y = v := by
        by_contra hne
        exact hy2 (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      exact ⟨u, Finset.ne_of_mem_erase hu, this ▸ huy⟩

end KN
