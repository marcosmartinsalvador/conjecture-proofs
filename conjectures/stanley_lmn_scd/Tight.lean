import conjectures.stanley_lmn_scd.Flow

/-!
# Without ceiling, only `{(b,...,b)}` has as many upper neighbours as elements
-/

namespace StanleyLmn

open Finset

variable {q : ℕ}

theorem two_le_per {v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} {x x' : Fin q → ℕ} {a a' : Fin q}
    (hx : x ∈ upS v q k A) (hx' : x' ∈ upS v q k A) (h : rem x a ∧ dn x a ∉ A)
    (h' : rem x' a' ∧ dn x' a' ∉ A) (hne : x ≠ x' ∨ a ≠ a') : 2 ≤ Per v k A := by
  classical
  unfold Per
  rw [← card_sigma]
  change 1 < _
  rw [one_lt_card]
  refine ⟨⟨x, a⟩, mem_sigma.2 ⟨hx, mem_filter.2 ⟨mem_univ _, h⟩⟩,
    ⟨x', a'⟩, mem_sigma.2 ⟨hx', mem_filter.2 ⟨mem_univ _, h'⟩⟩, ?_⟩
  intro e
  have e1 : x = x' := congrArg Sigma.fst e
  subst e1
  have e2 : a = a' := by simpa using e
  rcases hne with h | h
  · exact h rfl
  · exact h e2

theorem one_le_per {v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} {x : Fin q → ℕ} {a : Fin q}
    (hx : x ∈ upS v q k A) (h : rem x a ∧ dn x a ∉ A) : 1 ≤ Per v k A := by
  unfold Per
  exact le_trans (card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    (single_le_sum (f := fun x => #(univ.filter fun a => rem x a ∧ dn x a ∉ A))
      (fun _ _ => Nat.zero_le _) hx)

theorem tight {s v : ℕ} {k : ℤ} (hkv : k < v) {A : Finset (Fin (s + 3) → ℕ)}
    (hA : A ⊆ srt v (s + 3) k) (hs : #(upS v (s + 3) k A) ≤ #A) :
    ∀ y ∈ A, ∃ b : ℕ, y = fun _ => b := by
  classical
  have hfl := flow_bound' (r := s + 1) hkv hA
  have hc := cw_pos (s + 1)
  have hs' : (#(upS v (s + 3) k A) : ℝ) ≤ #A := by exact_mod_cast hs
  -- the consequences
  have hPer0 : (0 : ℝ) ≤ Per v k A := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ #((upS v (s + 3) k A).filter
      fun x => sc (r := s + 1) x = tp (r := s + 1) x) := Nat.cast_nonneg _
  have h0 : (if ∃ b : ℕ, (fun _ : Fin (s + 3) => b) ∈ A then cw (s + 1) else 0) ≤ cw (s + 1) := by
    split_ifs <;> linarith
  have h1 : ∀ x ∈ upS v (s + 3) k A, sc (r := s + 1) x ≠ tp (r := s + 1) x := by
    intro x hx he
    have h2 : 1 ≤ #((upS v (s + 3) k A).filter fun x => sc (r := s + 1) x = tp (r := s + 1) x) :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, he⟩⟩
    have h3 : (1 : ℝ) ≤ #((upS v (s + 3) k A).filter
        fun x => sc (r := s + 1) x = tp (r := s + 1) x) := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 := mul_nonneg hc.le hPer0
    linarith
  have h2 : Per v k A ≤ 1 := by
    have h3 : cw (s + 1) * Per v k A ≤ cw (s + 1) * 1 := by
      have h4 := mul_nonneg hc.le hT0
      linarith
    exact_mod_cast le_of_mul_le_mul_left h3 hc
  have h3 : (¬ ∃ b : ℕ, (fun _ : Fin (s + 3) => b) ∈ A) → Per v k A = 0 := by
    intro h
    rw [ite_eq_right h] at hfl
    have h4 := mul_nonneg hc.le hT0
    have h5 : cw (s + 1) * Per v k A ≤ cw (s + 1) * 0 := by linarith
    have h6 : (Per v k A : ℝ) ≤ 0 := le_of_mul_le_mul_left h5 hc
    exact_mod_cast le_antisymm h6 hPer0
  -- facts about members
  have hvk : ∀ y ∈ A, ∀ a, y a < v := by
    intro y hy a
    have hy' := (mem_srt.1 (hA hy)).2.1
    have : y a ≤ ∑ a, y a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  set T : Fin (s + 3) := Fin.last _ with hT
  set S : Fin (s + 3) := (Fin.last (s + 1)).castSucc with hS
  have hST : S < T := Fin.castSucc_lt_last _
  have hlow : ∀ a : Fin (s + 3), a ≠ T → a ≤ S := by
    intro a ha
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last c)
  have hlowT : ∀ a : Fin (s + 3), a ≤ T := Fin.le_last
  have h1' : ∀ x ∈ upS v (s + 3) k A, x S ≠ x T := h1
  -- members that are not constant have gap at least two
  have hgap : ∀ y ∈ A, (¬ ∃ b : ℕ, y = fun _ => b) → y S + 2 ≤ y T := by
    intro y hy hnc
    have hym := (mem_srt.1 (hA hy)).2.2
    by_contra hc'
    have h4 := hym hST.le
    rcases h4.eq_or_lt with h5 | h5
    · -- a lower row can be raised
      obtain ⟨a, ha1, ha2⟩ : ∃ a, a < S ∧ can y a := by
        by_contra hno
        push Not at hno
        apply hnc
        refine ⟨y T, ?_⟩
        have key : ∀ j : ℕ, ∀ a : Fin (s + 3), (s + 2) - a.1 = j → y a = y T := by
          intro j
          induction j using Nat.strong_induction_on with
          | _ j ih =>
            intro a ha
            by_cases h6 : a < S
            · have h7 := hno a h6
              unfold can at h7
              push Not at h7
              obtain ⟨b, hb1, hb2⟩ := h7
              have h8 := ih ((s + 2) - b.1) (by
                have := Fin.lt_def.1 hb1; have := b.2; omega) b rfl
              exact le_antisymm (hym (hlowT a)) (h8 ▸ hb2)
            · rcases eq_or_ne a T with h7 | h7
              · rw [h7]
              · rw [le_antisymm (hlow a h7) (not_lt.1 h6)]; exact h5
        funext a; exact key _ a rfl
      have hx := ad_mem_upS hA hy ha2 (hvk y hy a)
      apply h1' _ hx
      rw [ad_ne _ ha1.ne', ad_ne _ (ha1.trans hST).ne']; exact h5
    · have hca : can y S := by
        intro b hb
        have : b = T := by
          by_contra hbT; exact absurd (hlow b hbT) (not_le.2 hb)
        rw [this]; exact h5
      have hx := ad_mem_upS hA hy hca (hvk y hy S)
      apply h1' _ hx
      rw [ad_self, ad_ne _ hST.ne']; omega
  -- take a member with the smallest gap
  by_contra hex
  push Not at hex
  obtain ⟨y1, hy1, hy1c⟩ := hex
  have hne : (A.filter fun y => ¬ ∃ b : ℕ, y = fun _ => b).Nonempty :=
    ⟨y1, mem_filter.2 ⟨hy1, by push Not; exact hy1c⟩⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image _ (fun y => y T - y S) hne
  rw [mem_filter] at hy
  obtain ⟨hy, hync⟩ := hy
  have hym := (mem_srt.1 (hA hy)).2.2
  have hg := hgap y hy hync
  -- tuples with a smaller gap that are not constant are outside `A`
  have hout : ∀ z : Fin (s + 3) → ℕ, z T - z S < y T - y S → (¬ ∃ b : ℕ, z = fun _ => b) → z ∉ A := by
    intro z hz hnc hzA
    have := hmin z (mem_filter.2 ⟨hzA, hnc⟩)
    omega
  have hcaS : can y S := by
    intro b hb
    have : b = T := by
      by_contra hbT; exact absurd (hlow b hbT) (not_le.2 hb)
    rw [this]; omega
  set x1 := ad y S with hx1
  have hx1m : x1 ∈ upS v (s + 3) k A := ad_mem_upS hA hy hcaS (hvk y hy S)
  have x1S : x1 S = y S + 1 := ad_self _ _
  have x1n : ∀ a, a ≠ S → x1 a = y a := fun a ha => ad_ne _ ha
  set Z : Fin (s + 3) := (Fin.last s).castSucc.castSucc with hZ
  have hZS : Z < S := Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last _)
  have hlowZ : ∀ a : Fin (s + 3), a < S → a ≤ Z := by
    intro a ha
    rw [Fin.lt_def] at ha; rw [Fin.le_def]
    simp only [hS, hZ, Fin.val_castSucc, Fin.val_last] at ha ⊢
    omega
  have hp1 : rem x1 T ∧ dn x1 T ∉ A := by
    refine ⟨⟨by rw [x1n T hST.ne']; omega, fun b hb => ?_⟩, ?_⟩
    · rw [x1n T hST.ne']
      rcases eq_or_ne b S with h4 | h4
      · rw [h4, x1S]; omega
      · rw [x1n b h4]
        exact lt_of_le_of_lt (hym (hlow b hb.ne)) (by omega)
    · refine hout _ ?_ ?_
      · rw [dn_self, dn_ne _ hST.ne, x1S, x1n T hST.ne']; omega
      · rintro ⟨b, hb⟩
        have e1 := congrFun hb S
        have e2 := congrFun hb Z
        rw [dn_ne _ hST.ne, x1S] at e1
        rw [dn_ne _ (hZS.trans hST).ne, x1n Z hZS.ne] at e2
        have := hym hZS.le
        omega
  have hP1 := one_le_per hx1m hp1
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (fun _ : Fin (s + 3) => b) ∈ A := by
    by_contra h4; have := h3 h4; omega
  suffices h : 2 ≤ Per v k A by omega
  rcases (hym hZS.le).lt_or_eq with h4 | h4
  · -- raise the third row from the top
    have hcaZ : can y Z := by
      intro c hc'
      refine lt_of_lt_of_le h4 (hym ?_)
      by_contra h5; exact absurd (hlowZ c (not_le.1 h5)) (not_le.2 hc')
    have hx2m := ad_mem_upS hA hy hcaZ (hvk y hy Z)
    refine two_le_per hx1m hx2m hp1 (a' := T) ⟨⟨?_, fun c hc' => ?_⟩, ?_⟩ (Or.inl ?_)
    · rw [ad_ne _ (hZS.trans hST).ne']; omega
    · rw [ad_ne _ (hZS.trans hST).ne']
      rcases eq_or_ne c Z with h5 | h5
      · rw [h5, ad_self]; omega
      · rw [ad_ne _ h5]; exact lt_of_le_of_lt (hym (hlow c hc'.ne)) (by omega)
    · refine hout _ ?_ ?_
      · rw [dn_self, dn_ne _ hST.ne, ad_ne _ hZS.ne', ad_ne _ (hZS.trans hST).ne']; omega
      · rintro ⟨b', hb'⟩
        have e1 := congrFun hb' S
        have e2 := congrFun hb' T
        rw [dn_ne _ hST.ne, ad_ne _ hZS.ne'] at e1
        rw [dn_self, ad_ne _ (hZS.trans hST).ne'] at e2
        omega
    · intro e
      exact absurd (ad_injective y e) hZS.ne'
  · by_cases h5 : 0 < y Z
    · -- lower the lowest row of the cluster
      obtain ⟨j, hj1, hj2⟩ : ∃ j, y j = y Z ∧ ∀ c, c < j → y c < y Z := by
        obtain ⟨j, hj, hjm⟩ := exists_min_image (univ.filter fun j => y j = y Z) id
          ⟨Z, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        refine ⟨j, (mem_filter.1 hj).2, fun c hc' => ?_⟩
        by_contra h6
        have h7 : c ≤ Z := by
          by_contra h8
          have h9 := hjm Z (mem_filter.2 ⟨mem_univ _, rfl⟩)
          exact absurd (hc'.trans_le h9) (not_lt.2 (not_le.1 h8).le)
        have h8 : y c = y Z := le_antisymm (hym h7) (not_lt.1 h6)
        exact absurd (hjm c (mem_filter.2 ⟨mem_univ _, h8⟩)) (not_le.2 hc')
      have hjZ : j ≤ Z := by
        by_contra h6; have := hj2 Z (not_le.1 h6); omega
      have hjS : j < S := lt_of_le_of_lt hjZ hZS
      refine two_le_per hx1m hx1m hp1 (a' := j) ⟨⟨?_, fun c hc' => ?_⟩, ?_⟩
        (Or.inr (hjS.trans hST).ne')
      · rw [x1n j hjS.ne, hj1]; exact h5
      · rw [x1n j hjS.ne, x1n c (hc'.trans hjS).ne, hj1]; exact hj2 c hc'
      · refine hout _ ?_ ?_
        · rw [dn_ne _ hjS.ne', dn_ne _ (hjS.trans hST).ne', x1S, x1n T hST.ne']; omega
        · rintro ⟨b', hb'⟩
          have e1 := congrFun hb' S
          have e2 := congrFun hb' j
          rw [dn_ne _ hjS.ne', x1S] at e1
          rw [dn_self, x1n j hjS.ne, hj1] at e2
          omega
    · -- the lower rows are empty: look at the upper neighbour of the constant tuple
      have hbk := (mem_srt.1 (hA hb)).2.1
      have hyk := (mem_srt.1 (hA hy)).2.1
      have hb1 : 1 ≤ b := by
        by_contra h6
        have h7 : b = 0 := by omega
        rw [h7] at hbk
        have h8 : y T ≤ ∑ a, y a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ T)
        simp only [sum_const_zero] at hbk
        omega
      have hx3 := ad_mem_upS hA hb (a := T) (can_last (r := s + 1) _) (hvk _ hb T)
      have h0T : (0 : Fin (s + 3)) < Z ∨ (0 : Fin (s + 3)) = Z := (Fin.zero_le Z).lt_or_eq
      have h0S : (0 : Fin (s + 3)) < S := lt_of_le_of_lt (Fin.zero_le Z) hZS
      refine two_le_per hx1m hx3 hp1 (a' := 0) ⟨⟨?_, fun c hc' => ?_⟩, ?_⟩ (Or.inl ?_)
      · rw [ad_ne _ (h0S.trans hST).ne]; exact hb1
      · exact absurd hc' (not_lt.2 (Fin.zero_le c))
      · intro h6
        have h7 := hgap _ h6 (by
          rintro ⟨b', hb'⟩
          have e1 := congrFun hb' 0
          have e2 := congrFun hb' S
          rw [dn_self, ad_ne _ (h0S.trans hST).ne] at e1
          rw [dn_ne _ h0S.ne', ad_ne _ hST.ne] at e2
          omega)
        rw [dn_ne _ h0S.ne', ad_ne _ hST.ne, dn_ne _ (h0S.trans hST).ne', ad_self] at h7
        omega
      · intro e
        have e1 := congrFun e 0
        rw [x1n 0 h0S.ne, ad_ne _ (h0S.trans hST).ne] at e1
        have : y 0 ≤ y Z := hym (Fin.zero_le Z)
        omega

end StanleyLmn
