import conjectures.stanley_lmn_scd.Flow

/-!
# Isoperimetry when there is no ceiling
-/

namespace StanleyLmn

open Finset

variable {q : ℕ}

/-- move `u b` boxes from row `a` to row `b`, for all `b` -/
def sh (w : Fin q → ℕ) (a : Fin q) (u : Fin q → ℕ) : Fin q → ℕ :=
  fun b => if b = a then w a - ∑ c, u c else w b + u b

/-- move one box from row `a` to row `b` -/
def mv (w : Fin q → ℕ) (a b : Fin q) : Fin q → ℕ := sh w a (Pi.single b 1)

theorem mv_a (w : Fin q → ℕ) (a b : Fin q) : mv w a b a = w a - 1 := by
  simp [mv, sh]

theorem mv_ne (w : Fin q → ℕ) {a b c : Fin q} (h : c ≠ a) :
    mv w a b c = w c + if c = b then 1 else 0 := by
  simp [mv, sh, h, Pi.single_apply]

/-- elements that leave `S` by moving a box from row `a` to row `b` -/
def Ed (S : Finset (Fin q → ℕ)) (a b : Fin q) : Finset (Fin q → ℕ) :=
  S.filter fun w => b ≠ a ∧ 1 ≤ w a ∧ mv w a b ∉ S

theorem shift_loss (S : Finset (Fin q → ℕ)) (a : Fin q) (V : ℕ) : ∀ u : Fin q → ℕ, u a = 0 →
    ∑ b, u b = V →
    #(S.filter fun w => V ≤ w a ∧ sh w a u ∉ S) ≤ ∑ b, u b * #(Ed S a b) := by
  induction V with
  | zero =>
    intro u hu hV
    have h0 : ∀ b, u b = 0 := fun b => (sum_eq_zero_iff.1 hV) b (mem_univ _)
    rw [filter_false_of_mem]
    · simp
    · rintro w hw ⟨-, h⟩
      apply h
      have : sh w a u = w := by
        funext b; unfold sh
        split_ifs with hb
        · subst hb; simp [h0]
        · simp [h0]
      rw [this]; exact hw
  | succ V ih =>
    intro u hu hV
    obtain ⟨b, hb⟩ : ∃ b, 0 < u b := by
      by_contra hc; push Not at hc
      have : ∑ b, u b = 0 := sum_eq_zero fun b _ => Nat.le_zero.1 (hc b)
      omega
    have hba : b ≠ a := by rintro rfl; omega
    set u' := Function.update u b (u b - 1) with hu'
    have hu'b : u' b = u b - 1 := by simp [hu']
    have hu'n : ∀ c, c ≠ b → u' c = u c := fun c hc => by simp [hu', hc]
    have hs : ∀ g : Fin q → ℕ, ∑ c, u c * g c = ∑ c, u' c * g c + g b := by
      intro g
      have e1 : u b * g b + ∑ c ∈ univ.erase b, u c * g c = ∑ c, u c * g c :=
        add_sum_erase univ (fun c => u c * g c) (mem_univ b)
      have e2 : u' b * g b + ∑ c ∈ univ.erase b, u' c * g c = ∑ c, u' c * g c :=
        add_sum_erase univ (fun c => u' c * g c) (mem_univ b)
      have e3 : ∑ c ∈ univ.erase b, u' c * g c = ∑ c ∈ univ.erase b, u c * g c :=
        sum_congr rfl fun c hc => by rw [hu'n c (ne_of_mem_erase hc)]
      have e4 : u b * g b = u' b * g b + g b := by
        rw [hu'b]
        obtain ⟨t, ht⟩ : ∃ t, u b = t + 1 := ⟨u b - 1, by omega⟩
        rw [ht]; simp; ring
      omega
    have hV' : ∑ c, u' c = V := by
      have := hs (fun _ => 1)
      simp only [mul_one] at this
      omega
    have ih' := ih u' (by rw [hu'n a hba.symm]; exact hu) hV'
    have key : ∀ w : Fin q → ℕ, V + 1 ≤ w a → sh w a u = mv (sh w a u') a b := by
      intro w hw
      funext c
      by_cases hc : c = a
      · subst hc
        rw [mv_a]
        simp only [sh, ite_true, hV, hV']
        omega
      · rw [mv_ne _ hc]
        simp only [sh, hc, ite_false]
        by_cases hcb : c = b
        · subst hcb; rw [hu'b, ite_eq_left rfl]; omega
        · rw [hu'n c hcb, ite_eq_right hcb]; rfl
    have hsub : (S.filter fun w => V + 1 ≤ w a ∧ sh w a u ∉ S)
        ⊆ (S.filter fun w => V ≤ w a ∧ sh w a u' ∉ S)
          ∪ (S.filter fun w => V + 1 ≤ w a ∧ sh w a u' ∈ Ed S a b) := by
      intro w hw
      rw [mem_filter] at hw
      obtain ⟨h1, h2, h3⟩ := hw
      rw [mem_union, mem_filter, mem_filter]
      by_cases h4 : sh w a u' ∈ S
      · right
        refine ⟨h1, h2, ?_⟩
        rw [Ed, mem_filter]
        refine ⟨h4, hba, ?_, by rw [← key w h2]; exact h3⟩
        simp only [sh, ite_true, hV']; omega
      · left; exact ⟨h1, by omega, h4⟩
    have hinj : #(S.filter fun w => V + 1 ≤ w a ∧ sh w a u' ∈ Ed S a b) ≤ #(Ed S a b) := by
      refine card_le_card_of_injOn (fun w => sh w a u') (fun w hw => (mem_filter.1 hw).2.2) ?_
      intro w hw w' hw' e
      have g1 := (mem_filter.1 hw).2.1
      have g2 := (mem_filter.1 hw').2.1
      funext c
      have := congrFun e c
      simp only [sh, hV'] at this
      split_ifs at this with hc
      · subst hc; omega
      · omega
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ ∑ c, u' c * #(Ed S a c) + #(Ed S a b) := add_le_add ih' hinj
      _ = _ := (hs fun c => #(Ed S a c)).symm

/-- isoperimetry for sets of tuples of the same sum -/
theorem iso_cube {S : Finset (Fin q → ℕ)} {k R : ℕ} (hS : ∀ w ∈ S, ∑ a, w a = k)
    (hR : 2 * #S ≤ R ^ (q - 1)) (hk : q * (q * R) ≤ k) (hq : 0 < q) :
    #S ≤ 2 * R * ∑ a, ∑ b, #(Ed S a b) := by
  classical
  -- one row
  have h1 : ∀ a : Fin q, #(S.filter fun w => q * R ≤ w a) ≤ 2 * R * ∑ b, #(Ed S a b) := by
    intro a
    set U : Finset (Fin q → ℕ) := Fintype.piFinset fun b => if b = a then {0} else range R with hU
    have hUc : #U = R ^ (q - 1) := by
      rw [hU, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ a), ite_eq_left rfl,
        card_singleton, one_mul, prod_congr rfl (g := fun _ => R)]
      · rw [prod_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      · intro b hb; rw [ite_eq_right (ne_of_mem_erase hb), card_range]
    have hUm : ∀ u ∈ U, u a = 0 ∧ ∀ b, b ≠ a → u b < R := by
      intro u hu
      rw [hU, Fintype.mem_piFinset] at hu
      refine ⟨by simpa using hu a, fun b hb => ?_⟩
      have := hu b
      rwa [ite_eq_right hb, mem_range] at this
    set Sa := S.filter fun w => q * R ≤ w a with hSa
    have hUle : ∀ u ∈ U, ∑ b, u b ≤ q * R := by
      intro u hu
      have : ∑ b : Fin q, u b ≤ ∑ _b : Fin q, R := sum_le_sum fun b _ => by
        by_cases hb : b = a
        · rw [hb, (hUm u hu).1]; exact Nat.zero_le _
        · exact ((hUm u hu).2 b hb).le
      simpa using this
    have h2 : ∀ u ∈ U, #(Sa.filter fun w => sh w a u ∉ S) ≤ R * ∑ b, #(Ed S a b) := by
      intro u hu
      have h3 := shift_loss S a _ u (hUm u hu).1 rfl
      refine le_trans (card_le_card fun w hw => ?_) (h3.trans ?_)
      · rw [mem_filter, hSa, mem_filter] at hw
        rw [mem_filter]
        exact ⟨hw.1.1, (hUle u hu).trans hw.1.2, hw.2⟩
      · rw [mul_sum]
        refine sum_le_sum fun b _ => Nat.mul_le_mul_right _ ?_
        by_cases hb : b = a
        · rw [hb, (hUm u hu).1]; exact Nat.zero_le _
        · exact ((hUm u hu).2 b hb).le
    have h4 : ∀ w ∈ Sa, #(U.filter fun u => sh w a u ∈ S) ≤ #S := by
      intro w _
      refine card_le_card_of_injOn (fun u => sh w a u) (fun u hu => (mem_filter.1 hu).2) ?_
      intro u hu u' hu' e
      have g1 := (hUm u (mem_filter.1 hu).1).1
      have g2 := (hUm u' (mem_filter.1 hu').1).1
      funext b
      by_cases hb : b = a
      · rw [hb, g1, g2]
      · have := congrFun e b
        simp only [sh, hb, ite_false] at this
        omega
    have h5 : ∀ w ∈ Sa, #U ≤ 2 * #(U.filter fun u => sh w a u ∉ S) := by
      intro w hw
      have := h4 w hw
      have h6 := card_filter_add_card_filter_not (s := U) (fun u => sh w a u ∈ S)
      omega
    have h6 : ∑ u ∈ U, #(Sa.filter fun w => sh w a u ∉ S)
        = ∑ w ∈ Sa, #(U.filter fun u => sh w a u ∉ S) := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    have h7 := sum_le_sum h2
    rw [h6, sum_const, smul_eq_mul] at h7
    have h8 := sum_le_sum h5
    rw [sum_const, smul_eq_mul, ← mul_sum] at h8
    rcases Nat.eq_zero_or_pos #U with h0 | h0
    · have : #S = 0 := by omega
      have : #Sa ≤ #S := card_filter_le _ _
      omega
    · have h9 : #Sa * #U ≤ (2 * R * ∑ b, #(Ed S a b)) * #U := by
        calc _ ≤ _ := h8
          _ ≤ 2 * (#U * (R * ∑ b, #(Ed S a b))) := Nat.mul_le_mul_left _ h7
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right h9 h0
  -- every element has a long row
  have h2 : S ⊆ univ.biUnion fun a => S.filter fun w => q * R ≤ w a := by
    intro w hw
    rw [mem_biUnion]
    by_contra hc
    push Not at hc
    have h3 : ∀ a, w a < q * R := by
      intro a
      have := hc a (mem_univ _)
      rw [mem_filter, not_and, not_le] at this
      exact this hw
    have h4 : ∑ a, w a < ∑ _a : Fin q, q * R :=
      sum_lt_sum_of_nonempty ⟨⟨0, hq⟩, mem_univ _⟩ fun a _ => h3 a
    rw [hS w hw] at h4
    simp at h4
    omega
  calc #S ≤ _ := card_le_card h2
    _ ≤ ∑ a, #(S.filter fun w => q * R ≤ w a) := card_biUnion_le
    _ ≤ ∑ a, 2 * R * ∑ b, #(Ed S a b) := sum_le_sum fun a _ => h1 a
    _ = _ := by rw [mul_sum]

theorem mv_ad {w : Fin q → ℕ} {a b : Fin q} (h : 1 ≤ w a) (hab : b ≠ a) :
    mv w a b = dn (ad w b) a := by
  funext c
  by_cases hc : c = a
  · subst hc; rw [mv_a, dn_self, ad_ne _ hab.symm]
  · rw [mv_ne _ hc, dn_ne _ hc]
    by_cases hcb : c = b
    · subst hcb; rw [ad_self, ite_eq_left rfl]
    · rw [ad_ne _ hcb, ite_eq_right hcb, add_zero]

/-- Isoperimetry for increasing tuples without ceiling. -/
theorem iso {v k R : ℕ} (hkv : k < v) {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    (hR : 2 * (q.factorial * #A) ≤ R ^ (q - 1)) (hk : q * (q * R) ≤ k) (hq : 0 < q) :
    #A ≤ 2 * R * (q * (q * (q.factorial * Per v k A))) := by
  classical
  set S := orb v q k A with hS
  have hAS : A ⊆ S := by
    intro y hy
    have hy' := mem_srt.1 (hA hy)
    rw [hS, orb, mem_filter, mem_cube, so_eq hy'.2.2]
    exact ⟨⟨hy'.1, hy'.2.1⟩, hy⟩
  have hSc : ∀ w ∈ S, ∑ a, w a = k := by
    intro w hw
    have := (mem_cube.1 (mem_filter.1 hw).1).2
    exact_mod_cast this
  have hSA : #S ≤ q.factorial * #A := by
    rw [burnside hA, ← add_sum_erase univ _ (mem_univ (1 : Equiv.Perm (Fin q))), fixS_one]
    exact Nat.le_add_right _ _
  have h1 := iso_cube hSc (le_trans (by omega) hR) hk hq
  -- bad upper neighbours
  set B := (upS v q k A).filter fun x => ∃ a, rem x a ∧ dn x a ∉ A with hB
  have hBP : #B ≤ Per v k A := by
    unfold Per
    rw [card_eq_sum_ones, hB, sum_filter]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩
    · exact Nat.zero_le _
  have hBs : B ⊆ srt v q (k + 1) := (filter_subset _ _).trans (filter_subset _ _)
  have hOB : #(orb v q (k + 1) B) ≤ q.factorial * #B := by
    rw [burnside hBs, ← add_sum_erase univ _ (mem_univ (1 : Equiv.Perm (Fin q))), fixS_one]
    exact Nat.le_add_right _ _
  have h2 : ∀ a b, #(Ed S a b) ≤ q.factorial * Per v k A := by
    intro a b
    refine le_trans ?_ (hOB.trans (Nat.mul_le_mul_left _ hBP))
    refine card_le_card_of_injOn (fun w => ad w b) ?_ ?_
    · intro w hw
      rw [mem_coe, Ed, mem_filter] at hw
      obtain ⟨hw, hba, hwa, hmv⟩ := hw
      have hwS := hw
      rw [hS, orb, mem_filter, mem_cube] at hw
      obtain ⟨⟨hw1, hw2⟩, hwA⟩ := hw
      have hsum := hSc w hwS
      have hle : ∀ u : Fin q → ℕ, ∑ c, u c ≤ v → ∀ c, u c ≤ v := fun u hu c =>
        (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans hu
      have hx : ad w b ∈ cube v q (k + 1) := by
        rw [mem_cube, sum_ad, hsum]
        exact ⟨hle _ (by rw [sum_ad, hsum]; exact hkv), by push_cast; rfl⟩
      have h0 : 0 < ad w b a := by rw [ad_ne _ hba.symm]; exact hwa
      rw [mv_ad hwa hba] at hmv
      set z := dn (ad w b) a with hz
      have hzx : ad z a = ad w b := ad_dn h0
      have hzs : ∑ c, z c = k := by
        have := sum_ad z a
        rw [hzx, sum_ad, hsum] at this
        omega
      have hzA : so z ∉ A := by
        intro h
        apply hmv
        rw [hS, orb, mem_filter, mem_cube]
        exact ⟨⟨hle _ (by omega), by rw [hzs]⟩, h⟩
      rw [mem_coe, orb, mem_filter]
      refine ⟨hx, ?_⟩
      have hxs := mem_srt.1 (so_mem_srt hx)
      have hle1 : so w ≤ so (ad w b) := so_mono (le_ad w b)
      have hle2 : so z ≤ so (ad w b) := so_mono (by rw [← hzx]; exact le_ad z a)
      rw [hB, mem_filter]
      refine ⟨mem_filter.2 ⟨so_mem_srt hx, so w, hwA, hle1⟩, ?_⟩
      obtain ⟨c, hc⟩ := exists_ad hle2 (by rw [sum_so, sum_so, sum_ad, hsum, hzs])
      refine ⟨c, ?_, ?_⟩
      · rw [hc]; exact rem_ad (so_monotone z) c
      · rw [hc, dn_ad]; exact hzA
    · intro w _ w' _ e
      have := congrArg (fun u => dn u b) e
      simpa only [dn_ad] using this
  have hAS' := card_le_card hAS
  calc #A ≤ #S := hAS'
    _ ≤ _ := h1
    _ ≤ 2 * R * ∑ a : Fin q, ∑ b : Fin q, q.factorial * Per v k A :=
        Nat.mul_le_mul_left _ (sum_le_sum fun a _ => sum_le_sum fun b _ => h2 a b)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end StanleyLmn
