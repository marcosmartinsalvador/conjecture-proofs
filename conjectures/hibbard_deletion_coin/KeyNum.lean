import conjectures.hibbard_deletion_coin.Fw

/-! The mean number of keys in a part of the circle, and sums of what is known. -/

namespace Coin

open Finset Function

/-- The number of keys between the first two places. -/
noncomputable def kn {n M : ℕ} (c : Fin n → Fin M) (y : Fin 3 → ℤ) : ℝ :=
  ∑ x, if y 0 < pos x (c x) ∧ pos x (c x) ≤ y 1 then 1 else 0

section
variable {n M : ℕ} [NeZero n] [NeZero M]

omit [NeZero n] [NeZero M] in
lemma kn_nonneg (c : Fin n → Fin M) (y : Fin 3 → ℤ) : 0 ≤ kn c y :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma kn_avg {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) :
    cav A (fun c => kn c fun i => (s i).loc) ≤ xd M s + 3 + DD A s := by
  have hM := M_pos' (M := M)
  set p := (s 0).loc with hp
  set q := (s 1).loc with hq
  have hpq : p ≤ q := h.l01
  unfold kn
  rw [cav_sum]
  set J : Fin n → Finset (Fin M) := fun x => univ.filter fun u => p < pos x u ∧ pos x u ≤ q with hJ
  have h1 : ∀ x : Fin n, cav A (fun c => if p < pos x (c x) ∧ pos x (c x) ≤ q then (1 : ℝ) else 0) ≤
      ((J x).card : ℝ) / M + if x ∈ slots n s then 1 else cj A x := by
    intro x
    rw [cav_one h.ok.ne x (fun u => if p < pos x u ∧ pos x u ≤ q then (1 : ℝ) else 0),
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hc : (0 : ℝ) < (A x).card := by exact_mod_cast (h.ok.ne x).card_pos
    set k : ℝ := (((A x).filter fun u => p < pos x u ∧ pos x u ≤ q).card : ℝ) with hk
    have k0 : 0 ≤ k := Nat.cast_nonneg _
    have k1 : k ≤ (A x).card := by rw [hk]; exact_mod_cast card_filter_le _ _
    have k2 : k ≤ (J x).card := by
      rw [hk]; exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    have k3 : k / (A x).card ≤ 1 := by rw [div_le_one hc]; exact k1
    split_ifs with hx
    · have : 0 ≤ ((J x).card : ℝ) / M := by positivity
      linarith
    · have hj := cj_nonneg A x
      have e : k / (A x).card = k / M + cj A x * (k / (A x).card) := by
        unfold cj; field_simp; ring
      rw [e]
      have : k / M ≤ (J x).card / M := by gcongr
      nlinarith
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_add_distrib, ← sum_div]
  have h2 : ∑ x, ((J x).card : ℝ) ≤ (q - p : ℝ) := by
    have h3 : (univ.sigma J).card ≤ (Ioc p q).card := by
      refine card_le_card_of_injOn (fun x => pos x.1 x.2) ?_ ?_
      · rintro ⟨x, u⟩ hx
        rw [mem_coe, mem_sigma, hJ, mem_filter] at hx
        rw [mem_coe, mem_Ioc]; exact hx.2.2
      · rintro ⟨x, u⟩ _ ⟨x', u'⟩ _ hxx
        dsimp only at hxx
        have e1 := congrArg (slot n) hxx
        rw [slot_pos, slot_pos] at e1
        subst e1
        have e2 := congrArg (lev n M) hxx
        rw [lev_pos, lev_pos] at e2
        rw [e2]
    rw [card_sigma, Int.card_Ioc] at h3
    have h4 : ((∑ x, (J x).card : ℕ) : ℤ) ≤ q - p := by omega
    have h5 : ((∑ x, (J x).card : ℕ) : ℝ) ≤ ((q - p : ℤ) : ℝ) := by exact_mod_cast h4
    push_cast at h5; exact h5
  have h3 : ∑ x, (if x ∈ slots n s then (1 : ℝ) else cj A x) ≤ 3 + DD A s := by
    rw [sum_ite, sum_const, nsmul_eq_mul, mul_one]
    have e1 : (univ.filter fun x => x ∈ slots n s) = slots n s := by ext; simp
    have e2 : (univ.filter fun x => x ∉ slots n s) = (slots n s)ᶜ := by ext; simp
    rw [e1, e2]
    have h4 : ((slots n s).card : ℝ) ≤ 3 := by
      have := card_slots_le (n := n) s
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have : ∑ x ∈ (slots n s)ᶜ, cj A x = DD A s := rfl
    linarith
  have h4 : (∑ x, ((J x).card : ℝ)) / M ≤ xd M s := by unfold xd; gcongr
  linarith

lemma St_congr (hn : 2 ≤ n) (out : ℤ → Bool) {G G' : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ}
    (h : ∀ A s, Tr A s → G A s = G' A s) : St out G = St out G' :=
  le_antisymm (St_mono hn out fun A s hs => (h A s hs).le)
    (St_mono hn out fun A s hs => (h A s hs).ge)

/-- In terms of what is known. -/
lemma Fw_St (hn : 2 ≤ n) (o : Way) (w : ℕ) (g : (Fin 3 → ℤ) → ℝ) :
    Fw (n := n) (M := M) o w (fun _ => g) =
      St (n := n) (M := M) o fun A s => (itr T o w fun _ s => g fun i => (s i).loc) A s := by
  unfold Fw
  rw [Bi_eq]
  refine St_congr hn o fun A s hs => ?_
  exact (T_iter_eq_E hn o w (fun s => g fun i => (s i).loc) A s hs.ok).symm

/-- The sum over the ages. -/
lemma sum_Fw_St (hn : 2 ≤ n) (o : Way) (W : ℕ) (h : (Fin 3 → ℤ) → ℝ) :
    ∑ w ∈ range W, Fw (n := n) (M := M) o w (fun _ y => alL n y * h y) =
      St (n := n) (M := M) o (SS o W fun _ _ s => h fun i => (s i).loc) := by
  rw [sum_congr rfl fun w _ => Fw_St hn o w _, ← St_sum]
  unfold SS
  simp only [al_eq]

/-- The keys between the first two places, in the mean. -/
lemma Fw_kn (hn : 2 ≤ n) (o : Way) (w : ℕ) :
    Fw (n := n) (M := M) o w (fun c y => alL n y * kn c y) ≤
      Fw (n := n) (M := M) o w (fun _ y => alL n y * xl M y) + 3 * Fw (n := n) (M := M) o w (fun _ y => alL n y * 1) +
        St (n := n) (M := M) o (fun A s => (itr T o w fun A s => al n s * DD A s) A s) := by
  rw [Fw_St hn, Fw_St hn, ← St_mul, ← St_add, ← St_add]
  unfold Fw
  rw [Bi_eq]
  refine St_mono hn o fun A s hs => ?_
  have h1 := T_iter_class hn (tr_closed (n := n) (M := M) o) w (B := fun A s => al n s * (xd M s + 3 + DD A s))
    (B' := fun A s => (fun A s => (fun A s => (fun _ s => al n s * xd M s) A s +
      (fun _ s => 3 * (fun _ s => al n s * 1) A s) A s) A s + (fun A s => al n s * DD A s) A s) A s)
    (fun A s _ => le_of_eq (by ring)) A s hs
  rw [T_iter_add, T_iter_add, T_iter_mul] at h1
  have h1' : (itr T o w fun A s => al n s * (xd M s + 3 + DD A s)) A s ≤
      (itr T o w fun _ s => al n s * xd M s) A s + 3 * (itr T o w fun _ s => al n s * 1) A s +
        (itr T o w fun A s => al n s * DD A s) A s := h1
  have e1 : (fun (_ : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) => al n s * xd M s) =
      fun _ s => alL n (fun i => (s i).loc) * xl M fun i => (s i).loc := by
    funext A s; rw [al_eq]; rfl
  have e2 : (fun (_ : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) => al n s * 1) =
      fun _ s => alL n (fun i => (s i).loc) * 1 := by
    funext A s; rw [al_eq]
  rw [e1, e2] at h1'
  refine le_trans ?_ h1'
  have h2 : ∀ k (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s → ∀ o : Way,
      E o k (fun c s => alL n (fun i => (s i).loc) * kn c fun i => (s i).loc) A s ≤
        (itr T o k fun A s => al n s * (xd M s + 3 + DD A s)) A s := by
    intro k
    induction k with
    | zero =>
      intro A s hs o
      change cav A (fun c => alL n (fun i => (s i).loc) * kn c fun i => (s i).loc) ≤
        al n s * (xd M s + 3 + DD A s)
      rw [cav_const_mul, ← al_eq]
      exact mul_le_mul_of_nonneg_left (kn_avg hs) (al_nonneg s)
    | succ k ih =>
      intro A s hs o
      rw [E_succ hn o k _ hs.ok, itr_succ]
      exact T_iter_class hn (tr_closed (n := n) (M := M) o) 1 (B := E o.sw k _)
        (fun A s hs => ih A s hs o.sw) A s hs
  exact h2 w A s hs o

end

/-- What is known adds up to little. -/
theorem SS_DD {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], N0 ≤ n →
    n ≤ M → ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ A s => DD A s) A s ≤ ε * SS o W (fun _ _ s => zz M s) A s + C * (n * In A s) := by
  obtain ⟨C1, hC1, H1⟩ := SS_zz_le (θ := 1 / 4) (by norm_num) le_rfl
  set η := ε / (2 * C1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C2, hC2, H2⟩ := SS_one (η := ε / (2 * (16 / η))) (by positivity)
  refine ⟨16 / η * C2 + η * C1, by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  have hn8 : 8 ≤ n := by have := N0_ge'; omega
  have h1 : SS o W (fun _ A s => DD A s) A s ≤ 16 / η * SS o W (fun _ _ _ => 1) A s +
      (η * SS o W (fun _ A s => zz M s * Real.exp (1 / 4 * DD A s)) A s + 0 * SS o W (fun _ _ _ => 1) A s) := by
    refine SS_le_comb (by omega) o W hs fun t _ A s hs _ => ?_
    have hz := hs.zz_ge
    set x := DD A s
    set u := Real.exp (1 / 8 * x) with hu
    have e1 : Real.exp (1 / 4 * x) = u ^ 2 := by
      rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 := Real.add_one_le_exp (1 / 8 * x)
    rw [← hu] at e2
    have hu0 : 0 < u := Real.exp_pos _
    have e3 : 8 * u ≤ 16 / η + η * u ^ 2 := by
      have : 16 / η + η * u ^ 2 - 8 * u = (η * u - 4) ^ 2 / η := by field_simp; ring
      have h5 : 0 ≤ (η * u - 4) ^ 2 / η := by positivity
      linarith
    rw [e1]
    have e4 : η * u ^ 2 ≤ η * (zz M s * u ^ 2) := by
      have : 0 ≤ η * u ^ 2 := by positivity
      nlinarith
    linarith
  have h2 := H1 n M hn8 hnM o W A s hs
  have h3 := H2 n M hn hnM o W A s hs
  rw [zero_mul, add_zero] at h1
  calc _ ≤ 16 / η * (ε / (2 * (16 / η)) * SS o W (fun _ _ s => zz M s) A s + C2 * (n * In A s)) +
        η * (C1 * (SS o W (fun _ _ s => zz M s) A s + n * In A s)) := h1.trans (by gcongr)
    _ = (16 / η * (ε / (2 * (16 / η))) + η * C1) * SS o W (fun _ _ s => zz M s) A s +
        (16 / η * C2 + η * C1) * (n * In A s) := by ring
    _ = _ := by
        congr 2
        rw [hη]; field_simp; ring

end Coin
