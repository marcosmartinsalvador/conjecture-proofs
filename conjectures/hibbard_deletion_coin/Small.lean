import conjectures.hibbard_deletion_coin.Shift

/-! Functions of the state after one update that are small for a fresh key and bounded after a hop:
their mean is of order `1/n`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

/-- Small after one update from the state `A, s`. -/
structure Sm (θ C : ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) (out : ℤ → Bool)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) : Prop where
  fresh : ∀ j ∉ slots n s, |B (update A j univ) s| ≤
    C * Real.exp (θ * DD A s) * (cj A j + 1 / n)
  hop : ∀ a b A' z, Leaf (s a).loc b A A' z →
    |B (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s)| ≤
      C * Real.exp (θ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')

/-- Bounded after one update from the state `A, s`. -/
structure Bd (θ C : ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) (out : ℤ → Bool)
    (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ) : Prop where
  fresh : ∀ j ∉ slots n s, |B (update A j univ) s| ≤ C * Real.exp (θ * DD A s)
  hop : ∀ a b A' z, Leaf (s a).loc b A A' z →
    |B (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s)| ≤
      C * Real.exp (θ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')

variable {θ θ' C C' : ℝ} {A : Fin n → Finset (Fin M)} {s : ι → Walker} {out : ℤ → Bool}
  {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}

lemma cj_add_nonneg (A : Fin n → Finset (Fin M)) (j : Fin n) : 0 ≤ cj A j + 1 / (n : ℝ) := by
  have := cj_nonneg A j
  positivity

lemma cj_add_le (A : Fin n → Finset (Fin M)) (j : Fin n) : cj A j + 1 / (n : ℝ) ≤ 2 := by
  have h1 := cj_le_one A j
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
  linarith

lemma Sm.bd (hC : 0 ≤ C) (h : Sm θ C A s out B) : Bd θ (2 * C) A s out B where
  fresh j hj := by
    refine (h.fresh j hj).trans ?_
    have h1 := cj_add_le A j
    have h2 : 0 ≤ C * Real.exp (θ * DD A s) := by positivity
    nlinarith
  hop a b A' z hl := by
    refine (h.hop a b A' z hl).trans ?_
    have : 0 ≤ C * Real.exp (θ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
      positivity
    linarith

lemma Sm.mono (hC : 0 ≤ C) (hC' : C ≤ C') (hθ : θ ≤ θ') (h : Sm θ C A s out B) :
    Sm θ' C' A s out B where
  fresh j hj := by
    refine (h.fresh j hj).trans ?_
    have h1 := cj_add_nonneg A j
    have h2 := mul_le_mul_of_nonneg_right hθ (DD_nonneg A s)
    have hC0 : 0 ≤ C' := hC.trans hC'
    gcongr
  hop a b A' z hl := by
    refine (h.hop a b A' z hl).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hθ
      (D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')
    have hC0 : 0 ≤ C' := hC.trans hC'
    gcongr

lemma Bd.mono (hC : 0 ≤ C) (hC' : C ≤ C') (hθ : θ ≤ θ') (h : Bd θ C A s out B) :
    Bd θ' C' A s out B where
  fresh j hj := by
    refine (h.fresh j hj).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hθ (DD_nonneg A s)
    have hC0 : 0 ≤ C' := hC.trans hC'
    gcongr
  hop a b A' z hl := by
    refine (h.hop a b A' z hl).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hθ
      (D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')
    have hC0 : 0 ≤ C' := hC.trans hC'
    gcongr

lemma Sm.mul (hC : 0 ≤ C) (h : Sm θ C A s out B) (h' : Bd θ' C' A s out B') :
    Sm (θ + θ') (C * C') A s out fun A s => B A s * B' A s where
  fresh j hj := by
    rw [abs_mul]
    refine (mul_le_mul (h.fresh j hj) (h'.fresh j hj) (abs_nonneg _) ?_).trans (le_of_eq ?_)
    · have := cj_add_nonneg A j; positivity
    · rw [add_mul, Real.exp_add]; ring
  hop a b A' z hl := by
    rw [abs_mul]
    refine (mul_le_mul (h.hop a b A' z hl) (h'.hop a b A' z hl) (abs_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [add_mul, Real.exp_add]; ring

lemma Bd.mul (hC : 0 ≤ C) (h : Bd θ C A s out B) (h' : Bd θ' C' A s out B') :
    Bd (θ + θ') (C * C') A s out fun A s => B A s * B' A s where
  fresh j hj := by
    rw [abs_mul]
    refine (mul_le_mul (h.fresh j hj) (h'.fresh j hj) (abs_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    rw [add_mul, Real.exp_add]; ring
  hop a b A' z hl := by
    rw [abs_mul]
    refine (mul_le_mul (h.hop a b A' z hl) (h'.hop a b A' z hl) (abs_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [add_mul, Real.exp_add]; ring

lemma Sm.add (h : Sm θ C A s out B) (h' : Sm θ C' A s out B') :
    Sm θ (C + C') A s out fun A s => B A s + B' A s where
  fresh j hj := by
    refine (abs_add_le _ _).trans ((add_le_add (h.fresh j hj) (h'.fresh j hj)).trans (le_of_eq ?_))
    ring
  hop a b A' z hl := by
    refine (abs_add_le _ _).trans ((add_le_add (h.hop a b A' z hl) (h'.hop a b A' z hl)).trans
      (le_of_eq ?_))
    ring

lemma Bd.add (h : Bd θ C A s out B) (h' : Bd θ C' A s out B') :
    Bd θ (C + C') A s out fun A s => B A s + B' A s where
  fresh j hj := by
    refine (abs_add_le _ _).trans ((add_le_add (h.fresh j hj) (h'.fresh j hj)).trans (le_of_eq ?_))
    ring
  hop a b A' z hl := by
    refine (abs_add_le _ _).trans ((add_le_add (h.hop a b A' z hl) (h'.hop a b A' z hl)).trans
      (le_of_eq ?_))
    ring

lemma Sm.const_mul (r : ℝ) (h : Sm θ C A s out B) :
    Sm θ (|r| * C) A s out fun A s => r * B A s where
  fresh j hj := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.fresh j hj) (abs_nonneg _)).trans (le_of_eq (by ring))
  hop a b A' z hl := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.hop a b A' z hl) (abs_nonneg _)).trans (le_of_eq (by ring))

lemma Bd.const (hθ : 0 ≤ θ) {r : ℝ} (h : |r| ≤ C) : Bd θ C A s out fun _ _ => r where
  fresh j _ := by
    have h1 := Real.one_le_exp (mul_nonneg hθ (DD_nonneg A s))
    have h2 := abs_nonneg r
    nlinarith
  hop a b A' z _ := by
    have h1 := Real.one_le_exp (mul_nonneg hθ
      (D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'))
    have h2 := abs_nonneg r
    nlinarith

/-- A function that is smaller at every state that can come next. -/
lemma Sm.of_le (hs : Ok A s) (h : Sm θ C A s out B)
    (hB : ∀ A' s', Ok A' s' → |B' A' s'| ≤ |B A' s'|) : Sm θ C A s out B' where
  fresh j hj := (hB _ _ (hs.fresh fun hh => hj (mem_slots.2 hh))).trans (h.fresh j hj)
  hop a b A' z hl := (hB _ _ (hs.hop out hl)).trans (h.hop a b A' z hl)

lemma Bd.of_le (hs : Ok A s) (h : Bd θ C A s out B)
    (hB : ∀ A' s', Ok A' s' → |B' A' s'| ≤ |B A' s'|) : Bd θ C A s out B' where
  fresh j hj := (hB _ _ (hs.fresh fun hh => hj (mem_slots.2 hh))).trans (h.fresh j hj)
  hop a b A' z hl := (hB _ _ (hs.hop out hl)).trans (h.hop a b A' z hl)

lemma Bd.exp (hθ : 0 ≤ θ) (hs : Ok A s) :
    Bd θ 1 A s out fun A s => Real.exp (θ * DD A s) where
  fresh j hj := by
    rw [abs_of_pos (Real.exp_pos _), one_mul, DD_fresh hj]
    have := mul_le_mul_of_nonneg_left (sub_le_self (DD A s) (cj_nonneg A j)) hθ
    gcongr
  hop a b A' z hl := by
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    have := mul_le_mul_of_nonneg_left (DD_hop hs out hl) hθ
    gcongr

/-- The constant of the mean. -/
noncomputable def Ks (θ : ℝ) (ι : Type*) [Fintype ι] : ℝ := 1 + 1 / θ + 2 * Fintype.card ι

lemma Ks_pos (h0 : 0 < θ) : 0 < Ks θ ι := by unfold Ks; positivity

lemma T_neg (o : Way) (B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ)
    (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    T o (fun A s => -B A s) A s = -T o B A s := by
  have := T_mul o (-1) B A s
  simp only [neg_one_mul] at this
  exact this

variable [DecidableEq ι]

lemma Sm.T_le (hn : 2 ≤ n) {o : Way} (hs : Ok A s) (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (hC : 0 ≤ C)
    (h : Sm θ C A s o B) : |T o B A s| ≤ C * Ks θ ι * Real.exp (2 * θ * DD A s) / n := by
  have hD := DD_nonneg A s
  have key : ∀ B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ, Sm θ C A s o B →
      T o B A s ≤ C * Ks θ ι * Real.exp (2 * θ * DD A s) / n := by
    intro B h
    refine (T_small (u := C * Real.exp (θ * DD A s)) hn o hs (by positivity) hC h0.le h1
      (fun j hj => (le_abs_self _).trans (h.fresh j hj))
      fun a b A' z hl => (le_abs_self _).trans (h.hop a b A' z hl)).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 := one_add_le_fx h0 hD
    have h3 : Real.exp (2 * θ * DD A s) = Real.exp (θ * DD A s) * Real.exp (θ * DD A s) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : 1 ≤ Real.exp (θ * DD A s) := Real.one_le_exp (by positivity)
    have h5 : (0 : ℝ) ≤ Fintype.card ι := by positivity
    rw [h3]
    unfold Ks
    set e := Real.exp (θ * DD A s)
    have h6 : C * e * (1 + DD A s) ≤ C * e * ((1 + 1 / θ) * e) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 : 2 * Fintype.card ι * C * e * 1 ≤ 2 * Fintype.card ι * C * e * e :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  rw [abs_le]
  constructor
  · have h2 := key (fun A s => -B A s)
      ⟨fun j hj => by rw [abs_neg]; exact h.fresh j hj,
        fun a b A' z hl => by rw [abs_neg]; exact h.hop a b A' z hl⟩
    rw [T_neg] at h2
    linarith
  · exact key B h

omit [DecidableEq ι] in
lemma pow_one_le (h0 : 0 < θ) {d : ℝ} (hd : 0 ≤ d) :
    1 + d ≤ (1 + 1 / θ) * Real.exp (θ * d) := one_add_le_fx h0 hd

omit [Fintype ι] [DecidableEq ι] in
/-- One update of the mean later place is small. -/
lemma dN_sm (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → 2 * (Fintype.card ι + 1) ≤ n →
      n ≤ M → ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → ∀ i,
      Sm θ C A s o (fun A' s' => Nx o.sw r A' (s' i).loc - Nx o (r + 1) A (s i).loc) := by
  classical
  have hK := Kn_ge (ι := ι)
  set K := Kn ι with hKdef
  have hθ : 0 < θ / 2 := by linarith
  set c := 5 * K * (1 + 1 / (θ / 2)) with hc
  have hc0 : 0 < c := by positivity
  have hks := Ks_pos (ι := ι) hθ
  refine ⟨c + c * Ks (θ / 2) ι + 4 * K * (1 + 1 / θ), by positivity, ?_⟩
  intro n M _ _ hn hι hnM o r A s h i
  have hD := DD_nonneg A s
  have hsm : Sm (θ / 2) c A s o
      (fun A' s' => Nx o.sw r A' (s' i).loc - Nx o.sw r A (s i).loc) := by
    constructor
    · intro j hj
      refine (Nx_fresh hn hnM o.sw r h i hj).trans ?_
      have h2 := one_add_le_fx hθ hD
      have h3 := cj_nonneg A j
      have h4 : (0 : ℝ) ≤ 1 / n := by positivity
      rw [hc]
      calc cj A j * (5 * K * (1 + DD A s))
          ≤ cj A j * (5 * K * ((1 + 1 / (θ / 2)) * Real.exp (θ / 2 * DD A s))) := by gcongr
        _ = 5 * K * (1 + 1 / (θ / 2)) * Real.exp (θ / 2 * DD A s) * (cj A j + 0) := by ring
        _ ≤ _ := by gcongr
    · intro a b A' z hl
      refine (Nx_hop hn hnM hι o.sw o.sw r r h hl o i).trans ?_
      have hd := D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'
      have h2 := one_add_le_fx hθ hd
      rw [hc]
      calc 4 * K * (1 + D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')
          ≤ 5 * K * (1 + D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
            gcongr; norm_num
        _ ≤ 5 * K * ((1 + 1 / (θ / 2)) * Real.exp (θ / 2 *
              D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')) := by gcongr
        _ = _ := by ring
  have hst : |Nx o.sw r A (s i).loc - Nx o (r + 1) A (s i).loc| ≤
      c * Ks (θ / 2) ι * Real.exp (θ * DD A s) / n := by
    have h2 := hsm.T_le (by omega) h hθ (by linarith) hc0.le
    have h3 : T o (fun A' s' => Nx o.sw r A' (s' i).loc - Nx o.sw r A (s i).loc) A s =
        Nx o (r + 1) A (s i).loc - Nx o.sw r A (s i).loc := by
      have h4 := T_add o (fun A' s' => Nx o.sw r A' (s' i).loc)
        (fun _ _ => -Nx o.sw r A (s i).loc) A s
      rw [T_const, T_Nx (by omega) o r h i] at h4
      simp only [← sub_eq_add_neg] at h4
      exact h4
    rw [h3, abs_sub_comm] at h2
    refine h2.trans (le_of_eq ?_)
    congr 3
    ring
  constructor
  · intro j hj
    have h2 := hsm.fresh j hj
    have h3 := cj_nonneg A j
    have h4 : (0 : ℝ) ≤ 1 / n := by positivity
    have h5 : Real.exp (θ / 2 * DD A s) ≤ Real.exp (θ * DD A s) := by
      have := mul_nonneg h0.le hD
      gcongr; linarith
    set e := Real.exp (θ * DD A s)
    have h6 := abs_add_le (Nx o.sw r (update A j univ) (s i).loc - Nx o.sw r A (s i).loc)
      (Nx o.sw r A (s i).loc - Nx o (r + 1) A (s i).loc)
    rw [sub_add_sub_cancel] at h6
    have h7 : c * Real.exp (θ / 2 * DD A s) * (cj A j + 1 / n) ≤ c * e * (cj A j + 1 / n) := by
      gcongr
    have h8 : c * Ks (θ / 2) ι * e / n ≤ c * Ks (θ / 2) ι * e * (cj A j + 1 / n) := by
      rw [div_eq_mul_one_div]
      gcongr
      linarith
    have h9 : 0 ≤ 4 * K * (1 + 1 / θ) * e * (cj A j + 1 / n) := by positivity
    linarith
  · intro a b A' z hl
    refine (Nx_hop hn hnM hι o.sw o r (r + 1) h hl o i).trans ?_
    have hd := D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'
    have h2 := one_add_le_fx h0 hd
    set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 4 * K)
    have h4 : 0 ≤ (c + c * Ks (θ / 2) ι) * Real.exp (θ * d) := by positivity
    linarith

end Coin
