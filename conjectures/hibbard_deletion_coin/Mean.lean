import conjectures.hibbard_deletion_coin.Var

/-! The mean later place of a walker is a martingale. Its steps, and its variance. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A walker at the place `x`. -/
def wk (x : ℤ) : Unit → Walker := fun _ => ⟨x, x, true⟩

/-- The mean of a function of the place of a walker after `r` more updates. -/
noncomputable def Fx (f : ℤ → ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) : ℝ :=
  E o r (fun _ s => f (s ()).loc) A (wk x)

omit [Fintype ι] [DecidableEq ι] in
lemma E_place (f : ℤ → ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Unit → Walker) :
    E o r (fun _ s => f (s ()).loc) A s = Fx f o r A (s ()).loc := by
  unfold Fx E
  rw [Q_iter_eq_Q1 o r fun _ y => f y]
  rfl

omit [DecidableEq ι] in
lemma E_place' (f : ℤ → ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) (i : ι) :
    E o r (fun _ s => f (s i).loc) A s = Fx f o r A (s i).loc := by
  have h := E_comp o r (fun (_ : Fin n → Fin M) (s : Unit → Walker) => f (s ()).loc)
    (fun _ : Unit => i) A s
  rw [E_place] at h
  exact h

omit [DecidableEq ι] in
/-- One update. -/
lemma T_Fx (hn : 2 ≤ n) (f : ℤ → ℝ) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) (i : ι) :
    T o (fun A s => Fx f o.sw r A (s i).loc) A s = Fx f o (r + 1) A (s i).loc := by
  rw [← E_place' f o (r + 1) A s i, E_succ hn o r _ h]
  congr 1
  funext A s
  exact (E_place' f o.sw r A s i).symm

lemma Fx_zero (f : ℤ → ℝ) (o : Way) {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    (x : ℤ) : Fx f o 0 A x = f x := by
  unfold Fx; rw [E_zero]; exact cav_const hA _

lemma Fx_add (f g : ℤ → ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) :
    Fx (fun y => f y + g y) o r A x = Fx f o r A x + Fx g o r A x := E_add o r _ _ A _

lemma Fx_mul (a : ℝ) (f : ℤ → ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) :
    Fx (fun y => a * f y) o r A x = a * Fx f o r A x := E_mul o r _ _ A _

lemma Fx_const (a : ℝ) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    (x : ℤ) : Fx (fun _ => a) o r A x = a := E_const o r a hA _

lemma Fx_mono {f g : ℤ → ℝ} (h : ∀ y, f y ≤ g y) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M))
    (x : ℤ) : Fx f o r A x ≤ Fx g o r A x := E_mono o r (fun _ _ => h _) A _

/-- The mean later place, in units of the mean distance. -/
noncomputable def Nx (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) : ℝ :=
  Fx (fun y => (y : ℝ) / M) o r A x

lemma Nx_eq (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Unit → Walker) :
    E o r locF A s = Nx o r A (s ()).loc :=
  E_place (fun y => (y : ℝ) / M) o r A s

/-- The mean square of the later distance to `q`. -/
noncomputable def Sx (q : ℝ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) : ℝ :=
  Fx (fun y => ((y : ℝ) / M - q) ^ 2) o r A x

/-- The variance of the later place. -/
noncomputable def Vx (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (x : ℤ) : ℝ :=
  Sx (Nx o r A x) o r A x

lemma Sx_eq (q : ℝ) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    (x : ℤ) : Sx q o r A x = Vx o r A x + (Nx o r A x - q) ^ 2 := by
  have h : ∀ p, Sx p o r A x = Fx (fun y => ((y : ℝ) / M) ^ 2) o r A x +
      (-(2 * p) * Nx o r A x + p ^ 2) := by
    intro p
    unfold Sx Nx
    rw [← Fx_mul, ← Fx_const (p ^ 2) o r hA x, ← Fx_add, ← Fx_add]
    congr 1
    funext y; ring
  unfold Vx
  rw [h, h]; ring

lemma Vx_nonneg (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    (x : ℤ) : 0 ≤ Vx o r A x := by
  have := Fx_mono (n := n) (f := fun _ => (0 : ℝ))
    (g := fun y : ℤ => ((y : ℝ) / M - Nx o r A x) ^ 2) (fun _ => sq_nonneg _) o r A x
  rwa [Fx_const _ o r hA] at this

omit [DecidableEq ι] in
lemma T_Nx (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) (i : ι) :
    T o (fun A s => Nx o.sw r A (s i).loc) A s = Nx o (r + 1) A (s i).loc := T_Fx hn _ o r h i

omit [DecidableEq ι] in
/-- The mean square of a step of the martingale. -/
lemma T_step_sq (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) (i : ι) :
    T o (fun A' s' => (Nx o.sw r A' (s' i).loc - Nx o (r + 1) A (s i).loc) ^ 2) A s =
      Vx o (r + 1) A (s i).loc - T o (fun A' s' => Vx o.sw r A' (s' i).loc) A s := by
  set q := Nx o (r + 1) A (s i).loc with hq
  have h1 := T_Fx hn (fun y : ℤ => ((y : ℝ) / M - q) ^ 2) o r h i
  change T o (fun A s => Sx q o.sw r A (s i).loc) A s = Sx q o (r + 1) A (s i).loc at h1
  rw [Sx_eq q o (r + 1) h.ne, ← hq, sub_self] at h1
  have h2 : T o (fun A s => Sx q o.sw r A (s i).loc) A s =
      T o (fun A' s' => Vx o.sw r A' (s' i).loc + (Nx o.sw r A' (s' i).loc - q) ^ 2) A s := by
    refine le_antisymm (T_mono hn o h fun A' s' h' => ?_) (T_mono hn o h fun A' s' h' => ?_)
    · exact (Sx_eq q o.sw r h'.ne _).le
    · exact (Sx_eq q o.sw r h'.ne _).ge
  rw [h2, T_add] at h1
  linarith

/-! ### How near the mean is to the place, and how it changes -/

/-- The constant for `ι` walkers. -/
noncomputable def Kn (ι : Type*) [Fintype ι] : ℝ := 1000000 * (1 + Fintype.card ι)

omit [DecidableEq ι] in
lemma Kn_ge : 1000000 ≤ Kn ι := by
  unfold Kn
  have : (0 : ℝ) ≤ Fintype.card ι := by positivity
  nlinarith

omit [DecidableEq ι] in
lemma Nx_near (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (i : ι) :
    |Nx o r A (s i).loc - (s i).loc / M| ≤ Kn ι * (1 + DD A s) := by
  have h1 := drift hn hnM o r (h.comp fun _ : Unit => i)
  rw [Nx_eq] at h1
  refine h1.trans ?_
  have h2 : DD A (s ∘ fun _ : Unit => i) ≤ DD A s + Fintype.card ι := by
    unfold DD
    refine (D_le_add (slots n s) _ A).trans ?_
    have := card_slots_le (n := n) s
    have h3 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have h3 := DD_nonneg A s
  have h4 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  unfold Kn
  nlinarith

lemma Nx_fresh (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : ι → Walker} (h : Ok A s) (i : ι) {j : Fin n} (hj : j ∉ slots n s) :
    |Nx o r (update A j univ) (s i).loc - Nx o r A (s i).loc| ≤
      cj A j * (5 * Kn ι * (1 + DD A s)) := by
  have hK := Kn_ge (ι := ι)
  have hD := DD_nonneg A s
  have h1 := refresh (G := fun c => (itr Q o r fun _ (s : ι → Walker) => ((s i).loc : ℝ) / M) c s)
    (s := s) (x := (s i).loc / M) (K := Kn ι) (by linarith) (fun A' h' => by
      have h2 := Nx_near hn hnM o r h' i
      have h3 : cav A' (fun c => (itr Q o r fun _ (s : ι → Walker) => ((s i).loc : ℝ) / M) c s) =
          Nx o r A' (s i).loc := E_place' (fun y => (y : ℝ) / M) o r A' s i
      rw [h3]
      refine h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) h hj
  have h3 : ∀ A' : Fin n → Finset (Fin M), cav A' (fun c => (itr Q o r fun _ (s : ι → Walker) => ((s i).loc : ℝ) / M) c s) =
      Nx o r A' (s i).loc := fun A' => E_place' (fun y => (y : ℝ) / M) o r A' s i
  rw [h3, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (cj_nonneg A j))
  nlinarith

omit [NeZero n] in
lemma cj_mono {A A' : Fin n → Finset (Fin M)} {i : Fin n} (h : A' i ⊆ A i) : cj A i ≤ cj A' i := by
  have hM := M_pos' (M := M)
  unfold cj
  have : ((A' i).card : ℝ) ≤ (A i).card := by exact_mod_cast card_le_card h
  gcongr

omit [Fintype ι] [DecidableEq ι] in
/-- What was known before a hop is known after it. -/
lemma Leaf.D_ge {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ} (hl : Leaf p b A A' z)
    (S : Finset (Fin n)) : D S A ≤ D (insert (slot n (p + sg b * z)) S) A' + 1 := by
  have h1 : D S A ≤ D S A' := sum_le_sum fun i _ => cj_mono (hl.sub i)
  by_cases h : slot n (p + sg b * z) ∈ S
  · rw [insert_eq_of_mem h]; linarith
  · rw [D_insert _ h]
    linarith [cj_le_one A' (slot n (p + sg b * z))]

omit [DecidableEq ι] in
/-- The way of a walker in a hop. -/
lemma hop_way (hnM : n ≤ M) (hι : 2 * (Fintype.card ι + 1) ≤ n) {A A' : Fin n → Finset (Fin M)}
    {s : ι → Walker} {a : ι} {b : Bool} {z : ℕ} (hl : Leaf (s a).loc b A A' z) (out : ℤ → Bool)
    (i : ι) : |((mv out (slot n (s a).loc) (sg b * z) s i).loc : ℝ) / M - (s i).loc / M| ≤
      1 + 2 * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' := by
  have h1 := hop_len hnM hι hl
  have h0 := D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'
  by_cases h : slot n (s i).loc = slot n (s a).loc
  · rw [mv_loc_eq out _ h]
    push_cast
    rw [add_div, add_sub_cancel_left, mul_div_assoc, abs_mul, abs_sg, one_mul,
      abs_of_nonneg (by positivity)]
    exact h1
  · rw [mv_loc_ne out _ h, sub_self, abs_zero]; linarith

omit [DecidableEq ι] in
lemma Nx_hop (hn : 16 ≤ n) (hnM : n ≤ M) (hι : 2 * (Fintype.card ι + 1) ≤ n) (o o' : Way) (r r' : ℕ)
    {A A' : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {a : ι} {b : Bool} {z : ℕ}
    (hl : Leaf (s a).loc b A A' z) (out : ℤ → Bool) (i : ι) :
    |Nx o r (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s i).loc -
      Nx o' r' A (s i).loc| ≤
      4 * Kn ι * (1 + D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
  have hK := Kn_ge (ι := ι)
  have h0 := D_nonneg (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A'
  have h1 := Nx_near hn hnM o r (h.hop out hl) i
  have h2 := Nx_near hn hnM o' r' h i
  have h3 := hop_way hnM hι hl out i
  have h4 := DD_hop h out hl
  have h5 : DD A s ≤ _ := hl.D_ge (slots n s)
  set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' with hd
  have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ Kn ι)
  have h7 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Kn ι)
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- A quantity that is small when a slot gets a fresh key, and bounded after a hop, has a small mean
after one update. -/
lemma T_small (hn : 2 ≤ n) (out : Way) {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {u v θ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    (hf : ∀ j ∉ slots n s, B (update A j univ) s ≤ u * (cj A j + 1 / n))
    (hl : ∀ a b A' z, Leaf (s a).loc b A A' z →
      B (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s) ≤
        v * Real.exp (θ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')) :
    T out B A s ≤ (u * (1 + DD A s) + 2 * Fintype.card ι * v * Real.exp (θ * DD A s)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  refine (T_le (v := v * (2 * Real.exp (θ * DD A s))) out hf fun a => ?_).trans ?_
  · unfold hop2
    refine out.sum_le fun b => ?_
    refine (hopE_mono hn h.ne (h.occ a) fun A' z hl' => hl a b A' z hl').trans ?_
    rw [hopE_mul]
    exact mul_le_mul_of_nonneg_left (hopE_exp h0 h1 _ _ _ _) hv
  · refine div_le_div_of_nonneg_right ?_ hn0.le
    have h2 : ∑ j ∈ (slots n s)ᶜ, u * (cj A j + 1 / (n : ℝ)) ≤ u * (1 + DD A s) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hu
      have h3 : ∑ i ∈ (slots n s)ᶜ, cj A i = DD A s := rfl
      have h4 : (((slots n s)ᶜ).card : ℝ) ≤ n := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
      have h5 : (((slots n s)ᶜ).card : ℝ) * (1 / n) ≤ 1 := by
        rw [mul_one_div, div_le_one hn0]; exact h4
      linarith
    have h3 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
    have h4 : 0 ≤ v * (2 * Real.exp (θ * DD A s)) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    linarith

end Coin
