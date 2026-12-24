import conjectures.hibbard_deletion_coin.Lyap

/-! Two walkers that are near each other meet soon: the sum over all ages of what they contribute is
of order `n`. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

/-- One walker, moved for `t` updates. -/
lemma T_iter_loc (hn : 2 ≤ n) (o : Way) (t : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) (i : ι) :
    (itr T o t fun _ s => ((s i).loc : ℝ) / M) A s = Nx o t A (s i).loc := by
  rw [T_iter_eq_E hn o t (fun s => ((s i).loc : ℝ) / M) A s h]
  exact E_place' (fun y => (y : ℝ) / M) o t A s i

/-- The mean later place is a martingale. -/
lemma T_iter_Nx (hn : 2 ≤ n) (t : ℕ) : ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : ι → Walker), Ok A s → ∀ i,
    (itr T o t fun A s => Nx (o.at t) r A (s i).loc) A s = Nx o (r + t) A (s i).loc := by
  induction t with
  | zero => intro o r A s _ i; rfl
  | succ t ih =>
    intro o r A s h i
    rw [itr_succ, ← add_assoc, ← T_Nx hn o (r + t) h i]
    exact le_antisymm (T_mono hn o h fun A s h => (ih o.sw r A s h i).le)
      (T_mono hn o h fun A s h => (ih o.sw r A s h i).ge)

omit [NeZero M] in
lemma tt_large {n : ℕ} [NeZero n] (μ : ℕ) : (μ : ℝ) ≤ tt n (μ ^ 2 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_neZero n).ne'
  unfold tt
  refine Real.le_sqrt_of_sq_le ?_
  push_cast
  rw [mul_div_assoc, div_self hn0]
  linarith

/-- Two of the walkers meet. -/
lemma meet_pair (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) (m : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Ok A s) (i k : Fin 3) (hle : (s i).loc ≤ (s k).loc) :
    (itr T o m fun _ s => if slot n (s i).loc = slot n (s k).loc then (0 : ℝ) else 1) A s ≤
      Cm * ((((s k).loc : ℝ) - (s i).loc) / M + 4 + DD A s) / tt n m := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hD := DD_nonneg A s
  have hC := Cp_pos
  have ht := tt_pos n m
  have hsq := tt_sq n m
  set g : Fin 2 → Fin 3 := ![i, k] with hg
  set χ : (Fin 2 → Walker) → ℝ := fun s =>
    if slot n (s 0).loc = slot n (s 1).loc then (0 : ℝ) else 1 with hχ
  have e1 : (itr T o m fun _ s => if slot n (s i).loc = slot n (s k).loc then (0 : ℝ) else 1) A s =
      (itr T o m um) A (s ∘ g) := by
    rw [T_iter_eq_E hn2 o m (fun s : Fin 3 → Walker =>
      if slot n (s i).loc = slot n (s k).loc then (0 : ℝ) else 1) A s h]
    have h3 := T_iter_eq_E (n := n) (M := M) hn2 o m χ A (s ∘ g) (h.comp g)
    exact (h3.trans (E_comp (n := n) (M := M) o m (fun _ s => χ s) g A s).symm).symm
  rw [e1]
  have hp : Pair A (s ∘ g) := ⟨h.comp g, hle⟩
  set G : ℝ := (((s k).loc : ℝ) - (s i).loc) / M with hG
  have hG0 : 0 ≤ G := by
    have : ((s i).loc : ℝ) ≤ (s k).loc := by exact_mod_cast hle
    exact div_nonneg (by linarith) (Nat.cast_nonneg M)
  rw [le_div_iff₀ ht]
  have h0 : 0 ≤ (itr T o m um) A (s ∘ g) := by
    have := T_iter_class hn2 (pair_closed (n := n) (M := M) o) m (B := fun _ _ => 0) (B' := um)
      (fun A s _ => um_nonneg A s) A (s ∘ g) hp
    rwa [T_iter_const] at this
  by_cases hm : m ≤ n
  · have h1 : (itr T o m um) A (s ∘ g) ≤ 1 := by
      have := T_iter_class hn2 (pair_closed (n := n) (M := M) o) m (B := um) (B' := fun _ _ => 1)
        (fun A s _ => um_le A s) A (s ∘ g) hp
      rwa [T_iter_const] at this
    have h2 : tt n m ≤ 2 := by
      have h3 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hnp]; exact_mod_cast hm
      nlinarith
    have h3 : Cm * 1 ≤ Cm * (G + 4 + DD A s) := by
      have := Cm_pos; gcongr; linarith
    have h4 : 2 ≤ Cm := by unfold Cm; linarith
    have h5 := mul_le_mul h1 h2 ht.le zero_le_one
    linarith
  · push Not at hm
    have h1 := meet hn hnM o (w := m) (by omega) hp
    have h3 := DD_comp_le A s g
    change _ ≤ Cp * (G + 1 + DD A (s ∘ g)) / √(m / n) at h1
    have h6 : (1 : ℝ) ≤ m / n := by rw [one_le_div hnp]; exact_mod_cast hm.le
    have h7 : tt n m ≤ 2 * √(m / n) := by
      have h8 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m / n)
      have h9 := Real.sqrt_nonneg ((m : ℝ) / n)
      nlinarith
    have h8 : 0 < √((m : ℝ) / n) := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ h8] at h1
    calc _ ≤ (itr T o m um) A (s ∘ g) * (2 * √(m / n)) := by gcongr
      _ ≤ 2 * (Cp * (G + 1 + DD A (s ∘ g))) := by linarith
      _ ≤ 2 * (Cp * (G + 4 + DD A s)) := by gcongr ?_ * (?_ * ?_); linarith
      _ ≤ _ := by
        unfold Cm
        have : 0 ≤ Cp * (G + 4 + DD A s) := by positivity
        have : 0 ≤ G + 4 + DD A s := by positivity
        linarith

/-- The mean later distance of the outer walkers. -/
noncomputable def ZN (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  Nx o r A (s 2).loc - Nx o r A (s 0).loc

lemma Nx_le (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : Ok A s) {i k : ι} (hle : (s i).loc ≤ (s k).loc) :
    Nx o r A (s i).loc ≤ Nx o r A (s k).loc := by
  have h1 := gap_nonneg hn o r (A := A) (s := s ∘ ![i, k]) ⟨h.comp _, hle⟩
  have h2 : E o r gapF A (s ∘ ![i, k]) = Nx o r A (s k).loc - Nx o r A (s i).loc := by
    have e : (gapF : (Fin n → Fin M) → (Fin 2 → Walker) → ℝ) = fun c s =>
        (fun _ (s : Fin 2 → Walker) => ((s 1).loc : ℝ) / M) c s +
          (fun c s => (-1) * (fun _ (s : Fin 2 → Walker) => ((s 0).loc : ℝ) / M) c s) c s := by
      funext c s; unfold gapF; ring
    rw [e, E_add, E_mul, E_place' (fun y => (y : ℝ) / M) o r A _ 1,
      E_place' (fun y => (y : ℝ) / M) o r A _ 0]
    change Nx o r A (s k).loc + -1 * Nx o r A (s i).loc = _
    ring
  linarith

lemma Tr.ZN_nonneg (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Tr A s) : 0 ≤ ZN o r A s := by
  have := Nx_le hn o r h.ok (h.l01.trans h.l12)
  unfold ZN; linarith

lemma ZN_near (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Ok A s) :
    |ZN o r A s - (zz M s - 1)| ≤ 2 * Kn (Fin 3) * (1 + DD A s) := by
  have h1 := Nx_near hn hnM o r h 0
  have h2 := Nx_near hn hnM o r h 2
  unfold ZN zz
  rw [sub_div]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma T_iter_ZN (hn : 2 ≤ n) (o : Way) (r t : ℕ) (K : ℝ) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Ok A s) :
    (itr T o t fun A s => ZN (o.at t) r A s + K) A s = ZN o (r + t) A s + K := by
  have h1 := T_iter_Nx hn t o r A s h 2
  have h2 := T_iter_Nx hn t o r A s h 0
  have h3 := congrFun (congrFun (T_iter_add o t (fun A s => Nx (o.at t) r A (s 2).loc)
    (fun A (s : Fin 3 → Walker) => (-1) * Nx (o.at t) r A (s 0).loc + K)) A) s
  have h4 := congrFun (congrFun (T_iter_add o t (fun A (s : Fin 3 → Walker) =>
    (-1) * Nx (o.at t) r A (s 0).loc) (fun _ _ => K)) A) s
  have h5 := congrFun (congrFun (T_iter_mul o t (-1)
    (fun A (s : Fin 3 → Walker) => Nx (o.at t) r A (s 0).loc)) A) s
  have h6 := T_iter_const (n := n) (M := M) (ι := Fin 3) o t K
  have e : (fun (A : Fin n → Finset (Fin M)) s => ZN (o.at t) r A s + K) = fun A (s : Fin 3 → Walker) =>
      Nx (o.at t) r A (s 2).loc + ((-1) * Nx (o.at t) r A (s 0).loc + K) := by
    funext A s; unfold ZN; ring
  rw [e, h3, h4, h5, h1, h2, h6]
  unfold ZN; ring

end

/-- The mean square of the way of the mean later place. -/
lemma Nx_way (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → 2 * (Fintype.card ι + 1) ≤ n →
      n ≤ M → ∀ (i : ι) (m : ℕ) (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : ι → Walker),
      Ok A s → Wf s →
      (itr T o m fun A' s' => (Nx (o.at m) r A' (s' i).loc - Nx o (r + m) A (s i).loc) ^ 2) A s ≤
        C * (m / n) * (Real.exp (4 * θ * DD A s) + Kr (Fintype.card ι)) := by
  classical
  obtain ⟨C, hC, H⟩ := dN_sm ι h0 (by linarith)
  have hKs := Ks_pos (θ := 2 * θ) (ι := ι) (by linarith)
  refine ⟨C * (2 * C) * Ks (2 * θ) ι, by positivity, ?_⟩
  intro n M _ _ hn hι hnM i m o r A s h hw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set c := C * (2 * C) * Ks (2 * θ) ι with hc
  set q := Nx o (r + m) A (s i).loc with hq
  have key : ∀ (m r : ℕ), (itr T o m fun A' s' => (Nx (o.at m) r A' (s' i).loc - q) ^ 2) A s ≤
      (Nx o (r + m) A (s i).loc - q) ^ 2 + m * (c / n * (Real.exp (4 * θ * DD A s) + Kr (Fintype.card ι))) := by
    intro m
    induction m with
    | zero => intro r; simp [itr_zero, Way.at_zero]
    | succ m ih =>
      intro r
      rw [itr_last]
      have h2 : ∀ (A' : Fin n → Finset (Fin M)) s', Ok A' s' → Wf s' →
          T (o.at m) (fun A'' s'' => (Nx (o.at (m + 1)) r A'' (s'' i).loc - q) ^ 2) A' s' ≤
          (Nx (o.at m) (r + 1) A' (s' i).loc - q) ^ 2 + c / n * Real.exp (4 * θ * DD A' s') := by
        intro A' s' h' _
        rw [Way.at_succ']
        set o' := o.at m
        set p := Nx o' (r + 1) A' (s' i).loc
        have h3 := H n M hn hι hnM o' r A' s' h' i
        have h4 := (h3.mul hC.le (h3.bd hC.le)).T_le (by omega) h' (by linarith) (by linarith)
          (by positivity)
        have h5 := (abs_le.1 h4).2
        have e : (fun (A'' : Fin n → Finset (Fin M)) (s'' : ι → Walker) => (Nx o'.sw r A'' (s'' i).loc - q) ^ 2) =
            fun A'' s'' => (fun A'' (s'' : ι → Walker) => (Nx o'.sw r A'' (s'' i).loc - p) *
              (Nx o'.sw r A'' (s'' i).loc - p)) A'' s'' +
              (fun A'' s'' => (2 * (p - q)) * (fun A'' (s'' : ι → Walker) => Nx o'.sw r A'' (s'' i).loc) A'' s'' +
                (fun _ _ => (p - q) ^ 2 - 2 * (p - q) * p) A'' s'') A'' s'' := by
          funext A'' s''; ring
        rw [e, T_add, T_add, T_mul, T_const, T_Nx (by omega) o' r h' i]
        have e2 : θ + θ = 2 * θ := by ring
        have e3 : 2 * (θ + θ) * DD A' s' = 4 * θ * DD A' s' := by ring
        rw [e3, e2] at h5
        change _ + (2 * (p - q) * p + _) ≤ _
        have e4 : c / n * Real.exp (4 * θ * DD A' s') =
          C * (2 * C) * Ks (2 * θ) ι * Real.exp (4 * θ * DD A' s') / n := by rw [hc]; ring
        rw [e4]
        linarith
      refine (T_iter_mono (by omega) o m h2 A s h hw).trans ?_
      rw [T_iter_add o m (fun A' (s' : ι → Walker) => (Nx (o.at m) (r + 1) A' (s' i).loc - q) ^ 2)
        (fun A' s' => c / n * Real.exp (4 * θ * DD A' s')), T_iter_mul]
      have h3 := ih (r + 1)
      have h4 := T_iter_exp (by omega : 2 ≤ n) o (θ := 4 * θ) (by linarith) (by linarith) m h hw
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c / n)
      have e : r + 1 + m = r + (m + 1) := by omega
      rw [e] at h3
      push_cast
      linarith
  have h2 := key m r
  rw [← hq, sub_self] at h2
  refine h2.trans (le_of_eq ?_)
  ring

end Coin
