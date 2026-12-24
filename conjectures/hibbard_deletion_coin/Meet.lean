import conjectures.hibbard_deletion_coin.Twice
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two walkers meet: the chance that they have not met after `w` updates is at most their
distance divided by the square root of `w / n`, up to a constant factor. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- One if the two walkers have not met. -/
noncomputable def um (_ : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) : ℝ :=
  if slot n (s 0).loc = slot n (s 1).loc then 0 else 1

lemma um_nonneg (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) : 0 ≤ um A s := by
  unfold um; split_ifs <;> norm_num

lemma um_le (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) : um A s ≤ 1 := by
  unfold um; split_ifs <;> norm_num

lemma met_closed (out : ℤ → Bool) : Closed (n := n) (M := M) out
    (fun A (s : Fin 2 → Walker) => Ok A s ∧ slot n (s 0).loc = slot n (s 1).loc) := by
  refine ⟨fun h => h.1, fun h j hj => ⟨h.1.fresh fun hh => hj (mem_slots.2 hh), h.2⟩, ?_⟩
  rintro A s ⟨h1, h2⟩ a b A' z hl
  refine ⟨h1.hop out hl, ?_⟩
  have h4 : ∀ a', slot n (s a').loc = slot n (s a).loc := by
    intro a'; fin_cases a <;> fin_cases a' <;> simp [h2]
  rw [mv_loc_eq out _ (h4 0), mv_loc_eq out _ (h4 1)]
  rw [slot_eq_iff] at h2 ⊢
  have : (s 0).loc + sg b * z - ((s 1).loc + sg b * z) = (s 0).loc - (s 1).loc := by ring
  rwa [this]

lemma T_class (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {out : Way}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Closed out P)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hB : ∀ A s, P A s → B A s ≤ B' A s) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : P A s) : T out B A s ≤ T out B' A s :=
  T_iter_class hn hP 1 hB A s h

lemma T_iter_E (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (out : Way) (t r : ℕ)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) : ∀ (A : Fin n → Finset (Fin M)) s, Ok A s →
      (itr T out t (E (out.at t) r F)) A s = E out (t + r) F A s := by
  induction t generalizing out with
  | zero => intro A s _; simp [itr_zero, Way.at_zero]
  | succ t ih =>
    intro A s h
    rw [itr_succ, Nat.add_right_comm, E_succ hn out _ F h]
    exact le_antisymm (T_mono hn out h fun A s h => (ih out.sw A s h).le)
      (T_mono hn out h fun A s h => (ih out.sw A s h).ge)

lemma exp_quad {y : ℝ} (h : |y| ≤ 1) : 1 - y + y ^ 2 / 4 ≤ Real.exp (-y) := by
  have h1 := Real.exp_bound (x := -y) (by rwa [abs_neg]) (n := 3) (by norm_num)
  rw [abs_neg, abs_le] at h1
  have h2 := h1.1
  norm_num [sum_range_succ, Nat.factorial] at h2
  have h3 : |y| ^ 3 ≤ y ^ 2 := by
    rw [← sq_abs y]
    have := abs_nonneg y
    nlinarith [sq_nonneg |y|]
  nlinarith

/-- Jensen for a hop. -/
lemma hop_exp (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (h0 : A (slot n p) = {lev n M p})
    (f : (Fin n → Finset (Fin M)) → ℕ → ℝ) (k a : ℝ) :
    Real.exp (-(k * a)) * (1 - k * (hopE p b A f - a)) ≤
      hopE p b A fun A' z => Real.exp (-(k * f A' z)) := by
  have h1 := hopE_mono hn hA h0 (b := b)
    (F := fun A' z => Real.exp (-(k * a)) * (1 + k * a) + (-(Real.exp (-(k * a)) * k)) * f A' z)
    (G := fun A' z => Real.exp (-(k * f A' z))) fun A' z _ => by
      have := exp_tangent k a (f A' z); linarith
  rw [hopE_add, hopE_const, hopE_mul] at h1
  linarith

/-- The gain of one update, collected from the hops. -/
lemma gain1 (hn : 2 ≤ n) (o : Way) {r : ℕ} {k : ℝ} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Ok A s) (hs : Unmet n s) (δ : Fin 2 → Bool → ℝ)
    (hδ : ∀ a b, Real.exp (-(k * E o (r + 1) gapF A s)) *
        (1 - k * (aft o.sw r A s a b - E o (r + 1) gapF A s) + δ a b) ≤
      hopE (s a).loc b A fun A' z => Real.exp (-(k * E o.sw r gapF
        (update A' (slot n (s a).loc) univ) (mv o (slot n (s a).loc) (sg b * z) s)))) :
    Real.exp (-(k * E o (r + 1) gapF A s)) * (1 + (∑ a, ∑ b, o.wt b * δ a b) / n) ≤
      T o (fun A s => Real.exp (-(k * E o.sw r gapF A s))) A s := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set m := E o (r + 1) gapF A s with hm
  set f : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ := E o.sw r gapF with hf
  have hstep : m = (∑ j ∈ (slots n s)ᶜ, f (update A j univ) s +
      (hop2 o f A s 0 + hop2 o f A s 1)) / n := gap_step hn o r hp hs
  have hcard : (((slots n s)ᶜ).card : ℝ) = n - 2 := by
    rw [card_compl_slots, hs.card]; norm_num
  set e := Real.exp (-(k * m)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h2 : ∀ a, e * (1 - k * (hop2 o f A s a - m) + ∑ b, o.wt b * δ a b) ≤
      hop2 o (fun A s => Real.exp (-(k * f A s))) A s a := by
    intro a
    have h3 := sum_le_sum fun b (_ : b ∈ univ) =>
      mul_le_mul_of_nonneg_left (hδ a b) (o.wt_nonneg b)
    refine le_trans (le_of_eq ?_) h3
    have e1 : hop2 o f A s a = ∑ b, o.wt b * aft o.sw r A s a b := rfl
    rw [e1, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have := o.wt_add
    have e2 : o.wt false = 1 - o.wt true := by linarith
    rw [e2]; ring
  rw [T_eq o _ A hs.inj, Fin.sum_univ_two, Fin.sum_univ_two, le_div_iff₀ hnp]
  have h1 : ∑ j ∈ (slots n s)ᶜ, (e * (1 + k * m) + (-(e * k)) * f (update A j univ) s) ≤
      ∑ j ∈ (slots n s)ᶜ, Real.exp (-(k * f (update A j univ) s)) :=
    sum_le_sum fun j _ => by
      have := exp_tangent k m (f (update A j univ) s); rw [he]; linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum] at h1
  have h3 : m * n = ∑ j ∈ (slots n s)ᶜ, f (update A j univ) s +
      (hop2 o f A s 0 + hop2 o f A s 1) := by
    rw [hstep]; field_simp
  have h4 : ∀ q : ℝ, e * (1 + q / n) * n = e * n + e * q := fun q => by field_simp
  rw [h4]
  have h5 : (n - 2) * (e * (1 + k * m)) + -(e * k) * ∑ j ∈ (slots n s)ᶜ, f (update A j univ) s
      + e * (1 - k * (hop2 o f A s 0 - m)) + e * (1 - k * (hop2 o f A s 1 - m)) =
      e * n + e * k * (m * n - (∑ j ∈ (slots n s)ᶜ, f (update A j univ) s +
      (hop2 o f A s 0 + hop2 o f A s 1))) := by ring
  rw [h3, sub_self, mul_zero, add_zero] at h5
  have h6 := h2 0
  have h7 := h2 1
  linarith

/-- One update gains nothing or more. -/
lemma gain_mono (hn : 2 ≤ n) (o : Way) {r : ℕ} {k : ℝ} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Ok A s) (hs : Unmet n s) :
    Real.exp (-(k * E o (r + 1) gapF A s)) ≤
      T o (fun A s => Real.exp (-(k * E o.sw r gapF A s))) A s := by
  have h1 := gain1 hn o hp hs (r := r) (k := k) (fun _ _ => 0) fun a b => by
    rw [add_zero]
    exact hop_exp hn hp.ne (hp.occ a) (b := b) (fun A' z => E o.sw r gapF
        (update A' (slot n (s a).loc) univ) (mv o (slot n (s a).loc) (sg b * z) s)) k _
  simpa using h1

/-- One update gains the square of the change that a hop makes. -/
lemma gain_sq (hn : 2 ≤ n) (o : Way) {r : ℕ} {k : ℝ} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Ok A s) (hs : Unmet n s) (a : Fin 2) (b : Bool)
    (hb : 1 / 2 ≤ o.wt b)
    (hy : |k * (aft o.sw r A s a b - E o (r + 1) gapF A s)| ≤ 1) :
    Real.exp (-(k * E o (r + 1) gapF A s)) *
        (1 + (k * (aft o.sw r A s a b - E o (r + 1) gapF A s)) ^ 2 / 8 / n) ≤
      T o (fun A s => Real.exp (-(k * E o.sw r gapF A s))) A s := by
  set m := E o (r + 1) gapF A s with hm
  set y := k * (aft o.sw r A s a b - m) with hyd
  have he0 : 0 < Real.exp (-(k * m)) := Real.exp_pos _
  have b1 : ∀ a b x, Real.exp (-(k * x)) * (1 - k * (aft o.sw r A s a b - x)) ≤
      hopE (s a).loc b A fun A' z => Real.exp (-(k * E o.sw r gapF
        (update A' (slot n (s a).loc) univ) (mv o (slot n (s a).loc) (sg b * z) s))) :=
    fun a b x => hop_exp hn hp.ne (hp.occ a) (b := b) _ k x
  have h1 := gain1 hn o hp hs (r := r) (k := k)
    (fun a' b' => if a' = a ∧ b' = b then y ^ 2 / 4 else 0) fun a' b' => by
      rw [← hm]
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        have h6 := b1 a' b' (aft o.sw r A s a' b')
        have h7 := mul_le_mul_of_nonneg_left (exp_quad hy) he0.le
        rw [← Real.exp_add] at h7
        have h8 : -(k * m) + -y = -(k * aft o.sw r A s a' b') := by rw [hyd]; ring
        rw [h8] at h7
        rw [sub_self, mul_zero, sub_zero, mul_one] at h6
        exact h7.trans h6
      · rw [add_zero]; exact b1 a' b' m
  rw [← hm] at h1
  refine le_trans ?_ h1
  have h2 : y ^ 2 / 8 ≤ ∑ a', ∑ b', o.wt b' * (if a' = a ∧ b' = b then y ^ 2 / 4 else 0) := by
    have h3 : ∀ a' b', 0 ≤ o.wt b' * (if a' = a ∧ b' = b then y ^ 2 / 4 else 0) :=
      fun a' b' => mul_nonneg (o.wt_nonneg b') (by split_ifs <;> positivity)
    have h4 : o.wt b * (y ^ 2 / 4) ≤
        ∑ b', o.wt b' * (if a = a ∧ b' = b then y ^ 2 / 4 else 0) :=
      le_trans (by rw [if_pos ⟨rfl, rfl⟩]) (single_le_sum
        (f := fun b' => o.wt b' * (if a = a ∧ b' = b then y ^ 2 / 4 else 0))
        (fun b' _ => h3 a b') (mem_univ b))
    have h5 := single_le_sum (f := fun a' => ∑ b', o.wt b' *
      (if a' = a ∧ b' = b then y ^ 2 / 4 else 0))
      (fun a' _ => sum_nonneg fun b' _ => h3 a' b') (mem_univ a)
    have h6 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ y ^ 2 / 4)
    refine le_trans ?_ h5
    refine le_trans ?_ h4
    linarith
  gcongr

lemma hop2_mono (hn : 2 ≤ n) (o : Way) {B B' : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ}
    (hB : ∀ A s, Ok A s → B A s ≤ B' A s) {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : Ok A s) (a : Fin 2) : hop2 o B A s a ≤ hop2 o B' A s a :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (hopE_mono hn h.ne (h.occ a) fun _ _ hl => hB _ _ (h.hop o hl)) (o.wt_nonneg b)

lemma gain_mono' (hn : 2 ≤ n) (o : Way) {r : ℕ} {k : ℝ} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (hp : Ok A s) :
    Real.exp (-(k * E o (r + 1) gapF A s)) ≤
      T o (fun A s => Real.exp (-(k * E o.sw r gapF A s))) A s := by
  by_cases hs : slot n (s 0).loc = slot n (s 1).loc
  · rw [gap_same hn _ _ hp hs]
    set v := (((s 1).loc : ℝ) - (s 0).loc) / M with hv
    have hP : Closed (n := n) (M := M) o (fun A (s : Fin 2 → Walker) => Ok A s ∧
        slot n (s 0).loc = slot n (s 1).loc ∧ (((s 1).loc : ℝ) - (s 0).loc) / M = v) :=
      same_closed o v
    have h1 := T_class hn hP (B := fun _ _ => Real.exp (-(k * v)))
      (B' := fun A s => Real.exp (-(k * E o.sw r gapF A s)))
      (fun A s h => by rw [gap_same hn _ _ h.1 h.2.1, h.2.2]) ⟨hp, hs, hv.symm⟩
    rwa [T_const] at h1
  · exact gain_mono hn o hp hs

/-- **The gain of two updates.** -/
lemma gain (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) {r : ℕ} {h : ℝ}
    (hh : 10 ^ 8 ≤ h) {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (hp : Ok A s) (hs : Unmet n s) (hr : (1 - 2 / (n : ℝ)) ^ r ≤ c2) (hD : DD A s ≤ 4) :
    Real.exp (-(1 / h * E o (r + 2) gapF A s)) * (1 + c2 ^ 2 / (400 * h ^ 2) / n) ≤
      T o (T o.sw fun A s => Real.exp (-(1 / h * E o r gapF A s))) A s := by
  have hN := N0_ge'.trans hn
  have hn2 : 2 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hh0 : 0 < h := by linarith
  have hD0 := DD_nonneg A s
  set k : ℝ := 1 / h with hk
  have hk0 : 0 < k := by positivity
  have hsmall : ∀ x y : ℝ, |x - y| ≤ 10 ^ 8 → |k * (x - y)| ≤ 1 := by
    intro x y hxy
    rw [abs_mul, abs_of_pos hk0, hk, one_div, inv_mul_le_iff₀ hh0]
    linarith
  obtain ⟨d, hd⟩ := o.half
  set e := !d with hed
  have hde : d = !e := by rw [hed, Bool.not_not]
  have hw1 : 1 / 2 ≤ o.wt (!e) := by rw [← hde]; exact hd
  have hw2 : 1 / 2 ≤ o.sw.wt e := by rw [Way.wt_sw]; exact hw1
  have key := twice hn hnM o hr hp hs hD e
  set m := E o (r + 2) gapF A s with hm
  set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hg
  set G : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ :=
    T o.sw fun A s => Real.exp (-(k * E o r gapF A s)) with hG
  set f1 : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ := E o.sw (r + 1) gapF with hf1
  have hge : ∀ A s, Ok A s → Real.exp (-(k * f1 A s)) ≤ G A s := by
    intro A s h
    have := gain_mono' (r := r) (k := k) hn2 o.sw h
    rwa [o.sw_sw] at this
  set J := (slots n s)ᶜ with hJ
  set y : Fin n → ℝ := fun j => aft o r (update A j univ) s (ow e) e - f1 (update A j univ) s
    with hy
  have hok : ∀ j ∈ J, Ok (update A j univ) s := fun j hj =>
    hp.fresh fun hh => (mem_compl.1 hj) (mem_slots.2 hh)
  have hDj : ∀ j ∈ J, DD (update A j univ) s ≤ 4 := fun j hj => by
    rw [DD_fresh (mem_compl.1 hj)]; linarith [cj_nonneg A j]
  have near : ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)), Ok A s → DD A s ≤ 4 →
      |E o r gapF A s - g| ≤ 14000000 := fun o r A h1 h2 =>
    (gap_drift hn16 hnM o r h1).trans (by linarith)
  have near2 : ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)), Ok A s → DD A s ≤ 4 →
      ∀ a b, |aft o r A s a b - g| ≤ 50000000 := fun o r A h1 h2 a b =>
    (aft_near hn16 hnM o r h1 hs a b).trans (by linarith)
  have close : ∀ {x y : ℝ}, |x - g| ≤ 50000000 → |y - g| ≤ 14000000 → |k * (x - y)| ≤ 1 := by
    intro x y hx hy
    refine hsmall _ _ ?_
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have h1 := gain_sq (r := r + 1) (k := k) hn2 o hp hs (ow e) (!e) hw1
    (close (near2 _ _ _ hp hD _ _) (near _ _ _ hp hD))
  have h2 : ∀ j ∈ J, Real.exp (-(k * f1 (update A j univ) s)) +
      Real.exp (-(k * m)) * ((k * y j) ^ 2 / (24 * n)) ≤ G (update A j univ) s := by
    intro j hj
    have h3 := gain_sq (r := r) (k := k) hn2 o.sw (hok j hj) hs (ow e) e hw2
      (close (near2 _ _ _ (hok j hj) (hDj j hj) _ _) (near _ _ _ (hok j hj) (hDj j hj)))
    rw [o.sw_sw] at h3
    refine le_trans ?_ h3
    have h4 : |k * (f1 (update A j univ) s - m)| ≤ 1 :=
      close ((near _ _ _ (hok j hj) (hDj j hj)).trans (by norm_num)) (near _ _ _ hp hD)
    have h5 : Real.exp (-(k * m)) ≤ 3 * Real.exp (-(k * f1 (update A j univ) s)) := by
      have h6 : -(k * m) = -(k * f1 (update A j univ) s) +
          k * (f1 (update A j univ) s - m) := by ring
      rw [h6, Real.exp_add]
      have h7 : Real.exp (k * (f1 (update A j univ) s - m)) ≤ Real.exp 1 :=
        Real.exp_le_exp.2 (abs_le.1 h4).2
      have h8 := Real.exp_one_lt_three
      have h9 := Real.exp_pos (-(k * f1 (update A j univ) s))
      nlinarith
    have h6 : (0 : ℝ) ≤ (k * y j) ^ 2 / (24 * n) := by positivity
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    have e1 : 3 * Real.exp (-(k * f1 (update A j univ) s)) * ((k * y j) ^ 2 / (24 * n)) =
        Real.exp (-(k * f1 (update A j univ) s)) * ((k * y j) ^ 2 / 8 / n) := by
      field_simp; ring
    rw [e1] at h7
    linarith
  have h3 : T o (fun A s => Real.exp (-(k * f1 A s))) A s +
      Real.exp (-(k * m)) * (∑ j ∈ J, (k * y j) ^ 2) / (24 * n ^ 2) ≤ T o G A s := by
    rw [T_eq o _ A hs.inj, T_eq o _ A hs.inj, Fin.sum_univ_two, Fin.sum_univ_two]
    have h4 := sum_le_sum h2
    rw [sum_add_distrib, ← mul_sum, ← sum_div] at h4
    have h5 := hop2_mono hn2 o hge hp 0
    have h6 := hop2_mono hn2 o hge hp 1
    have e1 : Real.exp (-(k * m)) * (∑ j ∈ J, (k * y j) ^ 2) / (24 * (n : ℝ) ^ 2) =
        Real.exp (-(k * m)) * ((∑ j ∈ J, (k * y j) ^ 2) / (24 * n)) / n := by field_simp
    rw [e1, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hnp.le
    linarith
  refine le_trans ?_ h3
  refine le_trans ?_ (add_le_add_left h1 _)
  set x := aft o.sw (r + 1) A s (ow e) (!e) - m with hx
  have h4 : ∑ j ∈ J, (k * y j) ^ 2 = k ^ 2 * ∑ j ∈ J, y j ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h4]
  have hE := Real.exp_pos (-(k * m))
  have hY : 0 ≤ ∑ j ∈ J, y j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have h5 : c2 ^ 2 / (400 * h ^ 2) / n ≤ (k * x) ^ 2 / 8 / n +
      k ^ 2 * (∑ j ∈ J, y j ^ 2) / (24 * n ^ 2) := by
    have e1 : c2 ^ 2 / (400 * h ^ 2) / n = k ^ 2 / (24 * n ^ 2) * (n * (24 * c2 ^ 2 / 400)) := by
      rw [hk]; field_simp
    have e2 : (k * x) ^ 2 / 8 / n + k ^ 2 * (∑ j ∈ J, y j ^ 2) / (24 * n ^ 2) =
        k ^ 2 / (24 * n ^ 2) * (3 * n * x ^ 2 + ∑ j ∈ J, y j ^ 2) := by
      field_simp
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : (n : ℝ) * (24 * c2 ^ 2 / 400) ≤ (n - 2) * (c2 ^ 2 / 8) := by
      have := sq_nonneg c2
      nlinarith
    have h7 : ((n : ℝ) - 2) * x ^ 2 ≤ 3 * n * x ^ 2 := by
      have := sq_nonneg x
      nlinarith
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hE.le
  calc _ = Real.exp (-(k * m)) + Real.exp (-(k * m)) * (c2 ^ 2 / (400 * h ^ 2) / n) := by ring
    _ ≤ Real.exp (-(k * m)) + Real.exp (-(k * m)) * ((k * x) ^ 2 / 8 / n +
      k ^ 2 * (∑ j ∈ J, y j ^ 2) / (24 * n ^ 2)) := by linarith
    _ = _ := by ring

end Coin
