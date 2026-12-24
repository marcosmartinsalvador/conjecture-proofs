import conjectures.hibbard_deletion_coin.Spread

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

lemma T_class (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {out : ℤ → Bool}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Closed out P)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hB : ∀ A s, P A s → B A s ≤ B' A s) {A : Fin n → Finset (Fin M)} {s : ι → Walker}
    (h : P A s) : T out B A s ≤ T out B' A s :=
  T_iter_class hn hP 1 hB A s h

lemma T_iter_E (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (out : ℤ → Bool) (t r : ℕ)
    (F : (Fin n → Fin M) → (ι → Walker) → ℝ) : ∀ (A : Fin n → Finset (Fin M)) s, Ok A s →
      ((T out)^[t] (E out r F)) A s = E out (t + r) F A s := by
  induction t with
  | zero => intro A s _; simp
  | succ t ih =>
    intro A s h
    rw [iterate_succ_apply', Nat.add_right_comm, E_succ hn out _ F h]
    exact le_antisymm (T_mono hn out h fun A s h => (ih A s h).le)
      (T_mono hn out h fun A s h => (ih A s h).ge)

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

/-- The mean final distance after a hop is not far from the present distance. -/
lemma aft_near (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : Ok A s) (hs : Unmet n s)
    (hD : DD A s ≤ 4) (b : Bool) :
    |aft out r A s 0 b - (((s 1).loc : ℝ) - (s 0).loc) / M| ≤ 2 * 10 ^ 7 := by
  set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hg
  have key : ∀ A' z, Leaf (s 0).loc b A A' z →
      |E out r gapF (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg b * z) s) - g| ≤
      6000001 + 2000002 * D (insert (slot n ((s 0).loc + sg b * z)) (slots n s)) A' := by
    intro A' z hl
    have h1 := gap_drift hn hnM out r (h.hop out hl)
    have h2 := DD_hop h out hl
    have h3 := hop_len hnM (by simp; omega) hl
    rw [mv_loc_ne out (a := 1) _ hs.symm] at h1
    have h4 := loc_hop (n := n) (M := M) (s := s) out 0 b z
    have h5 : |(sg b : ℝ) * (z / M)| ≤
        1 + 2 * D (insert (slot n ((s 0).loc + sg b * z)) (slots n s)) A' := by
      rw [abs_mul, abs_sg, one_mul, abs_of_nonneg (by positivity)]; exact h3
    rw [sub_div, h4] at h1
    rw [hg, sub_div]
    rw [abs_le] at h1 h5 ⊢
    constructor <;> linarith [h1.1, h1.2, h5.1, h5.2]
  have h1 := hopE_lin (α := 6000001) (β := 2000002) (by norm_num) (s 0).loc b (slots n s) A
  have hD' : D (slots n s) A ≤ 4 := hD
  rw [abs_le]
  constructor
  · have h2 := hopE_mono (by omega) h.ne (h.occ 0) (F := fun A' z => g + (-1) *
      (6000001 + 2000002 * D (insert (slot n ((s 0).loc + sg b * z)) (slots n s)) A'))
      (G := fun A' z => E out r gapF (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg b * z) s)) fun A' z hl => by
          have := (abs_le.1 (key A' z hl)).1; linarith
    rw [hopE_add, hopE_const, hopE_mul] at h2
    unfold aft
    linarith
  · have h2 := hopE_mono (by omega) h.ne (h.occ 0) (G := fun A' z => g +
      (6000001 + 2000002 * D (insert (slot n ((s 0).loc + sg b * z)) (slots n s)) A'))
      (F := fun A' z => E out r gapF (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg b * z) s)) fun A' z hl => by
          have := (abs_le.1 (key A' z hl)).2; linarith
    rw [hopE_add, hopE_const] at h2
    unfold aft
    linarith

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

/-- The gain of one update. -/
lemma gain (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {r : ℕ} {h : ℝ}
    (hh : 4 * 10 ^ 7 ≤ h) {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (hp : Pair A s) (hs : Unmet n s) :
    Real.exp (-(1 / h * E out (r + 1) gapF A s)) ≤
        T out (fun A s => Real.exp (-(1 / h * E out r gapF A s))) A s ∧
      ((1 - 2 / (n : ℝ)) ^ r ≤ c2 → DD A s ≤ 4 →
        Real.exp (-(1 / h * E out (r + 1) gapF A s)) * (1 + c2 ^ 2 / (16 * h ^ 2) / n) ≤
        T out (fun A s => Real.exp (-(1 / h * E out r gapF A s))) A s) := by
  have hn2 : 2 ≤ n := by omega
  have hn16 : 16 ≤ n := by unfold L0 at hn; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hh0 : 0 < h := by linarith
  set k : ℝ := 1 / h with hk
  have hk0 : 0 < k := by positivity
  set m := E out (r + 1) gapF A s with hm
  set f : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ := E out r gapF with hf
  have hstep : m = (∑ j ∈ (slots n s)ᶜ, f (update A j univ) s +
      (hop2 out f A s 0 + hop2 out f A s 1)) / n := gap_step hn2 out r hp hs
  have hcard : (((slots n s)ᶜ).card : ℝ) = n - 2 := by
    rw [card_compl_slots, hs.card]; norm_num
  set e := Real.exp (-(k * m)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hT : ∀ q : ℝ, e * (1 - k * (hop2 out f A s 0 - m)) + q ≤
      hop2 out (fun A s => Real.exp (-(k * f A s))) A s 0 →
      e + q / n ≤ T out (fun A s => Real.exp (-(k * f A s))) A s := by
    intro q hq
    rw [T_eq out _ A hs.inj, Fin.sum_univ_two, le_div_iff₀ hnp]
    have h1 : ∑ j ∈ (slots n s)ᶜ, (e * (1 + k * m) + (-(e * k)) * f (update A j univ) s) ≤
        ∑ j ∈ (slots n s)ᶜ, Real.exp (-(k * f (update A j univ) s)) :=
      sum_le_sum fun j _ => by
        have := exp_tangent k m (f (update A j univ) s); rw [he]; linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum] at h1
    have h2 : e * (1 - k * (hop2 out f A s 1 - m)) ≤
        hop2 out (fun A s => Real.exp (-(k * f A s))) A s 1 := by
      unfold hop2
      rw [Fintype.sum_bool, Fintype.sum_bool]
      have a1 := hop_exp hn2 hp.ok.ne (hp.ok.occ 1) (b := true) (fun A' z =>
        f (update A' (slot n (s 1).loc) univ) (mv out (slot n (s 1).loc) (sg true * z) s)) k m
      have a2 := hop_exp hn2 hp.ok.ne (hp.ok.occ 1) (b := false) (fun A' z =>
        f (update A' (slot n (s 1).loc) univ) (mv out (slot n (s 1).loc) (sg false * z) s)) k m
      rw [← he] at a1 a2
      linarith
    have h3 : m * n = ∑ j ∈ (slots n s)ᶜ, f (update A j univ) s +
      (hop2 out f A s 0 + hop2 out f A s 1) := by
      rw [hstep]; field_simp
    have h4 : (e + q / n) * n = e * n + q := by field_simp
    rw [h4]
    have h5 : (n - 2) * (e * (1 + k * m)) + -(e * k) * ∑ j ∈ (slots n s)ᶜ, f (update A j univ) s
        + e * (1 - k * (hop2 out f A s 0 - m)) + e * (1 - k * (hop2 out f A s 1 - m)) =
        e * n + e * k * (m * n - (∑ j ∈ (slots n s)ᶜ, f (update A j univ) s +
      (hop2 out f A s 0 + hop2 out f A s 1))) := by ring
    rw [h3, sub_self, mul_zero, add_zero] at h5
    linarith
  have b1 : ∀ a b, Real.exp (-(k * a)) * (1 - k * (aft out r A s 0 b - a)) ≤
      hopE (s 0).loc b A fun A' z => Real.exp (-(k * f (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg b * z) s))) := fun a b =>
    hop_exp hn2 hp.ok.ne (hp.ok.occ 0) (b := b) _ k a
  have b2 : hop2 out f A s 0 = (aft out r A s 0 true + aft out r A s 0 false) / 2 := by
    unfold hop2 aft; rw [Fintype.sum_bool]
  have b3 : hop2 out (fun A s => Real.exp (-(k * f A s))) A s 0 =
      (hopE (s 0).loc true A (fun A' z => Real.exp (-(k * f (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg true * z) s)))) +
      hopE (s 0).loc false A (fun A' z => Real.exp (-(k * f (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg false * z) s))))) / 2 := by
    unfold hop2; rw [Fintype.sum_bool]
  constructor
  · have := hT 0 (by
      rw [b2, b3]
      have a1 := b1 m true
      have a2 := b1 m false
      rw [← he] at a1 a2
      linarith)
    simpa using this
  · intro hr hD
    have h1 := spread hn hnM out hr hp.ok hs hD
    have h2 := aft_near hn16 hnM out r hp.ok hs hD
    have h3 := gap_drift hn16 hnM out (r + 1) hp.ok
    rw [← hm] at h3
    set at' := aft out r A s 0 true
    set af := aft out r A s 0 false
    set g : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M
    have hy : ∀ b, |k * (aft out r A s 0 b - m)| ≤ 1 := by
      intro b
      have h4 := h2 b
      have h5 : |aft out r A s 0 b - m| ≤ 4 * 10 ^ 7 := by
        rw [abs_le] at h3 h4 ⊢
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      rw [abs_mul, abs_of_pos hk0, hk, one_div, inv_mul_le_iff₀ hh0]
      linarith
    have hq : ∀ b, e * (1 - k * (aft out r A s 0 b - m) + (k * (aft out r A s 0 b - m)) ^ 2 / 4) ≤
        hopE (s 0).loc b A fun A' z => Real.exp (-(k * f (update A' (slot n (s 0).loc) univ)
        (mv out (slot n (s 0).loc) (sg b * z) s))) := by
      intro b
      have h6 := b1 (aft out r A s 0 b) b
      have h7 := mul_le_mul_of_nonneg_left (exp_quad (hy b)) he0.le
      rw [he, ← Real.exp_add] at h7
      have h8 : -(k * m) + -(k * (aft out r A s 0 b - m)) = -(k * aft out r A s 0 b) := by ring
      rw [h8, ← he] at h7
      rw [sub_self, mul_zero, sub_zero, mul_one] at h6
      exact h7.trans h6
    have := hT (e * (c2 ^ 2 / (16 * h ^ 2))) (by
      rw [b2, b3]
      have a1 := hq true
      have a2 := hq false
      have hc := c2_pos
      have a3 : c2 ^ 2 ≤ (af - at') ^ 2 := by nlinarith
      have a4 : c2 ^ 2 / (16 * h ^ 2) ≤
          ((k * (at' - m)) ^ 2 / 4 + (k * (af - m)) ^ 2 / 4) / 2 := by
        have e1 : c2 ^ 2 / (16 * h ^ 2) = k ^ 2 * c2 ^ 2 / 16 := by rw [hk]; field_simp
        rw [e1]
        have e2 : k ^ 2 * c2 ^ 2 ≤ k ^ 2 * (af - at') ^ 2 := by gcongr
        nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (at' + af - 2 * m))]
      have a5 := mul_le_mul_of_nonneg_left a4 he0.le
      linarith)
    calc e * (1 + c2 ^ 2 / (16 * h ^ 2) / n) = e + e * (c2 ^ 2 / (16 * h ^ 2)) / n := by ring
      _ ≤ _ := this

end Coin
