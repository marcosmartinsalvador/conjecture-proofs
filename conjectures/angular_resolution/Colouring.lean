import Mathlib

/-!
Colouring a triangle-free graph when each colour of a point is in conflict with a small share of the
colours of each neighbour. The proof counts colourings (after Rosenfeld and Martinsson).
-/

open Finset Function

namespace AngRes

section

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Changing the value at `u` in all ways runs through all assignments, each `|C|` times. -/
theorem sum_update (u : V) (φ : (V → C) → ℝ) :
    ∑ f : V → C, ∑ c : C, φ (update f u c) = Fintype.card C * ∑ f : V → C, φ f := by
  classical
  have h : ∑ p : (V → C) × C, φ (update p.1 u p.2) = ∑ p : (V → C) × C, φ p.1 := by
    let σ : (V → C) × C → (V → C) × C := fun p => (update p.1 u p.2, p.1 u)
    have hσ : ∀ p, σ (σ p) = p := by
      intro p; refine Prod.ext ?_ ?_ <;> simp [σ]
    exact Finset.sum_bij' (fun p _ => σ p) (fun p _ => σ p) (by simp) (by simp)
      (fun p _ => hσ p) (fun p _ => hσ p) (by intro p _; simp [σ])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  simp [Finset.mul_sum, Finset.card_univ, mul_comm]

end

theorem ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    (if p then (1 : ℝ) else 0) = if q then 1 else 0 := by
  by_cases hq : q
  · rw [ite_eq_left (h.2 hq), ite_eq_left hq]
  · rw [ite_eq_right (fun hp => hq (h.1 hp)), ite_eq_right hq]

variable {V C : Type*} [DecidableEq V]
variable (F : SimpleGraph V) (conf : V → V → C → C → Prop)

/-- The value `c` at `u` has no conflict with the points of `S`. -/
def Loc (S : Finset V) (u : V) (f : V → C) (c : C) : Prop :=
  ∀ w ∈ S, F.Adj u w → ¬ conf u w c (f w)

open Classical in
/-- The indicator that there is no conflict inside `S`. -/
noncomputable def ind (S : Finset V) (f : V → C) : ℝ :=
  if ∀ u ∈ S, Loc F conf S u f (f u) then 1 else 0

open Classical in
/-- The indicator of `Loc`. -/
noncomputable def loc (S : Finset V) (u : V) (f : V → C) (c : C) : ℝ :=
  if Loc F conf S u f c then 1 else 0

open Classical in
/-- The indicator of a conflict. -/
noncomputable def cf (u v : V) (a b : C) : ℝ := if conf u v a b then 1 else 0

variable {F conf}

omit [DecidableEq V] in
theorem ind_nonneg (S : Finset V) (f : V → C) : 0 ≤ ind F conf S f := by
  unfold ind; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem loc_nonneg (S : Finset V) (u : V) (f : V → C) (c : C) : 0 ≤ loc F conf S u f c := by
  unfold loc; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem loc_le_one (S : Finset V) (u : V) (f : V → C) (c : C) : loc F conf S u f c ≤ 1 := by
  unfold loc; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem cf_nonneg (u v : V) (a b : C) : 0 ≤ cf conf u v a b := by
  unfold cf; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem cf_le_one (u v : V) (a b : C) : cf conf u v a b ≤ 1 := by
  unfold cf; split_ifs <;> norm_num

/-- `Loc` at `u` does not see the value of a point that is not a neighbour in `S`. -/
theorem loc_update {S : Finset V} {u w : V} (h : w ∉ S ∨ ¬ F.Adj u w) (f : V → C) (a c : C) :
    loc F conf S u (update f w a) c = loc F conf S u f c := by
  have : Loc F conf S u (update f w a) c ↔ Loc F conf S u f c := by
    unfold Loc
    refine forall₂_congr fun x hx => forall_congr' fun hux => ?_
    have hxw : x ≠ w := by
      rintro rfl
      rcases h with h | h
      · exact h hx
      · exact h hux
    simp [hxw]
  unfold loc; exact ite_iff this

theorem ind_update_notMem {S : Finset V} {v : V} (hv : v ∉ S) (f : V → C) (c : C) :
    ind F conf S (update f v c) = ind F conf S f := by
  have : (∀ u ∈ S, Loc F conf S u (update f v c) (update f v c u)) ↔
      ∀ u ∈ S, Loc F conf S u f (f u) := by
    refine forall₂_congr fun u hu => ?_
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    unfold Loc
    refine forall₂_congr fun x hx => forall_congr' fun _ => ?_
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    simp [huv, hxv]
  unfold ind; exact ite_iff this

/-- Splitting off one point of `S`. -/
theorem ind_update (hsymm : ∀ u w a b, conf u w a b → conf w u b a)
    {S : Finset V} {u : V} (hu : u ∈ S) (f : V → C) (c : C) :
    ind F conf S (update f u c) = ind F conf (S.erase u) f * loc F conf S u f c := by
  have key : (∀ x ∈ S, Loc F conf S x (update f u c) (update f u c x)) ↔
      (∀ x ∈ S.erase u, Loc F conf (S.erase u) x f (f x)) ∧ Loc F conf S u f c := by
    constructor
    · intro h
      refine ⟨fun x hx w hw hxw => ?_, fun w hw huw => ?_⟩
      · rw [mem_erase] at hx hw
        have := h x hx.2 w hw.2 hxw
        simpa [hx.1, hw.1] using this
      · have := h u hu w hw huw
        have hwu : w ≠ u := huw.ne'
        simpa [hwu] using this
    · rintro ⟨h1, h2⟩ x hx w hw hxw
      by_cases hxu : x = u
      · subst hxu
        have hwu : w ≠ x := hxw.ne'
        simpa [hwu] using h2 w hw hxw
      · by_cases hwu : w = u
        · subst hwu
          have := h2 x hx hxw.symm
          simp only [update_self, ne_eq, hxu, not_false_eq_true, update_of_ne]
          exact fun hc => this (hsymm _ _ _ _ hc)
        · simpa [hxu, hwu] using
            h1 x (mem_erase.2 ⟨hxu, hx⟩) w (mem_erase.2 ⟨hwu, hw⟩) hxw
  unfold ind loc
  by_cases h1 : ∀ x ∈ S.erase u, Loc F conf (S.erase u) x f (f x)
  · by_cases h2 : Loc F conf S u f c
    · rw [ite_eq_left (key.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; norm_num
    · rw [ite_eq_right (fun h => h2 (key.1 h).2), ite_eq_right h2]; norm_num
  · rw [ite_eq_right (fun h => h1 (key.1 h).1), ite_eq_right h1]; norm_num


section Main

variable [Fintype V] [Fintype C]

/-- The number of assignments without conflict inside `S`. -/
noncomputable def cnt (F : SimpleGraph V) (conf : V → V → C → C → Prop) (S : Finset V) : ℝ :=
  ∑ f : V → C, ind F conf S f

/-- The number of values at `u` without conflict with the points of `S`. -/
noncomputable def av (F : SimpleGraph V) (conf : V → V → C → C → Prop) (S : Finset V) (u : V)
    (f : V → C) : ℝ := ∑ c : C, loc F conf S u f c

omit [Fintype V] in
theorem av_nonneg (S : Finset V) (u : V) (f : V → C) : 0 ≤ av F conf S u f :=
  Finset.sum_nonneg fun _ _ => loc_nonneg _ _ _ _

omit [Fintype V] in
theorem av_update {S : Finset V} {u w : V} (h : w ∉ S ∨ ¬ F.Adj u w) (f : V → C) (a : C) :
    av F conf S u (update f w a) = av F conf S u f := by
  unfold av; exact Finset.sum_congr rfl fun c _ => loc_update h f a c

open Classical in
/-- The indicator that `u` has at most `s` free values. -/
noncomputable def low (F : SimpleGraph V) (conf : V → V → C → C → Prop) (s : ℝ) (S : Finset V)
    (u : V) (f : V → C) : ℝ := if av F conf S u f ≤ s then 1 else 0

omit [Fintype V] in
theorem low_nonneg (s : ℝ) (S : Finset V) (u : V) (f : V → C) : 0 ≤ low F conf s S u f := by
  unfold low; split_ifs <;> norm_num

omit [Fintype V] in
theorem low_update {s : ℝ} {S : Finset V} {u w : V} (h : w ∉ S ∨ ¬ F.Adj u w) (f : V → C)
    (a : C) : low F conf s S u (update f w a) = low F conf s S u f := by
  unfold low; rw [av_update h]

/-- Few assignments leave few free values at `u`. -/
theorem sum_low (hsymm : ∀ u w a b, conf u w a b → conf w u b a) {S : Finset V} {u : V}
    (hu : u ∈ S) {s : ℝ} (hs : 0 ≤ s) :
    Fintype.card C * ∑ f : V → C, ind F conf S f * low F conf s S u f
      ≤ s * cnt F conf (S.erase u) := by
  rw [← sum_update u (fun f => ind F conf S f * low F conf s S u f)]
  unfold cnt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have h1 : ∀ c, ind F conf S (update f u c) * low F conf s S u (update f u c) =
      (ind F conf (S.erase u) f * low F conf s S u f) * loc F conf S u f c := by
    intro c
    rw [ind_update hsymm hu, low_update (Or.inr (F.loopless.irrefl u))]; ring
  simp only [h1]
  rw [← Finset.mul_sum]
  change _ * av F conf S u f ≤ _
  have h2 : low F conf s S u f * av F conf S u f ≤ s := by
    unfold low; split_ifs with h
    · simpa using h
    · simpa using hs
  calc _ = ind F conf (S.erase u) f * (low F conf s S u f * av F conf S u f) := by ring
    _ ≤ ind F conf (S.erase u) f * s := mul_le_mul_of_nonneg_left h2 (ind_nonneg _ _)
    _ = _ := by ring

/-- The chance that a free value of `u` is in conflict with the value of `v` (0 if `u` has few). -/
noncomputable def rho (F : SimpleGraph V) (conf : V → V → C → C → Prop) (s : ℝ) (S : Finset V)
    (v u : V) (f : V → C) : ℝ :=
  (1 - low F conf s S u f) *
    ((∑ c : C, loc F conf S u f c * cf conf u v c (f v)) / av F conf S u f)

omit [Fintype V] in
theorem rho_nonneg {s : ℝ} (S : Finset V) (v u : V) (f : V → C) : 0 ≤ rho F conf s S v u f := by
  unfold rho
  refine mul_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun c _ =>
    mul_nonneg (loc_nonneg _ _ _ _) (cf_nonneg _ _ _ _)) (av_nonneg _ _ _))
  unfold low; split_ifs <;> norm_num

omit [Fintype V] in
theorem rho_le_half {β : ℝ} (hβ : 0 ≤ β) {S : Finset V} {v u : V}
    (hkill : ∀ b, ∑ a : C, cf conf u v a b ≤ β * Fintype.card C) (f : V → C) :
    rho F conf (2 * β * Fintype.card C) S v u f ≤ 1 / 2 := by
  unfold rho low
  split_ifs with h
  · norm_num
  · push Not at h
    have h0 : 0 ≤ 2 * β * (Fintype.card C : ℝ) := by positivity
    have h1 : ∑ c : C, loc F conf S u f c * cf conf u v c (f v) ≤ β * Fintype.card C := by
      refine (Finset.sum_le_sum fun c _ => ?_).trans (hkill (f v))
      exact (mul_le_mul_of_nonneg_right (loc_le_one _ _ _ _) (cf_nonneg _ _ _ _)).trans
        (one_mul _).le
    rw [sub_zero, one_mul, div_le_iff₀ (by linarith)]
    linarith

omit [Fintype V] in
theorem rho_update {s : ℝ} {S : Finset V} {v u w : V} (h : w ∉ S ∨ ¬ F.Adj u w) (hwv : w ≠ v)
    (f : V → C) (a : C) : rho F conf s S v u (update f w a) = rho F conf s S v u f := by
  unfold rho
  rw [low_update h, av_update h]
  simp only [loc_update h, update_of_ne hwv.symm]

omit [Fintype V] in
/-- Over all values of `v` the chance of conflict is `β` on average. -/
theorem sum_rho {s β : ℝ} (hβ : 0 ≤ β) {S : Finset V} {v u : V} (hv : v ∉ S)
    (hkill : ∀ a, ∑ b : C, cf conf u v a b ≤ β * Fintype.card C) (f : V → C) :
    ∑ c : C, rho F conf s S v u (update f v c) ≤ β * Fintype.card C := by
  have h1 : ∀ c, rho F conf s S v u (update f v c) = (1 - low F conf s S u f) *
      ((∑ a : C, loc F conf S u f a * cf conf u v a c) / av F conf S u f) := by
    intro c
    unfold rho
    rw [low_update (Or.inl hv), av_update (Or.inl hv)]
    simp only [loc_update (Or.inl hv), update_self]
  simp only [h1]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  have h2 : ∑ a : C, ∑ c : C, loc F conf S u f a * cf conf u v a c
      ≤ av F conf S u f * (β * Fintype.card C) := by
    unfold av
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hkill a) (loc_nonneg _ _ _ _)
  have h0 : 0 ≤ β * (Fintype.card C : ℝ) := by positivity
  have h3 : (∑ a : C, ∑ c : C, loc F conf S u f a * cf conf u v a c) / av F conf S u f
      ≤ β * Fintype.card C := by
    rcases (av_nonneg (F := F) (conf := conf) S u f).eq_or_lt with h | h
    · rw [← h, div_zero]; exact h0
    · rw [div_le_iff₀ h]; linarith
  have h4 : 0 ≤ 1 - low F conf s S u f ∧ 1 - low F conf s S u f ≤ 1 := by
    unfold low; split_ifs <;> norm_num
  calc _ ≤ (1 - low F conf s S u f) * (β * Fintype.card C) :=
        mul_le_mul_of_nonneg_left h3 h4.1
    _ ≤ 1 * (β * Fintype.card C) := mul_le_mul_of_nonneg_right h4.2 h0
    _ = _ := one_mul _

/-- Swapping the true event "`u` does not hit the value of `v`" for its chance. -/
theorem exchange (hsymm : ∀ u w a b, conf u w a b → conf w u b a) {s : ℝ} (hs : 0 ≤ s)
    {S : Finset V} {v u : V} (hu : u ∈ S) (hv : v ∉ S) (Y : (V → C) → ℝ)
    (hY : ∀ f c, Y (update f u c) = Y f) :
    ∑ f : V → C, ind F conf S f * Y f * (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      = ∑ f : V → C, ind F conf S f * Y f * (1 - rho F conf s S v u f) := by
  rcases isEmpty_or_nonempty C with hC | hC
  · have : IsEmpty (V → C) := ⟨fun f => hC.elim (f u)⟩
    simp
  have hq : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hvu : v ≠ u := fun h => hv (h ▸ hu)
  have huu : u ∉ S ∨ ¬ F.Adj u u := Or.inr (F.loopless.irrefl u)
  refine mul_left_cancel₀ hq ?_
  rw [← sum_update u, ← sum_update u]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [ind_update hsymm hu, hY, low_update huu, rho_update huu hvu.symm, update_self,
    update_of_ne hvu]
  have e1 : ∀ c, ind F conf (S.erase u) f * loc F conf S u f c * Y f *
      (1 - (1 - low F conf s S u f) * cf conf u v c (f v)) =
      ind F conf (S.erase u) f * Y f * (loc F conf S u f c -
        (1 - low F conf s S u f) * (loc F conf S u f c * cf conf u v c (f v))) := by
    intro c; ring
  have e2 : ∀ c, ind F conf (S.erase u) f * loc F conf S u f c * Y f *
      (1 - rho F conf s S v u f) = ind F conf (S.erase u) f * Y f * (1 - rho F conf s S v u f) *
        loc F conf S u f c := by
    intro c; ring
  simp only [e1, e2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_assoc (ind F conf (S.erase u) f * Y f)]
  congr 1
  change av F conf S u f - _ = (1 - rho F conf s S v u f) * av F conf S u f
  unfold rho
  by_cases h : av F conf S u f ≤ s
  · have : low F conf s S u f = 1 := by unfold low; rw [ite_eq_left h]
    rw [this]; ring
  · have h' : av F conf S u f ≠ 0 := by
      push Not at h; linarith
    field_simp

/-- All neighbours of `v` at once: none of the good ones hits the value of `v`. -/
theorem all_good (hsymm : ∀ u w a b, conf u w a b → conf w u b a) {s : ℝ} (hs : 0 ≤ s)
    {S N : Finset V} {v : V} (hN : N ⊆ S) (hv : v ∉ S)
    (hind : ∀ u ∈ N, ∀ w ∈ N, ¬ F.Adj u w) :
    ∑ f : V → C, ind F conf S f *
        ∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      = ∑ f : V → C, ind F conf S f * ∏ u ∈ N, (1 - rho F conf s S v u f) := by
  classical
  -- `T` is the set of points already swapped
  have key : ∀ T : Finset V, T ⊆ N →
      ∑ f : V → C, ind F conf S f *
        ∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      = ∑ f : V → C, ind F conf S f * ∏ u ∈ N, (if u ∈ T then 1 - rho F conf s S v u f
          else 1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha iT =>
      intro hT
      have haN : a ∈ N := hT (mem_insert_self _ _)
      have hva : v ≠ a := fun h => hv (h ▸ hN haN)
      rw [iT ((subset_insert _ _).trans hT)]
      let Y : (V → C) → ℝ := fun f => ∏ u ∈ N.erase a, (if u ∈ T then 1 - rho F conf s S v u f
          else 1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      have hY : ∀ f c, Y (update f a c) = Y f := by
        intro f c
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [mem_erase] at hu
        have h1 : a ∉ S ∨ ¬ F.Adj u a := Or.inr (hind u hu.2 a haN)
        rw [rho_update h1 hva.symm, low_update h1, update_of_ne hu.1, update_of_ne hva]
      have h := exchange (F := F) hsymm hs (hN haN) hv Y hY
      calc _ = ∑ f : V → C, ind F conf S f * Y f *
            (1 - (1 - low F conf s S a f) * cf conf a v (f a) (f v)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Finset.mul_prod_erase N _ haN, ite_eq_right ha]; ring
        _ = _ := h
        _ = _ := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Finset.mul_prod_erase N _ haN, ite_eq_left (mem_insert_self _ _), mul_assoc,
              mul_comm (Y f)]
            congr 2
            refine Finset.prod_congr rfl fun u hu => ?_
            rw [mem_erase] at hu
            simp [mem_insert, hu.1]
  rw [key N subset_rfl]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [ite_eq_left hu]

theorem exp_le_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : Real.exp (-2 * r) ≤ 1 - r := by
  have h2 : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
  have h3 : 1 ≤ (1 - r) * (1 + 2 * r) := by nlinarith
  have h4 : Real.exp (-2 * r) * Real.exp (2 * r) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h5 : 0 < Real.exp (2 * r) := Real.exp_pos _
  have h6 : 1 ≤ (1 - r) * Real.exp (2 * r) :=
    h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  nlinarith

/-- The average of `exp (-x)` is at least `exp (-average)`. -/
theorem jensen_exp {ι : Type*} (s : Finset ι) (x : ι → ℝ) {m : ℝ} (h : ∑ i ∈ s, x i ≤ m * #s) :
    #s * Real.exp (-m) ≤ ∑ i ∈ s, Real.exp (-x i) := by
  have h1 : ∀ i ∈ s, Real.exp (-m) * (1 + m - x i) ≤ Real.exp (-x i) := by
    intro i _
    have h2 := Real.add_one_le_exp (m - x i)
    have h3 : Real.exp (-x i) = Real.exp (-m) * Real.exp (m - x i) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have := Real.exp_pos (-m)
  nlinarith

theorem low_eq (s : ℝ) (S : Finset V) (u : V) (f : V → C) :
    low F conf s S u f = 0 ∨ low F conf s S u f = 1 := by
  unfold low; split_ifs <;> simp

theorem cf_eq (u v : V) (a b : C) : cf conf u v a b = 0 ∨ cf conf u v a b = 1 := by
  unfold cf; split_ifs <;> simp

/-- Adding `v` to `S`: a lower bound for the indicator. -/
theorem ind_insert_ge (hsymm : ∀ u w a b, conf u w a b → conf w u b a) {s : ℝ}
    {S N : Finset V} {v : V} (hN : ∀ u, u ∈ N ↔ u ∈ S ∧ F.Adj v u) (hv : v ∉ S) (f : V → C) :
    ind F conf S f * ∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      - ∑ u ∈ N, ind F conf S f * low F conf s S u f * cf conf u v (f u) (f v)
      ≤ ind F conf (insert v S) f := by
  have h1 : ind F conf (insert v S) f = ind F conf S f * loc F conf (insert v S) v f (f v) := by
    have := ind_update (F := F) hsymm (mem_insert_self v S) f (f v)
    rwa [update_eq_self, erase_insert hv] at this
  have hfac : ∀ u ∈ N, 0 ≤ 1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v) ∧
      1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v) ≤ 1 := by
    intro u _
    rcases low_eq (F := F) (conf := conf) s S u f with h | h <;>
      rcases cf_eq (conf := conf) u v (f u) (f v) with h' | h' <;> rw [h, h'] <;> norm_num
  have hprod : ∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v)) ≤ 1 :=
    Finset.prod_le_one₀ (fun u hu => (hfac u hu).1) (fun u hu => (hfac u hu).2)
  have hterm : ∀ u ∈ N, 0 ≤ low F conf s S u f * cf conf u v (f u) (f v) := fun u _ =>
    mul_nonneg (low_nonneg _ _ _ _) (cf_nonneg _ _ _ _)
  have h2 : ∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      - ∑ u ∈ N, low F conf s S u f * cf conf u v (f u) (f v)
      ≤ loc F conf (insert v S) v f (f v) := by
    by_cases h : Loc F conf (insert v S) v f (f v)
    · have : loc F conf (insert v S) v f (f v) = 1 := by unfold loc; rw [ite_eq_left h]
      rw [this]
      linarith [Finset.sum_nonneg hterm]
    · have h0 : loc F conf (insert v S) v f (f v) = 0 := by unfold loc; rw [ite_eq_right h]
      rw [h0]
      unfold Loc at h
      push Not at h
      obtain ⟨w, hw, hvw, hc⟩ := h
      have hwN : w ∈ N := (hN w).2 ⟨(mem_insert.1 hw).resolve_left hvw.ne', hvw⟩
      have hcf : cf conf w v (f w) (f v) = 1 := by
        unfold cf; rw [ite_eq_left (hsymm _ _ _ _ hc)]
      rcases low_eq (F := F) (conf := conf) s S w f with hl | hl
      · have : ∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v)) = 0 :=
          Finset.prod_eq_zero hwN (by rw [hl, hcf]; norm_num)
        rw [this]
        linarith [Finset.sum_nonneg hterm]
      · have := Finset.single_le_sum hterm hwN
        rw [hl, hcf] at this
        linarith
  rw [h1]
  calc _ = ind F conf S f * (∏ u ∈ N, (1 - (1 - low F conf s S u f) * cf conf u v (f u) (f v))
      - ∑ u ∈ N, low F conf s S u f * cf conf u v (f u) (f v)) := by
        rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (ind_nonneg _ _)

theorem cnt_nonneg (S : Finset V) : 0 ≤ cnt F conf S :=
  Finset.sum_nonneg fun _ _ => ind_nonneg _ _

/-- The count never drops by much when a point is added. -/
theorem cnt_step (hsymm : ∀ u w a b, conf u w a b → conf w u b a) {β : ℝ} (hβ : 0 ≤ β) {Δ : ℕ}
    [Nonempty C]
    (htri : ∀ u v w, F.Adj u v → F.Adj u w → ¬ F.Adj v w)
    (hdeg : ∀ v (N : Finset V), (∀ u ∈ N, F.Adj v u) → #N ≤ Δ)
    (hkill : ∀ u v, F.Adj u v → ∀ a, ∑ b : C, cf conf u v a b ≤ β * Fintype.card C)
    (hkill' : ∀ u v, F.Adj u v → ∀ b, ∑ a : C, cf conf u v a b ≤ β * Fintype.card C)
    {l : ℝ} (hl : l = Real.exp (-(2 * Δ * β)) / 2) (hineq : 2 * Δ * β ^ 2 ≤ l ^ 2) :
    ∀ n : ℕ, ∀ S : Finset V, #S = n → ∀ v, v ∉ S →
      l * cnt F conf S ≤ cnt F conf (insert v S) := by
  classical
  have hlpos : 0 < l := by rw [hl]; positivity
  have hq : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS v hv
  set s : ℝ := 2 * β * Fintype.card C with hs
  have hs0 : 0 ≤ s := by positivity
  let N : Finset V := {u ∈ S | F.Adj v u}
  have hNmem : ∀ u, u ∈ N ↔ u ∈ S ∧ F.Adj v u := by intro u; simp [N]
  have hNS : N ⊆ S := fun u hu => ((hNmem u).1 hu).1
  have hNadj : ∀ u ∈ N, F.Adj v u := fun u hu => ((hNmem u).1 hu).2
  have hNcard : (#N : ℝ) ≤ Δ := by exact_mod_cast hdeg v N hNadj
  have hNind : ∀ u ∈ N, ∀ w ∈ N, ¬ F.Adj u w := fun u hu w hw =>
    htri v u w (hNadj u hu) (hNadj w hw)
  have h1 := Finset.sum_le_sum fun (f : V → C) (_ : f ∈ univ) =>
    ind_insert_ge (F := F) (s := s) hsymm hNmem hv f
  rw [Finset.sum_sub_distrib, all_good hsymm hs0 hNS hv hNind] at h1
  -- the good neighbours
  have h2 : Real.exp (-(2 * Δ * β)) * cnt F conf S ≤
      ∑ f : V → C, ind F conf S f * ∏ u ∈ N, (1 - rho F conf s S v u f) := by
    have h3 : ∑ f : V → C, ind F conf S f * Real.exp (-∑ u ∈ N, 2 * rho F conf s S v u f) ≤
        ∑ f : V → C, ind F conf S f * ∏ u ∈ N, (1 - rho F conf s S v u f) := by
      refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _)
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun u _ => (Real.exp_pos _).le) fun u hu => ?_
      have := exp_le_one_sub (rho_nonneg (F := F) (conf := conf) (s := s) S v u f)
        (rho_le_half hβ (hkill' u v (hNadj u hu).symm) f)
      rwa [neg_mul] at this
    refine le_trans ?_ h3
    refine le_of_mul_le_mul_left ?_ hq
    rw [← sum_update v]
    unfold cnt
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    simp only [ind_update_notMem hv]
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _)
    refine jensen_exp univ _ ?_
    rw [Finset.sum_comm]
    calc ∑ u ∈ N, ∑ c : C, 2 * rho F conf s S v u (update f v c)
        ≤ ∑ u ∈ N, 2 * (β * Fintype.card C) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_rho hβ hv (hkill u v (hNadj u hu).symm) f) (by norm_num)
      _ = #N * (2 * (β * Fintype.card C)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * (2 * (β * Fintype.card C)) := mul_le_mul_of_nonneg_right hNcard (by positivity)
      _ = 2 * Δ * β * #(univ : Finset C) := by rw [Finset.card_univ]; ring
  -- the bad neighbours
  have h4 : ∑ f : V → C, ∑ u ∈ N, ind F conf S f * low F conf s S u f * cf conf u v (f u) (f v)
      ≤ Δ * (2 * β ^ 2 / l * cnt F conf S) := by
    rw [Finset.sum_comm]
    have h5 : ∀ u ∈ N, ∑ f : V → C, ind F conf S f * low F conf s S u f *
        cf conf u v (f u) (f v) ≤ 2 * β ^ 2 / l * cnt F conf S := by
      intro u hu
      have huv : u ≠ v := (hNadj u hu).ne'
      have huS := hNS hu
      have a1 : ∑ f : V → C, ind F conf S f * low F conf s S u f * cf conf u v (f u) (f v)
          ≤ β * ∑ f : V → C, ind F conf S f * low F conf s S u f := by
        refine le_of_mul_le_mul_left ?_ hq
        rw [← sum_update v, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        simp only [ind_update_notMem hv, low_update (Or.inl hv), update_self, update_of_ne huv]
        rw [← Finset.mul_sum, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (ind_nonneg _ _) (low_nonneg _ _ _ _))
        rw [mul_comm]
        exact hkill u v (hNadj u hu).symm (f u)
      have a2 := sum_low (F := F) hsymm huS hs0
      have a3 : l * cnt F conf (S.erase u) ≤ cnt F conf S := by
        have hlt : #(S.erase u) < n := by rw [← hS]; exact card_erase_lt_of_mem huS
        have := ih _ hlt (S.erase u) rfl u (notMem_erase u S)
        rwa [insert_erase huS] at this
      have a4 : ∑ f : V → C, ind F conf S f * low F conf s S u f
          ≤ 2 * β * cnt F conf (S.erase u) := by
        refine le_of_mul_le_mul_left ?_ hq
        refine a2.trans (le_of_eq ?_)
        rw [hs]; ring
      have a5 : cnt F conf (S.erase u) ≤ cnt F conf S / l := by
        rw [le_div_iff₀ hlpos]; linarith
      calc _ ≤ β * ∑ f : V → C, ind F conf S f * low F conf s S u f := a1
        _ ≤ β * (2 * β * (cnt F conf S / l)) :=
            mul_le_mul_of_nonneg_left (a4.trans
              (mul_le_mul_of_nonneg_left a5 (by positivity))) hβ
        _ = _ := by ring
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hNcard
      (mul_nonneg (by positivity) (cnt_nonneg _))
  have h6 : (Δ : ℝ) * (2 * β ^ 2 / l * cnt F conf S) ≤ l * cnt F conf S := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (cnt_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ hlpos]
    calc (Δ : ℝ) * (2 * β ^ 2) = 2 * Δ * β ^ 2 := by ring
      _ ≤ l ^ 2 := hineq
      _ = l * l := by ring
  have h7 : Real.exp (-(2 * Δ * β)) = 2 * l := by rw [hl]; ring
  rw [h7] at h2
  change _ ≤ cnt F conf (insert v S) at h1
  linarith

/-- **Colouring lemma.** A triangle-free graph of maximum degree `Δ`, where each colour of a point is
in conflict with at most a share `β` of the colours of each neighbour, has a colouring without
conflict when `8 Δ β² exp (4 Δ β) ≤ 1`. -/
theorem triangle_free_colouring (hsymm : ∀ u w a b, conf u w a b → conf w u b a) {β : ℝ}
    (hβ : 0 ≤ β) {Δ : ℕ} [Nonempty C]
    (htri : ∀ u v w, F.Adj u v → F.Adj u w → ¬ F.Adj v w)
    (hdeg : ∀ v (N : Finset V), (∀ u ∈ N, F.Adj v u) → #N ≤ Δ)
    (hkill : ∀ u v, F.Adj u v → ∀ a, ∑ b : C, cf conf u v a b ≤ β * Fintype.card C)
    (hineq : 8 * Δ * β ^ 2 * Real.exp (4 * Δ * β) ≤ 1) :
    ∃ f : V → C, ∀ u v, F.Adj u v → ¬ conf u v (f u) (f v) := by
  classical
  have hkill' : ∀ u v, F.Adj u v → ∀ b, ∑ a : C, cf conf u v a b ≤ β * Fintype.card C := by
    intro u v huv b
    refine le_trans (le_of_eq ?_) (hkill v u huv.symm b)
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold cf
    exact ite_iff ⟨hsymm _ _ _ _, hsymm _ _ _ _⟩
  set l : ℝ := Real.exp (-(2 * Δ * β)) / 2 with hl
  have hlpos : 0 < l := by rw [hl]; positivity
  have hineq' : 2 * Δ * β ^ 2 ≤ l ^ 2 := by
    have h1 : l ^ 2 * Real.exp (4 * Δ * β) = 1 / 4 := by
      rw [hl, div_pow, ← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add]
      have : ((2 : ℕ) : ℝ) * -(2 * Δ * β) + 4 * Δ * β = 0 := by push_cast; ring
      rw [this]; norm_num
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (4 * Δ * β))
    rw [h1]; linarith
  have hpos : ∀ S : Finset V, 0 < cnt F conf S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      unfold cnt ind
      simp only [notMem_empty, IsEmpty.forall_iff, implies_true, ite_true, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_pos (α := V → C)
    | insert v S hv iS =>
      have := cnt_step (F := F) hsymm hβ htri hdeg hkill hkill' hl hineq' _ S rfl v hv
      have h2 := mul_pos hlpos iS
      linarith
  have h := hpos univ
  unfold cnt at h
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  refine ⟨f, fun u v huv hc => ?_⟩
  unfold ind at hf
  have : ∀ u ∈ (univ : Finset V), Loc F conf univ u f (f u) := by
    by_contra hcon
    exact hf (ite_eq_right hcon)
  exact this u (mem_univ _) v (mem_univ _) huv hc

end Main

end AngRes
