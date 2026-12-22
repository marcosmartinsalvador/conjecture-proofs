import conjectures.steinitz_polynomial_grid.Tripods
import conjectures.steinitz_polynomial_grid.Network

/-! Section 6 of `PROOF.md`: masses and weights. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V} {ρ : Fin 3 → V → ℝ}
  {W : Wood S a ρ} {dep : V → ℕ} {cen : V → V} {reg : V → Finset V} {N : Fin 3 → V → ℕ} {D : ℕ}

/-- the centres of the tripods -/
noncomputable def Cn (a : Fin 3 → V) (cen : V → V) : Finset V := {v | Inner a v ∧ cen v = v}

theorem mem_Cn {v : V} : v ∈ Cn a cen ↔ Inner a v ∧ cen v = v := by simp [Cn]

/-- the corners of a tripod -/
noncomputable def Qs (a : Fin 3 → V) (cen : V → V) (v : V) : Finset V := {y | Inner a y ∧ cen y = v}

theorem mem_Qs {v y : V} : y ∈ Qs a cen v ↔ Inner a y ∧ cen y = v := by simp [Qs]

namespace Trip

variable (H : Trip W dep cen reg N D)
include H

theorem cen_mem {x : V} (hx : Inner a x) : cen x ∈ Cn a cen :=
  mem_Cn.2 ⟨H.cenI x hx, by
    have := (H.legc x hx 0 0 (H.Npos x hx 0)).2.1; rwa [Wood.pt_zero] at this⟩

theorem dep_cen {x : V} (hx : Inner a x) : dep (cen x) = dep x := by
  have := (H.legc x hx 0 0 (H.Npos x hx 0)).2.2; rwa [Wood.pt_zero] at this

theorem pt_mem {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t < N i v) : W.pt i v t ∈ Qs a cen v := by
  obtain ⟨h1, h2⟩ := mem_Cn.1 hv
  have := H.legc v h1 i t (by rwa [h2]); rw [h2] at this; exact mem_Qs.2 ⟨this.1, this.2.1⟩

theorem pos_N {v : V} (hv : v ∈ Cn a cen) (i : Fin 3) : 1 ≤ N i v := by
  obtain ⟨h1, h2⟩ := mem_Cn.1 hv; have := H.Npos v h1 i; rwa [h2] at this

theorem end_dep {v : V} (hv : v ∈ Cn a cen) (i : Fin 3) : dep (W.pt i v (N i v)) < dep v := by
  obtain ⟨h1, h2⟩ := mem_Cn.1 hv; have := H.endd v h1 i; rwa [h2] at this

theorem dep_Qs {v y : V} (hy : y ∈ Qs a cen v) : dep y = dep v := by
  obtain ⟨h1, h2⟩ := mem_Qs.1 hy; rw [← h2, H.dep_cen h1]

theorem end_nmem {v : V} (hv : v ∈ Cn a cen) (i : Fin 3) : W.pt i v (N i v) ∉ Qs a cen v := fun h => by
  have := H.end_dep hv i; rw [H.dep_Qs h] at this; exact lt_irrefl _ this

theorem pt_lt {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {s t : ℕ} (hst : s < t) (ht : t ≤ N i v) :
    Cone ρ i (W.pt i v s) (W.pt i v t) := by
  have h1 : Cone ρ i (W.pt i v s) (W.pt i v (s + 1)) := by
    rw [Wood.pt_succ]; exact (W.par_spec (mem_Qs.1 (H.pt_mem hv (by omega))).1 i).1
  rcases W.pt_mono i v (show s + 1 ≤ t by omega) with h | h
  · rwa [h] at h1
  · exact h1.trans h

theorem pt_inj {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {s t : ℕ} (hs : s ≤ N i v) (ht : t ≤ N i v)
    (h : W.pt i v s = W.pt i v t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · have := (H.pt_lt hv h1 ht).1; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := (H.pt_lt hv h1 hs).1; rw [h] at this; exact absurd this (lt_irrefl _)

theorem pt_leg {v : V} (hv : v ∈ Cn a cen) {i j : Fin 3} (hij : i ≠ j) {s t : ℕ} (hs : s ≤ N i v) (ht : t ≤ N j v)
    (h0 : 1 ≤ s) : W.pt i v s ≠ W.pt j v t := by
  intro h
  have h1 := H.pt_lt hv h0 hs
  rw [Wood.pt_zero] at h1
  by_cases ht0 : t = 0
  · subst ht0; rw [h, Wood.pt_zero] at h1; exact lt_irrefl _ h1.1
  · have h2 := H.pt_lt hv (Nat.pos_of_ne_zero ht0) ht
    rw [Wood.pt_zero, ← h] at h2; exact hij (h1.uniq h2)

theorem adj_pt {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t < N i v) :
    S.Adj (W.pt i v t) (W.pt i v (t + 1)) := by
  rw [Wood.pt_succ]; exact W.adj_par (mem_Qs.1 (H.pt_mem hv ht)).1 i

end Trip

noncomputable def deg (S : Sphere V) (x : V) : ℝ := ∑ y, if S.Adj x y then 1 else 0

theorem deg_nonneg (x : V) : 0 ≤ deg S x := sum_nonneg fun y _ => by split_ifs <;> norm_num

theorem sum_deg : ∑ x, deg S x + 12 = 6 * Fintype.card V := by
  have h : ∑ x, deg S x = (#{p : V × V | S.Adj p.1 p.2} : ℝ) := by
    unfold deg; rw [← sum_product', card_filter]; push_cast; rfl
  have hE : #{p : V × V | S.Adj p.1 p.2} + 12 = 6 * Fintype.card V := by
    have h := S.count
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [← h]; congr 1; symm
    refine card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht; simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨z, ht⟩
    · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' h
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at ht ht' h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, S.uniq ht ht'⟩
    · rintro ⟨x, y⟩ h; simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨z, hz⟩ := h; exact ⟨(x, y, z), by simpa using hz, rfl⟩
  rw [h]; exact_mod_cast hE

/-- masses -/
structure Mass (W : Wood S a ρ) (cen : V → V) (N : Fin 3 → V → ℕ) (m : V → ℝ) (M0 : ℝ) : Prop where
  eq : ∀ x, m x = 1 + deg S x + ∑ v ∈ Cn a cen, ∑ i, if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0
  sum_le : ∑ x, m x ≤ M0

noncomputable def mF (W : Wood S a ρ) (cen : V → V) (N : Fin 3 → V → ℕ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x => 1 + deg S x +
      ∑ v ∈ Cn a cen, ∑ i, if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, mF W cen N k y else 0

theorem mF_succ (k : ℕ) (x : V) : mF W cen N (k + 1) x = 1 + deg S x +
    ∑ v ∈ Cn a cen, ∑ i, if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, mF W cen N k y else 0 := rfl

theorem mF_nonneg (k : ℕ) (x : V) : 0 ≤ mF W cen N k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    refine add_nonneg (add_nonneg zero_le_one (deg_nonneg x)) (sum_nonneg fun v _ => sum_nonneg fun i _ => ?_)
    split_ifs
    · exact sum_nonneg fun y _ => ih y
    · exact le_rfl

theorem Trip.mF_stat (H : Trip W dep cen reg N D) : ∀ k x, D < dep x + k → mF W cen N (k + 1) x = mF W cen N k x := by
  intro k
  induction k with
  | zero => intro x h; have := H.le x; omega
  | succ k ih =>
    intro x h
    rw [mF_succ (k + 1), mF_succ k]
    congr 1
    refine sum_congr rfl fun v hv => sum_congr rfl fun i _ => ?_
    split_ifs with he
    · refine sum_congr rfl fun y hy => ih y ?_
      have h1 := H.end_dep hv i
      rw [he] at h1; rw [H.dep_Qs hy]; omega
    · rfl

theorem mF_sum_succ (k : ℕ) : ∑ x, mF W cen N (k + 1) x ≤ Fintype.card V + ∑ x, deg S x + 3 * ∑ y, mF W cen N k y := by
  have h1 : ∑ x, ∑ v ∈ Cn a cen, ∑ i, (if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, mF W cen N k y else 0) =
      ∑ v ∈ Cn a cen, 3 * ∑ y ∈ Qs a cen v, mF W cen N k y := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    simp
  have h2 : ∑ v ∈ Cn a cen, ∑ y ∈ Qs a cen v, mF W cen N k y ≤ ∑ y, mF W cen N k y := by
    rw [← sum_biUnion]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mF_nonneg k y
    · intro v _ w _ hvw
      simp only [Function.onFun]
      rw [disjoint_left]; intro y hy hy'
      exact hvw ((mem_Qs.1 hy).2.symm.trans (mem_Qs.1 hy').2)
  have h3 : ∑ x, mF W cen N (k + 1) x = (Fintype.card V + ∑ x, deg S x) +
      ∑ v ∈ Cn a cen, 3 * ∑ y ∈ Qs a cen v, mF W cen N k y := by
    simp only [mF_succ]; rw [sum_add_distrib, h1, sum_add_distrib]; simp
  rw [h3, ← mul_sum]; linarith

theorem mF_sum (k : ℕ) : ∑ x, mF W cen N k x + 7 * Fintype.card V ≤ 7 * Fintype.card V * 3 ^ k := by
  induction k with
  | zero => simp [mF]
  | succ k ih =>
    have h4 := sum_deg (S := S)
    have h5 := mF_sum_succ (W := W) (cen := cen) (N := N) k
    rw [pow_succ]
    have h0 : (0 : ℝ) ≤ Fintype.card V := by positivity
    linarith

theorem Trip.exists_mass (H : Trip W dep cen reg N D) :
    ∃ m, Mass W cen N m (7 * Fintype.card V * 3 ^ (D + 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = D + 1 := ⟨_, rfl⟩
  rw [← hk]
  refine ⟨mF W cen N k, fun x => ?_, ?_⟩
  · rw [← H.mF_stat k x (by omega), mF_succ]
  · have h1 := mF_sum (W := W) (cen := cen) (N := N) k
    have h0 : (0 : ℝ) ≤ 7 * Fintype.card V := by positivity
    linarith

noncomputable def mQ (a : Fin 3 → V) (cen : V → V) (m : V → ℝ) (v : V) : ℝ := ∑ y ∈ Qs a cen v, m y

/-- the mass used at place `t` of a leg -/
noncomputable def mA (W : Wood S a ρ) (cen : V → V) (N : Fin 3 → V → ℕ) (m : V → ℝ) (i : Fin 3) (v : V) (t : ℕ) : ℝ :=
  if t = 0 ∨ t = N i v then mQ a cen m v else m (W.pt i v t)

noncomputable def wt (W : Wood S a ρ) (cen : V → V) (N : Fin 3 → V → ℕ) (m : V → ℝ) (i : Fin 3) (v : V) (t : ℕ) : ℝ :=
  mQ a cen m v ^ 2 / (mA W cen N m i v t + mA W cen N m i v (t + 1))

/-- the weights -/
noncomputable def cW (W : Wood S a ρ) (cen : V → V) (N : Fin 3 → V → ℕ) (m : V → ℝ) (x y : V) : ℝ :=
  (if S.Adj x y then 1 else 0) + ∑ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t *
    ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then 1 else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0)

namespace Mass

variable {m : V → ℝ} {M0 : ℝ} (K : Mass W cen N m M0) (H : Trip W dep cen reg N D)
include K

theorem one_le (H : Trip W dep cen reg N D) (x : V) : 1 ≤ m x ∧ 0 < m x := by
  have hpos : ∀ d x, D ≤ dep x + d → 1 ≤ m x := by
    intro d
    induction d with
    | zero =>
      intro x h
      rw [K.eq x]
      have : ∑ v ∈ Cn a cen, ∑ i, (if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0) = 0 := by
        refine sum_eq_zero fun v hv => sum_eq_zero fun i _ => ?_
        rw [if_neg]; rintro rfl
        have := H.end_dep hv i; have := H.le v; omega
      rw [this]; linarith [deg_nonneg (S := S) x]
    | succ d ih =>
      intro x h
      rw [K.eq x]
      have : 0 ≤ ∑ v ∈ Cn a cen, ∑ i, (if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0) := by
        refine sum_nonneg fun v hv => sum_nonneg fun i _ => ?_
        split_ifs with he
        · refine sum_nonneg fun y hy => zero_le_one.trans (ih y ?_)
          have h1 := H.end_dep hv i; rw [he] at h1; rw [H.dep_Qs hy]; omega
        · exact le_rfl
      linarith [deg_nonneg (S := S) x]
  have := hpos D x (by omega)
  exact ⟨this, by linarith⟩

include H

theorem le_mQ {v y : V} (hy : y ∈ Qs a cen v) : m y ≤ mQ a cen m v :=
  single_le_sum (f := m) (fun y _ => (K.one_le H y).2.le) hy

theorem mQ_pos {v : V} (hv : v ∈ Cn a cen) : 1 ≤ mQ a cen m v :=
  (K.one_le H v).1.trans (K.le_mQ H (mem_Qs.2 (mem_Cn.1 hv)))

theorem le_M0 (x : V) : m x ≤ M0 :=
  (single_le_sum (f := m) (fun y _ => (K.one_le H y).2.le) (mem_univ x)).trans K.sum_le

theorem mQ_le (v : V) : mQ a cen m v ≤ M0 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (K.one_le H y).2.le).trans K.sum_le

theorem end_le {v : V} (hv : v ∈ Cn a cen) (i : Fin 3) : mQ a cen m v ≤ m (W.pt i v (N i v)) := by
  rw [K.eq]
  have h0 : ∀ v ∈ Cn a cen, ∀ i x, 0 ≤ (if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0) := by
    intro v _ i x; split_ifs
    · exact sum_nonneg fun y _ => (K.one_le H y).2.le
    · exact le_rfl
  have h1 := single_le_sum (f := fun u => ∑ j, if W.pt j u (N j u) = W.pt i v (N i v) then ∑ y ∈ Qs a cen u, m y else 0)
    (fun u hu => sum_nonneg fun j _ => h0 u hu j _) hv
  have h2 := single_le_sum (f := fun j => if W.pt j v (N j v) = W.pt i v (N i v) then ∑ y ∈ Qs a cen v, m y else 0)
    (fun j _ => h0 v hv j _) (mem_univ i)
  simp only [if_true] at h2
  have := deg_nonneg (S := S) (W.pt i v (N i v))
  unfold mQ; linarith

theorem mA_bounds {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t ≤ N i v) :
    1 ≤ mA W cen N m i v t ∧ mA W cen N m i v t ≤ mQ a cen m v := by
  unfold mA
  split_ifs with h
  · exact ⟨K.mQ_pos H hv, le_rfl⟩
  · push Not at h
    exact ⟨(K.one_le H _).1, K.le_mQ H (H.pt_mem hv (by omega))⟩

theorem wt_pos {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t < N i v) : 0 < wt W cen N m i v t := by
  have h1 := (K.mA_bounds H hv ht.le).1
  have h2 := (K.mA_bounds H hv (i := i) (t := t + 1) ht).1
  have := K.mQ_pos H hv
  unfold wt; positivity

theorem wt_first {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} : wt W cen N m i v 0 ≤ mQ a cen m v := by
  have h2 := (K.mA_bounds H hv (i := i) (t := 0 + 1) (H.pos_N hv i)).1
  have h3 := K.mQ_pos H hv
  have h1 : mA W cen N m i v 0 = mQ a cen m v := by simp [mA]
  unfold wt; rw [h1, div_le_iff₀ (by positivity)]; nlinarith

theorem wt_last {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t + 1 = N i v) :
    wt W cen N m i v t ≤ mQ a cen m v := by
  have h2 := (K.mA_bounds H hv (i := i) (t := t) (by omega)).1
  have h3 := K.mQ_pos H hv
  have h1 : mA W cen N m i v (t + 1) = mQ a cen m v := by simp [mA, ht]
  unfold wt; rw [h1, div_le_iff₀ (by positivity)]; nlinarith

theorem wt_inv {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t < N i v) :
    1 / wt W cen N m i v t = (mA W cen N m i v t + mA W cen N m i v (t + 1)) / mQ a cen m v ^ 2 := by
  unfold wt; rw [one_div_div]

/-- (6.3) -/
theorem res_ge {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t + 1 < N i v) :
    m (W.pt i v (t + 1)) / mQ a cen m v ^ 2 ≤ 1 / wt W cen N m i v t := by
  rw [K.wt_inv H hv (by omega)]
  have h1 := (K.mA_bounds H hv (i := i) (t := t) (by omega)).1
  have h2 : mA W cen N m i v (t + 1) = m (W.pt i v (t + 1)) := by
    unfold mA; rw [if_neg (by omega)]
  have := K.mQ_pos H hv
  rw [h2]; gcongr; linarith

/-- (6.1) -/
theorem res_sum {v : V} (hv : v ∈ Cn a cen) (i : Fin 3) :
    ∑ t ∈ range (N i v), 1 / wt W cen N m i v t ≤ 4 / mQ a cen m v := by
  have hm := K.mQ_pos H hv
  have hN := H.pos_N hv i
  obtain ⟨n, hn⟩ : ∃ n, N i v = n + 1 := ⟨N i v - 1, by omega⟩
  have hin : ∑ t ∈ range n, mA W cen N m i v (t + 1) ≤ mQ a cen m v := by
    have h1 : ∑ t ∈ range n, mA W cen N m i v (t + 1) = ∑ y ∈ (range n).image (fun t => W.pt i v (t + 1)), m y := by
      rw [sum_image]
      · refine sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        unfold mA; rw [if_neg (by omega)]
      · intro s hs t ht h
        have hs := mem_range.1 (mem_coe.1 hs); have ht := mem_range.1 (mem_coe.1 ht)
        have := H.pt_inj hv (i := i) (s := s + 1) (t := t + 1) (by omega) (by omega) h; omega
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => (K.one_le H y).2.le
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
    rw [mem_range] at ht
    exact H.pt_mem hv (by omega)
  have h0 : mA W cen N m i v 0 = mQ a cen m v := by simp [mA]
  have h1 : mA W cen N m i v (n + 1) = mQ a cen m v := by simp [mA, hn]
  rw [sum_congr rfl fun t ht => K.wt_inv H hv (mem_range.1 ht), ← sum_div, sum_add_distrib, hn,
    sum_range_succ', sum_range_succ (fun t => mA W cen N m i v (t + 1)), h0, h1, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem wt_nonneg {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t ∈ range (N i v)) :
    0 ≤ wt W cen N m i v t := (K.wt_pos H hv (mem_range.1 ht)).le

theorem cW_wt : S.Wt (cW W cen N m) := by
  have hnn : ∀ x y, 0 ≤ ∑ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t *
      ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then 1 else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) :=
    fun x y => sum_nonneg fun v hv => sum_nonneg fun i _ => sum_nonneg fun t ht =>
      mul_nonneg (K.wt_nonneg H hv ht) (by split_ifs <;> norm_num)
  refine ⟨fun x y => ?_, fun {x y} h => ?_, fun {x y} h => ?_⟩
  · unfold cW
    congr 1
    · congr 1; exact propext ⟨Adj.symm, Adj.symm⟩
    · exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => by rw [add_comm (ite _ _ _)]
  · unfold cW; rw [if_pos h]; linarith [hnn x y]
  · unfold cW; rw [if_neg h, zero_add]
    refine sum_eq_zero fun v hv => sum_eq_zero fun i _ => sum_eq_zero fun t ht => ?_
    have := H.adj_pt hv (mem_range.1 ht)
    rw [if_neg, if_neg]; · ring
    · rintro ⟨rfl, rfl⟩; exact h this.symm
    · rintro ⟨rfl, rfl⟩; exact h this

theorem wt_le_cW {v : V} (hv : v ∈ Cn a cen) {i : Fin 3} {t : ℕ} (ht : t < N i v) :
    wt W cen N m i v t ≤ cW W cen N m (W.pt i v t) (W.pt i v (t + 1)) := by
  have hnn : ∀ v ∈ Cn a cen, ∀ i, ∀ t ∈ range (N i v), ∀ x y, 0 ≤ wt W cen N m i v t *
      ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then (1 : ℝ) else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) :=
    fun v hv i t ht x y => mul_nonneg (K.wt_nonneg H hv ht) (by split_ifs <;> norm_num)
  set x := W.pt i v t; set y := W.pt i v (t + 1)
  have h1 := single_le_sum (f := fun u => ∑ j, ∑ s ∈ range (N j u), wt W cen N m j u s *
      ((if x = W.pt j u s ∧ y = W.pt j u (s + 1) then (1 : ℝ) else 0) + if y = W.pt j u s ∧ x = W.pt j u (s + 1) then 1 else 0))
    (fun u hu => sum_nonneg fun j _ => sum_nonneg fun s hs => hnn u hu j s hs x y) hv
  have h2 := single_le_sum (f := fun j => ∑ s ∈ range (N j v), wt W cen N m j v s *
      ((if x = W.pt j v s ∧ y = W.pt j v (s + 1) then (1 : ℝ) else 0) + if y = W.pt j v s ∧ x = W.pt j v (s + 1) then 1 else 0))
    (fun j _ => sum_nonneg fun s hs => hnn v hv j s hs x y) (mem_univ i)
  have h3 := single_le_sum (f := fun s => wt W cen N m i v s *
      ((if x = W.pt i v s ∧ y = W.pt i v (s + 1) then (1 : ℝ) else 0) + if y = W.pt i v s ∧ x = W.pt i v (s + 1) then 1 else 0))
    (fun s hs => hnn v hv i s hs x y) (mem_range.2 ht)
  have h4 : wt W cen N m i v t ≤ wt W cen N m i v t *
      ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then (1 : ℝ) else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) := by
    rw [if_pos ⟨rfl, rfl⟩]
    have := K.wt_pos H hv ht
    split_ifs <;> linarith
  have h5 : (0 : ℝ) ≤ if S.Adj x y then 1 else 0 := by split_ifs <;> norm_num
  unfold cW; linarith

/-- The energy of a function that lives on one tripod. -/
theorem energy_le {v0 : V} (hv0 : v0 ∈ Cn a cen) {φ : V → ℝ} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hs : ∀ x, φ x ≠ 0 → x ∈ Qs a cen v0) :
    En (cW W cen N m) φ ≤ mQ a cen m v0 +
      ∑ i, ∑ t ∈ range (N i v0), wt W cen N m i v0 t * (φ (W.pt i v0 t) - φ (W.pt i v0 (t + 1))) ^ 2 := by
  have hs' : ∀ x, x ∉ Qs a cen v0 → φ x = 0 := fun x hx => by by_contra h; exact hx (hs x h)
  -- the energy, edge by edge
  have e1 : En (cW W cen N m) φ = (∑ x, ∑ y, (if S.Adj x y then 1 else 0) * (φ x - φ y) ^ 2) / 2 +
      ∑ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t * (φ (W.pt i v t) - φ (W.pt i v (t + 1))) ^ 2 := by
    have h2 : ∀ (w : ℝ) (p q : V), ∑ x, ∑ y, w * ((if x = p ∧ y = q then 1 else 0) + if y = p ∧ x = q then 1 else 0) *
        (φ x - φ y) ^ 2 = 2 * (w * (φ p - φ q) ^ 2) := by
      intro w p q
      have : ∀ x y, w * ((if x = p ∧ y = q then 1 else 0) + if y = p ∧ x = q then 1 else 0) * (φ x - φ y) ^ 2 =
          (if x = p then if y = q then w * (φ x - φ y) ^ 2 else 0 else 0) +
          (if x = q then if y = p then w * (φ x - φ y) ^ 2 else 0 else 0) := by
        intro x y
        simp only [ite_and]
        split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero]
      ring
    have h3 : ∑ x, ∑ y, (∑ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t *
        ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then 1 else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0)) *
        (φ x - φ y) ^ 2 =
        ∑ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), 2 * (wt W cen N m i v t * (φ (W.pt i v t) - φ (W.pt i v (t + 1))) ^ 2) := by
      simp only [sum_mul]
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
      exact sum_congr rfl fun t _ => h2 _ _ _
    unfold En cW
    simp only [add_mul, sum_add_distrib]
    rw [h3, add_div]
    simp only [← mul_sum]; ring
  -- the first part
  have e2 : (∑ x, ∑ y, (if S.Adj x y then 1 else 0) * (φ x - φ y) ^ 2) / 2 ≤ ∑ x ∈ Qs a cen v0, deg S x := by
    have h3 : ∀ x y, (if S.Adj x y then (1 : ℝ) else 0) * (φ x - φ y) ^ 2 ≤
        (if x ∈ Qs a cen v0 then if S.Adj x y then 1 else 0 else 0) +
        (if y ∈ Qs a cen v0 then if S.Adj y x then 1 else 0 else 0) := by
      intro x y
      by_cases hxy : S.Adj x y
      · simp only [hxy, hxy.symm, if_true, one_mul]
        have b1 := h0 x; have b2 := h0 y; have b3 := h1 x; have b4 := h1 y
        by_cases hx : x ∈ Qs a cen v0 <;> by_cases hy : y ∈ Qs a cen v0 <;>
          simp only [hx, hy, if_true, if_false]
        · nlinarith
        · nlinarith
        · nlinarith
        · rw [hs' x hx, hs' y hy]; norm_num
      · have : ¬S.Adj y x := fun h => hxy h.symm
        simp [hxy, this]
    have h4 : ∑ x, ∑ y, (if x ∈ Qs a cen v0 then if S.Adj x y then (1 : ℝ) else 0 else 0) = ∑ x ∈ Qs a cen v0, deg S x := by
      rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ Qs a cen v0)]
      rw [sum_congr rfl fun x hx => sum_congr rfl fun y _ => if_pos (mem_filter.1 hx).2,
        sum_congr (s₁ := univ.filter fun x => ¬x ∈ Qs a cen v0) rfl fun x hx => sum_congr rfl fun y _ => if_neg (mem_filter.1 hx).2]
      simp only [sum_const_zero, add_zero]
      refine sum_congr ?_ fun x _ => rfl
      ext x; simp
    have h5 := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => h3 x y
    simp only [sum_add_distrib] at h5
    rw [h4, sum_comm (f := fun x y => if y ∈ Qs a cen v0 then if S.Adj y x then (1 : ℝ) else 0 else 0), h4] at h5
    linarith
  -- the other tripods
  have e3 : ∑ v ∈ (Cn a cen).erase v0, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t *
      (φ (W.pt i v t) - φ (W.pt i v (t + 1))) ^ 2 ≤
      ∑ x ∈ Qs a cen v0, ∑ v ∈ Cn a cen, ∑ i, if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0 := by
    rw [sum_comm (s := Qs a cen v0)]
    refine (sum_le_sum (g := fun v => ∑ x ∈ Qs a cen v0, ∑ i, if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0)
      fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun v _ _ => ?_)
    · obtain ⟨hne, hv⟩ := mem_erase.1 hv
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite_eq]
      have hin : ∀ t, t < N i v → φ (W.pt i v t) = 0 := fun t ht => hs' _ fun h =>
        hne ((mem_Qs.1 (H.pt_mem hv ht)).2.symm.trans (mem_Qs.1 h).2)
      obtain ⟨n, hn⟩ : ∃ n, N i v = n + 1 := ⟨N i v - 1, by have := H.pos_N hv i; omega⟩
      rw [hn, sum_range_succ, sum_eq_zero, zero_add, hin n (by omega), ← hn]
      · split_ifs with he
        · have b1 := h0 (W.pt i v (N i v)); have b2 := h1 (W.pt i v (N i v))
          have b3 := K.wt_last H hv hn.symm
          have b4 := K.wt_pos H hv (i := i) (t := n) (by omega)
          have b5 : (0 - φ (W.pt i v (N i v))) ^ 2 ≤ 1 := by nlinarith
          exact (mul_le_mul_of_nonneg_left b5 b4.le).trans (by rw [mul_one]; exact b3)
        · rw [hs' _ he]; simp
      · intro t ht
        rw [mem_range] at ht
        rw [hin t (by omega), hin (t + 1) (by omega)]; ring
    · refine sum_nonneg fun x _ => sum_nonneg fun i _ => ?_
      split_ifs
      · exact sum_nonneg fun y _ => (K.one_le H y).2.le
      · exact le_rfl
  have e4 : mQ a cen m v0 = ∑ x ∈ Qs a cen v0, (1 + deg S x) +
      ∑ x ∈ Qs a cen v0, ∑ v ∈ Cn a cen, ∑ i, if W.pt i v (N i v) = x then ∑ y ∈ Qs a cen v, m y else 0 := by
    unfold mQ; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => K.eq x
  have e5 : ∑ x ∈ Qs a cen v0, deg S x ≤ ∑ x ∈ Qs a cen v0, (1 + deg S x) :=
    sum_le_sum fun x _ => by linarith
  rw [e1, ← sum_erase_add _ _ hv0]
  linarith

/-- all weights are bounded -/
theorem cW_le (x y : V) : cW W cen N m x y ≤ 1 + 6 * Fintype.card V * M0 ^ 3 := by
  have hM : 1 ≤ M0 := (K.one_le H x).1.trans (K.le_M0 H x)
  have h1 : (if S.Adj x y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 : ∀ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t * ((if x = W.pt i v t ∧ y = W.pt i v (t + 1)
      then (1 : ℝ) else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) ≤ 6 * M0 ^ 3 := by
    intro v hv
    have hq := K.mQ_pos H hv
    have hq' := K.mQ_le H v
    have h3 : ∀ i, ∑ t ∈ range (N i v), wt W cen N m i v t * ((if x = W.pt i v t ∧ y = W.pt i v (t + 1)
        then (1 : ℝ) else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) ≤ M0 * (2 * M0 ^ 2) := by
      intro i
      have h4 : ∀ t ∈ range (N i v), wt W cen N m i v t * ((if x = W.pt i v t ∧ y = W.pt i v (t + 1)
          then (1 : ℝ) else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) ≤ 2 * M0 ^ 2 := by
        intro t ht
        have b1 := (K.mA_bounds H hv (mem_range.1 ht).le).1
        have b2 := (K.mA_bounds H hv (i := i) (t := t + 1) (mem_range.1 ht)).1
        have b3 : wt W cen N m i v t ≤ M0 ^ 2 := by
          unfold wt; rw [div_le_iff₀ (by positivity)]
          have : mQ a cen m v ^ 2 ≤ M0 ^ 2 := by gcongr
          nlinarith [sq_nonneg M0]
        have b4 := K.wt_nonneg H hv ht
        have b5 : ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then (1 : ℝ) else 0) +
            if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) ≤ 2 := by split_ifs <;> norm_num
        calc _ ≤ wt W cen N m i v t * 2 := mul_le_mul_of_nonneg_left b5 b4
          _ ≤ _ := by linarith
      have h5 : (N i v : ℝ) ≤ M0 := by
        refine le_trans ?_ hq'
        have : (N i v : ℝ) = ∑ y ∈ (range (N i v)).image (fun t => W.pt i v t), 1 := by
          rw [sum_const, card_image_of_injOn]
          · simp
          · intro s hs t ht h
            have hs := mem_range.1 (mem_coe.1 hs); have ht := mem_range.1 (mem_coe.1 ht)
            exact H.pt_inj hv hs.le ht.le h
        rw [this]
        refine (sum_le_sum fun y _ => (K.one_le H y).1).trans
          (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => (K.one_le H y).2.le)
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
        exact H.pt_mem hv (mem_range.1 ht)
      refine (sum_le_sum h4).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    refine (sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin]; ring
  have h6 : (#(Cn a cen) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  unfold cW
  refine add_le_add h1 ((sum_le_sum h2).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have : (0 : ℝ) ≤ 6 * M0 ^ 3 := by positivity
  nlinarith

end Mass

end Sphere

end PolyhedraGrid
