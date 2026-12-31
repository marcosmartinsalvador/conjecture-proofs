import conjectures.shuffle_sorting.Benes
import conjectures.shuffle_sorting.Net

/-! What can be done in `T` passes on `2 ^ d` wires, the wires in their binary order. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- The number written in binary, the last bit the most significant. -/
def num : (k : ℕ) → V k → ℕ
  | 0, _ => 0
  | k + 1, v => num k (Fin.init v) + if v (Fin.last k) then 2 ^ k else 0

lemma num_lt : ∀ (k : ℕ) (v : V k), num k v < 2 ^ k
  | 0, _ => by simp [num]
  | k + 1, v => by
    have := num_lt k (Fin.init v)
    simp only [num, pow_succ]; split <;> omega

lemma num_inj : ∀ (k : ℕ) (u v : V k), num k u = num k v → u = v
  | 0, _, _, _ => Subsingleton.elim _ _
  | k + 1, u, v, h => by
    have h1 := num_lt k (Fin.init u)
    have h2 := num_lt k (Fin.init v)
    simp only [num] at h
    have h3 : u (Fin.last k) = v (Fin.last k) := by
      cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k) <;> simp [hu, hv] at h ⊢ <;> omega
    rw [h3] at h
    have h4 := num_inj k _ _ (Nat.add_right_cancel h)
    rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, h3, h4]

/-- Words as numbers. -/
noncomputable def bin (k : ℕ) : V k ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (fun v => ⟨num k v, num_lt k v⟩) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun u v h => num_inj k u v (by simpa using h), by simp⟩)

@[simp] lemma bin_val {k : ℕ} (v : V k) : (bin k v : ℕ) = num k v := rfl

/-- A butterfly sorts contents whose zeros form an interval of a circle. -/
lemma bf_cyc : ∀ (k : ℕ) (x : V k → Bool) (a l : ℕ), (∀ v, x v = false ↔ (num k v + a) % 2 ^ k < l) →
    ∀ v, bf k x v = false ↔ num k v < l
  | 0, x, a, l, h, v => by simpa [num, bf, Nat.mod_one] using h v
  | k + 1, x, a, l, h, v => by
    have hH : 0 < 2 ^ k := by positivity
    have h0 := num_lt k (Fin.init v)
    have h1 : ∀ u : V k, x (Fin.snoc u false) = false ↔ (num k u + a) % (2 ^ k * 2) < l := fun u => by
      rw [h, ← pow_succ]; simp [num]
    have h2 : ∀ u : V k, x (Fin.snoc u true) = false ↔ (num k u + 2 ^ k + a) % (2 ^ k * 2) < l := fun u => by
      rw [h, ← pow_succ]; simp [num]
    have h3 : ∀ m, (m % (2 ^ k * 2) = m % 2 ^ k ∧ (m + 2 ^ k) % (2 ^ k * 2) = m % 2 ^ k + 2 ^ k) ∨
        (m % (2 ^ k * 2) = m % 2 ^ k + 2 ^ k ∧ (m + 2 ^ k) % (2 ^ k * 2) = m % 2 ^ k) := by
      intro m
      generalize 2 ^ k = H at hH ⊢
      have e1 := Nat.div_add_mod m H
      have e2 := Nat.mod_lt m hH
      rcases Nat.even_or_odd' (m / H) with ⟨c, hc | hc⟩
      · left
        rw [hc] at e1
        constructor
        · rw [show m = m % H + H * 2 * c by linarith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [show m % H + H * 2 * c = m % H + H * (2 * c) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]
        · rw [show m + H = (m % H + H) + H * 2 * c by linarith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · right
        rw [hc] at e1
        constructor
        · rw [show m = (m % H + H) + H * 2 * c by linarith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [show m % H + H + H * 2 * c = m % H + H * (2 * c + 1) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]
        · rw [show m + H = m % H + H * 2 * (c + 1) by linarith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [bf, num]
    cases hv : v (Fin.last k)
    · rw [bf_cyc k _ a (min l (2 ^ k)) (fun u => ?_)]
      · simp; omega
      · have h4 := h3 (num k u + a)
        have h5 := h1 u
        have h6 := h2 u
        rw [show num k u + 2 ^ k + a = num k u + a + 2 ^ k by ring] at h6
        have h7 := Nat.mod_lt (num k u + a) hH
        have h8 : cmp false (x (Fin.snoc u false)) (x (Fin.snoc u true)) = false ↔ (x (Fin.snoc u false) = false ∨ x (Fin.snoc u true) = false) := by
          generalize x (Fin.snoc u false) = p
          generalize x (Fin.snoc u true) = q
          revert p q; decide
        rw [h8, h5, h6]
        rcases h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> omega
    · rw [bf_cyc k _ a (l - 2 ^ k) (fun u => ?_)]
      · simp; omega
      · have h4 := h3 (num k u + a)
        have h5 := h1 u
        have h6 := h2 u
        rw [show num k u + 2 ^ k + a = num k u + a + 2 ^ k by ring] at h6
        have h7 := Nat.mod_lt (num k u + a) hH
        have h8 : cmp true (x (Fin.snoc u false)) (x (Fin.snoc u true)) = false ↔ (x (Fin.snoc u false) = false ∧ x (Fin.snoc u true) = false) := by
          generalize x (Fin.snoc u false) = p
          generalize x (Fin.snoc u true) = q
          revert p q; decide
        rw [h8, h5, h6]
        rcases h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> omega

/-- `L` is done by `T` passes. -/
def Real (d T : ℕ) (L : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool) : Prop :=
  ∃ l : List (Ops d), l.length = T ∧ ∀ x, runP l (x ∘ bin d) = L x ∘ bin d

lemma Real.id (d : ℕ) : Real d 0 _root_.id := ⟨[], rfl, fun _ => rfl⟩

lemma Real.comp {d T T' : ℕ} {L L' : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool} (h : Real d T L) (h' : Real d T' L') :
    Real d (T + T') (L' ∘ L) := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h3, h4⟩ := h'
  exact ⟨l ++ l', by simp [h1, h3], fun x => by rw [runP_append, h2, h4]; rfl⟩

lemma Real.keep (d T : ℕ) : Real d T _root_.id := by
  refine ⟨List.replicate T (allOps .keep d), by simp, fun x => ?_⟩
  induction T with
  | zero => rfl
  | succ T ih => rw [List.replicate_succ, runP_cons, gb_keep, ih]

lemma Real.pad {d T T' : ℕ} {L : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool} (h : Real d T L) (hT : T ≤ T') : Real d T' L := by
  have := h.comp (Real.keep d (T' - T))
  rwa [Nat.add_sub_cancel' hT] at this

lemma Real.zr {d T : ℕ} {L : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool} (h : Real d T L) (x : Fin (2 ^ d) → Bool) :
    ShuffleSort.zr (L x) = ShuffleSort.zr x := by
  obtain ⟨l, _, h2⟩ := h
  rw [← zr_comp (bin d) (L x), ← h2, zr_runP, zr_comp]

/-- Many problems side by side, with any arrangement before and after. -/
lemma Real.par {d k T : ℕ} {C : Type} [Fintype C] (e e' : Fin (2 ^ d) ≃ C × Fin (2 ^ k))
    {L : C → (Fin (2 ^ k) → Bool) → Fin (2 ^ k) → Bool} (h : ∀ c, Real k T (L c)) :
    Real d (T + 16) (fun x w => L (e' w).1 (fun u => x (e.symm ((e' w).1, u))) (e' w).2) := by
  classical
  have hc : 2 ^ d = Fintype.card C * 2 ^ k := by simpa using Fintype.card_congr e
  have hkd : k ≤ d := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 ⟨Fintype.card C, by rw [hc]; ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, d = k + r := ⟨d - k, by omega⟩
  have hC : Fintype.card (V r) = Fintype.card C := by
    rw [pow_add, mul_comm] at hc
    simpa using Nat.eq_of_mul_eq_mul_right (by positivity) hc
  let a : V r ≃ C := Fintype.equivOfCardEq hC
  let E : V (k + r) ≃ C × Fin (2 ^ k) := (splitE k r).trans (Equiv.prodCongr a (bin k))
  choose l hl hr using h
  obtain ⟨M, hM, hMr⟩ := runP_par k r T (fun q => l (a q)) (fun q => hl _)
  obtain ⟨p1, h1, h1'⟩ := perm_in_eight (((E.trans e.symm).trans (bin (k + r)).symm : V (k + r) ≃ V (k + r)) : V (k + r) → V (k + r)) (Equiv.injective _)
  obtain ⟨p2, h2, h2'⟩ := perm_in_eight ((((bin (k + r)).trans e').trans E.symm : V (k + r) ≃ V (k + r)) : V (k + r) → V (k + r)) (Equiv.injective _)
  refine ⟨p1 ++ (M ++ p2), by simp [h1, h2, hM]; ring, fun x => ?_⟩
  funext v
  rw [runP_append, runP_append, h2', h1']
  simp only [Function.comp, Equiv.trans_apply]
  rw [hMr]
  have hE : ∀ c j, E.symm (c, j) = (splitE k r).symm (a.symm c, (bin k).symm j) := fun c j => rfl
  have hE' : ∀ c u, E ((splitE k r).symm (c, u)) = (a c, bin k u) := fun c u => by simp [E]
  rcases h3 : e' (bin (k + r) v) with ⟨c, j⟩
  simp only [hE, Equiv.apply_symm_apply]
  have h6 : (fun u => ((x ∘ ⇑(bin (k + r))) ∘ ⇑((E.trans e.symm).trans (bin (k + r)).symm)) ((splitE k r).symm (a.symm c, u))) =
      fun u => x (e.symm (c, bin k u)) := by
    funext u
    simp only [Function.comp, Equiv.trans_apply, hE', Equiv.apply_symm_apply]
  rw [h6]
  have h4 := congrFun (hr c (fun u => x (e.symm (c, u)))) ((bin k).symm j)
  simp only [Function.comp_def, Equiv.apply_symm_apply] at h4
  exact h4

lemma Real.perm {d : ℕ} (σ : Fin (2 ^ d) ≃ Fin (2 ^ d)) : Real d 8 (fun x => x ∘ σ) := by
  obtain ⟨p, h1, h2⟩ := perm_in_eight (((bin d).trans (σ.trans (bin d).symm) : V d ≃ V d) : V d → V d) (Equiv.injective _)
  exact ⟨p, h1, fun x => by rw [h2]; funext v; simp⟩

/-- A round takes seventeen passes. -/
lemma Basic.real {d K : ℕ} {F : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool} (h : Basic K F) : Real d 17 F := by
  obtain ⟨C, _, e, e', o, hF⟩ := h
  let b : C × V K ≃ C × Fin (2 ^ K) := Equiv.prodCongr (Equiv.refl _) (bin K)
  have h1 : ∀ c, Real K 1 (fun x => gb K (o c) (x ∘ bin K) ∘ (bin K).symm) := fun c => ⟨[o c], rfl, fun x => by
    funext v; simp⟩
  have h2 := Real.par (e.trans b) (e'.trans b) h1
  convert h2 using 1
  funext x w
  rw [hF]
  simp only [Function.comp_def, b, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Prod.map,
    Equiv.symm_apply_apply, Equiv.refl_apply, Equiv.refl_symm]

lemma Net.real {d K T : ℕ} {F : (Fin (2 ^ d) → Bool) → Fin (2 ^ d) → Bool} (h : Net K T F) : Real d (17 * T) F := by
  induction h with
  | nil => exact Real.id d
  | cons _ hG ih => exact (ih.comp hG.real)

lemma exists_cut (g : ℕ → Bool) : ∀ s : ℕ, (∀ i j, i ≤ j → j < s → g i ≤ g j) → ∃ p ≤ s, ∀ j < s, g j = false ↔ j < p
  | 0, _ => ⟨0, le_rfl, by simp⟩
  | s + 1, h => by
    obtain ⟨p, hp, h1⟩ := exists_cut g s (fun i j hij hj => h i j hij (by omega))
    by_cases h2 : g s = false
    · refine ⟨s + 1, le_rfl, fun j hj => ⟨fun _ => hj, fun _ => ?_⟩⟩
      have := h j s (by omega) (by omega)
      rw [h2] at this
      exact Bool.eq_false_of_le_false this
    · refine ⟨p, by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h3 | rfl
      · exact h1 j h3
      · exact ⟨fun h => absurd h h2, fun h => by omega⟩

/-- Two sorted pieces are merged in nine passes. -/
theorem merge_real (k s : ℕ) (hs : s ≤ 2 ^ k) : ∃ L, Real k 9 L ∧ ∀ x : Fin (2 ^ k) → Bool,
    (∀ i j : Fin (2 ^ k), i ≤ j → (j : ℕ) < s → x i ≤ x j) → (∀ i j : Fin (2 ^ k), i ≤ j → s ≤ (i : ℕ) → x i ≤ x j) → Monotone (L x) := by
  let σf : Fin (2 ^ k) → Fin (2 ^ k) := fun j => if h : (j : ℕ) < s then j else ⟨2 ^ k - 1 - (j - s), by omega⟩
  have hσ : Function.Involutive σf := by
    intro j
    have := j.2
    simp only [σf]
    split_ifs with h1 h2 <;> first | rfl | (simp only at h2; omega) | (ext; simp only; omega)
  let σ : Fin (2 ^ k) ≃ Fin (2 ^ k) := hσ.toPerm
  have h1 : Real k 1 (fun x => bf k (x ∘ bin k) ∘ (bin k).symm) := ⟨[allOps .minmax k], rfl, fun x => by
    funext v; simp [gb_minmax]⟩
  refine ⟨_, (Real.perm σ).comp h1, fun x hx1 hx2 => ?_⟩
  obtain ⟨p, hp, hp'⟩ := exists_cut (fun i => if h : i < 2 ^ k then x ⟨i, h⟩ else true) s (fun i j hij hj => by
    have h3 : j < 2 ^ k := by omega
    have h4 : i < 2 ^ k := by omega
    simp only [h3, h4, dite_true]
    exact hx1 _ _ hij hj)
  obtain ⟨q, hq, hq'⟩ := exists_cut (fun i => if h : s + i < 2 ^ k then x ⟨s + i, h⟩ else true) (2 ^ k - s) (fun i j hij hj => by
    have h3 : s + j < 2 ^ k := by omega
    have h4 : s + i < 2 ^ k := by omega
    simp only [h3, h4, dite_true]
    exact hx2 _ _ (by simp only [Fin.mk_le_mk]; omega) (by simp))
  have h5 : ∀ v, bf k ((x ∘ σ) ∘ bin k) v = false ↔ num k v < p + q := by
    refine bf_cyc k _ q (p + q) (fun v => ?_)
    have hv := num_lt k v
    have hσv : ((x ∘ σ) ∘ bin k) v = x (σf (bin k v)) := rfl
    rw [hσv]
    by_cases h6 : num k v < s
    · have h7 : σf (bin k v) = bin k v := by simp [σf, h6]
      rw [h7]
      have h8 := hp' _ h6
      simp only [hv, dite_true] at h8
      rw [show x (bin k v) = x ⟨num k v, hv⟩ from rfl, h8]
      by_cases h9 : num k v + q < 2 ^ k
      · rw [Nat.mod_eq_of_lt h9]; omega
      · omega
    · have h7 : σf (bin k v) = ⟨s + (2 ^ k - 1 - num k v), by omega⟩ := by
        ext
        have h12 : ¬ ((bin k v : ℕ) < s) := h6
        have h13 : σf (bin k v) = ⟨2 ^ k - 1 - ((bin k v : ℕ) - s), by omega⟩ := dif_neg h12
        rw [h13]
        simp only [bin_val]
        omega
      rw [h7]
      have h8 := hq' (2 ^ k - 1 - num k v) (by omega)
      have h10 : s + (2 ^ k - 1 - num k v) < 2 ^ k := by omega
      simp only [h10, dite_true] at h8
      rw [h8]
      by_cases h9 : num k v + q < 2 ^ k
      · rw [Nat.mod_eq_of_lt h9]; omega
      · have h11 : (num k v + q) % 2 ^ k = num k v + q - 2 ^ k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h11]; omega
  intro i j hij
  have h6 := h5 ((bin k).symm i)
  have h7 := h5 ((bin k).symm j)
  have e1 : ∀ i, num k ((bin k).symm i) = (i : ℕ) := fun i => by rw [← bin_val]; simp
  rw [e1] at h6 h7
  have h8 : (i : ℕ) ≤ j := hij
  simp only [Function.comp_apply]
  rcases h9 : bf k ((x ∘ σ) ∘ bin k) ((bin k).symm j) with _ | _
  · have h10 := h7.1 h9
    rw [h6.2 (by omega)]
  · exact Bool.le_true _

lemma mono_eq {n : ℕ} {f g : Fin n → Bool} (hf : Monotone f) (hg : Monotone g) (h : ShuffleSort.zr f = ShuffleSort.zr g) : f = g := by
  have key : ∀ f g : Fin n → Bool, Monotone f → Monotone g → ShuffleSort.zr f = ShuffleSort.zr g → ∀ i, f i = false → g i = false := by
    intro f g hf hg h i hi
    by_contra hcon
    have h1 : ({w | g w = false} : Finset (Fin n)) ⊂ ({w | f w = false} : Finset (Fin n)) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hj ⊢
        have h2 : j ≤ i := by
          by_contra h3
          have := hg (not_le.1 h3).le
          rw [hj] at this
          exact hcon (Bool.eq_false_of_le_false this)
        have := hf h2
        rw [hi] at this
        exact Bool.eq_false_of_le_false this
      · have : i ∈ ({w | f w = false} : Finset (Fin n)) := by simp [hi]
        rw [← he] at this
        simp at this
        exact hcon this
    have := Finset.card_lt_card h1
    unfold ShuffleSort.zr at h
    omega
  funext i
  have h1 := key f g hf hg h i
  have h2 := key g f hg hf h.symm i
  cases hfi : f i <;> cases hgi : g i <;> simp_all

end ShuffleSort
