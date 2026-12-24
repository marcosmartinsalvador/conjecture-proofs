import conjectures.hibbard_deletion_coin.Speed

/-! Two walkers: they keep their order, and as long as they have not met, their final distance
is on average not too small. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

/-- A property that no update can break. -/
structure Closed (out : ℤ → Bool) (P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop) :
    Prop where
  ok : ∀ {A s}, P A s → Ok A s
  fresh : ∀ {A s}, P A s → ∀ j ∉ slots n s, P (update A j univ) s
  hop : ∀ {A s}, P A s → ∀ a b A' z, Leaf (s a).loc b A A' z →
    P (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s)

lemma E_class_le (hn : 2 ≤ n) {out : Way}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Closed out P)
    {F : (Fin n → Fin M) → (ι → Walker) → ℝ}
    {B : ℕ → (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (h0 : ∀ A s, P A s → cav A (fun c => F c s) ≤ B 0 A s)
    (hs : ∀ o : Way, o.out = out.out → ∀ w A s, P A s → T o (B w) A s ≤ B (w + 1) A s) (w : ℕ) :
    ∀ A s, P A s → E out w F A s ≤ B w A s := by
  induction w generalizing out with
  | zero => exact h0
  | succ w ih =>
    intro A s h
    rw [E_succ hn out w F (hP.ok h)]
    exact (T_mono_succ hn out (hP.ok h) (fun j hj => ih (out := out.sw) hP hs _ _ (hP.fresh h j hj))
      fun a b A' z hl => ih (out := out.sw) hP hs _ _ (hP.hop h a b A' z hl)).trans
        (hs out rfl w A s h)

lemma T_iter_class (hn : 2 ≤ n) {out : Way}
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Closed out P) (k : ℕ)
    {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}
    (hB : ∀ A s, P A s → B A s ≤ B' A s) :
    ∀ A s, P A s → (itr T out k B) A s ≤ (itr T out k B') A s := by
  induction k generalizing out with
  | zero => exact hB
  | succ k ih =>
    intro A s h
    rw [itr_succ, itr_succ]
    exact T_mono_succ hn out (hP.ok h) (fun j hj => ih (out := out.sw) hP _ _ (hP.fresh h j hj))
      fun a b A' z hl => ih (out := out.sw) hP _ _ (hP.hop h a b A' z hl)

/-- Two walkers in order. -/
structure Pair (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) : Prop where
  ok : Ok A s
  le : (s 0).loc ≤ (s 1).loc

/-- The distance of the two walkers. -/
noncomputable def gapF (_ : Fin n → Fin M) (s : Fin 2 → Walker) : ℝ :=
  (((s 1).loc : ℝ) - (s 0).loc) / M

lemma mv_loc_eq (out : ℤ → Bool) {s : ι → Walker} {a : ι} {j : Fin n} (d : ℤ)
    (h : slot n (s a).loc = j) : (mv out j d s a).loc = (s a).loc + d := by
  simp [mv, h, Walker.go]

lemma mv_loc_ne (out : ℤ → Bool) {s : ι → Walker} {a : ι} {j : Fin n} (d : ℤ)
    (h : slot n (s a).loc ≠ j) : mv out j d s a = s a := by
  simp [mv, h]

/-- A hop does not jump over a known key. -/
lemma Leaf.no_jump {A A' : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) {a : ι}
    {b : Bool} {z : ℕ} (hl : Leaf (s a).loc b A A' z) (a' : ι) {y : ℕ} (h1 : 1 ≤ y)
    (hy : (s a').loc = (s a).loc + sg b * y) : z ≤ y := by
  by_contra hc
  push Not at hc
  have h2 := hl.swept y h1 hc
  rw [← hy] at h2
  rw [sub_singleton (hl.sub _) (h.occ a') (hl.ne _)] at h2
  simp at h2

lemma pair_closed (out : ℤ → Bool) :
    Closed out (Pair : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → Prop) where
  ok h := h.ok
  fresh h j hj := ⟨h.ok.fresh fun hh => hj (mem_slots.2 hh), h.le⟩
  hop := by
    intro A s h a b A' z hl
    refine ⟨h.ok.hop out hl, ?_⟩
    have hle := h.le
    by_cases hs : slot n (s 0).loc = slot n (s 1).loc
    · fin_cases a
      · simp only [Fin.zero_eta, Fin.mk_one] at hl ⊢
        rw [mv_loc_eq out _ rfl, mv_loc_eq out _ hs.symm]; linarith
      · simp only [Fin.zero_eta, Fin.mk_one] at hl ⊢
        rw [mv_loc_eq out _ rfl, mv_loc_eq out _ hs]; linarith
    · have hne : (s 0).loc ≠ (s 1).loc := fun hh => hs (by rw [hh])
      have hlt : (s 0).loc < (s 1).loc := lt_of_le_of_ne hle hne
      have h1 := hl.one
      fin_cases a
      · simp only [Fin.zero_eta, Fin.mk_one] at hl ⊢
        rw [mv_loc_eq out _ rfl, mv_loc_ne out _ (Ne.symm hs)]
        cases b
        · simp only [sg]; simp; omega
        · have h2 := hl.no_jump h.ok 1 (y := ((s 1).loc - (s 0).loc).toNat) (by omega)
            (by simp only [sg]; simp; omega)
          simp only [sg]; simp; omega
      · simp only [Fin.zero_eta, Fin.mk_one] at hl ⊢
        rw [mv_loc_eq out _ rfl, mv_loc_ne out _ hs]
        cases b
        · have h2 := hl.no_jump h.ok 0 (y := ((s 1).loc - (s 0).loc).toNat) (by omega)
            (by simp only [sg]; simp; omega)
          simp only [sg]; simp; omega
        · simp only [sg]; simp; omega

/-- The mean final distance is not negative. -/
lemma gap_nonneg (hn : 2 ≤ n) (out : Way) (w : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Pair A s) : 0 ≤ E out w gapF A s := by
  have hM := M_pos' (M := M)
  have h1 := E_class_le (B := fun _ _ _ => (0 : ℝ)) hn (pair_closed (M := M) out)
    (F := fun c s => (-1) * gapF c s) (fun A s h => by
      unfold gapF
      rw [cav_const h.ok.ne]
      have h2 : ((s 0).loc : ℝ) ≤ (s 1).loc := by exact_mod_cast h.le
      have : 0 ≤ (((s 1).loc : ℝ) - (s 0).loc) / M := by
        apply div_nonneg _ hM.le; linarith
      linarith) (fun o _ w A s _ => (T_const o 0 A s).le) w A s h
  rw [E_mul] at h1
  linarith

/-- Two walkers in the same slot stay together, and their distance does not change. -/
lemma same_closed (out : ℤ → Bool) (r : ℝ) :
    Closed (n := n) (M := M) out (fun A (s : Fin 2 → Walker) => Ok A s ∧
      slot n (s 0).loc = slot n (s 1).loc ∧ (((s 1).loc : ℝ) - (s 0).loc) / M = r) := by
  refine ⟨fun h => h.1, fun h j hj => ⟨h.1.fresh fun hh => hj (mem_slots.2 hh), h.2⟩, ?_⟩
  rintro A s ⟨h1, h2, h3⟩ a b A' z hl
  refine ⟨h1.hop out hl, ?_⟩
  have h4 : ∀ a', slot n (s a').loc = slot n (s a).loc := by
    intro a'; fin_cases a <;> fin_cases a' <;> simp [h2]
  rw [mv_loc_eq out _ (h4 0), mv_loc_eq out _ (h4 1)]
  refine ⟨?_, ?_⟩
  · rw [slot_eq_iff] at h2 ⊢
    have : (s 0).loc + sg b * z - ((s 1).loc + sg b * z) = (s 0).loc - (s 1).loc := by ring
    rwa [this]
  · rw [← h3]; push_cast; ring

/-- Two walkers in the same slot move together. -/
lemma gap_same (hn : 2 ≤ n) (out : Way) (w : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) (hs : slot n (s 0).loc = slot n (s 1).loc) :
    E out w gapF A s = (((s 1).loc : ℝ) - (s 0).loc) / M := by
  set r : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M with hr
  have hP := same_closed (n := n) (M := M) out r
  apply le_antisymm
  · exact E_class_le (B := fun _ _ _ => r) hn hP
      (fun A s h => by unfold gapF; rw [cav_const h.1.ne]; exact h.2.2.le)
      (fun o _ w A s _ => (T_const o r A s).le) w A s ⟨h, hs, rfl⟩
  · have := E_class_le (B := fun _ _ _ => -r) hn hP (F := fun c s => (-1) * gapF c s)
      (fun A s h => by unfold gapF; rw [cav_const h.1.ne, h.2.2]; linarith)
      (fun o _ w A s _ => (T_const o _ A s).le) w A s ⟨h, hs, rfl⟩
    rw [E_mul] at this
    linarith

omit [NeZero n] in
/-- Knowing more slots costs at most one each. -/
lemma D_le_add (S S' : Finset (Fin n)) (A : Fin n → Finset (Fin M)) :
    D S' A ≤ D S A + S.card := by
  unfold D
  have h1 : ∑ i ∈ S'ᶜ, cj A i ≤ ∑ i ∈ Sᶜ ∪ S, cj A i :=
    sum_le_sum_of_subset_of_nonneg (by simp) fun i _ _ => cj_nonneg A i
  rw [sum_union disjoint_compl_left] at h1
  have h2 : ∑ i ∈ S, cj A i ≤ ∑ _i ∈ S, (1 : ℝ) := sum_le_sum fun i _ => cj_le_one A i
  simp at h2
  linarith

lemma E_gap (out : Way) (w : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) :
    E out w gapF A s = E out w locF A (s ∘ fun _ => 1) - E out w locF A (s ∘ fun _ => 0) := by
  rw [← E_comp, ← E_comp]
  have h : (gapF : (Fin n → Fin M) → (Fin 2 → Walker) → ℝ) =
      fun c s => (fun c (s : Fin 2 → Walker) => locF c (s ∘ fun _ => 1)) c s +
        (fun c s => (-1 : ℝ) * (fun c (s : Fin 2 → Walker) => locF c (s ∘ fun _ => 0)) c s) c s := by
    funext c s; unfold gapF locF; simp; ring
  rw [h, E_add, E_mul]; ring

/-- The mean final distance is the present one, up to what is known. -/
lemma gap_drift (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : Ok A s) :
    |E out w gapF A s - (((s 1).loc : ℝ) - (s 0).loc) / M| ≤ 2000000 * (3 + DD A s) := by
  rw [E_gap]
  have h1 := drift hn hnM out w (h.comp fun _ : Unit => (1 : Fin 2))
  have h0 := drift hn hnM out w (h.comp fun _ : Unit => (0 : Fin 2))
  have h2 : ∀ a : Fin 2, DD A (s ∘ fun _ : Unit => a) ≤ DD A s + 2 := by
    intro a
    refine (D_le_add (slots n s) _ A).trans ?_
    have := card_slots_le (n := n) s
    simp only [Fintype.card_fin] at this
    have h3 : ((slots n s).card : ℝ) ≤ 2 := by exact_mod_cast this
    unfold DD; linarith
  have h3 := h2 0
  have h4 := h2 1
  simp only [comp_apply] at h0 h1
  rw [abs_le] at h0 h1 ⊢
  rw [sub_div]
  constructor <;> linarith

end Coin
