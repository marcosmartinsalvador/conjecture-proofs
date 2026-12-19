import conjectures.tripartite_odd.LapAt

/-!
# The lengthened tables are uniform (PROOF.md, sections 2 and 3)
-/

open Finset

namespace TripartiteOdd

/-- A closed walk that is in part 0 exactly at the positions `0, L, 2L, …`, between a type
of part 1 and a type of part 2. -/
structure PureA (L : ℕ) (e : ℕ → Ty) : Prop where
  one : ∀ i, tp (e i) = 0 ↔ i % L = 0
  nb : (tp (e 1) = 1 ∧ tp (e (L - 1)) = 2) ∨ (tp (e 1) = 2 ∧ tp (e (L - 1)) = 1)

/-- The test of one base walk (singleton part `i`, length `2 k0 + 1`). -/
def tab_okW (i : Fin 3) (k0 : ℕ) (l : List Ty) : Bool :=
  let ℓ := 2 * k0 + 1
  let w := seqOf l
  l.length == ℓ && turnB sig1 w ℓ && tp (w 0) == i &&
    ((List.range ℓ).all fun p => p == 0 || tp (w p) != i) &&
    ((List.finRange 12).all fun x => decide (visL w ℓ x ≤ k0))

/-- The test of one base table: every walk passes `tab_okW`; base counts and lap counts. -/
def tab_ok (i : Fin 3) (k0 : ℕ) (L : List (List Ty)) : Bool :=
  L.length == 64 && L.all (tab_okW i k0) &&
  ((List.finRange 12).all fun a => (List.finRange 12).all fun b => tp a == tp b ||
    ((L.map fun l => ecntL (seqOf l) (2 * k0 + 1) a b).sum ==
        (if pairIdx a b = i then 4 * (2 * k0 - 1) else 4) &&
     (L.map fun l => ecntL (lapAt i (seqOf l 1) (seqOf l 0)) 4 a b).sum ==
        (if pairIdx a b = i then 16 else 0)))

/-- The neighbours of position 0 of every base walk lie in parts 1 and 2. -/
def tab_nb (k0 : ℕ) (L : List (List Ty)) : Bool :=
  L.all fun l => (tp (seqOf l 1) == 1 && tp (seqOf l (2 * k0)) == 2) ||
    (tp (seqOf l 1) == 2 && tp (seqOf l (2 * k0)) == 1)


theorem tab_sum_getD (f : List Ty → ℕ) (L : List (List Ty)) :
    ∑ i ∈ range L.length, f (L.getD i []) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, Nat.add_comm]

theorem tab_sum_fin (f : List Ty → ℕ) (L : List (List Ty)) (hL : L.length = 64) :
    ∑ j : Fin 64, f (L.getD j.val []) = (L.map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (L.getD i [])) 64, ← hL, tab_sum_getD]

theorem tab_mem (L : List (List Ty)) (hL : L.length = 64) (j : Fin 64) :
    L.getD j.val [] ∈ L := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- What `tab_okW` gives for one walk. -/
theorem tab_okW_sound {i : Fin 3} {k0 : ℕ} {l : List Ty} (h : tab_okW i k0 l = true) :
    Per (2 * k0 + 1) (seqOf l) ∧ Turning tp sig1 (seqOf l) ∧ tp (seqOf l 0) = i ∧
      (∀ p, p < 2 * k0 + 1 → p ≠ 0 → tp (seqOf l p) ≠ i) ∧
      ∀ x, vis (2 * k0 + 1) (seqOf l) x ≤ k0 := by
  simp only [tab_okW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.mem_finRange, decide_eq_true_eq,
    forall_const] at h
  obtain ⟨⟨⟨⟨hl, ht⟩, h0⟩, hp⟩, hv⟩ := h
  have hper : Per (2 * k0 + 1) (seqOf l) := by
    have := bc_seqOf_per l; rw [hl] at this; exact this
  refine ⟨hper, bc_turn ht hper (by omega), h0, ?_, ?_⟩
  · intro p hp' hp0
    rcases hp p hp' with h | h
    · exact absurd h hp0
    · exact h
  · intro x; rw [← bc_visL]; exact hv x

theorem tab_gen (i : Fin 3) (k : ℕ) (hk : 4 ≤ k) (k0 : ℕ) (hk0 : k0of k = k0)
    (L : List (List Ty)) (hL : tab_ok i k0 L = true) (c : Fin 3 → ℕ)
    (hc : ∀ t, c t = if t = i then 4 * (2 * k - 1) else 4) :
    PTab sig1 (2 * k + 1) k c (fun j : Fin 64 => extW i k (seqOf (L.getD j.val []))) := by
  have hkk : k0 + 2 * hof k = k := by have := len_eq k hk; rw [hk0] at this; omega
  have hk04 : 4 ≤ k0 := by rw [← hk0]; unfold k0of; split_ifs <;> omega
  simp only [tab_ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, forall_const] at hL
  obtain ⟨⟨hlen, hall⟩, hcnt⟩ := hL
  have hw : ∀ j : Fin 64, _ := fun j => tab_okW_sound (hall _ (tab_mem L hlen j))
  have hβ : ∀ j : Fin 64, Per (2 * k0of k + 1) (seqOf (L.getD j.val [])) := by
    intro j; rw [hk0]; exact (hw j).1
  have h1 : ∀ j : Fin 64, tp (seqOf (L.getD j.val []) 1) ≠ i :=
    fun j => (hw j).2.2.2.1 1 (by omega) (by omega)
  refine ⟨fun j => extW_per i k hk _, fun j => extW_turning i k hk _ (hβ j) (hw j).2.2.1 (h1 j)
    (hw j).2.1, ?_, ?_⟩
  · intro j x
    rw [vis_extW i k hk _ (hβ j) (hw j).2.2.1 (h1 j)]
    have hv1 := lapAt_vis i _ _ (hw j).2.2.1 (h1 j) x
    have hv0 := (hw j).2.2.2.2 x
    have : hof k * vis 4 (lapAt i (seqOf (L.getD j.val []) 1) (seqOf (L.getD j.val []) 0)) x ≤
        hof k * 1 := Nat.mul_le_mul_left _ hv1
    rw [hk0]; omega
  · intro a b hab
    rw [Finset.sum_congr rfl (fun j _ => ecnt_extW i k hk _ (hβ j) (hw j).2.2.1 (h1 j) a b),
      Finset.sum_add_distrib, ← Finset.mul_sum, hk0,
      tab_sum_fin (fun l => ecnt (2 * k0 + 1) (seqOf l) a b) L hlen,
      tab_sum_fin (fun l => ecnt 4 (lapAt i (seqOf l 1) (seqOf l 0)) a b) L hlen]
    rcases hcnt a b with h | ⟨hb, hl⟩
    · exact absurd h hab
    · simp only [bc_ecntL] at hb hl
      rw [hb, hl, hc]
      split_ifs <;> omega

theorem tab_pure (k : ℕ) (hk : 4 ≤ k) (k0 : ℕ) (hk0 : k0of k = k0)
    (L : List (List Ty)) (hL : tab_ok 0 k0 L = true) (hN : tab_nb k0 L = true) (j : Fin 64) :
    PureA (2 * k + 1) (extW 0 k (seqOf (L.getD j.val []))) := by
  have hkk : 2 * k0 + 4 * hof k = 2 * k := by have := len_eq k hk; rw [hk0] at this; omega
  have hk04 : 4 ≤ k0 := by rw [← hk0]; unfold k0of; split_ifs <;> omega
  simp only [tab_ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hL
  obtain ⟨⟨hlen, hall⟩, -⟩ := hL
  have hmem := tab_mem L hlen j
  obtain ⟨-, -, h0, hp, -⟩ := tab_okW_sound (hall _ hmem)
  set β := seqOf (L.getD j.val [])
  have hβ : Per (2 * k0of k + 1) β := by rw [hk0]; exact (tab_okW_sound (hall _ hmem)).1
  have h1 : tp (β 1) ≠ 0 := hp 1 (by omega) (by omega)
  have hper := extW_per 0 k hk β
  constructor
  · intro p
    rw [← hper.mod p]
    have hq : p % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
    generalize p % (2 * k + 1) = q at hq ⊢
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [extW_zero 0 k hk β]; simp [h0]
    · rcases Nat.lt_or_ge q (2 + 4 * hof k) with hq1 | hq1
      · obtain ⟨j', rfl⟩ : ∃ j', q = 1 + j' := ⟨q - 1, by omega⟩
        rw [extW_lap 0 k hk β hβ h0 h1 j' (by omega)]
        exact iff_of_false (lapAt_tp 0 _ _ h0 h1 j') (by omega)
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 4 * hof k := ⟨q - 4 * hof k, by omega⟩
        rw [extW_shift 0 k hk β hβ h0 h1 q' (by omega) (by rw [hk0]; omega)]
        exact iff_of_false (hp q' (by omega) (by omega)) (by omega)
  · have e1 := extW_one 0 k hk β
    have e2 : extW 0 k β (2 * k + 1 - 1) = β (2 * k0) := by
      rw [show 2 * k + 1 - 1 = 2 * k0 + 4 * hof k by omega]
      exact extW_shift 0 k hk β hβ h0 h1 _ (by omega) (by rw [hk0]; omega)
    rw [e1, e2]
    simp only [tab_nb, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hN
    exact hN _ hmem

/-! The finite checks, each run once by the kernel. -/

theorem tab_ok_tabAL4 : tab_ok 0 4 tabAL4 = true := by decide +kernel

theorem tab_ok_tabAL5 : tab_ok 0 5 tabAL5 = true := by decide +kernel

theorem tab_ok_tabArL4 : tab_ok 0 4 tabArL4 = true := by decide +kernel

theorem tab_ok_tabArL5 : tab_ok 0 5 tabArL5 = true := by decide +kernel

theorem tab_ok_tabBL4 : tab_ok 1 4 tabBL4 = true := by decide +kernel

theorem tab_ok_tabBL5 : tab_ok 1 5 tabBL5 = true := by decide +kernel

theorem tab_ok_tabCL4 : tab_ok 2 4 tabCL4 = true := by decide +kernel

theorem tab_ok_tabCL5 : tab_ok 2 5 tabCL5 = true := by decide +kernel

theorem tab_nb_tabAL4 : tab_nb 4 tabAL4 = true := by decide +kernel

theorem tab_nb_tabAL5 : tab_nb 5 tabAL5 = true := by decide +kernel

theorem tab_nb_tabArL4 : tab_nb 4 tabArL4 = true := by decide +kernel

theorem tab_nb_tabArL5 : tab_nb 5 tabArL5 = true := by decide +kernel

theorem extA_tab (k : ℕ) (hk : 4 ≤ k) : PTab sig1 (2 * k + 1) k (cA k) (extA k) := by
  have hc : ∀ t, cA k t = if t = 0 then 4 * (2 * k - 1) else 4 := by
    intro t; fin_cases t <;> rfl
  rcases (show k0of k = 4 ∨ k0of k = 5 by unfold k0of; split_ifs <;> simp) with h | h
  · have := tab_gen 0 k hk 4 h tabAL4 tab_ok_tabAL4 (cA k) hc
    convert this using 2 with j
    simp [extA, tabA0, h]
  · have := tab_gen 0 k hk 5 h tabAL5 tab_ok_tabAL5 (cA k) hc
    convert this using 2 with j
    simp [extA, tabA0, h]

theorem extAr_tab (k : ℕ) (hk : 4 ≤ k) : PTab sig1 (2 * k + 1) k (cA k) (extAr k) := by
  have hc : ∀ t, cA k t = if t = 0 then 4 * (2 * k - 1) else 4 := by
    intro t; fin_cases t <;> rfl
  rcases (show k0of k = 4 ∨ k0of k = 5 by unfold k0of; split_ifs <;> simp) with h | h
  · have := tab_gen 0 k hk 4 h tabArL4 tab_ok_tabArL4 (cA k) hc
    convert this using 2 with j
    simp [extAr, tabAr0, h]
  · have := tab_gen 0 k hk 5 h tabArL5 tab_ok_tabArL5 (cA k) hc
    convert this using 2 with j
    simp [extAr, tabAr0, h]

theorem extB_tab (k : ℕ) (hk : 4 ≤ k) : PTab sig1 (2 * k + 1) k (cB k) (extB k) := by
  have hc : ∀ t, cB k t = if t = 1 then 4 * (2 * k - 1) else 4 := by
    intro t; fin_cases t <;> rfl
  rcases (show k0of k = 4 ∨ k0of k = 5 by unfold k0of; split_ifs <;> simp) with h | h
  · have := tab_gen 1 k hk 4 h tabBL4 tab_ok_tabBL4 (cB k) hc
    convert this using 2 with j
    simp [extB, tabB0, h]
  · have := tab_gen 1 k hk 5 h tabBL5 tab_ok_tabBL5 (cB k) hc
    convert this using 2 with j
    simp [extB, tabB0, h]

theorem extC_tab (k : ℕ) (hk : 4 ≤ k) : PTab sig1 (2 * k + 1) k (cC k) (extC k) := by
  have hc : ∀ t, cC k t = if t = 2 then 4 * (2 * k - 1) else 4 := by
    intro t; fin_cases t <;> rfl
  rcases (show k0of k = 4 ∨ k0of k = 5 by unfold k0of; split_ifs <;> simp) with h | h
  · have := tab_gen 2 k hk 4 h tabCL4 tab_ok_tabCL4 (cC k) hc
    convert this using 2 with j
    simp [extC, tabC0, h]
  · have := tab_gen 2 k hk 5 h tabCL5 tab_ok_tabCL5 (cC k) hc
    convert this using 2 with j
    simp [extC, tabC0, h]

theorem extA_pure (k : ℕ) (hk : 4 ≤ k) (j : Fin 64) : PureA (2 * k + 1) (extA k j) := by
  rcases (show k0of k = 4 ∨ k0of k = 5 by unfold k0of; split_ifs <;> simp) with h | h
  · have := tab_pure k hk 4 h tabAL4 tab_ok_tabAL4 tab_nb_tabAL4 j
    simpa [extA, tabA0, h] using this
  · have := tab_pure k hk 5 h tabAL5 tab_ok_tabAL5 tab_nb_tabAL5 j
    simpa [extA, tabA0, h] using this

theorem extAr_pure (k : ℕ) (hk : 4 ≤ k) (j : Fin 64) : PureA (2 * k + 1) (extAr k j) := by
  rcases (show k0of k = 4 ∨ k0of k = 5 by unfold k0of; split_ifs <;> simp) with h | h
  · have := tab_pure k hk 4 h tabArL4 tab_ok_tabArL4 tab_nb_tabArL4 j
    simpa [extAr, tabAr0, h] using this
  · have := tab_pure k hk 5 h tabArL5 tab_ok_tabArL5 tab_nb_tabArL5 j
    simpa [extAr, tabAr0, h] using this

end TripartiteOdd
