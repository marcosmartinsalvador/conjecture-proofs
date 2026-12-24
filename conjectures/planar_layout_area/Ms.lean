import conjectures.planar_layout_area.Half
import conjectures.planar_layout_area.JumpP

/-! Replace one item of a bag by smaller items. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U : ℝ}

/-- the measure for the induction -/
def ms (B : Finset Itm) : ℕ := ∑ I ∈ B, I.ms

omit [Fintype N] in
theorem ms_pos {I : Itm} (h : I.Ok P L ζ U) : 0 < I.ms := by
  have := Finset.card_pos.2 (Itm.ne h)
  unfold Itm.ms; positivity

omit [Fintype N] in
theorem ms_sub {B B' : Finset Itm} (h : Bag P L ζ U B) (hs : B' ⊆ B) (hne : B' ≠ B) : ms B' < ms B := by
  obtain ⟨S, hS, hS'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hs, hne⟩)
  exact Finset.sum_lt_sum_of_subset hs hS hS' (ms_pos (h.ok S hS)) fun _ _ _ => Nat.zero_le _

omit [Fintype N] in
/-- items inside one item -/
theorem Bag.repl0 {B J : Finset Itm} {I : Itm} (h : Bag P L ζ U B) (hI : I ∈ B) (hJ : Bag P L ζ U J) (hs : ∀ K ∈ J, K.cells ⊆ I.cells) (hm : ms J < I.ms) :
    Bag P L ζ U (B.erase I ∪ J) ∧ Disjoint (B.erase I) J ∧ ms (B.erase I ∪ J) < ms B := by
  have hd : ∀ K ∈ B.erase I, ∀ K' ∈ J, Disjoint K.cells K'.cells := fun K hK K' hK' =>
    Finset.disjoint_of_subset_right (hs K' hK') (h.dj K (Finset.mem_of_mem_erase hK) I hI (Finset.ne_of_mem_erase hK))
  have dj : Disjoint (B.erase I) J := by
    rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨x, hx⟩ := Itm.ne (hJ.ok K hK')
    exact Finset.disjoint_left.1 (hd K hK K hK') hx hx
  refine ⟨⟨fun K hK => ?_, fun K hK K' hK' hne => ?_⟩, dj, ?_⟩
  · rcases Finset.mem_union.1 hK with hK | hK
    · exact h.ok K (Finset.mem_of_mem_erase hK)
    · exact hJ.ok K hK
  · rcases Finset.mem_union.1 hK with hK | hK <;> rcases Finset.mem_union.1 hK' with hK' | hK'
    · exact h.dj K (Finset.mem_of_mem_erase hK) K' (Finset.mem_of_mem_erase hK') hne
    · exact hd K hK K' hK'
    · exact (hd K' hK' K hK).symm
    · exact hJ.dj K hK K' hK' hne
  · unfold ms at hm ⊢
    rw [Finset.sum_union dj, ← Finset.add_sum_erase B _ hI]
    omega

/-- **Replace one item.** -/
theorem Bag.repl {B J : Finset Itm} {I : Itm} (h : Bag P L ζ U B) (hI : I ∈ B) (hJ : Bag P L ζ U J) (hc : J.biUnion Itm.cells = I.cells) (hm : ms J < I.ms) (c5 : ℝ) :
    Bag P L ζ U (B.erase I ∪ J) ∧ Disjoint (B.erase I) J ∧ bnd P (B.erase I ∪ J) = bnd P B ∧ ms (B.erase I ∪ J) < ms B ∧
      bN P (B.erase I ∪ J) = bN P B - I.sz P + bN P J ∧ bG P (B.erase I ∪ J) = bG P B - (P.X I.cells + 1) + bG P J ∧ bP P c5 L (B.erase I ∪ J) = bP P c5 L B - I.pot P c5 L + bP P c5 L J := by
  obtain ⟨h1, dj, h2⟩ := h.repl0 hI hJ (fun K hK => hc ▸ Finset.subset_biUnion_of_mem Itm.cells hK) hm
  have sp : ∀ f : Itm → ℝ, ∑ K ∈ B.erase I ∪ J, f K = ∑ K ∈ B, f K - f I + ∑ K ∈ J, f K := by
    intro f
    rw [Finset.sum_union dj, ← Finset.add_sum_erase B f hI]; ring
  refine ⟨h1, dj, ?_, h2, sp _, sp _, sp _⟩
  unfold bnd
  rw [Finset.union_biUnion, hc]
  conv_rhs => rw [← Finset.insert_erase hI]
  rw [Finset.biUnion_insert, Finset.union_comm]

omit [Fintype N] in
/-- a part of a good train is a good train -/
theorem Trn.Ok.sub {Q : Trn} (h : Q.Ok P L ζ) {a b : ℕ} (h1 : Q.i ≤ a) (h2 : a < b) (h3 : b ≤ Q.j) : Trn.Ok P L ζ { Q with i := a, j := b } ∧ Trn.sz P { Q with i := a, j := b } ≤ Q.sz P := by
  have hs : Trn.sz P { Q with i := a, j := b } ≤ Q.sz P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h3) fun t _ _ => add_nonneg (P.n_nonneg _) (Q.e0 t)
  refine ⟨⟨h2, fun t k1 k2 => h.ok t (h1.trans k1) (lt_of_lt_of_le k2 h3), fun t t' k1 k2 k3 k4 => h.dj t t' (h1.trans k1) (lt_of_lt_of_le k2 h3) (h1.trans k3) (lt_of_lt_of_le k4 h3), fun t k1 k2 => ?_⟩, hs⟩
  obtain ⟨z, z0, z1, z2⟩ := h.br t (h1.trans k1) (lt_of_lt_of_le k2 h3)
  exact ⟨z, z0, fun a' b' l1 l2 l3 l4 => z1 a' b' (h1.trans l1) l2 l3 (l4.trans h3), fun x l1 l2 => z2 x l1 (l2.trans (max_le_max hs le_rfl))⟩

/-- the items after breaking a train at `t` -/
def Trn.brk (Q : Trn) (t : ℕ) : Finset Itm :=
  (if Q.i < t then {.t { Q with j := t }} else ∅) ∪ ({.r (Q.S t)} ∪ if t + 1 < Q.j then {.t { Q with i := t + 1 }} else ∅)

theorem Trn.brk_mem {Q : Trn} {t : ℕ} {I : Itm} : I ∈ Q.brk t ↔ (Q.i < t ∧ I = .t { Q with j := t }) ∨ I = .r (Q.S t) ∨ (t + 1 < Q.j ∧ I = .t { Q with i := t + 1 }) := by
  unfold Trn.brk
  by_cases a : Q.i < t <;> by_cases b : t + 1 < Q.j <;> simp [a, b] <;> tauto

/-- sums over the items -/
theorem Trn.brk_sum {Q : Trn} {t : ℕ} (f : Itm → ℝ) : ∑ I ∈ Q.brk t, f I = (if Q.i < t then f (.t { Q with j := t }) else 0) + (f (.r (Q.S t)) + if t + 1 < Q.j then f (.t { Q with i := t + 1 }) else 0) := by
  unfold Trn.brk
  rw [Finset.sum_union, Finset.sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro I h1 h2
    split_ifs at h1 h2 with a b b
    · rw [Finset.mem_singleton.1 h1] at h2
      simp only [Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or] at h2
      have h3 : Q.i = t + 1 := by injection h2 with h2; exact congrArg Trn.i h2
      omega
    · rw [Finset.mem_singleton.1 h1] at h2
      simp at h2
    · simp at h1
    · simp at h1

/-- **Breaking a train.** -/
theorem Trn.brk_ok {Q : Trn} (h : Q.Ok P L ζ) (hU : Q.sz P ≤ U) {t : ℕ} (h1 : Q.i ≤ t) (h2 : t < Q.j) :
    Bag P L ζ U (Q.brk t) ∧ (Q.brk t).biUnion Itm.cells = (Itm.t Q).cells ∧ ms (Q.brk t) < (Itm.t Q).ms ∧ bN P (Q.brk t) = Q.sz P - Q.e t := by
  have cu : Q.cl Q.i t ∪ ((Q.S t).cells ∪ Q.cl (t + 1) Q.j) = Q.cl Q.i Q.j := by
    ext x
    simp only [Finset.mem_union, Trn.cl, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro (⟨s, h3, h4⟩ | h4 | ⟨s, h3, h4⟩)
      · exact ⟨s, by omega, h4⟩
      · exact ⟨t, by omega, h4⟩
      · exact ⟨s, by omega, h4⟩
    · rintro ⟨s, h3, h4⟩
      rcases lt_trichotomy s t with h5 | h5 | h5
      · exact Or.inl ⟨s, by omega, h4⟩
      · exact Or.inr (Or.inl (h5 ▸ h4))
      · exact Or.inr (Or.inr ⟨s, by omega, h4⟩)
  have cd : ∀ a b a' b', Q.i ≤ a → b ≤ a' → b' ≤ Q.j → Disjoint (Q.cl a b) (Q.cl a' b') := by
    intro a b a' b' k1 k2 k3
    unfold Trn.cl
    rw [Finset.disjoint_biUnion_left]; intro s hs
    rw [Finset.disjoint_biUnion_right]; intro s' hs'
    have := Finset.mem_Ico.1 hs; have := Finset.mem_Ico.1 hs'
    exact h.dj s s' (by omega) (by omega) (by omega) (by omega) (by omega)
  have c1 : Q.cl t (t + 1) = (Q.S t).cells := by unfold Trn.cl; rw [Nat.Ico_succ_singleton, Finset.singleton_biUnion]
  have d1 := cd Q.i t t (t + 1) le_rfl le_rfl h2
  have d2 := cd t (t + 1) (t + 1) Q.j h1 le_rfl le_rfl
  have d3 := cd Q.i t (t + 1) Q.j le_rfl (Nat.le_succ t) le_rfl
  rw [c1] at d1 d2
  have o2 := h.ok t h1 h2
  have ce : ∀ a, Q.cl a a = ∅ := fun a => by unfold Trn.cl; rw [Finset.Ico_self, Finset.biUnion_empty]
  refine ⟨⟨fun I hI => ?_, fun I hI I' hI' hne => ?_⟩, ?_, ?_, ?_⟩
  · rcases Trn.brk_mem.1 hI with ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩
    · obtain ⟨a, b⟩ := h.sub le_rfl k h2.le
      exact ⟨a, b.trans hU⟩
    · refine ⟨o2, le_trans ?_ hU⟩
      have := Finset.single_le_sum (f := fun s => P.n (Q.S s).cells + Q.e s) (s := Finset.Ico Q.i Q.j) (fun s _ => add_nonneg (P.n_nonneg _) (Q.e0 s)) (Finset.mem_Ico.2 ⟨h1, h2⟩)
      have e0 := Q.e0 t
      change P.n (Q.S t).cells ≤ Q.sz P
      unfold Trn.sz
      linarith
    · obtain ⟨a, b⟩ := h.sub (a := t + 1) (b := Q.j) (by omega) k le_rfl
      exact ⟨a, b.trans hU⟩
  · rcases Trn.brk_mem.1 hI with ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ <;> rcases Trn.brk_mem.1 hI' with ⟨k', rfl⟩ | rfl | ⟨k', rfl⟩
    · exact absurd rfl hne
    · exact d1
    · exact d3
    · exact d1.symm
    · exact absurd rfl hne
    · exact d2
    · exact d3.symm
    · exact d2.symm
    · exact absurd rfl hne
  · change _ = Q.cl Q.i Q.j
    rw [← cu]
    unfold Trn.brk
    rw [Finset.union_biUnion, Finset.union_biUnion, Finset.singleton_biUnion]
    have x1 : (if Q.i < t then ({.t { Q with j := t }} : Finset Itm) else ∅).biUnion Itm.cells = Q.cl Q.i t := by
      split_ifs with k
      · rw [Finset.singleton_biUnion]; rfl
      · rw [Finset.biUnion_empty, le_antisymm h1 (not_lt.1 k), ce]
    have x2 : (if t + 1 < Q.j then ({.t { Q with i := t + 1 }} : Finset Itm) else ∅).biUnion Itm.cells = Q.cl (t + 1) Q.j := by
      split_ifs with k
      · rw [Finset.singleton_biUnion]; rfl
      · rw [Finset.biUnion_empty, le_antisymm h2 (not_lt.1 k), ce]
    rw [x1, x2]; rfl
  · have a1 : (Q.cl Q.i Q.j).card = (Q.cl Q.i t).card + ((Q.S t).cells.card + (Q.cl (t + 1) Q.j).card) := by
      rw [← cu, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d1, d3⟩), Finset.card_union_of_disjoint d2]
    have a2 : 0 < (Q.S t).cells.card := Finset.card_pos.2 ⟨_, Rct.ne_cells ⟨o2.hx, o2.hy⟩⟩
    have a3 : Q.i < t → 0 < (Q.cl Q.i t).card := fun k => Finset.card_pos.2 (Itm.ne (P := P) (L := L) (ζ := ζ) (U := U) (I := .t { Q with j := t }) ⟨(h.sub le_rfl k h2.le).1, (h.sub le_rfl k h2.le).2.trans hU⟩)
    have a4 : t + 1 < Q.j → 0 < (Q.cl (t + 1) Q.j).card := fun k => Finset.card_pos.2 (Itm.ne (P := P) (L := L) (ζ := ζ) (U := U) (I := .t { Q with i := t + 1 }) ⟨(h.sub (a := t + 1) (b := Q.j) (by omega) k le_rfl).1, (h.sub (a := t + 1) (b := Q.j) (by omega) k le_rfl).2.trans hU⟩)
    have b1 : (ms (Q.brk t) : ℝ) = (if Q.i < t then 2 * ((Q.cl Q.i t).card : ℝ) ^ 2 + 1 else 0) + (2 * ((Q.S t).cells.card : ℝ) ^ 2 + if t + 1 < Q.j then 2 * ((Q.cl (t + 1) Q.j).card : ℝ) ^ 2 + 1 else 0) := by
      unfold ms; push_cast
      rw [Trn.brk_sum]
      unfold Itm.ms; push_cast
      simp only [add_zero]; rfl
    have b2 : ((Itm.t Q).ms : ℝ) = 2 * ((Q.cl Q.i Q.j).card : ℝ) ^ 2 + 1 := by unfold Itm.ms; push_cast; rfl
    have : (ms (Q.brk t) : ℝ) < ((Itm.t Q).ms : ℝ) := by
      rw [b1, b2, a1]; push_cast
      obtain ⟨u, hu⟩ : ∃ u, u = (Q.cl Q.i t).card := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = (Q.S t).cells.card := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, w = (Q.cl (t + 1) Q.j).card := ⟨_, rfl⟩
      rw [← hu] at a3 ⊢; rw [← hv] at a2 ⊢; rw [← hw] at a4 ⊢
      have v1 : (1 : ℝ) ≤ v := by exact_mod_cast a2
      have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      split_ifs with k1 k2 k2
      · have u1 : (1 : ℝ) ≤ u := by exact_mod_cast a3 k1
        have w1 : (1 : ℝ) ≤ w := by exact_mod_cast a4 k2
        nlinarith
      · have u1 : (1 : ℝ) ≤ u := by exact_mod_cast a3 k1
        have p1 : (1 : ℝ) ≤ u * v := by nlinarith
        have p2 := mul_nonneg u0 w0
        have p3 : (0 : ℝ) ≤ v * w := by positivity
        have p4 := sq_nonneg (w : ℝ)
        linarith
      · have w1 : (1 : ℝ) ≤ w := by exact_mod_cast a4 k2
        have p1 : (0 : ℝ) ≤ u * v := by positivity
        have p2 := mul_nonneg u0 w0
        have p3 : (1 : ℝ) ≤ v * w := by nlinarith
        have p4 := sq_nonneg (u : ℝ)
        linarith
      · have p1 : (0 : ℝ) ≤ u * v := by positivity
        have p2 := mul_nonneg u0 w0
        have p3 : (0 : ℝ) ≤ v * w := by positivity
        have p4 := sq_nonneg (u : ℝ)
        have p5 := sq_nonneg (w : ℝ)
        linarith
    exact_mod_cast this
  · unfold bN
    rw [Trn.brk_sum]
    have e : Q.sz P = ∑ s ∈ Finset.Ico Q.i t, (P.n (Q.S s).cells + Q.e s) + (P.n (Q.S t).cells + Q.e t) + ∑ s ∈ Finset.Ico (t + 1) Q.j, (P.n (Q.S s).cells + Q.e s) := by
      unfold Trn.sz
      rw [← Finset.sum_Ico_consecutive _ h1 h2.le, ← Finset.sum_Ico_consecutive _ (Nat.le_succ t) h2, Nat.Ico_succ_singleton, Finset.sum_singleton]
      simp only [Nat.succ_eq_add_one]; ring
    have x1 : (if Q.i < t then (Itm.t { Q with j := t }).sz P else 0) = ∑ s ∈ Finset.Ico Q.i t, (P.n (Q.S s).cells + Q.e s) := by
      split_ifs with k
      · rfl
      · rw [le_antisymm h1 (not_lt.1 k), Finset.Ico_self, Finset.sum_empty]
    have x2 : (if t + 1 < Q.j then (Itm.t { Q with i := t + 1 }).sz P else 0) = ∑ s ∈ Finset.Ico (t + 1) Q.j, (P.n (Q.S s).cells + Q.e s) := by
      split_ifs with k
      · rfl
      · rw [le_antisymm h2 (not_lt.1 k), Finset.Ico_self, Finset.sum_empty]
    rw [x1, x2, e]
    change _ + (P.n (Q.S t).cells + _) = _
    ring

/-- the potential and the wires after breaking a train -/
theorem Trn.brk_num {Q : Trn} (hL : 1 ≤ L) (h : Q.Ok P L ζ) {t : ℕ} (h1 : Q.i ≤ t) (h2 : t < Q.j) {z c5 : ℝ} (hz : (P.X (Q.cl Q.i t) : ℝ) + P.X (Q.S t).cells + P.X (Q.cl (t + 1) Q.j) ≤ P.X (Q.cl Q.i Q.j) + z) :
    bG P (Q.brk t) ≤ P.X (Itm.t Q).cells + 1 + (z + 2) ∧ bP P c5 L (Q.brk t) = Trn.pot P L { Q with j := t } + PlanarLayout.pot P c5 L (Q.S t) + Trn.pot P L { Q with i := t + 1 } := by
  constructor
  · unfold bG
    rw [Trn.brk_sum]
    have x1 : (if Q.i < t then ((P.X (Itm.t { Q with j := t }).cells : ℝ) + 1) else 0) ≤ P.X (Q.cl Q.i t) + 1 := by
      split_ifs with k
      · exact le_rfl
      · positivity
    have x2 : (if t + 1 < Q.j then ((P.X (Itm.t { Q with i := t + 1 }).cells : ℝ) + 1) else 0) ≤ P.X (Q.cl (t + 1) Q.j) + 1 := by
      split_ifs with k
      · exact le_rfl
      · positivity
    change _ + ((P.X (Q.S t).cells : ℝ) + 1 + _) ≤ (P.X (Q.cl Q.i Q.j) : ℝ) + 1 + (z + 2)
    linarith
  · unfold bP
    rw [Trn.brk_sum]
    have x1 : (if Q.i < t then (Itm.t { Q with j := t }).pot P c5 L else 0) = Trn.pot P L { Q with j := t } := by
      split_ifs with k
      · rfl
      · have e : t = Q.i := (le_antisymm h1 (not_lt.1 k)).symm
        unfold Trn.pot Trn.sz
        simp only [e, Finset.Ico_self, Finset.sum_empty]; simp
    have x2 : (if t + 1 < Q.j then (Itm.t { Q with i := t + 1 }).pot P c5 L else 0) = Trn.pot P L { Q with i := t + 1 } := by
      split_ifs with k
      · rfl
      · have e : Q.j = t + 1 := (le_antisymm h2 (not_lt.1 k)).symm
        unfold Trn.pot Trn.sz
        simp only [e, Finset.Ico_self, Finset.sum_empty]; simp
    rw [x1, x2]
    change _ + (PlanarLayout.pot P c5 L (Q.S t) + _) = _
    ring

end PlanarLayout
