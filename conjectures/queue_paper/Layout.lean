import conjectures.queue_paper.Statement

/-! Basic facts about layouts: how to build one, and the numbers `sn` and `qn` as minima. -/

namespace QueuePaper

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem mem_swap {S : Set (Sym2 V)} {a b : V} (h : s(a, b) ∈ S) : s(b, a) ∈ S := by
  rwa [Sym2.eq_swap]

/-- Choosing one admissible colour for every edge. -/
theorem exists_col {ι : Type} [Nonempty ι] (C : ι → V → V → Prop)
    (symm : ∀ i a b, C i a b → C i b a) (cover : ∀ a b, G.Adj a b → ∃ i, C i a b) :
    ∃ col : Sym2 V → ι, ∀ a b, G.Adj a b → C (col s(a, b)) a b := by
  classical
  have h : ∀ e : Sym2 V, ∃ i, ∀ a b, e = s(a, b) → G.Adj a b → C i a b := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : G.Adj a b
      · obtain ⟨i, hi⟩ := cover a b hab
        refine ⟨i, fun c d hcd _ => ?_⟩
        rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hi
        · exact symm _ _ _ hi
      · refine ⟨Classical.arbitrary ι, fun c d hcd hadj => ?_⟩
        rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hadj hab
        · exact absurd hadj.symm hab
  choose col hcol using h
  exact ⟨col, fun a b hab => hcol _ a b rfl hab⟩

/-- A mixed layout from positions in any linear order and a relation "the edge `ab` may be
given colour `i`". -/
theorem HasMixedLayout.of_rel {α : Type} [LinearOrder α] {s q : ℕ} (pos : V → α)
    (inj : Function.Injective pos) (hsq : 1 ≤ s + q) (C : Fin s ⊕ Fin q → V → V → Prop)
    (symm : ∀ i a b, C i a b → C i b a) (cover : ∀ a b, G.Adj a b → ∃ i, C i a b)
    (stack : ∀ i a b c d, C (.inl i) a b → C (.inl i) c d →
      ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d))
    (queue : ∀ i a b c d, C (.inr i) a b → C (.inr i) c d →
      ¬ (pos a < pos c ∧ pos c < pos d ∧ pos d < pos b)) :
    HasMixedLayout G s q := by
  have ne : Nonempty (Fin s ⊕ Fin q) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl ⟨0, hs⟩⟩
  obtain ⟨col, hcol⟩ := exists_col C symm cover
  refine ⟨LinearOrder.lift' pos inj, col, ?_, ?_⟩
  · intro i a b c d h1 h2
    refine stack i a b c d ?_ ?_
    · have := hcol a b h1.1; rwa [h1.2] at this
    · have := hcol c d h2.1; rwa [h2.2] at this
  · intro i a b c d h1 h2
    refine queue i a b c d ?_ ?_
    · have := hcol a b h1.1; rwa [h1.2] at this
    · have := hcol c d h2.1; rwa [h2.2] at this

theorem HasStackLayout.of_rel {α ι : Type} [LinearOrder α] [Fintype ι] [Nonempty ι]
    (pos : V → α) (inj : Function.Injective pos) (C : ι → V → V → Prop)
    (symm : ∀ i a b, C i a b → C i b a) (cover : ∀ a b, G.Adj a b → ∃ i, C i a b)
    (stack : ∀ i a b c d, C i a b → C i c d →
      ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d)) :
    HasStackLayout G (Fintype.card ι) := by
  obtain ⟨col, hcol⟩ := exists_col C symm cover
  let e := Fintype.equivFin ι
  refine ⟨LinearOrder.lift' pos inj, fun x => e (col x), ?_⟩
  intro i a b c d h1 h2
  refine stack (e.symm i) a b c d ?_ ?_
  · have := hcol a b h1.1; rwa [← h1.2, e.symm_apply_apply]
  · have := hcol c d h2.1; rwa [← h2.2, e.symm_apply_apply]

theorem HasQueueLayout.of_rel {α ι : Type} [LinearOrder α] [Fintype ι] [Nonempty ι]
    (pos : V → α) (inj : Function.Injective pos) (C : ι → V → V → Prop)
    (symm : ∀ i a b, C i a b → C i b a) (cover : ∀ a b, G.Adj a b → ∃ i, C i a b)
    (queue : ∀ i a b c d, C i a b → C i c d →
      ¬ (pos a < pos c ∧ pos c < pos d ∧ pos d < pos b)) :
    HasQueueLayout G (Fintype.card ι) := by
  obtain ⟨col, hcol⟩ := exists_col C symm cover
  let e := Fintype.equivFin ι
  refine ⟨LinearOrder.lift' pos inj, fun x => e (col x), ?_⟩
  intro i a b c d h1 h2
  refine queue (e.symm i) a b c d ?_ ?_
  · have := hcol a b h1.1; rwa [← h1.2, e.symm_apply_apply]
  · have := hcol c d h2.1; rwa [← h2.2, e.symm_apply_apply]

theorem HasStackLayout.mono {k l : ℕ} (h : HasStackLayout G k) (hkl : k ≤ l) :
    HasStackLayout G l := by
  obtain ⟨o, col, hcol⟩ := h
  refine ⟨o, fun e => Fin.castLE hkl (col e), fun i a b c d h1 h2 => ?_⟩
  exact hcol (col s(a, b)) a b c d ⟨h1.1, rfl⟩
    ⟨h2.1, Fin.castLE_injective hkl (h2.2.trans h1.2.symm)⟩

theorem HasQueueLayout.mono {k l : ℕ} (h : HasQueueLayout G k) (hkl : k ≤ l) :
    HasQueueLayout G l := by
  obtain ⟨o, col, hcol⟩ := h
  refine ⟨o, fun e => Fin.castLE hkl (col e), fun i a b c d h1 h2 => ?_⟩
  exact hcol (col s(a, b)) a b c d ⟨h1.1, rfl⟩
    ⟨h2.1, Fin.castLE_injective hkl (h2.2.trans h1.2.symm)⟩

/-- Every finite graph has some layout with each pair of vertices in a class of its own. -/
theorem exists_layouts [Finite V] (G : SimpleGraph V) :
    ∃ k, 1 ≤ k ∧ HasStackLayout G k ∧ HasQueueLayout G k := by
  classical
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  have key : ∀ (i : Option (Sym2 V)) (a b c d : V), i = some s(a, b) → i = some s(c, d) →
      s(a, b) = s(c, d) := by
    intro i a b c d h1 h2
    exact Option.some_injective _ (h1.symm.trans h2)
  refine ⟨Fintype.card (Option (Sym2 V)), Fintype.card_pos, ?_, ?_⟩
  · refine HasStackLayout.of_rel e e.injective (fun i a b => i = some s(a, b))
      (fun i a b h => by rw [h, Sym2.eq_swap]) (fun a b _ => ⟨_, rfl⟩) ?_
    rintro i a b c d h1 h2 ⟨h3, h4, h5⟩
    rcases Sym2.eq_iff.mp (key i a b c d h1 h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lt_irrefl _ h3
    · exact lt_irrefl _ h4
  · refine HasQueueLayout.of_rel e e.injective (fun i a b => i = some s(a, b))
      (fun i a b h => by rw [h, Sym2.eq_swap]) (fun a b _ => ⟨_, rfl⟩) ?_
    rintro i a b c d h1 h2 ⟨h3, h4, h5⟩
    rcases Sym2.eq_iff.mp (key i a b c d h1 h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lt_irrefl _ h3
    · exact lt_irrefl _ (h3.trans h4)

theorem stackNumber_spec [Finite V] (G : SimpleGraph V) :
    1 ≤ stackNumber G ∧ HasStackLayout G (stackNumber G) := by
  obtain ⟨k, h1, h2, _⟩ := exists_layouts G
  exact Nat.sInf_mem (s := {k | 1 ≤ k ∧ HasStackLayout G k}) ⟨k, h1, h2⟩

theorem queueNumber_spec [Finite V] (G : SimpleGraph V) :
    1 ≤ queueNumber G ∧ HasQueueLayout G (queueNumber G) := by
  obtain ⟨k, h1, _, h2⟩ := exists_layouts G
  exact Nat.sInf_mem (s := {k | 1 ≤ k ∧ HasQueueLayout G k}) ⟨k, h1, h2⟩

theorem stackNumber_le {k : ℕ} (hk : 1 ≤ k) (h : HasStackLayout G k) : stackNumber G ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

theorem queueNumber_le {k : ℕ} (hk : 1 ≤ k) (h : HasQueueLayout G k) : queueNumber G ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

theorem HasStackLayout.toMixed {s q : ℕ} (h : HasStackLayout G s) : HasMixedLayout G s q := by
  obtain ⟨o, col, hcol⟩ := h
  refine ⟨o, fun e => .inl (col e), fun i a b c d h1 h2 => ?_, fun i a b c d h1 _ => ?_⟩
  · exact hcol i a b c d ⟨h1.1, Sum.inl_injective h1.2⟩ ⟨h2.1, Sum.inl_injective h2.2⟩
  · exact absurd h1.2 Sum.inl_ne_inr

theorem mixedNumber_spec [Finite V] (G : SimpleGraph V) :
    1 ≤ mixedNumber G ∧ ∃ s q, s + q = mixedNumber G ∧ HasMixedLayout G s q := by
  obtain ⟨k, h1, h2, _⟩ := exists_layouts G
  exact Nat.sInf_mem (s := {k | 1 ≤ k ∧ ∃ s q, s + q = k ∧ HasMixedLayout G s q})
    ⟨k, h1, k, 0, rfl, h2.toMixed⟩

theorem mixedNumber_le {s q : ℕ} (hk : 1 ≤ s + q) (h : HasMixedLayout G s q) :
    mixedNumber G ≤ s + q :=
  Nat.sInf_le ⟨hk, s, q, rfl, h⟩

theorem mixedNumber_le_stackNumber [Finite V] (G : SimpleGraph V) :
    mixedNumber G ≤ stackNumber G := by
  have h := stackNumber_spec G
  exact mixedNumber_le (q := 0) h.1 h.2.toMixed

end QueuePaper
