import conjectures.steinitz_polynomial_grid.Sectors

/-! Section 5 of `PROOF.md`: the tripods. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V} {ρ : Fin 3 → V → ℝ}

namespace Wood

variable (W : Wood S a ρ)

/-- Every parent is a neighbour (by counting edges). -/
theorem adj_par {x : V} (hx : Inner a x) (i : Fin 3) : S.Adj x (W.par i x) := by
  let E : Finset (V × V) := {p | S.Adj p.1 p.2}
  have hE : #E + 12 = 6 * Fintype.card V := by
    have h := S.count
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [← h]; congr 1; symm
    refine card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht; simp only [mem_filter, mem_univ, true_and, E] at ht ⊢; exact ⟨z, ht⟩
    · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' h
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at ht ht' h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, S.uniq ht ht'⟩
    · rintro ⟨x, y⟩ h; simp only [mem_filter, mem_univ, true_and, E] at h
      obtain ⟨z, hz⟩ := h; exact ⟨(x, y, z), by simpa using hz, rfl⟩
  let I : Finset V := {x | Inner a x}
  have hI : #I + 3 = Fintype.card V := by
    have : (univ : Finset V) = I ∪ univ.image a := by
      ext v; simp only [mem_univ, mem_union, I, mem_filter, true_and, mem_image, true_iff]
      by_cases h : Inner a v
      · exact Or.inl h
      · unfold Inner at h; push Not at h; obtain ⟨k, hk⟩ := h; exact Or.inr ⟨k, hk.symm⟩
    rw [← card_univ, this, card_union_of_disjoint, card_image_of_injective _ W.a_inj]
    · simp
    · rw [disjoint_left]; intro v hv hv'
      simp only [I, mem_filter, mem_univ, true_and, mem_image] at hv hv'
      obtain ⟨k, hk⟩ := hv'; exact hv k hk.symm
  let A : Finset (V × Fin 3) := I ×ˢ univ
  let B : Finset (V × Fin 3) := A.filter fun p => S.Adj p.1 (W.par p.2 p.1)
  have hA : #A = 3 * #I := by simp [A, card_product, mul_comm]
  let O : Finset (V × V) := (univ : Finset (Fin 3)).offDiag.image fun p => (a p.1, a p.2)
  have hO : #O ≤ 6 := by
    refine card_image_le.trans ?_
    simp [offDiag_card]
  have hsub : E ⊆ O ∪ (B.image (fun p => (p.1, W.par p.2 p.1)) ∪ B.image (fun p => (W.par p.2 p.1, p.1))) := by
    rintro ⟨x, y⟩ h
    have h : S.Adj x y := by simpa [E] using h
    by_cases hi : Inner a x ∨ Inner a y
    · obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := W.edge_par h hi
      · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨(x, i), ?_, by rw [← h2]⟩))
        simp only [B, A, I, mem_filter, mem_product, mem_univ, and_true, true_and]
        exact ⟨h1, h2 ▸ h⟩
      · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(y, i), ?_, by rw [← h2]⟩))
        simp only [B, A, I, mem_filter, mem_product, mem_univ, and_true, true_and]
        exact ⟨h1, h2 ▸ h.symm⟩
    · push Not at hi
      have h1 : ∃ k, x = a k := by have := hi.1; unfold Inner at this; push Not at this; exact this
      have h2 : ∃ k, y = a k := by have := hi.2; unfold Inner at this; push Not at this; exact this
      obtain ⟨k, rfl⟩ := h1; obtain ⟨l, rfl⟩ := h2
      exact mem_union_left _ (mem_image.2 ⟨(k, l), by simpa using fun e => h.ne (by rw [e]), rfl⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le O (B.image (fun p => (p.1, W.par p.2 p.1)) ∪ B.image (fun p => (W.par p.2 p.1, p.1)))
  have h3 := card_union_le (B.image (fun p => (p.1, W.par p.2 p.1))) (B.image (fun p => (W.par p.2 p.1, p.1)))
  have h4 : #(B.image (fun p => (p.1, W.par p.2 p.1))) ≤ #B := card_image_le
  have h5 : #(B.image (fun p => (W.par p.2 p.1, p.1))) ≤ #B := card_image_le
  have hBA : B = A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have : (x, i) ∈ B := by rw [hBA]; simp [A, I, hx]
  exact (mem_filter.1 this).2

/-- the part of `X` in the sector -/
noncomputable def cut (X : Finset V) (i : Fin 3) (v : V) : Finset V := X.filter fun x => W.Sec i v x

theorem exists_pick (X : Finset V) (hX : X.Nonempty) (t : ℕ) : ∃ v ∈ X,
    (∃ i, t < #(W.cut X i v) ∧ ∀ u ∈ X, ∀ k, t < #(W.cut X k u) → #(W.cut X i v) ≤ #(W.cut X k u)) ∨
    (∀ u ∈ X, ∀ k, #(W.cut X k u) ≤ t) := by
  let P : Finset (V × Fin 3) := (X ×ˢ univ).filter fun p => t < #(W.cut X p.2 p.1)
  by_cases h : P.Nonempty
  · obtain ⟨⟨v, i⟩, h1, h2⟩ := exists_min_image P (fun p => #(W.cut X p.2 p.1)) h
    simp only [P, mem_filter, mem_product, mem_univ, and_true] at h1
    refine ⟨v, h1.1, Or.inl ⟨i, h1.2, fun u hu k hk => h2 (u, k) ?_⟩⟩
    simp [P, hu, hk]
  · obtain ⟨v, hv⟩ := hX
    refine ⟨v, hv, Or.inr fun u hu k => ?_⟩
    by_contra hcon
    exact h ⟨(u, k), by simp only [P, mem_filter, mem_product, mem_univ, and_true]; exact ⟨hu, not_le.1 hcon⟩⟩

noncomputable def pick (X : Finset V) (t : ℕ) : V :=
  if h : X.Nonempty then (W.exists_pick X h t).choose else a 0

theorem pick_spec {X : Finset V} (h : X.Nonempty) (t : ℕ) : W.pick X t ∈ X ∧
    ((∃ i, t < #(W.cut X i (W.pick X t)) ∧
      ∀ u ∈ X, ∀ k, t < #(W.cut X k u) → #(W.cut X i (W.pick X t)) ≤ #(W.cut X k u)) ∨
    (∀ u ∈ X, ∀ k, #(W.cut X k u) ≤ t)) := by
  unfold pick; rw [dif_pos h]; exact (W.exists_pick X h t).choose_spec

/-- the regions, with their thresholds and depths -/
inductive Node : Finset V → ℕ → ℕ → Prop
  | root (X : Finset V) (hX : ∀ x, x ∈ X ↔ Inner a x) (hne : X.Nonempty) : Node X (#X / 2) 1
  | step {X : Finset V} {t d : ℕ} (h : Node X t d) (i : Fin 3) (hne : (W.cut X i (W.pick X t)).Nonempty) :
      Node (W.cut X i (W.pick X t))
        (if #(W.cut X i (W.pick X t)) ≤ t then #(W.cut X i (W.pick X t)) / 2 else t) (d + 1)

variable {W}

theorem mem_cut {X : Finset V} {i : Fin 3} {v x : V} : x ∈ W.cut X i v ↔ x ∈ X ∧ W.Sec i v x := by simp [cut]

theorem Node.ne {X : Finset V} {t d : ℕ} (h : W.Node X t d) : X.Nonempty := by
  cases h <;> assumption

theorem Node.one_le {X : Finset V} {t d : ℕ} (h : W.Node X t d) : 1 ≤ d := by
  cases h <;> omega

theorem Node.inner {X : Finset V} {t d : ℕ} (h : W.Node X t d) : ∀ x ∈ X, Inner a x := by
  induction h with
  | root X hX _ => exact fun x hx => (hX x).1 hx
  | step _ i _ ih => exact fun x hx => ih x (mem_cut.1 hx).1

theorem Node.pick_inner {X : Finset V} {t d : ℕ} (h : W.Node X t d) : Inner a (W.pick X t) :=
  h.inner _ (W.pick_spec h.ne t).1

theorem Node.exit {X : Finset V} {t d : ℕ} (h : W.Node X t d) : ∀ u ∈ X, ∀ j s s', s ≤ s' →
    W.pt j u s ∉ X → W.pt j u s' ∉ X := by
  induction h with
  | root X hX _ =>
    intro u _ j s s' hs h1 h2
    rw [hX] at h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have : ∀ k, W.pt j u (s + k) = W.pt j u s := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [← add_assoc, pt_succ, ih, W.par_outer h1]
    rw [this] at h2; exact h1 h2
  | @step X t d h i _ ih =>
    intro u hu j s s' hs h1 h2
    rw [mem_cut] at hu h1 h2
    by_cases h3 : W.pt j u s ∈ X
    · exact sec_exit h.pick_inner hu.2 hs (fun h4 => h1 ⟨h3, h4⟩) h2.2
    · exact ih u hu.1 j s s' hs h3 h2.1

theorem Node.uniq {X : Finset V} {t d : ℕ} (h : W.Node X t d) : ∀ {X' : Finset V} {t' : ℕ} {x : V},
    W.Node X' t' d → x ∈ X → x ∈ X' → X = X' ∧ t = t' := by
  induction h with
  | root X hX _ =>
    intro X' t' x h' _ _
    generalize hd : (1 : ℕ) = d at h'
    cases h' with
    | root X' hX' _ =>
      have : X = X' := by ext y; rw [hX, hX']
      subst this; exact ⟨rfl, rfl⟩
    | step h' _ _ => have := h'.one_le; omega
  | @step X t d h i hne ih =>
    intro X' t' x h' hx hx'
    generalize hd : d + 1 = d' at h'
    cases h' with
    | root X' hX' _ => have := h.one_le; omega
    | @step Y s e h' j hne' =>
      obtain rfl : d = e := by omega
      rw [mem_cut] at hx hx'
      obtain ⟨rfl, rfl⟩ := ih h' hx.1 hx'.1
      obtain rfl := sec_uniq hx.2 hx'.2
      exact ⟨rfl, rfl⟩

/-- the region of smaller depth around a region -/
theorem Node.anc {X : Finset V} {t d : ℕ} (h : W.Node X t d) : ∀ e, 1 ≤ e → e < d →
    ∃ Y s i, W.Node Y s e ∧ X ⊆ W.cut Y i (W.pick Y s) := by
  induction h with
  | root X hX _ => intro e h1 h2; omega
  | @step X t d h i hne ih =>
    intro e h1 h2
    by_cases he : e = d
    · subst he; exact ⟨X, t, i, h, subset_rfl⟩
    · obtain ⟨Y, s, j, hY, hs⟩ := ih e h1 (by omega)
      exact ⟨Y, s, j, hY, fun x hx => hs (mem_cut.1 hx).1⟩

/-- A corner lies on the tripod of exactly one region. -/
theorem Node.at_uniq {X X' : Finset V} {t t' d d' : ℕ} {x : V} (h : W.Node X t d) (h' : W.Node X' t' d')
    (hx : x ∈ X) (hx' : x ∈ X') (ho : ∃ i, W.On i (W.pick X t) x) (ho' : ∃ i, W.On i (W.pick X' t') x) :
    X = X' ∧ t = t' ∧ d = d' := by
  have key : ∀ {X X' : Finset V} {t t' d d' : ℕ}, W.Node X t d → W.Node X' t' d' → x ∈ X → x ∈ X' →
      (∃ i, W.On i (W.pick X t) x) → ¬d < d' := by
    intro X X' t t' d d' h h' hx hx' ⟨j, hj⟩ hd
    obtain ⟨Y, s, i, hY, hs⟩ := h'.anc d h.one_le hd
    obtain ⟨rfl, rfl⟩ := h.uniq hY hx (mem_cut.1 (hs hx')).1
    exact sec_not_on (mem_cut.1 (hs hx')).2 hj
  obtain rfl : d = d' := le_antisymm (not_lt.1 (key h' h hx' hx ho')) (not_lt.1 (key h h' hx hx' ho))
  obtain ⟨rfl, rfl⟩ := h.uniq h' hx hx'
  exact ⟨rfl, rfl, rfl⟩

theorem exists_node {x : V} (hx : Inner a x) :
    ∃ X t d, W.Node X t d ∧ x ∈ X ∧ ∃ i, W.On i (W.pick X t) x := by
  have key : ∀ m X t d, W.Node X t d → x ∈ X → #X = m →
      ∃ X t d, W.Node X t d ∧ x ∈ X ∧ ∃ i, W.On i (W.pick X t) x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro X t d h hxX hm
    by_cases ho : ∃ i, W.On i (W.pick X t) x
    · exact ⟨X, t, d, h, hxX, ho⟩
    · push Not at ho
      obtain ⟨i, hi⟩ := sec_cover h.pick_inner ho
      have hxc : x ∈ W.cut X i (W.pick X t) := mem_cut.2 ⟨hxX, hi⟩
      refine ih _ ?_ _ _ _ (h.step i ⟨x, hxc⟩) hxc rfl
      rw [← hm]
      exact card_lt_card ⟨filter_subset _ _, fun h' =>
        not_sec_self i _ (mem_cut.1 (h' (W.pick_spec h.ne t).1)).2⟩
  exact key _ _ _ _ (Node.root ({x | Inner a x} : Finset V) (by simp) ⟨x, by simpa using hx⟩) (by simpa using hx) rfl

/-- a neighbour of a region lies on the tripod of a region around it -/
theorem Node.nbr {X : Finset V} {t d : ℕ} (h : W.Node X t d) : ∀ u ∈ X, ∀ y, Inner a y → y ∉ X → S.Adj u y →
    ∃ Y s e, W.Node Y s e ∧ e < d ∧ X ⊆ Y ∧ y ∈ Y ∧ ∃ i, W.On i (W.pick Y s) y := by
  induction h with
  | root X hX _ => intro u _ y hy h1; exact absurd ((hX y).2 hy) h1
  | @step X t d h i hne ih =>
    intro u hu y hy h1 huy
    by_cases hyX : y ∈ X
    · refine ⟨X, t, d, h, by omega, filter_subset _ _, hyX, ?_⟩
      by_contra ho
      push Not at ho
      obtain ⟨k, hk⟩ := sec_cover h.pick_inner ho
      have := sec_adj h.pick_inner (mem_cut.1 hu).2 hk huy
      subst this
      exact h1 (mem_cut.2 ⟨hyX, hk⟩)
    · obtain ⟨Y, s, e, h2, h3, h4, h5⟩ := ih u (mem_cut.1 hu).1 y hy hyX huy
      exact ⟨Y, s, e, h2, by omega, fun x hx => h4 (mem_cut.1 hx).1, h5⟩

/-- the depth is logarithmic -/
theorem Node.depth {X : Finset V} {t d : ℕ} (h : W.Node X t d) : #X ≤ 2 * t + 1 ∧
    ∃ (e : ℕ) (K : Finset (Fin 3)), d + #K ≤ 4 * e + 4 ∧ 2 ^ e ≤ Fintype.card V ∧
      t * 2 ^ (e + 1) ≤ Fintype.card V ∧ ∀ u ∈ X, ∀ k, t < #(W.cut X k u) → k ∈ K := by
  induction h with
  | root X hX hne =>
    have := card_le_univ X
    have := card_pos.2 hne
    refine ⟨by omega, 0, univ, by simp, by simpa using by omega, by omega, fun _ _ _ _ => mem_univ _⟩
  | @step X t d h i hne ih =>
    obtain ⟨h1, e, K, h2, h3, h4, h5⟩ := ih
    obtain ⟨hp, hs⟩ := W.pick_spec h.ne t
    set c := W.pick X t with hc
    have hpos := card_pos.2 hne
    by_cases hle : #(W.cut X i c) ≤ t
    · rw [if_pos hle]
      have h6 : 1 ≤ t := by omega
      refine ⟨by omega, e + 1, univ, ?_, ?_, ?_, fun _ _ _ _ => mem_univ _⟩
      · simp; omega
      · nlinarith [Nat.one_le_two_pow (n := e + 1)]
      · have : #(W.cut X i c) / 2 * 2 ≤ t := by omega
        calc #(W.cut X i c) / 2 * 2 ^ (e + 1 + 1) = (#(W.cut X i c) / 2 * 2) * 2 ^ (e + 1) := by ring
          _ ≤ t * 2 ^ (e + 1) := Nat.mul_le_mul_right _ this
          _ ≤ _ := h4
    · rw [if_neg hle]
      push Not at hle
      obtain ⟨i0, hi0, hmin⟩ := hs.resolve_right (fun h' => absurd (h' c hp i) (not_le.2 hle))
      have hdis : ∀ j k, j ≠ k → #(W.cut X j c) + #(W.cut X k c) + 1 ≤ #X := by
        intro j k hjk
        have hd : Disjoint (W.cut X j c) (W.cut X k c) := by
          rw [disjoint_left]; intro x hx hx'
          exact hjk (sec_uniq (mem_cut.1 hx).2 (mem_cut.1 hx').2)
        rw [← card_union_of_disjoint hd]
        exact card_lt_card ⟨union_subset (filter_subset _ _) (filter_subset _ _), fun h' => by
          rcases mem_union.1 (h' hp) with h | h <;> exact not_sec_self _ _ (mem_cut.1 h).2⟩
      have hii : i = i0 := by
        by_contra hne'
        have := hdis i i0 hne'; omega
      subst hii
      have hcard : #(W.cut X i c) ≤ #X := card_le_card (filter_subset _ _)
      have hiK := h5 c hp i hle
      refine ⟨by omega, e, K.erase i, ?_, h3, h4, ?_⟩
      · rw [card_erase_of_mem hiK]; have := card_pos.2 ⟨i, hiK⟩; omega
      · intro u hu k hk
        have hu' := mem_cut.1 hu
        have hmono : W.cut (W.cut X i c) k u ⊆ W.cut X k u := fun x hx =>
          mem_cut.2 ⟨(mem_cut.1 (mem_cut.1 hx).1).1, (mem_cut.1 hx).2⟩
        have hbig : t < #(W.cut X k u) := hk.trans_le (card_le_card hmono)
        refine mem_erase.2 ⟨?_, h5 u hu'.1 k hbig⟩
        rintro rfl
        have h6 := hmin u hu'.1 k hbig
        refine absurd h6 (not_le.2 (card_lt_card ⟨fun x hx => mem_cut.2 ⟨(mem_cut.1 hx).1,
          sec_nest h.pick_inner hu'.2 (mem_cut.1 hx).2⟩, fun h' => ?_⟩))
        exact not_sec_self k u (mem_cut.1 (h' hu)).2

end Wood

/-- The tripods: `cen x` is the centre of the tripod of `x`, `dep x` its depth, `reg x` its region, and the leg
of colour `i` of the tripod with centre `c` is `pt i c 0, ..., pt i c (N i c)`, the last one being its end. -/
structure Trip (W : Wood S a ρ) (dep : V → ℕ) (cen : V → V) (reg : V → Finset V) (N : Fin 3 → V → ℕ)
    (D : ℕ) : Prop where
  out : ∀ x, ¬Inner a x → dep x = 0
  pos : ∀ x, Inner a x → 1 ≤ dep x
  le : ∀ x, dep x ≤ D
  cenI : ∀ x, Inner a x → Inner a (cen x)
  Npos : ∀ x, Inner a x → ∀ i, 1 ≤ N i (cen x)
  leg : ∀ x, Inner a x → ∃ i t, t < N i (cen x) ∧ x = W.pt i (cen x) t
  legc : ∀ x, Inner a x → ∀ i t, t < N i (cen x) →
    Inner a (W.pt i (cen x) t) ∧ cen (W.pt i (cen x) t) = cen x ∧ dep (W.pt i (cen x) t) = dep x
  endd : ∀ x, Inner a x → ∀ i, dep (W.pt i (cen x) (N i (cen x))) < dep x
  endr : ∀ x, Inner a x → ∀ i, Inner a (W.pt i (cen x) (N i (cen x))) →
    reg x ⊆ reg (W.pt i (cen x) (N i (cen x)))
  regm : ∀ x, Inner a x → x ∈ reg x
  same : ∀ x y z, Inner a x → Inner a y → z ∈ reg x → z ∈ reg y → dep x = dep y → cen x = cen y
  adj : ∀ x y, S.Adj x y → Inner a x → Inner a y → dep y ≤ dep x → x ∈ reg y

theorem Wood.exists_trip (W : Wood S a ρ) :
    ∃ dep cen reg N, Trip W dep cen reg N (4 * Nat.log 2 (Fintype.card V) + 4) := by
  have hex : ∀ x, ∃ (X : Finset V) (t d : ℕ), Inner a x → W.Node X t d ∧ x ∈ X ∧ ∃ i, W.On i (W.pick X t) x := by
    intro x
    by_cases hx : Inner a x
    · obtain ⟨X, t, d, h⟩ := Wood.exists_node (W := W) hx; exact ⟨X, t, d, fun _ => h⟩
    · exact ⟨∅, 0, 0, fun h => absurd h hx⟩
  choose X t d hX using hex
  have hnode := fun x hx => (hX x hx).1
  have hmem := fun x hx => (hX x hx).2.1
  have hon := fun x hx => (hX x hx).2.2
  let dep : V → ℕ := fun x => if Inner a x then d x else 0
  let cen : V → V := fun x => W.pick (X x) (t x)
  have dI : ∀ x, Inner a x → dep x = d x := fun x hx => by simp [dep, hx]
  have dO : ∀ x, ¬Inner a x → dep x = 0 := fun x hx => by simp [dep, hx]
  -- the leg lengths
  have hN : ∀ i x, ∃ n, Inner a x → W.pt i (cen x) n ∉ X x ∧ ∀ s < n, W.pt i (cen x) s ∈ X x := by
    intro i x
    by_cases hx : Inner a x
    · have hc := (hnode x hx).pick_inner
      have he : ∃ n, W.pt i (cen x) n ∉ X x := by
        obtain ⟨n, hn⟩ := W.on_top hc i
        exact ⟨n, fun h => (hnode x hx).inner _ h i hn.symm⟩
      exact ⟨Nat.find he, fun _ => ⟨Nat.find_spec he, fun s hs => not_not.1 (Nat.find_min he hs)⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose N0 hN0 using hN
  have hsame : ∀ x, Inner a x → ∀ y, y ∈ X x → (∃ i, W.On i (cen x) y) → X y = X x ∧ t y = t x ∧ d y = d x := by
    intro x hx y hy ho
    have hyI := (hnode x hx).inner y hy
    exact (hnode y hyI).at_uniq (hnode x hx) (hmem y hyI) hy (hon y hyI) ho
  have hcX : ∀ x, Inner a x → cen x ∈ X x := fun x hx => (W.pick_spec (hnode x hx).ne _).1
  have hcs : ∀ x, Inner a x → X (cen x) = X x ∧ t (cen x) = t x ∧ d (cen x) = d x := fun x hx =>
    hsame x hx _ (hcX x hx) ⟨0, Wood.On.refl W 0 _⟩
  have hcc : ∀ x, Inner a x → cen (cen x) = cen x := fun x hx => by
    show W.pick _ _ = W.pick _ _; rw [(hcs x hx).1, (hcs x hx).2.1]
  let N : Fin 3 → V → ℕ := fun i c => N0 i c
  have hNc : ∀ x, Inner a x → ∀ i, W.pt i (cen x) (N i (cen x)) ∉ X x ∧ ∀ s < N i (cen x), W.pt i (cen x) s ∈ X x := by
    intro x hx i
    have := hN0 i (cen x) (hnode x hx).pick_inner
    rwa [hcc x hx, (hcs x hx).1] at this
  refine ⟨dep, cen, X, N, dO, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem, ?_, ?_⟩
  · intro x hx; rw [dI x hx]; exact (hnode x hx).one_le
  · intro x
    by_cases hx : Inner a x
    · rw [dI x hx]
      obtain ⟨-, e, K, h1, h2, -⟩ := (hnode x hx).depth
      have := Nat.le_log_of_pow_le (by norm_num) h2
      omega
    · rw [dO x hx]; omega
  · exact fun x hx => (hnode x hx).pick_inner
  · intro x hx i
    by_contra h
    have h0 : N i (cen x) = 0 := by omega
    have := (hNc x hx i).1
    rw [h0] at this; exact this (hcX x hx)
  · intro x hx
    obtain ⟨i, s, hs⟩ := hon x hx
    refine ⟨i, s, ?_, hs⟩
    by_contra h
    exact (hnode x hx).exit _ (hcX x hx) i _ s (not_lt.1 h) (hNc x hx i).1 (hs ▸ hmem x hx)
  · intro x hx i s hs
    have h1 := (hNc x hx i).2 s hs
    have h2 := (hnode x hx).inner _ h1
    obtain ⟨e1, e2, e3⟩ := hsame x hx _ h1 ⟨i, s, rfl⟩
    refine ⟨h2, ?_, by rw [dI _ h2, dI x hx, e3]⟩
    show W.pick _ _ = W.pick _ _; rw [e1, e2]
  all_goals
    try
      intro x hx i
      have hend := (hNc x hx i).1
      have hpos : 1 ≤ N i (cen x) := by
        by_contra h
        have h0 : N i (cen x) = 0 := by omega
        rw [h0] at hend; exact hend (hcX x hx)
      have hlast := (hNc x hx i).2 (N i (cen x) - 1) (by omega)
      have hstep : S.Adj (W.pt i (cen x) (N i (cen x) - 1)) (W.pt i (cen x) (N i (cen x))) := by
        have := W.adj_par ((hnode x hx).inner _ hlast) i
        rwa [← W.pt_succ, Nat.sub_add_cancel hpos] at this
  · by_cases he : Inner a (W.pt i (cen x) (N i (cen x)))
    · obtain ⟨Y, s, e, h1, h2, h3, h4, h5⟩ := (hnode x hx).nbr _ hlast _ he hend hstep
      have := (hnode _ he).at_uniq h1 (hmem _ he) h4 (hon _ he) h5
      rw [dI _ he, dI x hx, this.2.2]; exact h2
    · rw [dO _ he, dI x hx]; exact (hnode x hx).one_le
  · intro he
    obtain ⟨Y, s, e, h1, h2, h3, h4, h5⟩ := (hnode x hx).nbr _ hlast _ he hend hstep
    have := (hnode _ he).at_uniq h1 (hmem _ he) h4 (hon _ he) h5
    rw [this.1]; exact h3
  · intro x y z hx hy hzx hzy hd
    rw [dI x hx, dI y hy] at hd
    have h1 := hnode x hx; rw [hd] at h1
    obtain ⟨e1, e2⟩ := h1.uniq (hnode y hy) hzx hzy
    show W.pick _ _ = W.pick _ _; rw [e1, e2]
  · intro x y hxy hx hy hd
    rw [dI x hx, dI y hy] at hd
    by_cases hyX : y ∈ X x
    · rcases hd.lt_or_eq with h | h
      · obtain ⟨Y, s, i, h1, h2⟩ := (hnode x hx).anc _ (hnode y hy).one_le h
        obtain ⟨e1, e2⟩ := h1.uniq (hnode y hy) (Wood.mem_cut.1 (h2 hyX)).1 (hmem y hy)
        rw [← e1]; exact (Wood.mem_cut.1 (h2 (hmem x hx))).1
      · have h1 := hnode x hx; rw [← h] at h1
        rw [← (h1.uniq (hnode y hy) hyX (hmem y hy)).1]; exact hmem x hx
    · obtain ⟨Y, s, e, h1, h2, h3, h4, h5⟩ := (hnode x hx).nbr x (hmem x hx) y hy hyX hxy
      have := (hnode _ hy).at_uniq h1 (hmem _ hy) h4 (hon _ hy) h5
      rw [this.1]; exact h3 (hmem x hx)

end Sphere

end PolyhedraGrid
