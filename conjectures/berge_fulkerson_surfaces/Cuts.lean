import conjectures.berge_fulkerson_surfaces.NetDelete

/-!
# Small cuts in a smallest cubic graph without the six matchings
-/

namespace BFS

open Finset Classical

variable {V : Type} [Fintype V]

/-- A smallest graph of the class without the six matchings. -/
structure Min (G : Cubic V) (c : ℕ) : Prop where
  conn : ∀ X : Finset V, X.Nonempty → X ≠ univ →
    2 ≤ (univ.filter fun d : Dart V => d.1 ∈ X ∧ (G.mate d).1 ∉ X).card
  faces : G.FacesC c
  small : Smaller c (Fintype.card V)
  nbf : ¬ G.BF

/-- The darts that leave `X`. -/
noncomputable def ct (G : Cubic V) (X : Finset V) : Finset (Dart V) :=
  univ.filter fun d => d.1 ∈ X ∧ (G.mate d).1 ∉ X

theorem mem_ct {G : Cubic V} {X : Finset V} {d : Dart V} : d ∈ ct G X ↔ d.1 ∈ X ∧ (G.mate d).1 ∉ X := by
  simp [ct]

theorem mate_inj (G : Cubic V) : Function.Injective G.mate := fun a b h => by
  rw [← G.invol a, h, G.invol]

theorem ct_compl (G : Cubic V) (X : Finset V) : (ct G Xᶜ).card = (ct G X).card := by
  rw [← card_image_of_injective (ct G X) (mate_inj G)]
  congr 1
  ext d
  simp only [mem_image, mem_ct, mem_compl, not_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨G.mate d, ⟨h2, by rwa [G.invol]⟩, G.invol d⟩
  · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, by rwa [G.invol]⟩

theorem ct_submod (G : Cubic V) (X Y : Finset V) :
    (ct G (X ∩ Y)).card + (ct G (X ∪ Y)).card ≤ (ct G X).card + (ct G Y).card := by
  simp only [ct, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  by_cases h1 : d.1 ∈ X <;> by_cases h2 : d.1 ∈ Y <;> by_cases h3 : (G.mate d).1 ∈ X <;>
    by_cases h4 : (G.mate d).1 ∈ Y <;> simp [h1, h2, h3, h4]

/-- The darts at the vertices of `X`. -/
theorem darts_card (X : Finset V) : (univ.filter fun d : Dart V => d.1 ∈ X).card = 3 * X.card := by
  have : (univ.filter fun d : Dart V => d.1 ∈ X) = X ×ˢ (univ : Finset (Fin 3)) := by
    ext ⟨x, i⟩; simp
  rw [this, card_product]
  simp [mul_comm]

/-- An edge inside `X`. -/
theorem inner_dart {G : Cubic V} {X : Finset V} (h : (ct G X).card < 3 * X.card) :
    ∃ d : Dart V, d.1 ∈ X ∧ (G.mate d).1 ∈ X := by
  by_contra hne
  push Not at hne
  have : (univ.filter fun d : Dart V => d.1 ∈ X) ⊆ ct G X := by
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    exact mem_ct.mpr ⟨hd, hne d hd⟩
  have := card_le_card this
  rw [darts_card] at this
  omega

theorem even_inner (G : Cubic V) (s : Finset (Dart V)) (hs : ∀ d ∈ s, G.mate d ∈ s) : s.card % 2 = 0 := by
  have h : ∑ d ∈ s, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun d _ => G.mate d) ?_ ?_ ?_ ?_
    · intro d _; decide
    · intro d _ _; exact G.ne d
    · intro d hd; exact hs d hd
    · intro d _; exact G.invol d
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  have := (ZMod.natCast_eq_zero_iff _ _).mp h
  omega

/-- Loops are impossible. -/
theorem no_loop {G : Cubic V} {c : ℕ} (M : Min G c) (d : Dart V) : (G.mate d).1 ≠ d.1 := by
  intro h
  by_cases hu : ({d.1} : Finset V) = univ
  · have := even_inner G univ (fun _ _ => mem_univ _)
    have h1 := darts_card ({d.1} : Finset V)
    have h2 : (univ.filter fun e : Dart V => e.1 ∈ ({d.1} : Finset V)) = univ := by
      rw [hu]; simp
    rw [h2, card_singleton] at h1
    omega
  · have h2 := M.conn {d.1} (singleton_nonempty _) hu
    have h1 := darts_card ({d.1} : Finset V)
    have : (univ.filter fun e : Dart V => e.1 ∈ ({d.1} : Finset V) ∧ (G.mate e).1 ∉ ({d.1} : Finset V)) ⊆
        ((univ.filter fun e : Dart V => e.1 ∈ ({d.1} : Finset V)).erase d).erase (G.mate d) := by
      intro e he
      simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_erase] at he ⊢
      refine ⟨?_, ?_, he.1⟩
      · rintro rfl
        exact he.2 (by rw [G.invol])
      · rintro rfl
        exact he.2 h
    have := card_le_card this
    rw [card_erase_of_mem, card_erase_of_mem, h1, card_singleton] at this
    · omega
    · simp
    · simp [G.ne, h]

/-! ### Lists of deleted darts -/

/-- The choice of deleted darts that belongs to a list. -/
noncomputable def pick (ds : List (Dart V)) (x : V) : Option (Fin 3) :=
  if h : ∃ i, (x, i) ∈ ds then some h.choose else none

theorem pick_iff {ds : List (Dart V)} (h : ∀ d ∈ ds, ∀ e ∈ ds, d.1 = e.1 → d = e) (x : V) (i : Fin 3) :
    pick ds x = some i ↔ (x, i) ∈ ds := by
  unfold pick
  constructor
  · intro h'
    split_ifs at h' with h1
    rw [← Option.some.inj h']
    exact h1.choose_spec
  · intro h'
    have h1 : ∃ i, (x, i) ∈ ds := ⟨i, h'⟩
    rw [dif_pos h1]
    exact congrArg some (Prod.ext_iff.mp (h _ h1.choose_spec _ h' rfl)).2

theorem pick_none {ds : List (Dart V)} {x : V} (h : ∀ d ∈ ds, d.1 ≠ x) : pick ds x = none := by
  unfold pick
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact h _ hi rfl

/-- Deleting a nonempty matching such that what is left has no small cut. -/
theorem del_list {G : Cubic V} {c : ℕ} (M : Min G c) (ds : List (Dart V)) (hne : ds ≠ [])
    (h1 : ∀ d ∈ ds, ∀ e ∈ ds, d.1 = e.1 → d = e) (h2 : ∀ d ∈ ds, G.mate d ∈ ds)
    (hc : ∀ X : Finset V, X.Nonempty → X ≠ univ → 2 ≤ ((ct G X).filter (fun d => d ∉ ds)).card) :
    G.DelBF (pick ds) := by
  refine delBF M.faces M.small _ ?_ ?_ ?_
  · intro d hd
    rw [pick_iff h1] at hd ⊢
    exact h2 _ hd
  · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds hne
    refine ⟨d.1, ?_⟩
    rw [(pick_iff h1 d.1 d.2).mpr hd]
    simp
  · intro X hX hX'
    refine le_trans (hc X hX hX') (card_le_card ?_)
    intro d hd
    simp only [mem_filter, mem_ct, mem_univ, true_and] at hd ⊢
    exact ⟨hd.1.1, hd.1.2, fun h => hd.2 ((pick_iff h1 d.1 d.2).mp h)⟩

/-- A labelling that is right at the vertices outside `X`. -/
structure Out (G : Cubic V) (X : Finset V) (M : Dart V → Finset (Fin 6)) : Prop where
  sym : ∀ d, M (G.mate d) = M d
  two : ∀ d, d.1 ∉ X → (M d).card = 2
  dis : ∀ x, x ∉ X → ∀ i j, i ≠ j → Disjoint (M (x, i)) (M (x, j))

/-- One edge that is in no small cut can be deleted. -/
theorem del_one {G : Cubic V} {c : ℕ} (M : Min G c) (d : Dart V) (X : Finset V) (h1 : d.1 ∈ X)
    (h2 : (G.mate d).1 ∈ X)
    (hc : ∀ Y : Finset V, Y.Nonempty → Y ≠ univ → (d ∈ ct G Y ∨ G.mate d ∈ ct G Y) → 3 ≤ (ct G Y).card) :
    ∃ L, Out G X L := by
  have hl := no_loop M d
  obtain ⟨L, e1, e2, e3, _⟩ := del_list M [d, G.mate d] (by simp)
    (by
      intro e he f hf h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · rfl
      · exact absurd h.symm hl
      · exact absurd h hl
      · rfl)
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      rcases he with rfl | rfl
      · right; rfl
      · left; exact G.invol _)
    (by
      intro Y hY hY'
      by_cases h : d ∈ ct G Y ∨ G.mate d ∈ ct G Y
      · have h3 := hc Y hY hY' h
        have : ∃ f, (ct G Y).erase f ⊆ (ct G Y).filter (fun e => e ∉ [d, G.mate d]) := by
          rcases h with h | h
          · refine ⟨d, fun e he => ?_⟩
            rw [mem_erase] at he
            simp only [mem_filter, he.2, true_and, List.mem_cons, List.not_mem_nil, or_false, not_or]
            refine ⟨he.1, ?_⟩
            rintro rfl
            rw [mem_ct] at h he
            exact h.2 he.2.1
          · refine ⟨G.mate d, fun e he => ?_⟩
            rw [mem_erase] at he
            simp only [mem_filter, he.2, true_and, List.mem_cons, List.not_mem_nil, or_false, not_or]
            refine ⟨?_, he.1⟩
            rintro rfl
            rw [mem_ct] at h he
            exact he.2.2 h.1
        obtain ⟨f, hf⟩ := this
        have := card_le_card hf
        have := pred_card_le_card_erase (s := ct G Y) (a := f)
        omega
      · push Not at h
        rw [filter_true_of_mem]
        · exact M.conn Y hY hY'
        · intro e he h'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with rfl | rfl
          · exact h.1 he
          · exact h.2 he)
  have hS : ∀ x, x ∉ X → pick [d, G.mate d] x = none := by
    intro x hx
    apply pick_none
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (rintro rfl; first | exact hx h1 | exact hx h2)
  exact ⟨L, e1, fun e he => e2 e (by rw [hS _ he]; simp), fun x hx => e3 x (hS x hx)⟩

/-! ### Parity and gluing -/

theorem out_parity {G : Cubic V} {X : Finset V} {L : Dart V → Finset (Fin 6)} (h : Out G Xᶜ L) (i : Fin 6) :
    ((ct G X).filter (fun d => i ∈ L d)).card % 2 = (ct G X).card % 2 := by
  have six : ∀ x ∈ X, (univ.filter fun d : Dart V => d.1 = x ∧ i ∈ L d).card = 1 := by
    intro x hx
    have hx' : x ∉ Xᶜ := by simpa using hx
    have key : ∀ P Q R : Finset (Fin 6), P.card = 2 → Q.card = 2 → R.card = 2 → Part P Q R →
        (if i ∈ P then 1 else 0) + (if i ∈ Q then 1 else 0) + (if i ∈ R then 1 else 0) = 1 := by
      intro P Q R hP hQ hR hp
      have h1 := (part_iff hP hQ hR).mp hp i
      have k1 : i ∈ P → i ∉ Q := fun h => disjoint_left.mp hp.1 h
      have k2 : i ∈ P → i ∉ R := fun h => disjoint_left.mp hp.2.1 h
      have k3 : i ∈ Q → i ∉ R := fun h => disjoint_left.mp hp.2.2 h
      by_cases i ∈ P <;> by_cases i ∈ Q <;> by_cases i ∈ R <;> simp_all
    have h1 := key _ _ _ (h.two (x, 0) hx') (h.two (x, 1) hx') (h.two (x, 2) hx')
      ⟨h.dis x hx' _ _ (by decide), h.dis x hx' _ _ (by decide), h.dis x hx' _ _ (by decide)⟩
    rw [← h1]
    have : (univ.filter fun d : Dart V => d.1 = x ∧ i ∈ L d) =
        ((univ : Finset (Fin 3)).filter (fun j => i ∈ L (x, j))).image (fun j => (x, j)) := by
      ext ⟨y, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨j, h, rfl, rfl⟩
      · rintro ⟨k, h, rfl, rfl⟩; exact ⟨rfl, h⟩
    rw [this, card_image_of_injective _ (Prod.mk_right_injective x), card_filter, Fin.sum_univ_three]
  have h1 : (univ.filter fun d : Dart V => d.1 ∈ X ∧ i ∈ L d).card = X.card := by
    have : (univ.filter fun d : Dart V => d.1 ∈ X ∧ i ∈ L d) =
        X.biUnion (fun x => univ.filter fun d : Dart V => d.1 = x ∧ i ∈ L d) := by
      ext d; simp
    rw [this, card_biUnion, sum_congr rfl six]
    · simp
    · intro x _ y _ hxy
      refine disjoint_left.mpr ?_
      intro d h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hxy (h1.1.symm.trans h2.1)
  have h2 := even_inner G (univ.filter fun d : Dart V => (d.1 ∈ X ∧ (G.mate d).1 ∈ X) ∧ i ∈ L d) (by
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    rw [G.invol, h.sym]
    exact ⟨⟨hd.1.2, hd.1.1⟩, hd.2⟩)
  have h3 := even_inner G (univ.filter fun d : Dart V => (d.1 ∈ X ∧ (G.mate d).1 ∈ X)) (by
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    rw [G.invol]
    exact ⟨hd.2, hd.1⟩)
  have h4 : (univ.filter fun d : Dart V => d.1 ∈ X ∧ i ∈ L d).card =
      ((ct G X).filter (fun d => i ∈ L d)).card +
      (univ.filter fun d : Dart V => (d.1 ∈ X ∧ (G.mate d).1 ∈ X) ∧ i ∈ L d).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_ct]
      tauto
    · rw [disjoint_left]
      intro d h1 h2
      simp only [mem_filter, mem_univ, true_and, mem_ct] at h1 h2
      exact h1.1.2 h2.1.2
  have h5 : (univ.filter fun d : Dart V => d.1 ∈ X).card = (ct G X).card +
      (univ.filter fun d : Dart V => (d.1 ∈ X ∧ (G.mate d).1 ∈ X)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext d
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_ct]
      tauto
    · rw [disjoint_left]
      intro d h1 h2
      simp only [mem_filter, mem_univ, true_and, mem_ct] at h1 h2
      exact h1.2 h2.2
  rw [darts_card] at h5
  omega

theorem out_parity' {G : Cubic V} {X : Finset V} {L : Dart V → Finset (Fin 6)} (h : Out G X L) (i : Fin 6) :
    ((ct G X).filter (fun d => i ∈ L d)).card % 2 = (ct G X).card % 2 := by
  have h1 := out_parity (X := Xᶜ) (by simpa using h) i
  rw [ct_compl] at h1
  rw [← h1]
  congr 1
  rw [← card_image_of_injective _ (mate_inj G)]
  congr 1
  ext d
  simp only [mem_image, mem_filter, mem_ct, mem_compl, not_not]
  constructor
  · rintro ⟨e, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨h2, by rwa [G.invol]⟩, by rwa [h.sym]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨G.mate d, ⟨⟨h2, by rwa [G.invol]⟩, by rwa [h.sym]⟩, G.invol d⟩

/-- Two labellings, one for each side, that agree on the cut up to a permutation of the colours. -/
theorem glue {G : Cubic V} {X : Finset V} {L M : Dart V → Finset (Fin 6)} (h1 : Out G X L) (h2 : Out G Xᶜ M)
    (p : Equiv.Perm (Fin 6)) (hp : ∀ d ∈ ct G X, (M d).map p.toEmbedding = L d) : G.BF := by
  let N : Dart V → Finset (Fin 6) := fun d =>
    if d.1 ∈ X ∧ (G.mate d).1 ∈ X then (M d).map p.toEmbedding else L d
  have a1 : ∀ d, d.1 ∈ X → N d = (M d).map p.toEmbedding := by
    intro d hd
    by_cases h : (G.mate d).1 ∈ X
    · simp only [N, hd, h, and_self, if_true]
    · simp only [N, h, and_false, if_false]
      exact (hp d (mem_ct.mpr ⟨hd, h⟩)).symm
  have a2 : ∀ d, d.1 ∉ X → N d = L d := by
    intro d hd
    simp only [N, hd, false_and, if_false]
  refine ⟨N, ?_, ?_, ?_⟩
  · intro d
    simp only [N, G.invol, h1.sym, h2.sym, and_comm]
  · intro d
    by_cases h : d.1 ∈ X
    · rw [a1 d h, card_map]
      exact h2.two d (by simpa using h)
    · rw [a2 d h]
      exact h1.two d h
  · intro x i j hij
    by_cases h : x ∈ X
    · rw [a1 (x, i) h, a1 (x, j) h, disjoint_map]
      exact h2.dis x (by simpa using h) i j hij
    · rw [a2 (x, i) h, a2 (x, j) h]
      exact h1.dis x h i j hij

theorem perm_part {P Q R P' Q' R' : Finset (Fin 6)} (h1 : P.card = 2) (h2 : Q.card = 2) (h3 : R.card = 2)
    (h : Part P Q R) (h1' : P'.card = 2) (h2' : Q'.card = 2) (h3' : R'.card = 2) (h' : Part P' Q' R') :
    ∃ p : Equiv.Perm (Fin 6), P.map p.toEmbedding = P' ∧ Q.map p.toEmbedding = Q' ∧
      R.map p.toEmbedding = R' := by
  have std : ∀ {P Q R : Finset (Fin 6)}, P.card = 2 → Q.card = 2 → R.card = 2 → Part P Q R →
      ∃ p : Equiv.Perm (Fin 6), ({0, 1} : Finset (Fin 6)).map p.toEmbedding = P ∧
        ({2, 3} : Finset (Fin 6)).map p.toEmbedding = Q ∧ ({4, 5} : Finset (Fin 6)).map p.toEmbedding = R := by
    intro P Q R h1 h2 h3 h
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h1
    obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp h2
    obtain ⟨e, f, hef, rfl⟩ := card_eq_two.mp h3
    obtain ⟨g1, g2, g3⟩ := h
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at g1 g2 g3
    have inj : Function.Injective ![a, b, c, d, e, f] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), ?_, ?_, ?_⟩ <;> ext x <;> simp [eq_comm]
  obtain ⟨p, p1, p2, p3⟩ := std h1 h2 h3 h
  obtain ⟨q, q1, q2, q3⟩ := std h1' h2' h3' h'
  refine ⟨p.symm.trans q, ?_, ?_, ?_⟩
  · rw [← p1, ← q1, map_map]; congr 1; ext x; simp
  · rw [← p2, ← q2, map_map]; congr 1; ext x; simp
  · rw [← p3, ← q3, map_map]; congr 1; ext x; simp

theorem perm_one {P P' : Finset (Fin 6)} (h1 : P.card = 2) (h1' : P'.card = 2) :
    ∃ p : Equiv.Perm (Fin 6), P.map p.toEmbedding = P' := by
  have ext : ∀ P : Finset (Fin 6), P.card = 2 → ∃ Q R : Finset (Fin 6), Q.card = 2 ∧ R.card = 2 ∧ Part P Q R := by
    intro P hP
    have h4 : Pᶜ.card = 4 := by rw [card_compl, hP]; rfl
    obtain ⟨Q, hQ, hQ'⟩ := exists_subset_card_eq (show 2 ≤ Pᶜ.card by omega)
    refine ⟨Q, Pᶜ \ Q, hQ', by rw [card_sdiff_of_subset hQ]; omega, ?_, ?_, ?_⟩
    · exact disjoint_compl_right.mono_right hQ
    · exact disjoint_compl_right.mono_right sdiff_subset
    · exact disjoint_sdiff
  obtain ⟨Q, R, a1, a2, a3⟩ := ext P h1
  obtain ⟨Q', R', b1, b2, b3⟩ := ext P' h1'
  obtain ⟨p, hp, _⟩ := perm_part h1 a1 a2 a3 h1' b1 b2 b3
  exact ⟨p, hp⟩

/-! ### The cuts -/

/-- On one side of a 2-edge cut an edge can be deleted, so the other side has a labelling. -/
theorem half2 {G : Cubic V} {c : ℕ} (M : Min G c) {X : Finset V} (hX : X.Nonempty) (hX' : X ≠ univ)
    (h : (ct G X).card = 2) : ∃ L, Out G X L := by
  let fam : Finset (Finset V) := X.powerset.filter (fun Y => Y.Nonempty ∧ (ct G Y).card = 2)
  have hf : fam.Nonempty := ⟨X, by simp [fam, hX, h]⟩
  obtain ⟨Y, hY, hmin⟩ := exists_min_image fam card hf
  simp only [fam, mem_filter, mem_powerset] at hY hmin
  obtain ⟨hYX, hYne, hY2⟩ := hY
  have hYu : Y ≠ univ := by
    rintro rfl
    exact hX' (univ_subset_iff.mp hYX)
  obtain ⟨d, d1, d2⟩ := inner_dart (G := G) (X := Y) (by
    have := card_pos.mpr hYne
    omega)
  refine del_one M d X (hYX d1) (hYX d2) ?_
  intro Z hZ hZ' hd
  by_contra hlt
  have hZ2 : (ct G Z).card = 2 := by
    have := M.conn Z hZ hZ'
    have h' : 2 ≤ (ct G Z).card := this
    omega
  have hin : (Y ∩ Z).Nonempty ∧ (Y \ Z).Nonempty := by
    rcases hd with hd | hd <;> rw [mem_ct] at hd
    · exact ⟨⟨d.1, mem_inter.mpr ⟨d1, hd.1⟩⟩, ⟨_, mem_sdiff.mpr ⟨d2, hd.2⟩⟩⟩
    · rw [G.invol] at hd
      exact ⟨⟨_, mem_inter.mpr ⟨d2, hd.1⟩⟩, ⟨_, mem_sdiff.mpr ⟨d1, hd.2⟩⟩⟩
  have small : ∀ W : Finset V, W ⊆ Y → W.Nonempty → W.card < Y.card → 3 ≤ (ct G W).card := by
    intro W h1 h2 h3
    have h4 : 2 ≤ (ct G W).card := M.conn W h2 (by
      rintro rfl
      exact hYu (univ_subset_iff.mp h1))
    by_contra h5
    have := hmin W ⟨h1.trans hYX, h2, by omega⟩
    omega
  have e1 : (Y ∩ Z).card + (Y \ Z).card = Y.card := card_inter_add_card_sdiff Y Z
  have p1 := card_pos.mpr hin.1
  have p2 := card_pos.mpr hin.2
  have s1 := small _ inter_subset_left hin.1 (by omega)
  have s2 := small _ sdiff_subset hin.2 (by omega)
  have t1 := ct_submod G Y Z
  have t2 := ct_submod G Y Zᶜ
  rw [← sdiff_eq_inter_compl, ct_compl] at t2
  have u1 : Y ∪ Z = univ := by
    by_contra hne
    have : 2 ≤ (ct G (Y ∪ Z)).card := M.conn _ (hYne.mono subset_union_left) hne
    omega
  have u2 : Y ∪ Zᶜ = univ := by
    by_contra hne
    have : 2 ≤ (ct G (Y ∪ Zᶜ)).card := M.conn _ (hYne.mono subset_union_left) hne
    omega
  apply hYu
  rw [eq_univ_iff_forall] at u1 u2 ⊢
  intro x
  have := u1 x
  have := u2 x
  simp only [mem_union, mem_compl] at *
  tauto

/-- There is no 2-edge cut. -/
theorem cut_three {G : Cubic V} {c : ℕ} (M : Min G c) {X : Finset V} (hX : X.Nonempty) (hX' : X ≠ univ) :
    3 ≤ (ct G X).card := by
  have h2 : 2 ≤ (ct G X).card := M.conn X hX hX'
  by_contra hlt
  have h : (ct G X).card = 2 := by omega
  obtain ⟨L, hL⟩ := half2 M hX hX' h
  obtain ⟨N, hN⟩ := half2 M (X := Xᶜ) (by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ X := by
      by_contra h'; push Not at h'; exact hX' (eq_univ_iff_forall.mpr h')
    exact ⟨x, by simpa using hx⟩) (by simpa using hX.ne_empty) (by rw [ct_compl, h])
  obtain ⟨d, e, hde, hc⟩ := card_eq_two.mp h
  have same : ∀ K : Dart V → Finset (Fin 6),
      (∀ i, ((ct G X).filter (fun d => i ∈ K d)).card % 2 = (ct G X).card % 2) → K d = K e := by
    intro K hK
    ext i
    have := hK i
    rw [h, hc, filter_insert, filter_singleton] at this
    by_cases h1 : i ∈ K d <;> by_cases h2 : i ∈ K e <;> simp_all
  have sL := same L (out_parity' hL)
  have sN := same N (out_parity hN)
  have hd : d ∈ ct G X := by rw [hc]; simp
  have cL : (L d).card = 2 := by
    rw [← hL.sym]
    exact hL.two _ (mem_ct.mp hd).2
  have cN : (N d).card = 2 := hN.two d (by simpa using (mem_ct.mp hd).1)
  obtain ⟨p, hp⟩ := perm_one cN cL
  refine M.nbf (glue hL hN p ?_)
  intro f hf
  rw [hc, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact hp
  · rw [← sN, ← sL, hp]

/-- A 3-edge cut is the star of a vertex. -/
theorem cut_star {G : Cubic V} {c : ℕ} (M : Min G c) {X : Finset V} (hX : X.Nonempty) (hX' : X ≠ univ)
    (h : (ct G X).card = 3) : X.card = 1 ∨ Xᶜ.card = 1 := by
  by_contra hne
  push Not at hne
  have hXc : Xᶜ.Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ X := by
      by_contra h'; push Not at h'; exact hX' (eq_univ_iff_forall.mpr h')
    exact ⟨x, by simpa using hx⟩
  have half : ∀ Y : Finset V, Y.Nonempty → Y.card ≠ 1 → (ct G Y).card = 3 → ∃ L, Out G Y L := by
    intro Y h1 h2 h3
    obtain ⟨d, d1, d2⟩ := inner_dart (G := G) (X := Y) (by
      have := card_pos.mpr h1
      omega)
    exact del_one M d Y d1 d2 (fun Z hZ hZ' _ => cut_three M hZ hZ')
  obtain ⟨L, hL⟩ := half X hX hne.1 h
  obtain ⟨N, hN⟩ := half Xᶜ hXc hne.2 (by rw [ct_compl, h])
  obtain ⟨d, e, f, h1, h2, h3, hc⟩ := card_eq_three.mp h
  have part : ∀ K : Dart V → Finset (Fin 6), (K d).card = 2 → (K e).card = 2 → (K f).card = 2 →
      (∀ i, ((ct G X).filter (fun d => i ∈ K d)).card % 2 = (ct G X).card % 2) → Part (K d) (K e) (K f) := by
    intro K k1 k2 k3 hK
    rw [part_iff k1 k2 k3]
    intro i
    have := hK i
    rw [h, hc, card_filter, sum_insert (by simp [h1, h2]), sum_pair h3] at this
    rw [add_assoc, this]
  have hd : d ∈ ct G X := by rw [hc]; simp
  have he : e ∈ ct G X := by rw [hc]; simp
  have hf : f ∈ ct G X := by rw [hc]; simp
  have cL : ∀ g ∈ ct G X, (L g).card = 2 := by
    intro g hg
    rw [← hL.sym]
    exact hL.two _ (mem_ct.mp hg).2
  have cN : ∀ g ∈ ct G X, (N g).card = 2 := fun g hg => hN.two g (by simpa using (mem_ct.mp hg).1)
  obtain ⟨p, p1, p2, p3⟩ := perm_part (cN d hd) (cN e he) (cN f hf)
    (part N (cN d hd) (cN e he) (cN f hf) (out_parity hN)) (cL d hd) (cL e he) (cL f hf)
    (part L (cL d hd) (cL e he) (cL f hf) (out_parity' hL))
  refine M.nbf (glue hL hN p ?_)
  intro g hg
  rw [hc, mem_insert, mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact p1
  · exact p2
  · exact p3

end BFS
