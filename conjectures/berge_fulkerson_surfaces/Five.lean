import conjectures.berge_fulkerson_surfaces.FiveFin
import conjectures.berge_fulkerson_surfaces.Flags

/-!
# Four edges of two neighbouring 5-faces can be deleted

Vertices of the patch: the 5-cycles `0 1 2 3 4` and `0 5 6 7 1`. Deleted: `1-2`, `3-4`, `0-5`, `6-7`.
-/

namespace BFS

open Finset Classical

variable {V : Type} [Fintype V] {G : Cubic V} {c : ℕ}

theorem thirdA (M : Min G c) {x y z : V} (hy : Adj G x y) (hz : Adj G x z) (hyz : y ≠ z) :
    ∃ d : Dart V, d.1 = x ∧ (G.mate d).1 ≠ y ∧ (G.mate d).1 ≠ z ∧
      ∀ e : Dart V, e.1 = x → (G.mate e).1 = y ∨ (G.mate e).1 = z ∨ e = d := by
  obtain ⟨a, a1, a2⟩ := hy
  obtain ⟨b, b1, b2⟩ := hz
  have hab : a ≠ b := by rintro rfl; exact hyz (a2.symm.trans b2)
  obtain ⟨g, g1, g2, g3, g4⟩ := third (a1.trans b1.symm) hab
  refine ⟨g, g1.trans a1, ?_, ?_, ?_⟩
  · intro h; exact g2 (no_digon M g1 (h.trans a2.symm))
  · intro h; exact g3 (no_digon M (g1.trans (a1.trans b1.symm)) (h.trans b2.symm))
  · intro e he
    rcases g4 e (he.trans a1.symm) with h | h | h
    · left; rw [h, a2]
    · right; left; rw [h, b2]
    · right; right; exact h

/-- The edges of the patch. -/
def pe (i j : Fin 8) : Bool :=
  let l : List (Fin 8 × Fin 8) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7), (7, 1)]
  l.contains (i, j) || l.contains (j, i)

/-- Counting edges of a cut that are given by a list of darts. -/
theorem cross_count (X : Finset V) (C : Finset (Dart V)) (l : List (Dart V)) :
    ∀ R : Finset (Dart V), R ⊆ C → (l.map (fun d => s(d.1, (G.mate d).1))).Nodup →
      (∀ d ∈ l, (d.1 ∈ X → (G.mate d).1 ∉ X → d ∈ C) ∧ (d.1 ∉ X → (G.mate d).1 ∈ X → G.mate d ∈ C)) →
      (∀ d ∈ l, d ∉ R ∧ G.mate d ∉ R) →
      R.card + (l.map (fun d => (decide (d.1 ∈ X) ^^ decide ((G.mate d).1 ∈ X)).toNat)).sum ≤ C.card := by
  induction l with
  | nil => intro R h _ _ _; simpa using card_le_card h
  | cons d l ih =>
    intro R hR hn h1 h2
    rw [List.map_cons, List.nodup_cons] at hn
    have hd := h1 d (by simp)
    have hd' := h2 d (by simp)
    have h1' := fun e (he : e ∈ l) => h1 e (List.mem_cons_of_mem _ he)
    have h2' := fun e (he : e ∈ l) => h2 e (List.mem_cons_of_mem _ he)
    have hne : ∀ e ∈ l, e ≠ d ∧ G.mate e ≠ d ∧ e ≠ G.mate d ∧ G.mate e ≠ G.mate d := by
      intro e he
      have : s(e.1, (G.mate e).1) ≠ s(d.1, (G.mate d).1) := fun h =>
        hn.1 (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; exact this rfl
      · rintro rfl; exact this (by rw [G.invol]; exact Sym2.eq_swap)
      · rintro rfl; exact this (by rw [G.invol]; exact Sym2.eq_swap)
      · intro h; rw [mate_inj G h] at this; exact this rfl
    have go : ∀ d' : Dart V, d' ∈ C → d' ∉ R → (∀ e ∈ l, e ≠ d' ∧ G.mate e ≠ d') →
        R.card + 1 + (l.map (fun d => (decide (d.1 ∈ X) ^^ decide ((G.mate d).1 ∈ X)).toNat)).sum ≤ C.card := by
      intro d' g1 g2 g3
      have := ih (insert d' R) (insert_subset g1 hR) hn.2 h1' (by
        intro e he
        have := h2' e he
        have := g3 e he
        simp only [mem_insert, not_or]
        tauto)
      rwa [card_insert_of_notMem g2] at this
    rw [List.map_cons, List.sum_cons]
    by_cases c1 : d.1 ∈ X <;> by_cases c2 : (G.mate d).1 ∈ X
    · have := ih R hR hn.2 h1' h2'
      simpa [c1, c2] using this
    · have := go d (hd.1 c1 c2) hd'.1 (fun e he => ⟨(hne e he).1, (hne e he).2.1⟩)
      simp only [c1, c2, decide_true, decide_false, Bool.xor_false, Bool.toNat_true]
      omega
    · have := go (G.mate d) (hd.2 c1 c2) hd'.2 (fun e he => ⟨(hne e he).2.2.1, (hne e he).2.2.2⟩)
      simp only [c1, c2, decide_true, decide_false, Bool.xor_true, Bool.not_false, Bool.toNat_true]
      omega
    · have := ih R hR hn.2 h1' h2'
      simpa [c1, c2] using this

/-- The part of `Y` outside the patch. -/
theorem sideY (M : Min G c) (f : Fin 8 → V) (hf : Function.Injective f) (th : Fin 8 → Dart V) (I : Finset (Fin 8))
    (h1 : ∀ p ∈ I, (G.mate (th p)).1 ∉ Set.range f)
    (h2 : ∀ d : Dart V, d.1 ∈ Set.range f → (G.mate d).1 ∉ Set.range f → ∃ p ∈ I, d = th p)
    (Y : Finset V) (hY : Y.Nonempty) :
    let b := (univ.filter fun d : Dart V => (d.1 ∈ Y ∧ d.1 ∉ Set.range f) ∧
      ((G.mate d).1 ∉ Y ∧ (G.mate d).1 ∉ Set.range f)).card
    let k := ∑ p ∈ I, if (G.mate (th p)).1 ∈ Y then 1 else 0
    (b = 0 ∧ (∀ p ∈ I, (G.mate (th p)).1 ∉ Y) ∧ ∃ i, f i ∈ Y) ∨ 4 ≤ b + k ∨
      (3 ≤ b + k ∧ ∀ p ∈ I, ∀ r ∈ I, (G.mate (th p)).1 ∈ Y → (G.mate (th r)).1 ∈ Y →
        (G.mate (th p)).1 = (G.mate (th r)).1) := by
  intro b k
  let O : Finset V := Y.filter (fun x => x ∉ Set.range f)
  have mO : ∀ x, x ∈ O ↔ x ∈ Y ∧ x ∉ Set.range f := by intro x; simp [O]
  rcases O.eq_empty_or_nonempty with hO | hO
  · left
    have hn : ∀ x, x ∈ Y → x ∈ Set.range f := by
      intro x hx
      by_contra h
      have : x ∈ O := (mO x).mpr ⟨hx, h⟩
      rw [hO] at this
      simp at this
    refine ⟨?_, fun p hp h => h1 p hp (hn _ h), ?_⟩
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro d _ ⟨⟨g1, g2⟩, _⟩
      exact g2 (hn _ g1)
    · obtain ⟨x, hx⟩ := hY
      obtain ⟨i, rfl⟩ := hn x hx
      exact ⟨i, hx⟩
  · right
    have f0 : f 0 ∉ O := fun h => ((mO _).mp h).2 ⟨0, rfl⟩
    have f1 : f 1 ∉ O := fun h => ((mO _).mp h).2 ⟨1, rfl⟩
    have hOu : O ≠ univ := fun h => f0 (h ▸ mem_univ _)
    have h3 := cut_three M hO hOu
    have hsub : ct G O ⊆ (univ.filter fun d : Dart V => (d.1 ∈ Y ∧ d.1 ∉ Set.range f) ∧
        ((G.mate d).1 ∉ Y ∧ (G.mate d).1 ∉ Set.range f)) ∪
        (I.filter (fun p => (G.mate (th p)).1 ∈ Y)).image (fun p => G.mate (th p)) := by
      intro d hd
      rw [mem_ct, mO, mO] at hd
      rw [mem_union]
      by_cases hr : (G.mate d).1 ∈ Set.range f
      · right
        obtain ⟨p, hp, h⟩ := h2 (G.mate d) hr (by rw [G.invol]; exact hd.1.2)
        have : d = G.mate (th p) := by rw [← h, G.invol]
        exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, this ▸ hd.1.1⟩, this.symm⟩
      · left
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hd.1, fun h => hd.2 ⟨h, hr⟩, hr⟩
    have hle : (ct G O).card ≤ b + k := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      refine Nat.add_le_add_left (card_image_le.trans ?_) _
      rw [card_filter]
    by_cases h4 : (ct G O).card = 3
    · right
      refine ⟨by omega, ?_⟩
      have hO1 : O.card = 1 := by
        rcases cut_star M hO hOu h4 with h | h
        · exact h
        · exfalso
          have : ({f 0, f 1} : Finset V) ⊆ Oᶜ := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rw [mem_compl]
            rcases hx with rfl | rfl
            · exact f0
            · exact f1
          have := card_le_card this
          rw [h, card_pair (fun h => absurd (hf h) (by decide))] at this
          omega
      obtain ⟨w, hw⟩ := card_eq_one.mp hO1
      intro p hp r hr g1 g2
      have a1 := (mO _).mpr ⟨g1, h1 p hp⟩
      have a2 := (mO _).mpr ⟨g2, h1 r hr⟩
      rw [hw, mem_singleton] at a1 a2
      rw [a1, a2]
    · left; omega

theorem Gir.no2 {A : V → V → Prop} (hA : Gir A) {x y z : V} (h1 : A x y) (h2 : A y z) : ¬ A x z :=
  fun h => hA.tri h1 h2 (hA.symm h)

theorem Gir.no3 {A : V → V → Prop} (hA : Gir A) {x y z w : V} (h1 : A x y) (h2 : A y z) (h3 : A z w)
    (hxz : x ≠ z) (hyw : y ≠ w) : ¬ A x w :=
  fun h => hA.sq h1 h2 h3 (hA.symm h) hxz hyw

/-- The ends of the patch. -/
def ends8 : Finset (Fin 8) := {2, 3, 4, 5, 6, 7}

/-- Two ends with a short way between them. -/
def close8 (p r : Fin 8) : Prop := pe p r = true ∨ (∃ k, pe p k = true ∧ pe k r = true) ∨ (p = 4 ∧ r = 7)

instance (p r : Fin 8) : Decidable (close8 p r) := by unfold close8; infer_instance

/-- From the counts of `sideY` to the finite condition. -/
theorem toSide (val al : Bool) (X Y : Finset V) (hY : ∀ x, x ∈ Y ↔ decide (x ∈ X) = val) (f q : Fin 8 → V)
    (I : Finset (Fin 8)) (b : Fin 8 → Bool) (hI : I ⊆ ends8) (hb : ∀ p ∈ I, b p = decide (q p ∈ X))
    (hb' : ∀ p ∈ ends8, p ∉ I → b p = !val)
    (cm : ∀ p ∈ I, ∀ r ∈ I, p ≠ r → close8 p r → q p = q r → False)
    (H : (al.toNat = 0 ∧ (∀ p ∈ I, q p ∉ Y) ∧ ∃ i, f i ∈ Y) ∨
          4 ≤ al.toNat + ∑ p ∈ I, (if q p ∈ Y then 1 else 0) ∨
          (3 ≤ al.toNat + ∑ p ∈ I, (if q p ∈ Y then 1 else 0) ∧
          ∀ p ∈ I, ∀ r ∈ I, q p ∈ Y → q r ∈ Y → q p = q r)) :
    side val al (decide (f 0 ∈ X)) (decide (f 1 ∈ X)) (decide (f 2 ∈ X)) (decide (f 3 ∈ X))
          (decide (f 4 ∈ X)) (decide (f 5 ∈ X)) (decide (f 6 ∈ X)) (decide (f 7 ∈ X))
          (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) = true := by
  have hv : (!val) ≠ val := by cases val <;> decide
  have back : ∀ p ∈ ends8, b p = val → p ∈ I ∧ q p ∈ Y := by
    intro p hp h
    by_cases hi : p ∈ I
    · exact ⟨hi, (hY _).mpr ((hb p hi).symm.trans h)⟩
    · exact absurd ((hb' p hp hi).symm.trans h) hv
  have hsum : ∑ p ∈ I, (if q p ∈ Y then 1 else 0) = (b 2 == val).toNat + (b 3 == val).toNat + (b 4 == val).toNat +
      (b 5 == val).toNat + (b 6 == val).toNat + (b 7 == val).toNat := by
    have e1 : ∑ p ∈ I, (if q p ∈ Y then 1 else 0) = ∑ p ∈ ends8, (b p == val).toNat := by
      rw [← sum_subset hI]
      · refine sum_congr rfl fun p hp => ?_
        by_cases h : q p ∈ Y
        · rw [if_pos h, hb p hp, (hY _).mp h]; simp
        · have : b p ≠ val := fun h' => h ((hY _).mpr ((hb p hp).symm.trans h'))
          rw [if_neg h, beq_eq_false_iff_ne.mpr this]; rfl
      · intro p hp hi
        rw [hb' p hp hi, beq_eq_false_iff_ne.mpr hv]; rfl
    rw [e1]
    unfold ends8
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_pair (by decide)]
    ring
  rw [hsum] at H
  apply side_intro
  rcases H with ⟨b1, b2, i, b3⟩ | H | ⟨b1, b2⟩
  · left
    have n : ∀ p ∈ ends8, b p ≠ val := fun p hp h => b2 p (back p hp h).1 (back p hp h).2
    refine ⟨by revert b1; cases al <;> decide, n 2 (by decide), n 3 (by decide), n 4 (by decide), n 5 (by decide),
      n 6 (by decide), n 7 (by decide), ?_⟩
    have h := (hY _).mp b3
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      clear h b3; revert i; decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · right; left; omega
  · right; right
    have n : ∀ p ∈ ends8, ∀ r ∈ ends8, p ≠ r → close8 p r → ¬ (b p = val ∧ b r = val) := by
      rintro p hp r hr hpr hh ⟨g1, g2⟩
      obtain ⟨p1, p2⟩ := back p hp g1
      obtain ⟨r1, r2⟩ := back r hr g2
      exact cm p p1 r r1 hpr hh (b2 p p1 r r1 p2 r2)
    exact ⟨by omega, n 2 (by decide) 3 (by decide) (by decide) (by decide),
      n 3 (by decide) 4 (by decide) (by decide) (by decide), n 2 (by decide) 4 (by decide) (by decide) (by decide),
      n 5 (by decide) 6 (by decide) (by decide) (by decide), n 6 (by decide) 7 (by decide) (by decide) (by decide),
      n 5 (by decide) 7 (by decide) (by decide) (by decide), n 4 (by decide) 5 (by decide) (by decide) (by decide),
      n 2 (by decide) 7 (by decide) (by decide) (by decide), n 4 (by decide) 7 (by decide) (by decide) (by decide)⟩

/-- After deleting the four edges there is still no cut with fewer than two edges. -/
theorem cut55 (M : Min G c) (hA : Gir (Adj G)) (f : Fin 8 → V) (hf : Function.Injective f)
    (ha : ∀ i j, pe i j = true → Adj G (f i) (f j))
    (noW : ∀ w, w ∉ Set.range f → Adj G (f 4) w → Adj G (f 7) w → False) (S : V → Option (Fin 3))
    (hS : ∀ d : Dart V, S d.1 = some d.2 → s(d.1, (G.mate d).1) ∈
      ({s(f 1, f 2), s(f 3, f 4), s(f 0, f 5), s(f 6, f 7)} : Set (Sym2 V)))
    (X : Finset V) (hX : X.Nonempty) (hX' : X ≠ univ) :
    2 ≤ (univ.filter fun d : Dart V => d.1 ∈ X ∧ (G.mate d).1 ∉ X ∧ S d.1 ≠ some d.2).card := by
  by_contra hlt
  set C := univ.filter fun d : Dart V => d.1 ∈ X ∧ (G.mate d).1 ∉ X ∧ S d.1 ≠ some d.2 with hC
  have hC1 : C.card ≤ 1 := by omega
  -- the third darts
  have nbr : ∀ p : Fin 8, p ≠ 0 → p ≠ 1 → ∃ a b, a ≠ b ∧ pe p a = true ∧ pe p b = true ∧
      ∀ j, pe p j = true → j = a ∨ j = b := by decide
  have T : ∀ p : Fin 8, ∃ d : Dart V, p ≠ 0 → p ≠ 1 → d.1 = f p ∧ (∀ j, pe p j = true → (G.mate d).1 ≠ f j) ∧
      ∀ e : Dart V, e.1 = f p → (∃ j, pe p j = true ∧ (G.mate e).1 = f j) ∨ e = d := by
    intro p
    by_cases h0 : p = 0
    · exact ⟨(f 0, 0), fun h => absurd h0 h⟩
    by_cases h1 : p = 1
    · exact ⟨(f 0, 0), fun _ h => absurd h1 h⟩
    obtain ⟨a, b, hab, pa, pb, pj⟩ := nbr p h0 h1
    obtain ⟨d, d1, d2, d3, d4⟩ := thirdA M (ha p a pa) (ha p b pb) (fun h => hab (hf h))
    refine ⟨d, fun _ _ => ⟨d1, ?_, ?_⟩⟩
    · intro j hj
      rcases pj j hj with rfl | rfl
      · exact d2
      · exact d3
    · intro e he
      rcases d4 e he with h | h | h
      · exact Or.inl ⟨a, pa, h⟩
      · exact Or.inl ⟨b, pb, h⟩
      · exact Or.inr h
  choose th hth using T
  have full : ∀ p : Fin 8, p = 0 ∨ p = 1 → ∀ e : Dart V, e.1 = f p → (G.mate e).1 ∈ Set.range f := by
    have n3 : ∀ p : Fin 8, p = 0 ∨ p = 1 → ∃ a b k, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ pe p a = true ∧ pe p b = true ∧
        pe p k = true := by decide
    intro p hp e he
    obtain ⟨a, b, k, h1, h2, h3, pa, pb, pk⟩ := n3 p hp
    obtain ⟨d, d1, d2, d3, d4⟩ := thirdA M (ha p a pa) (ha p b pb) (fun h => h1 (hf h))
    obtain ⟨g, g1, g2⟩ := ha p k pk
    have hg : g = d := by
      rcases d4 g g1 with h | h | h
      · exact absurd (hf (h.symm.trans g2)) h2
      · exact absurd (hf (h.symm.trans g2)) h3
      · exact h
    rcases d4 e he with h | h | h
    · exact ⟨a, h.symm⟩
    · exact ⟨b, h.symm⟩
    · exact ⟨k, by rw [h, ← hg, g2]⟩
  -- where the third darts lead
  have near : ∀ p : Fin 8, p ≠ 0 → p ≠ 1 → ∀ j, (p = 3 ∧ j = 6) ∨ (p = 6 ∧ j = 3) ∨ p = j ∨ pe p j = true ∨
      (∃ k, pe p k = true ∧ pe k j = true) ∨
      (∃ k l, pe p k = true ∧ pe k l = true ∧ pe l j = true ∧ p ≠ l ∧ k ≠ j) := by decide
  have lead : ∀ p : Fin 8, p ≠ 0 → p ≠ 1 → ∀ j, (G.mate (th p)).1 = f j → (p = 3 ∧ j = 6) ∨ (p = 6 ∧ j = 3) := by
    intro p h0 h1 j hj
    obtain ⟨t1, t2, -⟩ := hth p h0 h1
    have hadj : Adj G (f p) (f j) := ⟨th p, t1, hj⟩
    rcases near p h0 h1 j with h | h | h | h | ⟨k, k1, k2⟩ | ⟨k, l, k1, k2, k3, k4, k5⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ rfl) (Adj.ne M hadj)
    · exact absurd hj (t2 j h)
    · exact absurd hadj (hA.no2 (ha _ _ k1) (ha _ _ k2))
    · exact absurd hadj (hA.no3 (ha _ _ k1) (ha _ _ k2) (ha _ _ k3) (fun h => k4 (hf h)) (fun h => k5 (hf h)))
  -- common neighbours
  have common : ∀ p r : Fin 8, p ≠ 0 → p ≠ 1 → r ≠ 0 → r ≠ 1 → p ≠ r →
      (G.mate (th p)).1 ∉ Set.range f → close8 p r →
      (G.mate (th p)).1 = (G.mate (th r)).1 → False := by
    intro p r p0 p1 r0 r1 hpr ho h he
    have a1 : Adj G (f p) (G.mate (th p)).1 := ⟨th p, (hth p p0 p1).1, rfl⟩
    have a2 : Adj G (f r) (G.mate (th p)).1 := ⟨th r, (hth r r0 r1).1, he.symm⟩
    rcases h with h | ⟨k, k1, k2⟩ | ⟨rfl, rfl⟩
    · exact hA.no2 (hA.symm (ha _ _ h)) a1 a2
    · exact hA.sq (ha _ _ k1) (ha _ _ k2) a2 (hA.symm a1) (fun h => hpr (hf h)) (fun h => ho ⟨k, h⟩)
    · exact noW _ ho a1 a2
  -- the edges outside the patch
  let R := univ.filter fun d : Dart V => (d.1 ∈ X ∧ d.1 ∉ Set.range f) ∧
      ((G.mate d).1 ∉ X ∧ (G.mate d).1 ∉ Set.range f)
  have hSr : ∀ d : Dart V, S d.1 = some d.2 → d.1 ∈ Set.range f ∧ (G.mate d).1 ∈ Set.range f := by
    intro d hd
    have := hS d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at this
    rcases this with (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) <;>
      rw [h, h'] <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hRC : R ⊆ C := by
    intro d hd
    simp only [R, C, mem_filter, mem_univ, true_and] at hd ⊢
    exact ⟨hd.1.1, hd.2.1, fun h => hd.1.2 (hSr d h).1⟩
  let al : Bool := decide (R.card = 1)
  have hal : al.toNat = R.card := by
    have := (card_le_card hRC).trans hC1
    simp only [al]
    interval_cases h : R.card <;> simp
  have hR' : (univ.filter fun d : Dart V => (d.1 ∈ Xᶜ ∧ d.1 ∉ Set.range f) ∧
      ((G.mate d).1 ∉ Xᶜ ∧ (G.mate d).1 ∉ Set.range f)).card = R.card := by
    rw [← card_image_of_injective R (mate_inj G)]
    congr 1
    ext d
    simp only [R, mem_filter, mem_univ, true_and, mem_image, mem_compl, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨G.mate d, ⟨h2, by rwa [G.invol]⟩, G.invol d⟩
    · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, by rwa [G.invol]⟩
  -- the edges of the patch that stay
  obtain ⟨e23, a1, a2⟩ := ha 2 3 (by decide)
  obtain ⟨e56, a3, a4⟩ := ha 5 6 (by decide)
  obtain ⟨e01, a5, a6⟩ := ha 0 1 (by decide)
  obtain ⟨e17, a7, a8⟩ := ha 1 7 (by decide)
  obtain ⟨e40, a9, a10⟩ := ha 4 0 (by decide)
  obtain ⟨t2, -, u2⟩ := hth 2 (by decide) (by decide)
  obtain ⟨t3, -, u3⟩ := hth 3 (by decide) (by decide)
  obtain ⟨t4, -, u4⟩ := hth 4 (by decide) (by decide)
  obtain ⟨t5, -, u5⟩ := hth 5 (by decide) (by decide)
  obtain ⟨t6, -, u6⟩ := hth 6 (by decide) (by decide)
  obtain ⟨t7, -, u7⟩ := hth 7 (by decide) (by decide)
  have out : ∀ p : Fin 8, p ≠ 0 → p ≠ 1 → p ≠ 3 → p ≠ 6 → (G.mate (th p)).1 ∉ Set.range f := by
    rintro p h0 h1 h3 h6 ⟨j, hj⟩
    rcases lead p h0 h1 j hj.symm with h | h
    · exact h3 h.1
    · exact h6 h.1
  have inC : ∀ d : Dart V, s(d.1, (G.mate d).1) ∉
      ({s(f 1, f 2), s(f 3, f 4), s(f 0, f 5), s(f 6, f 7)} : Set (Sym2 V)) →
      (d.1 ∈ X → (G.mate d).1 ∉ X → d ∈ C) ∧ (d.1 ∉ X → (G.mate d).1 ∈ X → G.mate d ∈ C) := by
    intro d hd
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · simp only [C, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2, fun h => hd (hS d h)⟩
    · simp only [C, mem_filter, mem_univ, true_and]
      refine ⟨h2, by rwa [G.invol], fun h => hd ?_⟩
      have := hS _ h
      rw [G.invol] at this
      rwa [Sym2.eq_swap (a := d.1)]
  have inR : ∀ d : Dart V, d.1 ∈ Set.range f → d ∉ R ∧ G.mate d ∉ R := by
    intro d hd
    simp only [R, mem_filter, mem_univ, true_and, not_and, not_not, G.invol]
    exact ⟨fun h => absurd hd h.2, fun _ _ => hd⟩
  have ex : ∃ x, x ∉ X := by
    by_contra h; push Not at h; exact hX' (eq_univ_iff_forall.mpr h)
  have hXc : Xᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := ex
    exact ⟨x, by simpa using hx⟩
  have cov : ∀ I : Finset (Fin 8), (∀ p, p ≠ 0 → p ≠ 1 → (G.mate (th p)).1 ∉ Set.range f → p ∈ I) →
      ∀ d : Dart V, d.1 ∈ Set.range f → (G.mate d).1 ∉ Set.range f → ∃ p ∈ I, d = th p := by
    rintro I hI d ⟨p, hp⟩ hd
    by_cases h0 : p = 0
    · exact absurd (full p (Or.inl h0) d hp.symm) hd
    by_cases h1 : p = 1
    · exact absurd (full p (Or.inr h1) d hp.symm) hd
    rcases (hth p h0 h1).2.2 d hp.symm with ⟨j, -, h⟩ | h
    · exact absurd ⟨j, h.symm⟩ hd
    · exact ⟨p, hI p h0 h1 (h ▸ hd), h⟩
  by_cases chord : (G.mate (th 3)).1 = f 6
  · -- `3` and `6` are joined
    have h6 : (G.mate (th 6)).1 = f 3 := by
      rcases u6 (G.mate (th 3)) chord with ⟨j, j1, j2⟩ | h
      · rw [G.invol, t3] at j2
        have := hf j2
        subst this
        exact absurd j1 (by decide)
      · rw [← h, G.invol, t3]
    let I : Finset (Fin 8) := {2, 4, 5, 7}
    have hI1 : ∀ p ∈ I, (G.mate (th p)).1 ∉ Set.range f := by
      intro p hp
      have : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 3 ∧ p ≠ 6 := by revert p; decide
      exact out p this.1 this.2.1 this.2.2.1 this.2.2.2
    have hI2 := cov I (by
      intro p h0 h1 h
      have h3 : p ≠ 3 := by rintro rfl; exact h ⟨6, chord.symm⟩
      have h6' : p ≠ 6 := by rintro rfl; exact h ⟨3, h6.symm⟩
      clear h
      revert p; decide)
    have o2 := out 2 (by decide) (by decide) (by decide) (by decide)
    have o4 := out 4 (by decide) (by decide) (by decide) (by decide)
    have o5 := out 5 (by decide) (by decide) (by decide) (by decide)
    have o7 := out 7 (by decide) (by decide) (by decide) (by decide)
    have s1 := sideY M f hf th I hI1 hI2 X hX
    have s2 := sideY M f hf th I hI1 hI2 Xᶜ hXc
    simp only at s1 s2
    rw [hR', ← hal] at s2
    rw [show (univ.filter fun d : Dart V => (d.1 ∈ X ∧ d.1 ∉ Set.range f) ∧
      ((G.mate d).1 ∉ X ∧ (G.mate d).1 ∉ Set.range f)).card = al.toNat from hal.symm] at s1
    have q2 : ∀ j, (G.mate (th 2)).1 ≠ f j := fun j h => o2 ⟨j, h.symm⟩
    have q4 : ∀ j, (G.mate (th 4)).1 ≠ f j := fun j h => o4 ⟨j, h.symm⟩
    have q5 : ∀ j, (G.mate (th 5)).1 ≠ f j := fun j h => o5 ⟨j, h.symm⟩
    have q7 : ∀ j, (G.mate (th 7)).1 ≠ f j := fun j h => o7 ⟨j, h.symm⟩
    have N := cross_count (G := G) X C [e23, e56, e01, e17, e40, th 2, th 3, th 4, th 5, th 7] R hRC
      (by
        simp only [List.map_cons, List.map_nil, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, t2, t3, t4, t5, t7, chord]
        simp [Sym2.eq_iff, hf.eq_iff, q2, q4, q5, q7, fun j => (q2 j).symm, fun j => (q4 j).symm,
          fun j => (q5 j).symm, fun j => (q7 j).symm])
      (by
        intro d hd
        apply inC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, t2, t3, t4, t5, t7, chord] <;>
          simp [Sym2.eq_iff, hf.eq_iff, q2, q4, q5, q7])
      (by
        intro d hd
        apply inR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [a1, a3, a5, a7, a9, t2, t3, t4, t5, t7, Set.mem_range_self])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, t2, t3, t4, t5, t7, chord] at N
    have cm : ∀ p ∈ I, ∀ r ∈ I, p ≠ r → close8 p r → (G.mate (th p)).1 = (G.mate (th r)).1 → False := by
      intro p hp r hr hpr hh h
      have i01 : ∀ p ∈ I, p ≠ 0 ∧ p ≠ 1 := by decide
      exact common p r (i01 p hp).1 (i01 p hp).2 (i01 r hr).1 (i01 r hr).2 hpr (hI1 p hp) hh h
    have go : ∀ (val : Bool) (Y : Finset V), (∀ x, x ∈ Y ↔ decide (x ∈ X) = val) → _ → _ := fun val Y hY H =>
      toSide val al X Y hY f (fun p => (G.mate (th p)).1) I
        (fun p => if p = 3 ∨ p = 6 then !val else decide ((G.mate (th p)).1 ∈ X)) (by decide)
        (by
          intro p hp
          have : ¬ (p = 3 ∨ p = 6) := by revert p; decide
          rw [if_neg this])
        (by
          intro p hp hp'
          have : p = 3 ∨ p = 6 := by revert p; decide
          rw [if_pos this]) cm H
    refine fin55' _ _ _ _ _ _ _ _ ?_ al (decide ((G.mate (th 2)).1 ∈ X)) (decide ((G.mate (th 4)).1 ∈ X))
      (decide ((G.mate (th 5)).1 ∈ X)) (decide ((G.mate (th 7)).1 ∈ X)) ?_ (go true X (by simp) s1) (go false Xᶜ (by simp) s2)
    · unfold inn; omega
    · unfold inn; omega
  · -- all third edges leave the patch
    have o3 : (G.mate (th 3)).1 ∉ Set.range f := by
      rintro ⟨j, hj⟩
      rcases lead 3 (by decide) (by decide) j hj.symm with h | h
      · exact chord (by rw [← hj, h.2])
      · exact absurd h.1 (by decide)
    have o6 : (G.mate (th 6)).1 ∉ Set.range f := by
      rintro ⟨j, hj⟩
      rcases lead 6 (by decide) (by decide) j hj.symm with h | h
      · exact absurd h.1 (by decide)
      · obtain ⟨-, rfl⟩ := h
        rcases u3 (G.mate (th 6)) hj.symm with ⟨j, j1, j2⟩ | h
        · rw [G.invol, t6] at j2
          have := hf j2
          subst this
          exact absurd j1 (by decide)
        · exact chord (by rw [← h, G.invol, t6])
    let I : Finset (Fin 8) := ends8
    have hI1 : ∀ p ∈ I, (G.mate (th p)).1 ∉ Set.range f := by
      intro p hp
      have h01 : p ≠ 0 ∧ p ≠ 1 := by revert p; decide
      by_cases h3 : p = 3
      · rw [h3]; exact o3
      by_cases h6 : p = 6
      · rw [h6]; exact o6
      exact out p h01.1 h01.2 h3 h6
    have hI2 := cov I (by
      intro p h0 h1 h
      clear h
      revert p; decide)
    have s1 := sideY M f hf th I hI1 hI2 X hX
    have s2 := sideY M f hf th I hI1 hI2 Xᶜ hXc
    simp only at s1 s2
    rw [hR', ← hal] at s2
    rw [show (univ.filter fun d : Dart V => (d.1 ∈ X ∧ d.1 ∉ Set.range f) ∧
      ((G.mate d).1 ∉ X ∧ (G.mate d).1 ∉ Set.range f)).card = al.toNat from hal.symm] at s1
    have q2 : ∀ j, (G.mate (th 2)).1 ≠ f j := fun j h => hI1 2 (by decide) ⟨j, h.symm⟩
    have q3 : ∀ j, (G.mate (th 3)).1 ≠ f j := fun j h => hI1 3 (by decide) ⟨j, h.symm⟩
    have q4 : ∀ j, (G.mate (th 4)).1 ≠ f j := fun j h => hI1 4 (by decide) ⟨j, h.symm⟩
    have q5 : ∀ j, (G.mate (th 5)).1 ≠ f j := fun j h => hI1 5 (by decide) ⟨j, h.symm⟩
    have q6 : ∀ j, (G.mate (th 6)).1 ≠ f j := fun j h => hI1 6 (by decide) ⟨j, h.symm⟩
    have q7 : ∀ j, (G.mate (th 7)).1 ≠ f j := fun j h => hI1 7 (by decide) ⟨j, h.symm⟩
    have N := cross_count (G := G) X C [e23, e56, e01, e17, e40, th 2, th 3, th 4, th 5, th 6, th 7] R hRC
      (by
        simp only [List.map_cons, List.map_nil, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, t2, t3, t4, t5, t6, t7]
        simp [Sym2.eq_iff, hf.eq_iff, q2, q3, q4, q5, q6, q7, fun j => (q2 j).symm, fun j => (q3 j).symm,
          fun j => (q4 j).symm, fun j => (q5 j).symm, fun j => (q6 j).symm, fun j => (q7 j).symm])
      (by
        intro d hd
        apply inC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, t2, t3, t4, t5, t6, t7] <;>
          simp [Sym2.eq_iff, hf.eq_iff, q2, q3, q4, q5, q6, q7])
      (by
        intro d hd
        apply inR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [a1, a3, a5, a7, a9, t2, t3, t4, t5, t6, t7, Set.mem_range_self])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, t2, t3, t4, t5, t6, t7] at N
    have cm : ∀ p ∈ I, ∀ r ∈ I, p ≠ r → close8 p r → (G.mate (th p)).1 = (G.mate (th r)).1 → False := by
      intro p hp r hr hpr hh h
      have i01 : ∀ p ∈ I, p ≠ 0 ∧ p ≠ 1 := by decide
      exact common p r (i01 p hp).1 (i01 p hp).2 (i01 r hr).1 (i01 r hr).2 hpr (hI1 p hp) hh h
    have go : ∀ (val : Bool) (Y : Finset V), (∀ x, x ∈ Y ↔ decide (x ∈ X) = val) → _ → _ := fun val Y hY H =>
      toSide val al X Y hY f (fun p => (G.mate (th p)).1) I
        (fun p => decide ((G.mate (th p)).1 ∈ X)) (Subset.refl _) (fun p _ => rfl) (fun p hp hp' => absurd hp hp')
        cm H
    refine fin55 _ _ _ _ _ _ _ _ ?_ al _ _ _ _ _ _ ?_ (go true X (by simp) s1) (go false Xᶜ (by simp) s2)
    · unfold inn; omega
    · unfold inn; omega

end BFS
