import conjectures.round_selection.Statement
import conjectures.round_selection.Core
import conjectures.round_selection.Colour
import conjectures.round_selection.Rand

/-!
Round one. Two things that share a colour are asked, and the pairs of a short list `T`.
Then in every set `W` of things few pairs are left undecided, at most a fixed number for each thing of `W`.
-/

namespace Rounds

open Finset

variable {n r N : ℕ}

/-- The questions of round one. -/
def G1 (c : Fin r → Fin n → Fin N) (T : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => (∃ j, c j x = c j y) ∨ (x, y) ∈ T

/-- An answer of round one. -/
def Ans (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop := G.Adj x y ∧ σ x < σ y

lemma ans_eq {G : SimpleGraph (Fin n)} {σ τ : Equiv.Perm (Fin n)} (h : SameAnswers G σ τ) : Ans G σ = Ans G τ := by
  funext x y
  exact propext (and_congr_right fun hxy => h x y hxy)

lemma ans_lt {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : Relation.TransGen (Ans G σ) x y) : σ x < σ y := by
  induction h with
  | single h => exact h.2
  | tail _ h ih => exact ih.trans h.2

open Classical in
lemma g1_edges (c : Fin r → Fin n → Fin N) (T : Finset (Fin n × Fin n)) :
    (G1 c T).edgeSet.ncard ≤ #(Same c) + #T := by
  have h : (G1 c T).edgeSet ⊆ (((Same c).image fun t => s(t.2.1, t.2.2)) ∪ T.image fun t => s(t.1, t.2) :
      Finset (Sym2 (Fin n))) := by
    intro e
    induction e using Sym2.ind with | _ x y => ?_
    intro he
    rw [SimpleGraph.mem_edgeSet, G1, SimpleGraph.fromRel_adj] at he
    rw [mem_coe, mem_union, mem_image, mem_image]
    obtain ⟨hne, (⟨j, hj⟩ | hT) | (⟨j, hj⟩ | hT)⟩ := he
    · left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(j, y, x), by simp [Same, h, hj], Sym2.eq_swap⟩
      · exact ⟨(j, x, y), by simp [Same, h, hj], rfl⟩
    · right; exact ⟨(x, y), hT, rfl⟩
    · left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(j, y, x), by simp [Same, h, hj], Sym2.eq_swap⟩
      · exact ⟨(j, x, y), by simp [Same, h, hj], rfl⟩
    · right; exact ⟨(y, x), hT, Sym2.eq_swap⟩
  calc (G1 c T).edgeSet.ncard ≤ _ := Set.ncard_le_ncard h (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {h : ℕ}

/-- The colours seen from the places of a list `i` of things. -/
def cs (c : Fin r → Fin n → Fin N) (i : Fin h → Fin n) (j : Fin r) (p : Fin h) : Fin N := c j (i p)

lemma cs_few {c : Fin r → Fin n → Fin N} {E : ℕ} (hc : FewRepeats c E) {i : Fin h → Fin n}
    (hi : Function.Injective i) : FewRepeats (cs c i) E := by
  classical
  intro V hV
  have h1 := hc (V.image i) (card_image_le.trans hV)
  rw [card_image_of_injective _ hi] at h1
  simp only [image_image] at h1
  exact h1

open Classical in
/-- The pairs of things that meet the list: what the lists of `R` look like from the things. -/
noncomputable def Un (c : Fin r → Fin n → Fin N) (l : ℕ) (i : Fin h → Fin n) (F : Finset (Fin h × Fin h)) :
    Finset (Fin n × Fin n) :=
  (F.biUnion (R (up (cs c i)) (dn (cs c i)) l)).image fun q => (i q.1, i q.2)

open Classical in
lemma un_card (c : Fin r → Fin n → Fin N) (l : ℕ) {i : Fin h → Fin n} (hi : Function.Injective i)
    (F : Finset (Fin h × Fin h)) : #(Un c l i F) = #(F.biUnion (R (up (cs c i)) (dn (cs c i)) l)) := by
  refine card_image_of_injective _ fun p q h => ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hi h.1) (hi h.2)

open Classical in
/-- All large unions for lists of `h` things. -/
noncomputable def Us (c : Fin r → Fin n → Fin N) (l τ h : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  ((univ : Finset ((Fin h → Fin n) × (Fin h → Fin h × Fin h))).image fun s => Un c l s.1 (univ.image s.2)).filter
      fun S => h * τ ≤ #S

lemma us_card (c : Fin r → Fin n → Fin N) (l τ : ℕ) (hh : h ≤ n) : #(Us c l τ h) ≤ n ^ (3 * h) := by
  classical
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  calc n ^ h * (h * h) ^ h ≤ n ^ h * (n * n) ^ h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hh hh) _)
    _ = n ^ (3 * h) := by rw [← sq, ← pow_mul, ← pow_add]; congr 1; ring

open Classical in
/-- A short list that meets every large union, for lists of things of every length. -/
lemma list_exists (c : Fin r → Fin n → Fin N) (l τ t : ℕ) (hτ : 0 < τ)
    (hd : ∀ h, 0 < h → h ≤ n → (n + 1) * (n ^ (3 * h) * (n * n - h * τ) ^ t) ≤ (n * n) ^ t) (hn : 0 < n) :
    ∃ T : Finset (Fin n × Fin n), #T ≤ t ∧ ∀ (h : ℕ) (i : Fin h → Fin n) (F : Finset (Fin h × Fin h)), 0 < h →
      h ≤ n → #F ≤ h → h * τ ≤ #(Un c l i F) → ¬ Disjoint (Un c l i F) T := by
  have hα : Fintype.card (Fin n × Fin n) = n * n := by simp
  obtain ⟨T, hT, hall⟩ := hitting ((Icc 1 n).biUnion (Us c l τ)) t (by
    rw [hα]
    have hpos : 0 < (n * n) ^ t := by positivity
    have a1 : ∑ S ∈ (Icc 1 n).biUnion (Us c l τ), (n * n - #S) ^ t ≤ ∑ h ∈ Icc 1 n, n ^ (3 * h) * (n * n - h * τ) ^ t := by
      have b1 : ∀ I : Finset ℕ, ∑ S ∈ I.biUnion (Us c l τ), (n * n - #S) ^ t ≤ ∑ h ∈ I, ∑ S ∈ Us c l τ h, (n * n - #S) ^ t := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp
        | insert a I ha ih =>
          rw [biUnion_insert, sum_insert ha]
          have := sum_union_inter (s₁ := Us c l τ a) (s₂ := I.biUnion (Us c l τ)) (f := fun S => (n * n - #S) ^ t)
          omega
      refine (b1 _).trans (sum_le_sum fun h hh => ?_)
      rw [mem_Icc] at hh
      calc ∑ S ∈ Us c l τ h, (n * n - #S) ^ t ≤ ∑ _S ∈ Us c l τ h, (n * n - h * τ) ^ t :=
            sum_le_sum fun S hS => Nat.pow_le_pow_left (Nat.sub_le_sub_left (mem_filter.mp hS).2 _) _
        _ = #(Us c l τ h) * (n * n - h * τ) ^ t := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (us_card c l τ hh.2)
    have a2 : (n + 1) * ∑ h ∈ Icc 1 n, n ^ (3 * h) * (n * n - h * τ) ^ t ≤ n * (n * n) ^ t := by
      rw [mul_sum]
      calc _ ≤ ∑ _h ∈ Icc 1 n, (n * n) ^ t := sum_le_sum fun h hh => by
            rw [mem_Icc] at hh; exact hd h hh.1 hh.2
        _ = _ := by simp
    have a3 : (n + 1) * ∑ h ∈ Icc 1 n, n ^ (3 * h) * (n * n - h * τ) ^ t < (n + 1) * (n * n) ^ t := by
      refine a2.trans_lt ?_; rw [add_mul]; omega
    exact a1.trans_lt (lt_of_mul_lt_mul_left a3 (Nat.zero_le _)))
  refine ⟨T, hT, fun h i F hh hhn hF hbig => hall _ (mem_biUnion.mpr ⟨h, mem_Icc.mpr ⟨hh, hhn⟩, mem_filter.mpr ⟨?_, hbig⟩⟩)⟩
  -- a short list is the image of a function on `Fin h`
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [Un, biUnion_empty, image_empty, card_empty, Nat.le_zero, Nat.mul_eq_zero] at hbig
    omega
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin h → Fin h × Fin h, univ.image φ = F := by
    have : Nonempty F := hne.to_subtype
    have hc : Fintype.card F ≤ Fintype.card (Fin h) := by simpa using hF
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun i => (Function.invFun g i : F), ?_⟩
    ext p
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (Function.invFun g i).2
    · intro hp
      exact ⟨g ⟨p, hp⟩, by rw [Function.leftInverse_invFun g.injective]⟩
  exact mem_image.mpr ⟨(i, φ), mem_univ _, by rw [hφ]⟩

lemma step_ans {c : Fin r → Fin n → Fin N} {T : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} {i : Fin h → Fin n}
    (hi : ∀ a b, a < b → σ (i a) < σ (i b)) {a b : Fin h}
    (hab : Relation.ReflTransGen (CStep (cs c i)) a b) :
    Relation.ReflTransGen (Ans (G1 c T) σ) (i a) (i b) := by
  refine Relation.ReflTransGen.lift i (fun x y hxy => ?_) _ _ hab
  obtain ⟨hlt, j, hj⟩ := hxy
  have h1 := hi x y hlt
  exact ⟨(SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => h1.ne (congrArg σ h), Or.inl (Or.inl ⟨j, hj⟩)⟩, h1⟩

/-- A pair left undecided reaches nothing in the list. -/
lemma undecided {c : Fin r → Fin n → Fin N} {T : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} {l : ℕ}
    {i : Fin h → Fin n} (hi : ∀ a b, a < b → σ (i a) < σ (i b))
    {p q : Fin h × Fin h} (hp : ¬ Relation.TransGen (Ans (G1 c T) σ) (i p.1) (i p.2))
    (hq : q ∈ R (up (cs c i)) (dn (cs c i)) l p) : (i q.1, i q.2) ∉ T := by
  classical
  intro hT
  simp only [R, mem_filter, mem_univ, true_and] at hq
  have h1 := step_ans (T := T) hi (up_path l p.1 q.1 hq.1.1)
  have h2 := step_ans (T := T) hi (dn_path l p.2 q.2 hq.2.1)
  have hlt : q.1 < q.2 := by
    rw [Fin.lt_def]; have := hq.1.2; have := hq.2.2; omega
  have h4 := hi _ _ hlt
  have h3 : Ans (G1 c T) σ (i q.1) (i q.2) :=
    ⟨(SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => h4.ne (congrArg σ h), Or.inl (Or.inr hT)⟩, h4⟩
  exact hp ((Relation.TransGen.tail' h1 h3).trans_left h2)

open Classical in
/-- Round one, with all numbers left free. -/
theorem round_one {E l τ t : ℕ} (hn : 0 < n) (hN : 0 < N) (hr : 1 ≤ r) (hτ0 : 0 < τ)
    (ha : 8 * n * 2 ^ r * E ^ 6 ≤ N ^ 6) (hb : 2 * r ^ l ≤ E) (hc : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l))
    (hd : ∀ h, 0 < h → h ≤ n → (n + 1) * (n ^ (3 * h) * (n * n - h * τ) ^ t) ≤ (n * n) ^ t) :
    ∃ G : SimpleGraph (Fin n), (∃ S : ℕ, S * N ≤ 2 * (r * (n * n)) ∧ G.edgeSet.ncard ≤ S + t) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)),
        #{p ∈ W ×ˢ W | σ p.1 < σ p.2 ∧ ¬ Relation.TransGen (Ans G σ) p.1 p.2} ≤ #W * (64 * l * N + 2 * τ) := by
  obtain ⟨c, hfew, hsame⟩ := colour_exists (r := r) (N := N) E hn hN ha
  obtain ⟨T, hT, hhit⟩ := list_exists c l τ t hτ0 hd hn
  refine ⟨G1 c T, ⟨#(Same c), hsame, (g1_edges c T).trans (by omega)⟩, fun σ W => ?_⟩
  -- the things of `W` in their order
  obtain ⟨h, hh⟩ : ∃ h, #W = h := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · have : W = ∅ := card_eq_zero.mp (hh.trans h0)
    subst this; simp
  have hhn : h ≤ n := by rw [← hh]; simpa using card_le_univ W
  have hcard : #(W.map σ.toEmbedding) = h := by rw [card_map, hh]
  set e := (W.map σ.toEmbedding).orderEmbOfFin hcard with he
  set i : Fin h → Fin n := fun a => σ.symm (e a) with hi
  have hi1 : ∀ a b, a < b → σ (i a) < σ (i b) := by
    intro a b hab; simp only [hi, Equiv.apply_symm_apply]; exact e.strictMono hab
  have hi2 : Function.Injective i := fun a b hab => e.injective (σ.symm.injective hab)
  have hi3 : ∀ x ∈ W, ∃ a, i a = x := by
    intro x hx
    have : σ x ∈ Set.range e := by
      rw [he, range_orderEmbOfFin]; exact mem_coe.mpr (mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by simp [hi, ha]⟩
  set Q : Finset (Fin h × Fin h) :=
    {p | p.1 < p.2 ∧ ¬ Relation.TransGen (Ans (G1 c T) σ) (i p.1) (i p.2)} with hQ
  have h1 : #Q ≤ 32 * l * (2 * N * h) + 2 * (h * τ) := by
    refine core (up_inj _) (dn_inj _) (up_sparse (cs_few hfew hi2)) (dn_sparse (cs_few hfew hi2)) hb hr hc
      (fun j => ?_) (fun j => ?_) Q (fun F hF hFn => ?_) fun p hp => (mem_filter.mp hp).2.1
    · push_cast; exact up_gap _ j
    · push_cast; exact dn_gap _ j
    · by_contra hcon
      push Not at hcon
      rw [← un_card c l hi2] at hcon
      refine hhit h i F hpos hhn hFn hcon (disjoint_left.mpr fun q hq hqT => ?_)
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      obtain ⟨p, hp, hpq⟩ := mem_biUnion.mp hq'
      exact undecided hi1 (mem_filter.mp (hF hp)).2.2 hpq hqT
  have h2 : #{p ∈ W ×ˢ W | σ p.1 < σ p.2 ∧ ¬ Relation.TransGen (Ans (G1 c T) σ) p.1 p.2} ≤ #Q := by
    refine (card_le_card fun p hp => ?_).trans (card_image_le (s := Q) (f := fun q => (i q.1, i q.2)))
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨hx, hy⟩, hlt, hno⟩ := hp
    obtain ⟨a, ha⟩ := hi3 _ hx
    obtain ⟨b, hb⟩ := hi3 _ hy
    refine mem_image.mpr ⟨(a, b), ?_, by simp [ha, hb]⟩
    simp only [hQ, mem_filter, mem_univ, true_and, ha, hb]
    refine ⟨?_, hno⟩
    by_contra hab
    rcases (not_lt.mp hab).eq_or_lt with e1 | e1
    · subst e1; rw [← ha, ← hb] at hlt; exact lt_irrefl _ hlt
    · have := hi1 b a e1; rw [ha, hb] at this; exact lt_asymm this hlt
  rw [hh]
  refine h2.trans (h1.trans (le_of_eq ?_)); ring

end Rounds
