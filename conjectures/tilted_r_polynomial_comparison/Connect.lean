import conjectures.tilted_r_polynomial_comparison.Moves

/-!
# Any two reflection orderings are joined by moves

The word property for the longest element of the symmetric group, in the language of
`IsReflOrd`.

Picture: `n` wires, wire `i` starts at height `i`; reading a list of roots from the left,
the root `(a, b)` is the crossing of the wires `a < b`. `ConnBelow P c a`: after the prefix
`P`, the wire `c` is below the wire `a`. `ConnAdj P a b`: no third wire lies between `a` and
`b` after `P`. The first root after a prefix of a reflection ordering joins two adjacent
wires (`conn_adj_head`); a root joining two adjacent wires can be brought to the front of
the rest by moves (`conn_bring`); induction on the length of the rest gives the theorem.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### Moves keep the multiset of roots and the conditions -/

lemma conn_perm3 {α : Type*} (x y z : α) (B : List α) :
    (x :: y :: z :: B).Perm (z :: y :: x :: B) :=
  ((List.Perm.swap y x (z :: B)).trans (List.Perm.cons y (List.Perm.swap z x B))).trans
    (List.Perm.swap z y (x :: B))

theorem Move.perm {L L' : List (PosRoot n)} (h : Move L L') : L.Perm L' := by
  rcases h with ⟨A, B, β, γ, -, rfl, rfl⟩ | ⟨A, B, i, j, k, hij, hjk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact List.Perm.append_left A (List.Perm.swap γ β B)
  · exact List.Perm.append_left A (conn_perm3 _ _ _ B)
  · exact List.Perm.append_left A (conn_perm3 _ _ _ B)

/-- A sublist that meets the middle block `M` in at most one element stays a sublist when
`M` is replaced by a list `M'` containing it. -/
lemma conn_sublist_mid {α : Type*} {l A M M' B : List α} (h : List.Sublist l (A ++ (M ++ B)))
    (hl : l.Nodup) (hM : ∀ u ∈ M, u ∈ M')
    (hone : ∀ u ∈ l, ∀ v ∈ l, u ∈ M → v ∈ M → u = v) :
    List.Sublist l (A ++ (M' ++ B)) := by
  obtain ⟨l₁, r, rfl, h₁, hr⟩ := List.sublist_append_iff.1 h
  obtain ⟨l₂, l₃, rfl, h₂, h₃⟩ := List.sublist_append_iff.1 hr
  refine h₁.append (List.Sublist.append ?_ h₃)
  rcases l₂ with _ | ⟨u, _ | ⟨v, t⟩⟩
  · exact List.nil_sublist _
  · exact List.singleton_sublist.2 (hM u (h₂.subset (by simp)))
  · exfalso
    have hu : u ∈ M := h₂.subset (by simp)
    have hv : v ∈ M := h₂.subset (by simp)
    have huv := hone u (by simp) v (by simp) hu hv
    subst huv
    simp [List.nodup_append] at hl

lemma conn_tri_nodup {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    [root i j hij, root i k (hij.trans hjk), root j k hjk].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    List.nodup_nil, root, Subtype.mk.injEq, Prod.mk.injEq, true_and, and_true, or_false,
    not_false_eq_true]
  omega

lemma conn_tri_nodup' {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    [root j k hjk, root i k (hij.trans hjk), root i j hij].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    List.nodup_nil, root, Subtype.mk.injEq, Prod.mk.injEq, true_and, and_true, or_false,
    not_false_eq_true]
  omega

/-- Two different roots of one triple share an index. -/
lemma conn_tri_share {i j k : Fin n} (hij : i < j) (hjk : j < k) {u v : PosRoot n}
    (hu : u = root i j hij ∨ u = root i k (hij.trans hjk) ∨ u = root j k hjk)
    (hv : v = root i j hij ∨ v = root i k (hij.trans hjk) ∨ v = root j k hjk)
    (hne : u ≠ v) : ¬ Disjoint2 u v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [Disjoint2, root] at hne ⊢

/-- Two different roots lying in two triples force the triples to be equal. -/
lemma conn_tri_two {i j k i' j' k' : Fin n} (hij : i < j) (hjk : j < k) (hij' : i' < j')
    (hjk' : j' < k') {u v : PosRoot n}
    (hu : u = root i j hij ∨ u = root i k (hij.trans hjk) ∨ u = root j k hjk)
    (hv : v = root i j hij ∨ v = root i k (hij.trans hjk) ∨ v = root j k hjk)
    (hu' : u = root i' j' hij' ∨ u = root i' k' (hij'.trans hjk') ∨ u = root j' k' hjk')
    (hv' : v = root i' j' hij' ∨ v = root i' k' (hij'.trans hjk') ∨ v = root j' k' hjk')
    (hne : u ≠ v) : i' = i ∧ j' = j ∧ k' = k := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hu' with h1 | h1 | h1 <;> rcases hv' with h2 | h2 | h2 <;>
    simp only [root, Subtype.mk.injEq, Prod.mk.injEq, ne_eq, true_and, and_true,
      not_true_eq_false] at h1 h2 hne <;> omega

lemma conn_sublist3 {α : Type*} (A B : List α) (x y z : α) :
    List.Sublist [x, y, z] (A ++ x :: y :: z :: B) :=
  List.sublist_append_of_sublist_right (by simp)

theorem Move.isReflOrd {L L' : List (PosRoot n)} (h : Move L L') (hL : IsReflOrd L) :
    IsReflOrd L' := by
  have hp := h.perm
  refine ⟨hp.nodup_iff.1 hL.1, fun β => hp.subset (hL.2.1 β), ?_⟩
  intro i j k hij hjk
  have hmem : ∀ u, (u ∈ [root i j hij, root i k (hij.trans hjk), root j k hjk] ↔
      u ∈ [root j k hjk, root i k (hij.trans hjk), root i j hij]) := by
    intro u; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil]; tauto
  rcases h with ⟨A, B, β, γ, hd, rfl, rfl⟩ |
      ⟨A, B, a, b, c, hab, hbc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · -- exchange of two roots with no common index
    have hone : ∀ l : List (PosRoot n), (∀ u, u ∈ l ↔
        u = root i j hij ∨ u = root i k (hij.trans hjk) ∨ u = root j k hjk) →
        ∀ u ∈ l, ∀ v ∈ l, u ∈ [β, γ] → v ∈ [β, γ] → u = v := by
      intro l hl u hu v hv hu2 hv2
      by_contra hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu2 hv2
      have hs := conn_tri_share hij hjk ((hl u).1 hu) ((hl v).1 hv) hne
      rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · exact hne rfl
      · exact hs hd
      · exact hs ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
      · exact hne rfl
    have hM : ∀ u ∈ [β, γ], u ∈ [γ, β] := by intro u; simp <;> tauto
    rcases hL.2.2 i j k hij hjk with h3 | h3
    · left
      exact conn_sublist_mid (M := [β, γ]) h3 (conn_tri_nodup hij hjk) hM
        (hone _ (by intro u; simp))
    · right
      exact conn_sublist_mid (M := [β, γ]) h3 (conn_tri_nodup' hij hjk) hM
        (hone _ (by intro u; simp <;> tauto))
  all_goals
    by_cases he : i = a ∧ j = b ∧ k = c
    · obtain ⟨rfl, rfl, rfl⟩ := he
      first
        | exact Or.inl (conn_sublist3 A B _ _ _)
        | exact Or.inr (conn_sublist3 A B _ _ _)
    · have hone : ∀ l : List (PosRoot n), (∀ u, u ∈ l ↔
          u = root i j hij ∨ u = root i k (hij.trans hjk) ∨ u = root j k hjk) →
          ∀ M : List (PosRoot n), (∀ u, u ∈ M ↔
            u = root a b hab ∨ u = root a c (hab.trans hbc) ∨ u = root b c hbc) →
          ∀ u ∈ l, ∀ v ∈ l, u ∈ M → v ∈ M → u = v := by
        intro l hl M hM u hu v hv hu2 hv2
        by_contra hne
        exact he (conn_tri_two hab hbc hij hjk ((hM u).1 hu2) ((hM v).1 hv2) ((hl u).1 hu)
          ((hl v).1 hv) hne)
      rcases hL.2.2 i j k hij hjk with h3 | h3
      · left
        refine conn_sublist_mid (M := [_, _, _]) (M' := [_, _, _]) h3 (conn_tri_nodup hij hjk)
          (by intro u; simp <;> tauto) (hone _ (by intro u; simp) _ (by intro u; simp <;> tauto))
      · right
        refine conn_sublist_mid (M := [_, _, _]) (M' := [_, _, _]) h3 (conn_tri_nodup' hij hjk)
          (by intro u; simp <;> tauto) (hone _ (by intro u; simp <;> tauto) _
            (by intro u; simp <;> tauto))

/-! ### Chains of moves -/

lemma conn_rtg_perm {L L' : List (PosRoot n)} (h : Relation.ReflTransGen Move L L') :
    L.Perm L' := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hm ih => exact ih.trans hm.perm

lemma conn_rtg_reflOrd {L L' : List (PosRoot n)} (h : Relation.ReflTransGen Move L L')
    (hL : IsReflOrd L) : IsReflOrd L' := by
  induction h with
  | refl => exact hL
  | tail _ hm ih => exact hm.isReflOrd ih

/-! ### Prefixes of reflection orderings -/

/-- The pair `(x, y)` is an entry of `P`. -/
def ConnIn (P : List (PosRoot n)) (x y : Fin n) : Prop := (x, y) ∈ P.map Subtype.val

lemma connIn_iff (P : List (PosRoot n)) {x y : Fin n} (h : x < y) :
    ConnIn P x y ↔ root x y h ∈ P := by
  unfold ConnIn
  constructor
  · intro hm
    obtain ⟨u, hu, hu'⟩ := List.mem_map.1 hm
    have : u = root x y h := Subtype.ext hu'
    exact this ▸ hu
  · intro hm
    exact List.mem_map.2 ⟨_, hm, rfl⟩

lemma connIn_append (P : List (PosRoot n)) {c d : Fin n} (hcd : c < d) (x y : Fin n) :
    ConnIn (P ++ [root c d hcd]) x y ↔ ConnIn P x y ∨ (x = c ∧ y = d) := by
  unfold ConnIn
  simp [root, Prod.ext_iff]

/-- After the prefix `P`, the wire `c` is below the wire `a`. -/
def ConnBelow (P : List (PosRoot n)) (c a : Fin n) : Prop :=
  (c < a ∧ ¬ ConnIn P c a) ∨ (a < c ∧ ConnIn P a c)

/-- After the prefix `P`, no third wire lies between the wires `a` and `b`. -/
def ConnAdj (P : List (PosRoot n)) (a b : Fin n) : Prop :=
  ∀ c, c ≠ a → c ≠ b → (ConnBelow P c a ↔ ConnBelow P c b)

lemma connBelow_swap (P : List (PosRoot n)) {x y : Fin n} (h : x ≠ y) :
    ConnBelow P x y ↔ ¬ ConnBelow P y x := by
  unfold ConnBelow
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', lt_asymm h']
  · simp [h', lt_asymm h']

lemma connBelow_append_of (P : List (PosRoot n)) {c d : Fin n} (hcd : c < d) (x y : Fin n)
    (h1 : x ≠ c ∨ y ≠ d) (h2 : y ≠ c ∨ x ≠ d) :
    ConnBelow (P ++ [root c d hcd]) x y ↔ ConnBelow P x y := by
  unfold ConnBelow
  rw [connIn_append, connIn_append]
  constructor
  · rintro (⟨h3, h4⟩ | ⟨h3, h4 | h4⟩)
    · exact Or.inl ⟨h3, fun h5 => h4 (Or.inl h5)⟩
    · exact Or.inr ⟨h3, h4⟩
    · exfalso; rcases h2 with h2 | h2 <;> [exact h2 h4.1; exact h2 h4.2]
  · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · refine Or.inl ⟨h3, ?_⟩
      rintro (h5 | h5)
      · exact h4 h5
      · rcases h1 with h1 | h1 <;> [exact h1 h5.1; exact h1 h5.2]
    · exact Or.inr ⟨h3, Or.inl h4⟩

lemma conn_not_mem_prefix {P Q : List (PosRoot n)} (hnd : (P ++ Q).Nodup) {x : PosRoot n}
    (hx : x ∈ Q) : x ∉ P := fun hP => (List.nodup_append.1 hnd).2.2 x hP x hx rfl

lemma conn_pair_prefix {α : Type*} {P Q : List α} {x y : α} (h : List.Sublist [x, y] (P ++ Q))
    (hnd : (P ++ Q).Nodup) (hy : y ∈ P) : x ∈ P := by
  obtain ⟨l₁, l₂, he, h₁, h₂⟩ := List.sublist_append_iff.1 h
  rcases l₁ with _ | ⟨u, l₁⟩
  · simp only [List.nil_append] at he
    subst he
    have hyQ : y ∈ Q := h₂.subset (by simp)
    exact absurd rfl ((List.nodup_append.1 hnd).2.2 y hy y hyQ)
  · simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact h₁.subset (by simp)

lemma conn_triple_prefix {P Q : List (PosRoot n)} (hL : IsReflOrd (P ++ Q)) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    (ConnIn P i k → ConnIn P i j ∨ ConnIn P j k) ∧
      (ConnIn P i j → ConnIn P j k → ConnIn P i k) := by
  rw [connIn_iff P hij, connIn_iff P hjk, connIn_iff P (hij.trans hjk)]
  rcases hL.2.2 i j k hij hjk with h | h
  · have h12 := (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans h
    have h23 := (List.Sublist.cons _ (List.Sublist.refl _)).trans h
    exact ⟨fun hk => Or.inl (conn_pair_prefix h12 hL.1 hk),
      fun _ hjk' => conn_pair_prefix h23 hL.1 hjk'⟩
  · have h12 := (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans h
    have h23 := (List.Sublist.cons _ (List.Sublist.refl _)).trans h
    exact ⟨fun hk => Or.inr (conn_pair_prefix h12 hL.1 hk),
      fun hij' _ => conn_pair_prefix h23 hL.1 hij'⟩

lemma connBelow_of_lt (P : List (PosRoot n)) {c a : Fin n} (h : c < a) :
    ConnBelow P c a ↔ ¬ ConnIn P c a := by
  unfold ConnBelow; simp [h, lt_asymm h]

lemma connBelow_of_gt (P : List (PosRoot n)) {c a : Fin n} (h : a < c) :
    ConnBelow P c a ↔ ConnIn P a c := by
  unfold ConnBelow; simp [h, lt_asymm h]

/-- The first root after a prefix of a reflection ordering joins two adjacent wires. -/
lemma conn_adj_head {P Q : List (PosRoot n)} {a b : Fin n} (hab : a < b)
    (hL : IsReflOrd (P ++ root a b hab :: Q)) : ConnAdj P a b := by
  have hL' : IsReflOrd ((P ++ [root a b hab]) ++ Q) := by simpa using hL
  have hnab : ¬ ConnIn P a b := by
    rw [connIn_iff P hab]; exact conn_not_mem_prefix hL.1 (by simp)
  have e := fun x y => connIn_append P hab x y
  intro c hca hcb
  rcases lt_trichotomy c a with h1 | h1 | h1
  · have hP := conn_triple_prefix hL h1 hab
    have hP' := conn_triple_prefix hL' h1 hab
    rw [connBelow_of_lt P h1, connBelow_of_lt P (h1.trans hab)]
    constructor
    · intro h2 h3
      rcases hP.1 h3 with h4 | h4
      · exact h2 h4
      · exact hnab h4
    · intro h2 h3
      rcases (e c b).1 (hP'.2 ((e c a).2 (Or.inl h3)) ((e a b).2 (Or.inr ⟨rfl, rfl⟩))) with h4 | h4
      · exact h2 h4
      · exact hca h4.1
  · exact absurd h1 hca
  · rcases lt_trichotomy c b with h2 | h2 | h2
    · have hP := conn_triple_prefix hL h1 h2
      have hP' := conn_triple_prefix hL' h1 h2
      rw [connBelow_of_gt P h1, connBelow_of_lt P h2]
      constructor
      · intro h3 h4
        exact hnab (hP.2 h3 h4)
      · intro h3
        by_contra h4
        rcases hP'.1 ((e a b).2 (Or.inr ⟨rfl, rfl⟩)) with h5 | h5
        · rcases (e a c).1 h5 with h5 | h5
          · exact h4 h5
          · exact hcb h5.2
        · rcases (e c b).1 h5 with h5 | h5
          · exact h3 h5
          · exact hca h5.1
    · exact absurd h2 hcb
    · have hP := conn_triple_prefix hL hab h2
      have hP' := conn_triple_prefix hL' hab h2
      rw [connBelow_of_gt P h1, connBelow_of_gt P h2]
      constructor
      · intro h3
        rcases hP.1 h3 with h4 | h4
        · exact absurd h4 hnab
        · exact h4
      · intro h3
        rcases (e a c).1 (hP'.2 ((e a b).2 (Or.inr ⟨rfl, rfl⟩)) ((e b c).2 (Or.inl h3))) with h4 | h4
        · exact h4
        · exact absurd h4.2 hcb

/-! ### Bringing a crossing of two adjacent wires to the front -/

lemma conn_mem_of_ne {x y : PosRoot n} {Q : List (PosRoot n)} (h : x ∈ y :: Q) (hne : x ≠ y) :
    x ∈ Q := by
  rcases List.mem_cons.1 h with h | h
  · exact absurd h hne
  · exact h

lemma conn_root_ne {a b c d : Fin n} (hab : a < b) (hcd : c < d) (h : a ≠ c ∨ b ≠ d) :
    root a b hab ≠ root c d hcd := by
  intro he
  simp only [root, Subtype.mk.injEq, Prod.mk.injEq] at he
  rcases h with h | h
  · exact h he.1
  · exact h he.2

/-- The case `ρ = (b, c)` of `conn_bring`: the crossings `bc, ac, ab` become neighbours,
then they are reversed. -/
lemma conn_bring_bc (m : ℕ)
    (ih : ∀ m' < m, ∀ (P Q : List (PosRoot n)), Q.length = m' → IsReflOrd (P ++ Q) →
      ∀ (a b : Fin n) (hab : a < b), root a b hab ∈ Q → ConnAdj P a b →
        ∃ Q', Relation.ReflTransGen Move (P ++ Q) (P ++ root a b hab :: Q'))
    (P Q₁ : List (PosRoot n)) (hm : Q₁.length < m) {a b c : Fin n} (hab : a < b)
    (hbc : b < c) (hL : IsReflOrd (P ++ root b c hbc :: Q₁)) (habQ : root a b hab ∈ Q₁)
    (hadj : ConnAdj P a b) :
    ∃ Q', Relation.ReflTransGen Move (P ++ root b c hbc :: Q₁) (P ++ root a b hab :: Q') := by
  have hac : a < c := hab.trans hbc
  have hadjbc := conn_adj_head hbc hL
  have habP : root a b hab ∉ P := conn_not_mem_prefix hL.1 (List.mem_cons_of_mem _ habQ)
  have hbcP : root b c hbc ∉ P := conn_not_mem_prefix hL.1 (by simp)
  have hacP : root a c hac ∉ P := by
    intro h
    rcases (conn_triple_prefix hL hab hbc).1 ((connIn_iff P hac).2 h) with h1 | h1
    · exact habP ((connIn_iff P hab).1 h1)
    · exact hbcP ((connIn_iff P hbc).1 h1)
  have hacQ : root a c hac ∈ Q₁ := by
    have h1 := hL.2.1 (root a c hac)
    rcases List.mem_append.1 h1 with h1 | h1
    · exact absurd h1 hacP
    · exact conn_mem_of_ne h1 (conn_root_ne hac hbc (Or.inl (ne_of_lt hab)))
  have hL1 : IsReflOrd ((P ++ [root b c hbc]) ++ Q₁) := by simpa using hL
  have hadj1 : ConnAdj (P ++ [root b c hbc]) a c := by
    intro x hxa hxc
    by_cases hxb : x = b
    · subst hxb
      rw [connBelow_of_gt _ hab, connBelow_of_lt _ hbc, connIn_append, connIn_append]
      constructor
      · rintro (h | h)
        · exact absurd ((connIn_iff P hab).1 h) habP
        · exact absurd h.1 (ne_of_lt hab)
      · intro h; exact absurd (Or.inr ⟨rfl, rfl⟩) h
    · rw [connBelow_append_of P hbc x a (Or.inl hxb) (Or.inr hxc),
        connBelow_append_of P hbc x c (Or.inl hxb) (Or.inr hxc)]
      exact (hadj x hxa hxb).trans (hadjbc x hxb hxc)
  obtain ⟨Q₂, hch1⟩ := ih _ hm (P ++ [root b c hbc]) Q₁ rfl hL1 a c hac hacQ hadj1
  have hL2 := conn_rtg_reflOrd hch1 hL1
  have hlen : Q₂.length + 1 = Q₁.length := by
    have := (conn_rtg_perm hch1).length_eq
    simp at this; omega
  have hL2' : IsReflOrd ((P ++ [root b c hbc] ++ [root a c hac]) ++ Q₂) := by
    simpa using hL2
  have habQ₂ : root a b hab ∈ Q₂ := by
    have h1 := hL2.2.1 (root a b hab)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with (h1 | h1) | h1 | h1
    · exact absurd h1 habP
    · exact absurd h1 (conn_root_ne hab hbc (Or.inl (ne_of_lt hab)))
    · exact absurd h1 (conn_root_ne hab hac (Or.inr (ne_of_lt hbc)))
    · exact h1
  have hadj2 : ConnAdj (P ++ [root b c hbc] ++ [root a c hac]) a b := by
    intro x hxa hxb
    by_cases hxc : x = c
    · subst hxc
      rw [connBelow_of_gt _ hac, connBelow_of_gt _ hbc, connIn_append, connIn_append,
        connIn_append, connIn_append]
      constructor
      · intro _; exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · intro _; exact Or.inr ⟨rfl, rfl⟩
    · rw [connBelow_append_of _ hac x a (Or.inl hxa) (Or.inr hxc),
        connBelow_append_of P hbc x a (Or.inl hxb) (Or.inr hxc),
        connBelow_append_of _ hac x b (Or.inl hxa) (Or.inr hxc),
        connBelow_append_of P hbc x b (Or.inl hxb) (Or.inr hxc)]
      exact hadj x hxa hxb
  obtain ⟨Q₃, hch2⟩ := ih _ (by omega) _ Q₂ rfl hL2' a b hab habQ₂ hadj2
  refine ⟨root a c hac :: root b c hbc :: Q₃, ?_⟩
  have c1 : Relation.ReflTransGen Move (P ++ root b c hbc :: Q₁)
      (P ++ root b c hbc :: root a c hac :: Q₂) := by simpa using hch1
  have c2 : Relation.ReflTransGen Move (P ++ root b c hbc :: root a c hac :: Q₂)
      (P ++ root b c hbc :: root a c hac :: root a b hab :: Q₃) := by simpa using hch2
  have hmove : Move (P ++ root b c hbc :: root a c hac :: root a b hab :: Q₃)
      (P ++ root a b hab :: root a c hac :: root b c hbc :: Q₃) :=
    Or.inr ⟨P, Q₃, a, b, c, hab, hbc, Or.inr ⟨rfl, rfl⟩⟩
  exact (c1.trans c2).tail hmove

/-- The case `ρ = (z, a)` of `conn_bring`: the crossings `za, zb, ab` become neighbours,
then they are reversed. -/
lemma conn_bring_za (m : ℕ)
    (ih : ∀ m' < m, ∀ (P Q : List (PosRoot n)), Q.length = m' → IsReflOrd (P ++ Q) →
      ∀ (a b : Fin n) (hab : a < b), root a b hab ∈ Q → ConnAdj P a b →
        ∃ Q', Relation.ReflTransGen Move (P ++ Q) (P ++ root a b hab :: Q'))
    (P Q₁ : List (PosRoot n)) (hm : Q₁.length < m) {z a b : Fin n} (hza : z < a)
    (hab : a < b) (hL : IsReflOrd (P ++ root z a hza :: Q₁)) (habQ : root a b hab ∈ Q₁)
    (hadj : ConnAdj P a b) :
    ∃ Q', Relation.ReflTransGen Move (P ++ root z a hza :: Q₁) (P ++ root a b hab :: Q') := by
  have hzb : z < b := hza.trans hab
  have hadjza := conn_adj_head hza hL
  have habP : root a b hab ∉ P := conn_not_mem_prefix hL.1 (List.mem_cons_of_mem _ habQ)
  have hzaP : root z a hza ∉ P := conn_not_mem_prefix hL.1 (by simp)
  have hzbP : root z b hzb ∉ P := by
    intro h
    rcases (conn_triple_prefix hL hza hab).1 ((connIn_iff P hzb).2 h) with h1 | h1
    · exact hzaP ((connIn_iff P hza).1 h1)
    · exact habP ((connIn_iff P hab).1 h1)
  have hzbQ : root z b hzb ∈ Q₁ := by
    have h1 := hL.2.1 (root z b hzb)
    rcases List.mem_append.1 h1 with h1 | h1
    · exact absurd h1 hzbP
    · exact conn_mem_of_ne h1 (conn_root_ne hzb hza (Or.inr (ne_of_gt hab)))
  have hL1 : IsReflOrd ((P ++ [root z a hza]) ++ Q₁) := by simpa using hL
  have hadj1 : ConnAdj (P ++ [root z a hza]) z b := by
    intro x hxz hxb
    by_cases hxa : x = a
    · subst hxa
      rw [connBelow_of_gt _ hza, connBelow_of_lt _ hab, connIn_append, connIn_append]
      constructor
      · intro _ h
        rcases h with h | h
        · exact habP ((connIn_iff P hab).1 h)
        · exact absurd h.1 (ne_of_gt hza)
      · intro _; exact Or.inr ⟨rfl, rfl⟩
    · rw [connBelow_append_of P hza x z (Or.inl hxz) (Or.inr hxa),
        connBelow_append_of P hza x b (Or.inl hxz) (Or.inr hxa)]
      exact (hadjza x hxz hxa).trans (hadj x hxa hxb)
  obtain ⟨Q₂, hch1⟩ := ih _ hm (P ++ [root z a hza]) Q₁ rfl hL1 z b hzb hzbQ hadj1
  have hL2 := conn_rtg_reflOrd hch1 hL1
  have hlen : Q₂.length + 1 = Q₁.length := by
    have := (conn_rtg_perm hch1).length_eq
    simp at this; omega
  have hL2' : IsReflOrd ((P ++ [root z a hza] ++ [root z b hzb]) ++ Q₂) := by
    simpa using hL2
  have habQ₂ : root a b hab ∈ Q₂ := by
    have h1 := hL2.2.1 (root a b hab)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with (h1 | h1) | h1 | h1
    · exact absurd h1 habP
    · exact absurd h1 (conn_root_ne hab hza (Or.inl (ne_of_gt hza)))
    · exact absurd h1 (conn_root_ne hab hzb (Or.inl (ne_of_gt hza)))
    · exact h1
  have hadj2 : ConnAdj (P ++ [root z a hza] ++ [root z b hzb]) a b := by
    intro x hxa hxb
    by_cases hxz : x = z
    · subst hxz
      rw [connBelow_of_lt _ hza, connBelow_of_lt _ hzb, connIn_append, connIn_append,
        connIn_append, connIn_append]
      constructor
      · intro h; exact absurd (Or.inl (Or.inr ⟨rfl, rfl⟩)) h
      · intro h; exact absurd (Or.inr ⟨rfl, rfl⟩) h
    · rw [connBelow_append_of _ hzb x a (Or.inl hxz) (Or.inr hxb),
        connBelow_append_of P hza x a (Or.inl hxz) (Or.inr hxa),
        connBelow_append_of _ hzb x b (Or.inl hxz) (Or.inr hxb),
        connBelow_append_of P hza x b (Or.inl hxz) (Or.inr hxa)]
      exact hadj x hxa hxb
  obtain ⟨Q₃, hch2⟩ := ih _ (by omega) _ Q₂ rfl hL2' a b hab habQ₂ hadj2
  refine ⟨root z b hzb :: root z a hza :: Q₃, ?_⟩
  have c1 : Relation.ReflTransGen Move (P ++ root z a hza :: Q₁)
      (P ++ root z a hza :: root z b hzb :: Q₂) := by simpa using hch1
  have c2 : Relation.ReflTransGen Move (P ++ root z a hza :: root z b hzb :: Q₂)
      (P ++ root z a hza :: root z b hzb :: root a b hab :: Q₃) := by simpa using hch2
  have hmove : Move (P ++ root z a hza :: root z b hzb :: root a b hab :: Q₃)
      (P ++ root a b hab :: root z b hzb :: root z a hza :: Q₃) :=
    Or.inr ⟨P, Q₃, z, a, b, hza, hab, Or.inl ⟨rfl, rfl⟩⟩
  exact (c1.trans c2).tail hmove

/-- A crossing of two wires that are adjacent after `P` can be brought to the front of the
rest of a reflection ordering by moves. -/
theorem conn_bring : ∀ (m : ℕ) (P Q : List (PosRoot n)), Q.length = m → IsReflOrd (P ++ Q) →
    ∀ (a b : Fin n) (hab : a < b), root a b hab ∈ Q → ConnAdj P a b →
      ∃ Q', Relation.ReflTransGen Move (P ++ Q) (P ++ root a b hab :: Q') := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P Q hm hL a b hab hmem hadj
  rcases Q with _ | ⟨⟨⟨c, d⟩, hcd⟩, Q₁⟩
  · simp at hmem
  change IsReflOrd (P ++ root c d hcd :: Q₁) at hL
  change root a b hab ∈ root c d hcd :: Q₁ at hmem
  change ∃ Q', Relation.ReflTransGen Move (P ++ root c d hcd :: Q₁) (P ++ root a b hab :: Q')
  have hlt : Q₁.length < m := by simp at hm; omega
  by_cases hρ : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := hρ
    exact ⟨Q₁, Relation.ReflTransGen.refl⟩
  have hmem1 : root a b hab ∈ Q₁ := conn_mem_of_ne hmem (by
    intro he; simp only [root, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact hρ ⟨he.1.symm, he.2.symm⟩)
  have hadjcd := conn_adj_head hcd hL
  have habP : ¬ ConnIn P a b := by
    rw [connIn_iff P hab]; exact conn_not_mem_prefix hL.1 (List.mem_cons_of_mem _ hmem1)
  have hcdP : ¬ ConnIn P c d := by
    rw [connIn_iff P hcd]; exact conn_not_mem_prefix hL.1 (by simp)
  by_cases hca : c = a
  · subst hca
    exfalso
    have hdb : d ≠ b := fun h => hρ ⟨rfl, h⟩
    have h1 := hadj d (ne_of_gt hcd) hdb
    have h2 := hadjcd b (ne_of_gt hab) (Ne.symm hdb)
    rw [connBelow_of_gt _ hcd] at h1
    rw [connBelow_of_gt _ hab] at h2
    have h3 : ¬ ConnBelow P d b := fun h => hcdP (h1.2 h)
    have h4 : ¬ ConnBelow P b d := fun h => habP (h2.2 h)
    exact h4 ((connBelow_swap P (Ne.symm hdb)).2 h3)
  by_cases hdb : d = b
  · subst hdb
    exfalso
    have h1 := hadj c hca (ne_of_lt hcd)
    have h2 := hadjcd a (Ne.symm hca) (ne_of_lt hab)
    rw [connBelow_of_lt _ hcd] at h1
    rw [connBelow_of_lt _ hab] at h2
    have h3 : ConnBelow P c a := h1.2 hcdP
    have h4 : ConnBelow P a c := h2.2 habP
    exact (connBelow_swap P hca).1 h3 h4
  by_cases hcb : c = b
  · subst hcb
    exact conn_bring_bc m ih P Q₁ hlt hab hcd hL hmem1 hadj
  by_cases hda : d = a
  · subst hda
    exact conn_bring_za m ih P Q₁ hlt hcd hab hL hmem1 hadj
  -- no common index: exchange
  have hL1 : IsReflOrd ((P ++ [root c d hcd]) ++ Q₁) := by simpa using hL
  have hadj1 : ConnAdj (P ++ [root c d hcd]) a b := by
    intro x hxa hxb
    rw [connBelow_append_of P hcd x a (Or.inr (Ne.symm hda)) (Or.inl (Ne.symm hca)),
      connBelow_append_of P hcd x b (Or.inr (Ne.symm hdb)) (Or.inl (Ne.symm hcb))]
    exact hadj x hxa hxb
  obtain ⟨Q₁', hch⟩ := ih _ hlt (P ++ [root c d hcd]) Q₁ rfl hL1 a b hab hmem1 hadj1
  refine ⟨root c d hcd :: Q₁', ?_⟩
  have c1 : Relation.ReflTransGen Move (P ++ root c d hcd :: Q₁)
      (P ++ root c d hcd :: root a b hab :: Q₁') := by simpa using hch
  have hmove : Move (P ++ root c d hcd :: root a b hab :: Q₁')
      (P ++ root a b hab :: root c d hcd :: Q₁') :=
    Or.inl ⟨P, Q₁', root c d hcd, root a b hab, ⟨hca, hcb, hda, hdb⟩, rfl, rfl⟩
  exact c1.tail hmove

/-! ### The theorem -/

lemma conn_reach_aux : ∀ (m : ℕ) (P Q₁ Q₂ : List (PosRoot n)), Q₂.length = m →
    IsReflOrd (P ++ Q₁) → IsReflOrd (P ++ Q₂) →
      Relation.ReflTransGen Move (P ++ Q₁) (P ++ Q₂) := by
  intro m
  induction m with
  | zero =>
    intro P Q₁ Q₂ hm h₁ h₂
    rw [List.length_eq_zero_iff] at hm
    subst hm
    rcases Q₁ with _ | ⟨x, Q₁⟩
    · exact Relation.ReflTransGen.refl
    · exfalso
      have hx : x ∈ P := by simpa using h₂.2.1 x
      exact conn_not_mem_prefix h₁.1 (by simp) hx
  | succ m ih =>
    intro P Q₁ Q₂ hm h₁ h₂
    rcases Q₂ with _ | ⟨⟨⟨a, b⟩, hab⟩, Q₂⟩
    · simp at hm
    change a < b at hab
    change IsReflOrd (P ++ root a b hab :: Q₂) at h₂
    change Relation.ReflTransGen Move (P ++ Q₁) (P ++ root a b hab :: Q₂)
    have hadj := conn_adj_head hab h₂
    have habQ : root a b hab ∈ Q₁ := by
      rcases List.mem_append.1 (h₁.2.1 (root a b hab)) with h | h
      · exact absurd h (conn_not_mem_prefix h₂.1 (by simp))
      · exact h
    obtain ⟨Q₁', hch⟩ := conn_bring _ P Q₁ rfl h₁ a b hab habQ hadj
    have h₃ := conn_rtg_reflOrd hch h₁
    have hlen : Q₁'.length = m := by
      have e1 := (conn_rtg_perm hch).length_eq
      have e2 := ((conn_rtg_perm hch).symm.trans (List.perm_of_nodup_nodup_toFinset_eq h₁.1 h₂.1
        (by
          ext x; simp only [List.mem_toFinset]; exact iff_of_true (h₁.2.1 x) (h₂.2.1 x)))).length_eq
      simp at e1 e2 hm; omega
    have h₃' : IsReflOrd ((P ++ [root a b hab]) ++ Q₁') := by simpa using h₃
    have h₂' : IsReflOrd ((P ++ [root a b hab]) ++ Q₂) := by simpa using h₂
    have := ih (P ++ [root a b hab]) Q₁' Q₂ (by simp at hm; omega) h₃' h₂'
    exact hch.trans (by simpa using this)

/-- Any two reflection orderings are joined by a chain of moves. -/
theorem reach_of_isReflOrd (L₁ L₂ : List (PosRoot n)) (h₁ : IsReflOrd L₁) (h₂ : IsReflOrd L₂) :
    Relation.ReflTransGen Move L₁ L₂ :=
  conn_reach_aux _ [] L₁ L₂ rfl h₁ h₂

end TiltedCore
