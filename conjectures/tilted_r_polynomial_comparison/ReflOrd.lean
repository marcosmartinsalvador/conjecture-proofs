import conjectures.tilted_r_polynomial_comparison.Basic

/-!
# Two reflection orderings (Lemma 4 of PROOF.md)

For every simple root `α = α_k` there is a reflection ordering `L₁ ++ [α]` with `α` last, and
for every such ordering, `α :: s(L₁)` is again a reflection ordering (`s = s_k`).

PROOF.md proves Lemma 4 with Björner's bijection (C8); here it is proved directly.

* `exists_ordLast`: one explicit choice (checked by `check_ord.py` of the scout for
  `n ≤ 8`): the roots with both positions in `{0, …, k}` or both in `{k+1, …, n-1}`, in
  lexicographic order, followed by the roots `e_i - e_j` with `i ≤ k < j`, ordered by `i`
  increasing and then `j` decreasing; the last one is `e_k - e_{k+1}`.
* `conj_isReflOrd`: for a triple `i < j < l` not containing both `k, k+1`, `s` maps its three
  roots to the three roots of the triple `s(i) < s(j) < s(l)` in the same roles; a triple
  containing `k, k+1` contains `α`, which moves from last to first, while `s` exchanges the
  other two roots of the triple, so the middle one stays in the middle.
-/

open Finset List

namespace TiltedCore

variable {n : ℕ}

/-! ### Sublists of a sorted list -/

/-- If `L` is sorted weakly by the key `f` and `l` strictly by `f`, and every entry of `l` is
in `L`, then `l` is a sublist of `L`. -/
theorem ro_sublist_of_sorted_key {α : Type*} (f : α → ℕ) :
    ∀ (L l : List α), L.Pairwise (fun x y => f x ≤ f y) → l.Pairwise (fun x y => f x < f y) →
      (∀ x ∈ l, x ∈ L) → l <+ L
  | [], l, _, _, hsub => by
      cases l with
      | nil => exact List.Sublist.slnil
      | cons y l => exact absurd (hsub y (by simp)) (by simp)
  | _ :: _, [], _, _, _ => List.nil_sublist _
  | x :: L, y :: l, hL, hl, hsub => by
      rw [List.pairwise_cons] at hL hl
      by_cases hyx : y = x
      · subst hyx
        apply List.Sublist.cons_cons
        apply ro_sublist_of_sorted_key f L l hL.2 hl.2
        intro z hz
        have h1 := hl.1 z hz
        rcases List.mem_cons.mp (hsub z (by simp [hz])) with h3 | h3
        · subst h3; omega
        · exact h3
      · apply List.Sublist.cons
        have hyL : y ∈ L := by
          rcases List.mem_cons.mp (hsub y (by simp)) with h3 | h3
          · exact absurd h3 hyx
          · exact h3
        have hxy := hL.1 y hyL
        apply ro_sublist_of_sorted_key f L (y :: l) hL.2 (List.pairwise_cons.mpr hl)
        intro z hz
        rcases List.mem_cons.mp hz with h3 | h3
        · subst h3; exact hyL
        · have h1 := hl.1 z h3
          rcases List.mem_cons.mp (hsub z (by simp [h3])) with h4 | h4
          · subst h4; omega
          · exact h4

/-! ### The explicit ordering with `α_k` last -/

/-- `a n + c < b n` for `a < b`, `c < n`. -/
theorem ro_lex_aux {a b c m : ℕ} (hab : a < b) (hc : c < m) : a * m + c < b * m := by
  have h1 : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m hab
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Sort key of the ordering of `exists_ordLast`: the roots inside the blocks `{0, …, k}` and
`{k+1, …, n-1}` in lexicographic order, then the cross roots `e_i - e_j` (`i ≤ k < j`) by `i`
increasing and `j` decreasing. -/
def ro_ordKey (k : Fin n) (β : PosRoot n) : ℕ :=
  if β.1.1.val ≤ k.val ∧ k.val < β.1.2.val then
    n * n + (β.1.1.val * n + (n - 1 - β.1.2.val))
  else β.1.1.val * n + β.1.2.val

theorem ro_ordKey_root (k i j : Fin n) (hij : i < j) :
    ro_ordKey k (root i j hij) = if i.val ≤ k.val ∧ k.val < j.val then
      n * n + (i.val * n + (n - 1 - j.val)) else i.val * n + j.val := rfl

theorem ro_ordKey_simple (k : Fin n) (h : k.val + 1 < n) :
    ro_ordKey k (simple k h) = n * n + (k.val * n + (n - 1 - (k.val + 1))) := by
  change ro_ordKey k (root k ⟨k.val + 1, h⟩ (by simp [Fin.lt_def])) = _
  rw [ro_ordKey_root]
  split_ifs with hc
  · rfl
  · exact absurd ⟨le_refl _, Nat.lt_succ_self _⟩ hc

theorem ro_ordKey_triple (k : Fin n) (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    (ro_ordKey k (root i j hij) < ro_ordKey k (root i l (hij.trans hjl)) ∧
      ro_ordKey k (root i l (hij.trans hjl)) < ro_ordKey k (root j l hjl)) ∨
    (ro_ordKey k (root j l hjl) < ro_ordKey k (root i l (hij.trans hjl)) ∧
      ro_ordKey k (root i l (hij.trans hjl)) < ro_ordKey k (root i j hij)) := by
  rw [ro_ordKey_root, ro_ordKey_root, ro_ordKey_root]
  have hl := l.isLt
  rw [Fin.lt_def] at hij hjl
  have f1 := ro_lex_aux hij hl
  have f2 := ro_lex_aux (hij.trans hjl) hl
  have f3 := ro_lex_aux (hjl.trans hl) hl
  have f4 : n - 1 - l.val < n := by omega
  have f5 := ro_lex_aux hij f4
  split_ifs <;> omega

theorem ro_ordKey_lt_simple (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n)
    (hβ : β ≠ simple k h) : ro_ordKey k β < ro_ordKey k (simple k h) := by
  obtain ⟨⟨i, j⟩, hij⟩ := β
  have hne : ¬ (i.val = k.val ∧ j.val = k.val + 1) := by
    rintro ⟨h1, h2⟩
    exact hβ (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  change ro_ordKey k (root i j hij) < _
  rw [ro_ordKey_root, ro_ordKey_simple]
  change i.val < j.val at hij
  have hj := j.isLt
  have f1 := ro_lex_aux (hij.trans hj) hj
  have f2 : n - 1 - j.val < n := by omega
  split_ifs with c1
  · rcases Nat.lt_or_ge i.val k.val with h3 | h3
    · have := ro_lex_aux h3 f2
      omega
    · have h4 : i.val = k.val := by omega
      rw [h4]
      omega
  · omega

/-- The list of `exists_ordLast` without its last entry. -/
noncomputable def ro_ordList (k : Fin n) (h : k.val + 1 < n) : List (PosRoot n) :=
  List.mergeSort ((univ : Finset (PosRoot n)).erase (simple k h)).toList
    (fun a b => decide (ro_ordKey k a ≤ ro_ordKey k b))

theorem ro_mem_ordList (k : Fin n) (h : k.val + 1 < n) (β : PosRoot n) :
    β ∈ ro_ordList k h ↔ β ≠ simple k h := by
  simp [ro_ordList]

theorem ro_nodup_ordList (k : Fin n) (h : k.val + 1 < n) : (ro_ordList k h).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (Finset.nodup_toList _)

theorem ro_pairwise_ordList (k : Fin n) (h : k.val + 1 < n) :
    (ro_ordList k h ++ [simple k h]).Pairwise (fun x y => ro_ordKey k x ≤ ro_ordKey k y) := by
  rw [List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · have := List.pairwise_mergeSort (le := fun a b => decide (ro_ordKey k a ≤ ro_ordKey k b))
      (fun a b c hab hbc => by simp at hab hbc ⊢; omega) (fun a b => by simp; omega)
      ((univ : Finset (PosRoot n)).erase (simple k h)).toList
    exact this.imp (fun hab => by simpa using hab)
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact (ro_ordKey_lt_simple k h a ((ro_mem_ordList k h a).mp ha)).le

/-- There is a reflection ordering whose last root is `α_k`. -/
theorem exists_ordLast (k : Fin n) (h : k.val + 1 < n) :
    ∃ L₁ : List (PosRoot n), IsReflOrd (L₁ ++ [simple k h]) := by
  refine ⟨ro_ordList k h, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨ro_nodup_ordList k h, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact (ro_mem_ordList k h a).mp ha
  · intro β
    rw [List.mem_append, List.mem_singleton, ro_mem_ordList]
    by_cases hβ : β = simple k h
    · exact Or.inr hβ
    · exact Or.inl hβ
  · intro i j l hij hjl
    have hall : ∀ β, β ∈ ro_ordList k h ++ [simple k h] := by
      intro β
      rw [List.mem_append, List.mem_singleton, ro_mem_ordList]
      by_cases hβ : β = simple k h
      · exact Or.inr hβ
      · exact Or.inl hβ
    rcases ro_ordKey_triple k i j l hij hjl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      apply ro_sublist_of_sorted_key (ro_ordKey k) _ _ (ro_pairwise_ordList k h)
      · simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
          forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
        omega
      · intro x _; exact hall x
    · right
      apply ro_sublist_of_sorted_key (ro_ordKey k) _ _ (ro_pairwise_ordList k h)
      · simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
          forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
        omega
      · intro x _; exact hall x

/-! ### Conjugating by `s_k` -/

theorem ro_sublist_of_append_single {α : Type*} {a : α} {l L : List α} (hs : l <+ L ++ [a])
    (ha : a ∉ l) : l <+ L := by
  obtain ⟨r₁, r₂, he, h1, h2⟩ := List.sublist_append_iff.mp hs
  subst he
  cases r₂ with
  | nil => simpa using h1
  | cons c r =>
    have hc : c ∈ [a] := h2.subset (by simp)
    rw [List.mem_singleton] at hc
    subst hc
    exact absurd (by simp) ha

theorem ro_not_cons_sublist_append_single {α : Type*} {a x : α} {l L : List α}
    (hs : a :: x :: l <+ L ++ [a]) (ha : a ∉ L) : False := by
  obtain ⟨r₁, r₂, he, h1, h2⟩ := List.sublist_append_iff.mp hs
  have hlen := h2.length_le
  cases r₁ with
  | nil =>
    simp only [List.nil_append] at he
    subst he
    simp at hlen
  | cons c r =>
    simp only [List.cons_append, List.cons.injEq] at he
    exact ha (h1.subset (by simp [he.1]))

theorem ro_sSwap_val (k : Fin n) (h : k.val + 1 < n) (x : Fin n) :
    (sSwap k h x).val =
      if x.val = k.val then k.val + 1 else if x.val = k.val + 1 then k.val else x.val := by
  simp only [sSwap, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]

/-- `sRoot` of a root, computed through the values of the positions. -/
theorem ro_sRoot_eq_of_val (k : Fin n) (h : k.val + 1 < n) (β γ : PosRoot n)
    (h1 : (sSwap k h β.1.1).val = γ.1.1.val) (h2 : (sSwap k h β.1.2).val = γ.1.2.val) :
    sRoot k h β = γ := by
  have hlt : sSwap k h β.1.1 < sSwap k h β.1.2 := by
    rw [Fin.lt_def, h1, h2]; exact γ.2
  unfold sRoot
  split_ifs with hc
  · exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

theorem ro_root_eq_simple {k : Fin n} {h : k.val + 1 < n} {a b : Fin n} {hab : a < b}
    (h1 : a.val = k.val) (h2 : b.val = k.val + 1) : root a b hab = simple k h :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

theorem ro_val_of_root_eq_simple {k : Fin n} {h : k.val + 1 < n} {a b : Fin n} {hab : a < b}
    (he : root a b hab = simple k h) : a.val = k.val ∧ b.val = k.val + 1 := by
  have e1 := congrArg (fun β : PosRoot n => β.1.1.val) he
  have e2 := congrArg (fun β : PosRoot n => β.1.2.val) he
  exact ⟨e1, e2⟩

/-- Lemma 4 of PROOF.md: if `L₁ ++ [α_k]` is a reflection ordering, so is
`α_k :: L₁.map s_k`. -/
theorem conj_isReflOrd {k : Fin n} {h : k.val + 1 < n} {L₁ : List (PosRoot n)}
    (hL : IsReflOrd (L₁ ++ [simple k h])) :
    IsReflOrd (simple k h :: L₁.map (sRoot k h)) := by
  obtain ⟨hnd, hall, htri⟩ := hL
  have hnd' := List.nodup_append.mp hnd
  have hαL : simple k h ∉ L₁ := fun hm =>
    hnd'.2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hmap : ∀ l : List (PosRoot n), l <+ L₁ → l.map (sRoot k h) <+ L₁.map (sRoot k h) :=
    fun l hl => hl.map _
  have hσ := ro_sSwap_val k h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, hnd'.1.map (sRoot_injective k h)⟩
    intro hm
    obtain ⟨β, hβ, hβe⟩ := List.mem_map.mp hm
    rw [sRoot_eq_simple_iff] at hβe
    exact hαL (hβe ▸ hβ)
  · intro β
    by_cases hβ : β = simple k h
    · rw [hβ]; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨sRoot k h β, ?_, sRoot_sRoot k h β⟩
      rcases List.mem_append.mp (hall (sRoot k h β)) with h1 | h1
      · exact h1
      · exfalso
        rw [List.mem_singleton, sRoot_eq_simple_iff] at h1
        exact hβ h1
  · intro i j l hij hjl
    have hij' := Fin.lt_def.mp hij
    have hjl' := Fin.lt_def.mp hjl
    by_cases A1 : i.val = k.val ∧ j.val = k.val + 1
    · -- the triple is `k < k+1 < l`
      have e : root i j hij = simple k h := ro_root_eq_simple A1.1 A1.2
      left
      rw [e]
      apply List.Sublist.cons_cons
      rcases htri i j l hij hjl with hs | hs
      · rw [e] at hs
        exact (ro_not_cons_sublist_append_single hs hαL).elim
      · rw [e] at hs
        have hs' : [root j l hjl, root i l (hij.trans hjl)] <+ L₁ :=
          (List.append_sublist_append_right [simple k h]).mp hs
        have := hmap _ hs'
        rw [List.map_cons, List.map_cons, List.map_nil,
          ro_sRoot_eq_of_val k h (root j l hjl) (root i l (hij.trans hjl))
            (by simp only [root, hσ]; split_ifs <;> omega)
            (by simp only [root, hσ]; split_ifs <;> omega),
          ro_sRoot_eq_of_val k h (root i l (hij.trans hjl)) (root j l hjl)
            (by simp only [root, hσ]; split_ifs <;> omega)
            (by simp only [root, hσ]; split_ifs <;> omega)] at this
        exact this
    by_cases A2 : j.val = k.val ∧ l.val = k.val + 1
    · -- the triple is `i < k < k+1`
      have e : root j l hjl = simple k h := ro_root_eq_simple A2.1 A2.2
      right
      rw [e]
      apply List.Sublist.cons_cons
      rcases htri i j l hij hjl with hs | hs
      · rw [e] at hs
        have hs' : [root i j hij, root i l (hij.trans hjl)] <+ L₁ :=
          (List.append_sublist_append_right [simple k h]).mp hs
        have := hmap _ hs'
        rw [List.map_cons, List.map_cons, List.map_nil,
          ro_sRoot_eq_of_val k h (root i j hij) (root i l (hij.trans hjl))
            (by simp only [root, hσ]; split_ifs <;> omega)
            (by simp only [root, hσ]; split_ifs <;> omega),
          ro_sRoot_eq_of_val k h (root i l (hij.trans hjl)) (root i j hij)
            (by simp only [root, hσ]; split_ifs <;> omega)
            (by simp only [root, hσ]; split_ifs <;> omega)] at this
        exact this
      · rw [e] at hs
        exact (ro_not_cons_sublist_append_single hs hαL).elim
    · -- the triple does not contain both `k` and `k+1`: `s` keeps its order
      have h1 : sSwap k h i < sSwap k h j := by
        rw [Fin.lt_def, hσ, hσ]; split_ifs <;> omega
      have h2 : sSwap k h j < sSwap k h l := by
        rw [Fin.lt_def, hσ, hσ]; split_ifs <;> omega
      have hss : ∀ x : Fin n, sSwap k h (sSwap k h x) = x := fun x => by
        simp [sSwap]
      have e1 : sRoot k h (root _ _ h1) = root i j hij :=
        ro_sRoot_eq_of_val k h _ _ (by simp [root, hss]) (by simp [root, hss])
      have e2 : sRoot k h (root _ _ (h1.trans h2)) = root i l (hij.trans hjl) :=
        ro_sRoot_eq_of_val k h _ _ (by simp [root, hss]) (by simp [root, hss])
      have e3 : sRoot k h (root _ _ h2) = root j l hjl :=
        ro_sRoot_eq_of_val k h _ _ (by simp [root, hss]) (by simp [root, hss])
      have hn1 : root _ _ h1 ≠ simple k h := fun he => by
        have := ro_val_of_root_eq_simple he
        rw [hσ, hσ] at this
        split_ifs at this <;> omega
      have hn2 : root _ _ (h1.trans h2) ≠ simple k h := fun he => by
        have := ro_val_of_root_eq_simple he
        rw [hσ, hσ] at this
        split_ifs at this <;> omega
      have hn3 : root _ _ h2 ≠ simple k h := fun he => by
        have := ro_val_of_root_eq_simple he
        rw [hσ, hσ] at this
        split_ifs at this <;> omega
      rcases htri _ _ _ h1 h2 with hs | hs
      · left
        apply List.Sublist.cons
        have := hmap _ (ro_sublist_of_append_single hs (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hn1.symm, hn2.symm, hn3.symm⟩))
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, e1, e2, e3] at this
        exact this
      · right
        apply List.Sublist.cons
        have := hmap _ (ro_sublist_of_append_single hs (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hn3.symm, hn2.symm, hn1.symm⟩))
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, e1, e2, e3] at this
        exact this

end TiltedCore
