import conjectures.boolean_dimension_planar.PMap

/-!
The search tree of a plane map: for every vertex the least word of a path from the root, where the
letter of a step is the clockwise distance from the edge of entry to the edge of exit.
-/

namespace BDP

open Classical

/-! ### words -/

/-- at the first difference `u` is smaller -/
def Dl (u v : List ℕ) : Prop := ∃ p a b s t, u = p ++ a :: s ∧ v = p ++ b :: t ∧ a < b

theorem tri (u v : List ℕ) : u <+: v ∨ v <+: u ∨ Dl u v ∨ Dl v u := by
  induction u generalizing v with
  | nil => exact Or.inl (List.nil_prefix)
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons b v =>
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inr (Or.inr (Or.inl ⟨[], a, b, u, v, rfl, rfl, h⟩))
      · rcases ih v with h | h | ⟨p, x, y, s, t, h1, h2, h3⟩ | ⟨p, x, y, s, t, h1, h2, h3⟩
        · exact Or.inl ((List.prefix_cons_inj a).2 h)
        · exact Or.inr (Or.inl ((List.prefix_cons_inj a).2 h))
        · exact Or.inr (Or.inr (Or.inl ⟨a :: p, x, y, s, t, by simp [h1], by simp [h2], h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a :: p, x, y, s, t, by simp [h1], by simp [h2], h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[], b, a, v, u, rfl, rfl, h⟩))

theorem Dl.lt {u v : List ℕ} (h : Dl u v) : u < v := by
  obtain ⟨p, a, b, s, t, rfl, rfl, h⟩ := h
  induction p with
  | nil => exact List.cons_lt_cons_iff.2 (Or.inl h)
  | cons x p ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

theorem pfx_lt {u v : List ℕ} (h : u <+: v) (hne : u ≠ v) : u < v := by
  obtain ⟨t, rfl⟩ := h
  have : t ≠ [] := by rintro rfl; simp at hne
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil this
  clear hne this
  induction u with
  | nil => exact List.nil_lt_cons b t
  | cons x p ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

theorem pfx_le {u v : List ℕ} (h : u <+: v) : u ≤ v := by
  by_cases e : u = v
  · rw [e]
  · exact (pfx_lt h e).le

theorem Dl.app {u v : List ℕ} (h : Dl u v) (s t : List ℕ) : Dl (u ++ s) (v ++ t) := by
  obtain ⟨p, a, b, s', t', rfl, rfl, h⟩ := h
  exact ⟨p, a, b, s' ++ s, t' ++ t, by simp, by simp, h⟩

theorem le_cases {u v : List ℕ} (h : u ≤ v) : u <+: v ∨ Dl u v := by
  rcases tri u v with q | q | q | q
  · exact Or.inl q
  · left; rw [le_antisymm h (pfx_le q)]
  · exact Or.inr q
  · exact absurd q.lt (not_lt.2 h)

theorem letter_le {w : List ℕ} {a b : ℕ} {s t : List ℕ} (h : w ++ a :: s ≤ w ++ b :: t) : a ≤ b := by
  by_contra q
  exact absurd (Dl.lt ⟨w, b, a, t, s, rfl, rfl, not_le.1 q⟩) (not_lt.2 h)

/-! ### paths -/

variable {V : Type*} [Fintype V]

/-- the word `w` leads from the root to `v`, and arrives there at position `e` -/
inductive Pth (P : PMap V) (E : V → V → Prop) (root : V) : List ℕ → V → ℕ → Prop
  | nil : Pth P E root [] root 0
  | snoc {w v e c} : Pth P E root w v e → E v c →
      Pth P E root (w ++ [cw P.M e (P.pos v c)]) c (P.pos c v)

variable {P : PMap V} {E : V → V → Prop} {root : V}

theorem Pth.nil_inv {v : V} {e : ℕ} (h : Pth P E root [] v e) : v = root ∧ e = 0 := by
  generalize hw : ([] : List ℕ) = w at h
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc h1 h2 => simp at hw

theorem Pth.snoc_inv {w : List ℕ} {a : ℕ} {c : V} {e' : ℕ} (h : Pth P E root (w ++ [a]) c e') :
    ∃ v e, Pth P E root w v e ∧ E v c ∧ a = cw P.M e (P.pos v c) ∧ e' = P.pos c v := by
  generalize hw : w ++ [a] = w' at h
  cases h with
  | nil => simp at hw
  | snoc h1 h2 =>
    obtain ⟨rfl, h3⟩ := List.append_inj' hw rfl
    exact ⟨_, _, h1, h2, by simpa using h3, rfl⟩

theorem Pth.ext {w : List ℕ} {v b : V} {e : ℕ} (h : Pth P E root w v e) (r : Reach E v b) :
    ∃ m e', Pth P E root (w ++ m) b e' := by
  induction r with
  | refl => exact ⟨[], e, by simpa using h⟩
  | tail _ h2 ih =>
    obtain ⟨m, e', h3⟩ := ih
    exact ⟨m ++ [_], _, by rw [← List.append_assoc]; exact h3.snoc h2⟩

theorem Pth.split {m : List ℕ} : ∀ {w : List ℕ} {b : V} {e' : ℕ}, Pth P E root (w ++ m) b e' →
    ∃ v e, Pth P E root w v e ∧ Reach E v b := by
  induction m using List.reverseRecOn with
  | nil => intro w b e' h; exact ⟨b, e', by simpa using h, Relation.ReflTransGen.refl⟩
  | append_singleton m a ih =>
    intro w b e' h
    rw [← List.append_assoc] at h
    obtain ⟨v, e, h1, h2, -, -⟩ := h.snoc_inv
    obtain ⟨v', e'', h3, h4⟩ := ih h1
    exact ⟨v', e'', h3, h4.tail h2⟩

/-- the hypotheses: a digraph on the edges of the map, without cycles, one source -/
structure Dig (P : PMap V) (E : V → V → Prop) (root : V) : Prop where
  adj : ∀ x y, E x y → P.adj x y
  irr : ∀ x, ¬ E x x
  ac : ∀ a b, Reach E a b → Reach E b a → a = b
  src : ∀ v, Reach E root v

theorem Dig.noback (D : Dig P E root) {x y : V} (h : E x y) : ¬ Reach E y x := by
  intro r
  have := D.ac x y (Relation.ReflTransGen.single h) r
  subst this; exact D.irr _ h

theorem Dig.entry (D : Dig P E root) {w : List ℕ} {v : V} {e : ℕ} (h : Pth P E root w v e) :
    e ≤ P.M ∧ ∀ c, E v c → e < P.M := by
  cases h with
  | nil => exact ⟨Nat.zero_le _, fun c h => by have := P.pos_lt _ _ (D.adj _ _ h); omega⟩
  | snoc h1 h2 =>
    have := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ h2))
    exact ⟨this.2.le, fun _ _ => this.2⟩

theorem Dig.det (D : Dig P E root) {w : List ℕ} {v : V} {e : ℕ} (h : Pth P E root w v e) :
    ∀ {v' : V} {e' : ℕ}, Pth P E root w v' e' → v' = v ∧ e' = e := by
  induction h with
  | nil => intro v' e' h; exact h.nil_inv
  | snoc h1 h2 ih =>
    intro v' e' h
    obtain ⟨v2, e2, h3, h4, h5, h6⟩ := h.snoc_inv
    obtain ⟨rfl, rfl⟩ := ih h3
    have := P.pos_inj _ _ _ (D.adj _ _ h2) (D.adj _ _ h4)
      (cw_inj ((D.entry h1).2 _ h2) (P.pos_lt _ _ (D.adj _ _ h2)).2 (P.pos_lt _ _ (D.adj _ _ h4)).2 h5)
    subst this
    exact ⟨rfl, h6⟩

/-- the number of vertices before `v` -/
noncomputable def hgt (E : V → V → Prop) (v : V) : ℕ := (Finset.univ.filter fun u => Reach E u v).card

theorem Dig.hgt_lt (D : Dig P E root) {x y : V} (h : E x y) : hgt E x < hgt E y := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.tail h
  · intro q
    have : y ∈ Finset.univ.filter fun u => Reach E u x := q (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Relation.ReflTransGen.refl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact D.noback h this

theorem Dig.bound (D : Dig P E root) {w : List ℕ} {v : V} {e : ℕ} (h : Pth P E root w v e) :
    w.length ≤ hgt E v ∧ ∀ a ∈ w, a < 2 * P.M + 1 := by
  induction h with
  | nil => simp
  | snoc h1 h2 ih =>
    have := D.hgt_lt h2
    refine ⟨by simp; omega, ?_⟩
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact ih.2 a h
    · have h3 := P.pos_lt _ _ (D.adj _ _ h2)
      simp only [List.mem_singleton] at h
      subst h; unfold cw; split_ifs <;> omega

theorem Dig.exists_min (D : Dig P E root) (b : V) : ∃ w e, Pth P E root w b e ∧
    ∀ w' e', Pth P E root w' b e' → w ≤ w' := by
  have hf : {w : List ℕ | ∃ e, Pth P E root w b e}.Finite := by
    have h1 : ((List.map (Fin.val : Fin (2 * P.M + 1) → ℕ)) ''
        {l : List (Fin (2 * P.M + 1)) | l.length ≤ hgt E b}).Finite :=
      (List.finite_length_le _ _).image _
    refine h1.subset ?_
    rintro w ⟨e, h⟩
    obtain ⟨h2, h3⟩ := D.bound h
    refine ⟨w.attach.map fun a => ⟨a.1, h3 a.1 a.2⟩, by simpa using h2, ?_⟩
    simp [List.map_map, Function.comp_def]
  have hn : {w : List ℕ | ∃ e, Pth P E root w b e}.Nonempty := by
    obtain ⟨m, e, h⟩ := (Pth.nil (P := P) (E := E) (root := root)).ext (D.src b)
    exact ⟨_, e, h⟩
  obtain ⟨w, ⟨e, h1⟩, h2⟩ := Set.exists_min_image _ id hf hn
  exact ⟨w, e, h1, fun w' e' h => h2 w' ⟨e', h⟩⟩

end BDP
