import conjectures.queue_power.Model

namespace QueuePower
open Finset
variable {R C : Type} {E : R → C → Prop} {g a b k : ℕ}

private abbrev Node (g a b : ℕ) (I : Type) := Unit ⊕ Fin b ⊕ (Child g a b × I)
private abbrev root {I : Type} : Node g a b I := .inl ()
private abbrev branch {I : Type} (z : Fin b) : Node g a b I := .inr (.inl z)
private abbrev sub {I : Type} (j : Child g a b) (t : I) : Node g a b I := .inr (.inr (j,t))

variable (D : Decomp E k)

open Classical in
private noncomputable def parent : Node g a b D.Node → Node g a b D.Node
  | .inl _ => root
  | .inr (.inl _) => root
  | .inr (.inr (j,t)) => if t = D.root then branch j.1 else sub j (D.parent t)

private def depth : Node g a b D.Node → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_,t)) => D.depth t + 2

open Classical in
private noncomputable def rows : Node g a b D.Node → Finset (Rows g a b R)
  | .inl _ => univ.image Sum.inl
  | .inr (.inl z) => insert (.inr (.inl z)) (univ.image Sum.inl)
  | .inr (.inr (j,t)) => insert (.inr (.inl j.1))
      ((univ.image fun i => Sum.inl (j.2 i)) ∪
        ((D.rows t).image fun x => Sum.inr (Sum.inr (j,x))))

open Classical in
private noncomputable def cols : Node g a b D.Node → Finset (Cols g a b C)
  | .inr (.inr (j,t)) => (D.cols t).image fun y => (j,y)
  | _ => ∅

private theorem rowSize (g a b : ℕ) (wide : 2*g ≤ k) (t : Node g a b D.Node) :
    (rows D t).card + (cols D t).card ≤ k+(a+1)+1 := by
  classical
  rcases t with _ | z | ⟨j,t⟩
  · simp only [rows, cols, card_empty, Nat.add_zero]
    apply le_trans card_image_le
    simp only [card_univ, Old, Fintype.card_fin]
    omega
  · simp only [rows, cols, card_empty, Nat.add_zero]
    apply le_trans (card_insert_le ..)
    apply le_trans (Nat.add_le_add_right card_image_le 1)
    simp only [card_univ, Old, Fintype.card_fin]
    omega
  · simp only [rows, cols]
    apply le_trans (Nat.add_le_add (card_insert_le ..) card_image_le)
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) 1) _)
    have h := D.bound t
    have h1 : (univ.image (fun i => (Sum.inl (j.2 i) : Rows g a b R))).card ≤ a := by
      apply le_trans card_image_le
      simp
    have h2 : ((D.rows t).image (fun x => (Sum.inr (Sum.inr (j,x)) : Rows g a b R))).card ≤
        (D.rows t).card := card_image_le
    omega

private theorem edgeBag (g a b : ℕ) (x : Rows g a b R) (y : Cols g a b C)
    (he : extend g a b E x y) : ∃ t, x ∈ rows D t ∧ y ∈ cols D t := by
  classical
  obtain ⟨j,y⟩ := y
  rcases x with x | z | ⟨i,x⟩
  · obtain ⟨t,h,_⟩ := D.colTree y
    obtain ⟨p,hp⟩ := he
    exact ⟨sub j t, by simpa [rows, sub] using (show ∃ p, j.2 p = x from ⟨p,hp⟩),
      by simp [cols, h]⟩
  · obtain ⟨t,h,_⟩ := D.colTree y
    change j.1 = z at he
    exact ⟨sub j t, by simp [rows, he], by simp [cols, h]⟩
  · change i = j ∧ E x y at he
    obtain ⟨rfl, e⟩ := he
    obtain ⟨t,hx,hy⟩ := D.cover x y e
    exact ⟨sub i t, by simp [rows, hx], by simp [cols, hy]⟩

private theorem rowsConnected (g a b : ℕ) (x : Rows g a b R) :
    ∃ t, x ∈ rows D t ∧ ∀ i, x ∈ rows D i → i ≠ t →
      i ≠ root ∧ x ∈ rows D (parent D i) := by
  classical
  rcases x with x | z | ⟨j,x⟩
  · refine ⟨root, by simp [rows], ?_⟩
    rintro (u | z | ⟨j,t⟩) h ht
    · exact (ht rfl).elim
    · exact ⟨by simp [root], by simp [parent, root, rows]⟩
    · refine ⟨by simp [root], ?_⟩
      simp only [parent]
      split
      · simp [rows]
      · simpa [sub, rows] using h
  · refine ⟨branch z, by simp [rows], ?_⟩
    rintro (u | v | ⟨j,t⟩) h ht
    · simp [rows] at h
    · simp [rows] at h
      subst v
      exact (ht rfl).elim
    · simp [rows] at h
      refine ⟨by simp [root], ?_⟩
      simp only [parent]
      split <;> simp [rows, h]
  · obtain ⟨s,hs,reach⟩ := D.rowTree x
    refine ⟨sub j s, by simp [rows, hs], ?_⟩
    rintro (u | z | ⟨i,t⟩) h ht
    · simp [rows] at h
    · simp [rows] at h
    · simp [rows] at h
      obtain ⟨hx, rfl⟩ := h
      obtain ⟨hn,hp⟩ := reach t hx (by intro eq; apply ht; rw [eq])
      exact ⟨by simp [root], by simp [parent, hn, sub, rows, hp]⟩

private theorem colsConnected (g a b : ℕ) (y : Cols g a b C) :
    ∃ t, y ∈ cols D t ∧ ∀ i, y ∈ cols D i → i ≠ t →
      i ≠ root ∧ y ∈ cols D (parent D i) := by
  classical
  obtain ⟨j,y⟩ := y
  obtain ⟨s,hs,reach⟩ := D.colTree y
  refine ⟨sub j s, by simp [cols, hs], ?_⟩
  rintro (u | z | ⟨i,t⟩) h ht
  · simp [cols] at h
  · simp [cols] at h
  · simp [cols] at h
    obtain ⟨hy, rfl⟩ := h
    obtain ⟨hn,hp⟩ := reach t hy (by intro eq; apply ht; rw [eq])
    exact ⟨by simp [root], by simp [parent, hn, sub, cols, hp]⟩

noncomputable def extendBags (g a b : ℕ) (wide : 2*g ≤ k) :
    Decomp (extend g a b E) (k+(a+1)) where
  Node := Node g a b D.Node
  finite := by have := D.finite; let _ := Fintype.ofFinite D.Node; infer_instance
  root := root
  parent := parent D
  depth := depth D
  rootParent := rfl
  down := by
    rintro (u | z | ⟨j,t⟩) h
    · exact (h rfl).elim
    · exact Nat.zero_lt_one
    · simp only [parent]
      split
      · simp [depth]
      · exact Nat.add_lt_add_right (D.down t (by assumption)) 2
  rows := rows D
  cols := cols D
  bound := rowSize D g a b wide
  cover := edgeBag D g a b
  rowTree := rowsConnected D g a b
  colTree := colsConnected D g a b

end QueuePower
