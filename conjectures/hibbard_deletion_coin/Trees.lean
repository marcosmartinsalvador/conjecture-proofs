import conjectures.hibbard_deletion_coin.Statement
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Facts about search trees: the keys, the stamps, and the sum of the depths. -/

namespace BinaryTree

/-- A search tree: the keys increase from left to right. -/
def Sorted (t : BinaryTree ℕ) : Prop := t.keys.Pairwise (· < ·)

lemma sorted_node {l r : BinaryTree ℕ} {k : ℕ} : Sorted (node k l r) ↔
    Sorted l ∧ Sorted r ∧ (∀ a ∈ l.keys, a < k) ∧ (∀ b ∈ r.keys, k < b) := by
  simp only [Sorted, keys, List.pairwise_append, List.pairwise_cons, List.mem_cons]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h3, fun a ha => h4 a ha k (Or.inl rfl), h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ⟨h4, h2⟩, ?_⟩
    rintro a ha b (rfl | hb)
    · exact h3 a ha
    · exact (h3 a ha).trans (h4 b hb)

lemma mem_node {l r : BinaryTree ℕ} {k y : ℕ} :
    y ∈ (node k l r).keys ↔ y = k ∨ y ∈ l.keys ∨ y ∈ r.keys := by
  simp only [keys, List.mem_append, List.mem_cons]; tauto

lemma mem_keys_insert {x y : ℕ} {t : BinaryTree ℕ} :
    y ∈ (t.insert x).keys ↔ y = x ∨ y ∈ t.keys := by
  induction t with
  | nil => simp [insert, keys]
  | node k l r ihl ihr =>
    simp only [insert]
    split_ifs <;> simp only [keys, List.mem_append, List.mem_cons, ihl, ihr] <;> tauto

lemma sorted_insert {x : ℕ} {t : BinaryTree ℕ} (h : Sorted t) (hx : x ∉ t.keys) :
    Sorted (t.insert x) := by
  induction t with
  | nil => simp [insert, Sorted, keys]
  | node k l r ihl ihr =>
    rw [sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [keys, List.mem_append, List.mem_cons, not_or] at hx
    simp only [insert]
    split_ifs with hk
    · rw [sorted_node]
      refine ⟨ihl h1 hx.1, h2, ?_, h4⟩
      intro a ha
      rcases mem_keys_insert.1 ha with rfl | ha
      · exact hk
      · exact h3 a ha
    · rw [sorted_node]
      refine ⟨h1, ihr h2 hx.2.2, h3, ?_⟩
      intro a ha
      rcases mem_keys_insert.1 ha with rfl | ha
      · omega
      · exact h4 a ha

lemma keys_minKey : ∀ {l r : BinaryTree ℕ} {k : ℕ},
    (node k l r).keys = minKey (node k l r) :: (deleteMin (node k l r)).keys
  | nil, r, k => by simp [keys, minKey, deleteMin]
  | node b a c, r, k => by
    have h := keys_minKey (l := a) (r := c) (k := b)
    rw [keys, h]
    simp [keys, minKey, deleteMin]

lemma keys_maxKey : ∀ {l r : BinaryTree ℕ} {k : ℕ},
    (node k l r).keys = (deleteMax (node k l r)).keys ++ [maxKey (node k l r)]
  | l, nil, k => by simp [keys, maxKey, deleteMax]
  | l, node b a c, k => by
    have h := keys_maxKey (l := a) (r := c) (k := b)
    rw [keys, h]
    simp [keys, maxKey, deleteMax]

lemma keys_rightJoin (l r : BinaryTree ℕ) : (rightJoin l r).keys = l.keys ++ r.keys := by
  cases r with
  | nil => simp [rightJoin, keys]
  | node b a c => rw [rightJoin, keys, ← keys_minKey]

lemma keys_leftJoin (l r : BinaryTree ℕ) : (leftJoin l r).keys = l.keys ++ r.keys := by
  cases l with
  | nil => simp [leftJoin, keys]
  | node b a c => rw [leftJoin, keys, keys_maxKey (k := b)]; simp

lemma keys_delete {e : Bool} {x : ℕ} {t : BinaryTree ℕ} (h : Sorted t) :
    (t.delete (fullJoin e) x).keys = t.keys.erase x := by
  induction t with
  | nil => simp [delete, keys]
  | node k l r ihl ihr =>
    rw [sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hj : (fullJoin e l r).keys = l.keys ++ r.keys := by
      unfold fullJoin
      split_ifs
      · exact keys_rightJoin l r
      · exact keys_leftJoin l r
    simp only [delete]
    by_cases hk : x < k
    · have hr : x ∉ k :: r.keys := by
        simp only [List.mem_cons, not_or]
        exact ⟨hk.ne, fun hx => absurd (h4 x hx) (by omega)⟩
      rw [ite_eq_left hk]
      by_cases hx : x ∈ l.keys
      · rw [keys, ihl h1, keys, List.erase_append_left _ hx]
      · rw [keys, ihl h1, keys, List.erase_append_right _ hx, List.erase_of_not_mem hx,
          List.erase_of_not_mem hr]
    · rw [ite_eq_right hk]
      by_cases hk' : k < x
      · have hl : x ∉ l.keys := fun hx => absurd (h3 x hx) (by omega)
        rw [ite_eq_left hk', keys, ihr h2, keys, List.erase_append_right _ hl, List.erase_cons_tail]
        simpa using hk'.ne
      · obtain rfl : x = k := by omega
        have hl : x ∉ l.keys := fun hx => absurd (h3 x hx) (by omega)
        rw [ite_eq_right hk', hj, keys, List.erase_append_right _ hl, List.erase_cons_head]

lemma sorted_delete {e : Bool} {x : ℕ} {t : BinaryTree ℕ} (h : Sorted t) :
    Sorted (t.delete (fullJoin e) x) := by
  rw [Sorted, keys_delete h]
  exact h.sublist List.erase_sublist

lemma mem_keys_delete {e : Bool} {x y : ℕ} {t : BinaryTree ℕ} (h : Sorted t) :
    y ∈ (t.delete (fullJoin e) x).keys ↔ y ≠ x ∧ y ∈ t.keys := by
  rw [keys_delete h]
  exact List.Nodup.mem_erase_iff (h.imp fun h => h.ne)

/-! ### The stamps -/

/-- Every key is at least as old as the keys below it. -/
def Heap (β : ℕ → ℕ) : BinaryTree ℕ → Prop
  | nil => True
  | node k l r => (∀ y ∈ l.keys, β k ≤ β y) ∧ (∀ y ∈ r.keys, β k ≤ β y) ∧ Heap β l ∧ Heap β r

lemma Heap.congr {β β' : ℕ → ℕ} {t : BinaryTree ℕ} (h : Heap β t) (hb : ∀ y ∈ t.keys, β' y = β y) :
    Heap β' t := by
  induction t with
  | nil => trivial
  | node k l r ihl ihr =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [mem_node] at hb
    refine ⟨fun y hy => ?_, fun y hy => ?_, ihl h3 fun y hy => hb y (by tauto),
      ihr h4 fun y hy => hb y (by tauto)⟩
    · rw [hb k (by tauto), hb y (by tauto)]; exact h1 y hy
    · rw [hb k (by tauto), hb y (by tauto)]; exact h2 y hy

lemma Heap.insert {β : ℕ → ℕ} {t : BinaryTree ℕ} (h : Heap β t) {x : ℕ}
    (hx : ∀ y ∈ t.keys, β y ≤ β x) : Heap β (t.insert x) := by
  induction t with
  | nil => simp [BinaryTree.insert, Heap, keys]
  | node k l r ihl ihr =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [mem_node] at hx
    simp only [BinaryTree.insert]
    split_ifs
    · refine ⟨fun y hy => ?_, h2, ihl h3 fun y hy => hx y (by tauto), h4⟩
      rcases mem_keys_insert.1 hy with rfl | hy
      · exact hx k (by tauto)
      · exact h1 y hy
    · refine ⟨h1, fun y hy => ?_, h3, ihr h4 fun y hy => hx y (by tauto)⟩
      rcases mem_keys_insert.1 hy with rfl | hy
      · exact hx k (by tauto)
      · exact h2 y hy

lemma mem_deleteMin {l r : BinaryTree ℕ} {k y : ℕ} (h : y ∈ (deleteMin (node k l r)).keys) :
    y ∈ (node k l r).keys := by
  rw [keys_minKey]; exact List.mem_cons_of_mem _ h

lemma mem_deleteMax {l r : BinaryTree ℕ} {k y : ℕ} (h : y ∈ (deleteMax (node k l r)).keys) :
    y ∈ (node k l r).keys := by
  rw [keys_maxKey]; exact List.mem_append_left _ h

lemma Heap.deleteMin {β : ℕ → ℕ} : ∀ {t : BinaryTree ℕ}, Heap β t → Heap β t.deleteMin
  | nil, _ => trivial
  | node _ nil _, h => h.2.2.2
  | node _ (node _ _ _) _, h =>
    ⟨fun y hy => h.1 y (mem_deleteMin hy), h.2.1, Heap.deleteMin h.2.2.1, h.2.2.2⟩

lemma Heap.deleteMax {β : ℕ → ℕ} : ∀ {t : BinaryTree ℕ}, Heap β t → Heap β t.deleteMax
  | nil, _ => trivial
  | node _ _ nil, h => h.2.2.1
  | node _ _ (node _ _ _), h =>
    ⟨h.1, fun y hy => h.2.1 y (mem_deleteMax hy), h.2.2.1, Heap.deleteMax h.2.2.2⟩

/-- `y` is the next key after `x` on the side `e`. -/
def NB (e : Bool) (t : BinaryTree ℕ) (x y : ℕ) : Prop :=
  if e then x < y ∧ ∀ z ∈ t.keys, x < z → y ≤ z else y < x ∧ ∀ z ∈ t.keys, z < x → z ≤ y

/-- The next key takes over the stamp of the deleted key if it is younger. -/
lemma Heap.delete {β β' : ℕ → ℕ} {e : Bool} {x : ℕ} {t : BinaryTree ℕ} (hs : Sorted t)
    (h : Heap β t) (hx : x ∈ t.keys)
    (h1 : ∀ y ∈ t.keys, y ≠ x → NB e t x y → β' y = min (β y) (β x))
    (h2 : ∀ y ∈ t.keys, y ≠ x → ¬ NB e t x y → β' y = β y) : Heap β' (t.delete (fullJoin e) x) := by
  classical
  induction t with
  | nil => trivial
  | node k l r ihl ihr =>
    rw [sorted_node] at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    obtain ⟨g1, g2, g3, g4⟩ := h
    have hk0 : k ∈ (node k l r).keys := by rw [mem_node]; tauto
    have hl0 : ∀ y ∈ l.keys, y ∈ (node k l r).keys := fun y hy => by rw [mem_node]; tauto
    have hr0 : ∀ y ∈ r.keys, y ∈ (node k l r).keys := fun y hy => by rw [mem_node]; tauto
    have hlow : ∀ y ∈ (node k l r).keys, y ≠ x → min (β y) (β x) ≤ β' y ∧ β' y ≤ β y := by
      intro y hy hyx
      by_cases hb : NB e (node k l r) x y
      · rw [h1 y hy hyx hb]; exact ⟨le_rfl, min_le_left _ _⟩
      · rw [h2 y hy hyx hb]; exact ⟨min_le_left _ _, le_rfl⟩
    have hkx : ∀ y ∈ (node k l r).keys, β k ≤ β y := by
      intro y hy
      rw [mem_node] at hy
      rcases hy with rfl | hy | hy
      · exact le_rfl
      · exact g1 y hy
      · exact g2 y hy
    have hroot : k ≠ x → ∀ y ∈ (node k l r).keys, y ≠ x → β' k ≤ β' y := by
      intro hkx' y hy hyx
      exact (hlow k hk0 hkx').2.trans ((le_min (hkx y hy) (hkx x hx)).trans (hlow y hy hyx).1)
    simp only [BinaryTree.delete]
    by_cases hk : x < k
    · rw [ite_eq_left hk]
      have hxl : x ∈ l.keys := by
        rw [mem_node] at hx
        rcases hx with rfl | hx | hx
        · omega
        · exact hx
        · have := s4 x hx; omega
      have hnbl : ∀ y ∈ l.keys, NB e (node k l r) x y ↔ NB e l x y := by
        intro y hy
        have hy1 := s3 y hy
        unfold NB
        simp only [mem_node]
        cases e
        · simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun h => ⟨h.1, fun z hz => h.2 z (by tauto)⟩, fun h => ⟨h.1, fun z hz hzx => ?_⟩⟩
          rcases hz with rfl | hz | hz
          · omega
          · exact h.2 z hz hzx
          · have := s4 z hz; omega
        · simp only [ite_true]
          refine ⟨fun h => ⟨h.1, fun z hz => h.2 z (by tauto)⟩, fun h => ⟨h.1, fun z hz hzx => ?_⟩⟩
          rcases hz with rfl | hz | hz
          · omega
          · exact h.2 z hz hzx
          · have := s4 z hz; omega
      have hnbr : ∀ y ∈ r.keys, ¬ NB e (node k l r) x y := by
        intro y hy
        have hy1 := s4 y hy
        unfold NB
        cases e
        · simp only [Bool.false_eq_true, ite_false]; intro h; omega
        · simp only [ite_true]; intro h; have := h.2 k hk0 hk; omega
      refine ⟨fun y hy => ?_, fun y hy => ?_, ihl s1 g3 hxl ?_ ?_, g4.congr ?_⟩
      · rw [mem_keys_delete s1] at hy
        exact hroot hk.ne' y (hl0 y hy.2) hy.1
      · exact hroot hk.ne' y (hr0 y hy) (by have := s4 y hy; omega)
      · exact fun y hy hyx hb => h1 y (hl0 y hy) hyx ((hnbl y hy).2 hb)
      · exact fun y hy hyx hb => h2 y (hl0 y hy) hyx fun h => hb ((hnbl y hy).1 h)
      · exact fun y hy => h2 y (hr0 y hy) (by have := s4 y hy; omega) (hnbr y hy)
    · rw [ite_eq_right hk]
      by_cases hk' : k < x
      · rw [ite_eq_left hk']
        have hxr : x ∈ r.keys := by
          rw [mem_node] at hx
          rcases hx with rfl | hx | hx
          · omega
          · have := s3 x hx; omega
          · exact hx
        have hnbr : ∀ y ∈ r.keys, NB e (node k l r) x y ↔ NB e r x y := by
          intro y hy
          have hy1 := s4 y hy
          unfold NB
          simp only [mem_node]
          cases e
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun h => ⟨h.1, fun z hz => h.2 z (by tauto)⟩,
              fun h => ⟨h.1, fun z hz hzx => ?_⟩⟩
            rcases hz with rfl | hz | hz
            · omega
            · have := s3 z hz; omega
            · exact h.2 z hz hzx
          · simp only [ite_true]
            refine ⟨fun h => ⟨h.1, fun z hz => h.2 z (by tauto)⟩,
              fun h => ⟨h.1, fun z hz hzx => ?_⟩⟩
            rcases hz with rfl | hz | hz
            · omega
            · have := s3 z hz; omega
            · exact h.2 z hz hzx
        have hnbl : ∀ y ∈ l.keys, ¬ NB e (node k l r) x y := by
          intro y hy
          have hy1 := s3 y hy
          unfold NB
          cases e
          · simp only [Bool.false_eq_true, ite_false]; intro h; have := h.2 k hk0 hk'; omega
          · simp only [ite_true]; intro h; omega
        refine ⟨fun y hy => ?_, fun y hy => ?_, g3.congr ?_, ihr s2 g4 hxr ?_ ?_⟩
        · exact hroot hk'.ne y (hl0 y hy) (by have := s3 y hy; omega)
        · rw [mem_keys_delete s2] at hy
          exact hroot hk'.ne y (hr0 y hy.2) hy.1
        · exact fun y hy => h2 y (hl0 y hy) (by have := s3 y hy; omega) (hnbl y hy)
        · exact fun y hy hyx hb => h1 y (hr0 y hy) hyx ((hnbr y hy).2 hb)
        · exact fun y hy hyx hb => h2 y (hr0 y hy) hyx fun h => hb ((hnbr y hy).1 h)
      · rw [ite_eq_right hk']
        obtain rfl : x = k := by omega
        have a1 : ∀ y ∈ l.keys, y ≠ x := fun y hy => (s3 y hy).ne
        have a2 : ∀ y ∈ r.keys, y ≠ x := fun y hy => (s4 y hy).ne'
        cases e
        · simp only [fullJoin, Bool.false_eq_true, ite_false]
          have hr1 : ∀ y ∈ r.keys, β' y = β y := fun y hy => h2 y (hr0 y hy) (a2 y hy) (by
            unfold NB; simp only [Bool.false_eq_true, ite_false]
            have := s4 y hy; intro h; omega)
          cases l with
          | nil => exact g4.congr hr1
          | node a b c =>
            have hm := keys_maxKey (l := b) (r := c) (k := a)
            have hm1 : maxKey (node a b c) ∈ (node a b c).keys := by rw [hm]; simp
            have hm2 : ∀ y ∈ (BinaryTree.deleteMax (node a b c)).keys, y < maxKey (node a b c) := by
              intro y hy
              rw [Sorted, hm, List.pairwise_append] at s1
              exact s1.2.2 y hy _ (by simp)
            have hm3 : NB false (node x (node a b c) r) x (maxKey (node a b c)) := by
              unfold NB; simp only [Bool.false_eq_true, ite_false]
              refine ⟨s3 _ hm1, fun z hz hzx => ?_⟩
              rw [mem_node] at hz
              rcases hz with rfl | hz | hz
              · omega
              · rw [hm, List.mem_append, List.mem_singleton] at hz
                rcases hz with hz | rfl
                · exact (hm2 z hz).le
                · exact le_rfl
              · have := s4 z hz; omega
            have hroot' : ∀ y ∈ (node x (node a b c) r).keys, y ≠ x →
                β' (maxKey (node a b c)) ≤ β' y := by
              intro y hy hyx
              rw [h1 _ (hl0 _ hm1) (a1 _ hm1) hm3]
              exact (min_le_right _ _).trans ((le_min (hkx y hy) le_rfl).trans (hlow y hy hyx).1)
            refine ⟨fun y hy => ?_, fun y hy => hroot' y (hr0 y hy) (a2 y hy),
              g3.deleteMax.congr fun y hy => ?_, g4.congr hr1⟩
            · have := mem_deleteMax hy
              exact hroot' y (hl0 y this) (a1 y this)
            · have h3 := mem_deleteMax hy
              refine h2 y (hl0 y h3) (a1 y h3) fun hb => ?_
              unfold NB at hb; simp only [Bool.false_eq_true, ite_false] at hb
              have := hb.2 _ (hl0 _ hm1) (s3 _ hm1)
              have := hm2 y hy
              omega
        · simp only [fullJoin, ite_true]
          have hl1 : ∀ y ∈ l.keys, β' y = β y := fun y hy => h2 y (hl0 y hy) (a1 y hy) (by
            unfold NB; simp only [ite_true]
            have := s3 y hy; intro h; omega)
          cases r with
          | nil => exact g3.congr hl1
          | node a b c =>
            have hm := keys_minKey (l := b) (r := c) (k := a)
            have hm1 : minKey (node a b c) ∈ (node a b c).keys := by rw [hm]; simp
            have hm2 : ∀ y ∈ (BinaryTree.deleteMin (node a b c)).keys, minKey (node a b c) < y := by
              intro y hy
              rw [Sorted, hm, List.pairwise_cons] at s2
              exact s2.1 y hy
            have hm3 : NB true (node x l (node a b c)) x (minKey (node a b c)) := by
              unfold NB; simp only [ite_true]
              refine ⟨s4 _ hm1, fun z hz hzx => ?_⟩
              rw [mem_node] at hz
              rcases hz with rfl | hz | hz
              · omega
              · have := s3 z hz; omega
              · rw [hm, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact le_rfl
                · exact (hm2 z hz).le
            have hroot' : ∀ y ∈ (node x l (node a b c)).keys, y ≠ x →
                β' (minKey (node a b c)) ≤ β' y := by
              intro y hy hyx
              rw [h1 _ (hr0 _ hm1) (a2 _ hm1) hm3]
              exact (min_le_right _ _).trans ((le_min (hkx y hy) le_rfl).trans (hlow y hy hyx).1)
            refine ⟨fun y hy => hroot' y (hl0 y hy) (a1 y hy), fun y hy => ?_, g3.congr hl1,
              g4.deleteMin.congr fun y hy => ?_⟩
            · have := mem_deleteMin hy
              exact hroot' y (hr0 y this) (a2 y this)
            · have h3 := mem_deleteMin hy
              refine h2 y (hr0 y h3) (a2 y h3) fun hb => ?_
              unfold NB at hb; simp only [ite_true] at hb
              have := hb.2 _ (hr0 _ hm1) (s4 _ hm1)
              have := hm2 y hy
              omega

/-- The textbook rule is the full rule, perhaps with another coin. Either there are two subtrees, or
the key whose stamp could change is older. -/
lemma textbook_full {β : ℕ → ℕ} (e : Bool) {x : ℕ} {t : BinaryTree ℕ} (hs : Sorted t)
    (h : Heap β t) (hβ : ∀ y ∈ t.keys, ∀ z ∈ t.keys, β y = β z → y = z) (hx : x ∈ t.keys) :
    ∃ d, t.delete (textbookJoin e) x = t.delete (fullJoin d) x ∧
      ((d = e ∧ ∃ y ∈ t.keys, NB (!e) t x y ∧ β x < β y) ∨
        ∀ y ∈ t.keys, NB d t x y → β y ≤ β x) := by
  induction t with
  | nil => simp [keys] at hx
  | node k l r ihl ihr =>
    rw [sorted_node] at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    obtain ⟨g1, g2, g3, g4⟩ := h
    have hk0 : k ∈ (node k l r).keys := by rw [mem_node]; tauto
    have hl0 : ∀ y ∈ l.keys, y ∈ (node k l r).keys := fun y hy => by rw [mem_node]; tauto
    have hr0 : ∀ y ∈ r.keys, y ∈ (node k l r).keys := fun y hy => by rw [mem_node]; tauto
    by_cases hk : x < k
    · have hxl : x ∈ l.keys := by
        rw [mem_node] at hx
        rcases hx with rfl | hx | hx
        · omega
        · exact hx
        · have := s4 x hx; omega
      obtain ⟨d, h1, h2⟩ := ihl s1 g3 (fun y hy z hz => hβ y (hl0 y hy) z (hl0 z hz)) hxl
      refine ⟨d, by simp only [BinaryTree.delete, hk, ite_true, h1], ?_⟩
      rcases h2 with ⟨rfl, y, hy, h2, h3⟩ | h2
      · refine Or.inl ⟨rfl, y, hl0 y hy, ?_, h3⟩
        have hy1 := s3 y hy
        unfold NB at h2 ⊢
        cases d
        · simp only [Bool.not_false, ite_true] at h2 ⊢
          refine ⟨h2.1, fun z hz hxz => ?_⟩
          rw [mem_node] at hz
          rcases hz with rfl | hz | hz
          · omega
          · exact h2.2 z hz hxz
          · have := s4 z hz; omega
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h2 ⊢
          refine ⟨h2.1, fun z hz hxz => ?_⟩
          rw [mem_node] at hz
          rcases hz with rfl | hz | hz
          · omega
          · exact h2.2 z hz hxz
          · have := s4 z hz; omega
      · right
        intro y hy hb
        rw [mem_node] at hy
        rcases hy with rfl | hy | hy
        · exact g1 x hxl
        · refine h2 y hy ?_
          unfold NB at hb ⊢
          cases d
          · simp only [Bool.false_eq_true, ite_false] at hb ⊢
            exact ⟨hb.1, fun z hz => hb.2 z (hl0 z hz)⟩
          · simp only [ite_true] at hb ⊢
            exact ⟨hb.1, fun z hz => hb.2 z (hl0 z hz)⟩
        · have hy1 := s4 y hy
          exfalso
          unfold NB at hb
          cases d
          · simp only [Bool.false_eq_true, ite_false] at hb; omega
          · simp only [ite_true] at hb; have := hb.2 k hk0 hk; omega
    by_cases hk' : k < x
    · have hxr : x ∈ r.keys := by
        rw [mem_node] at hx
        rcases hx with rfl | hx | hx
        · omega
        · have := s3 x hx; omega
        · exact hx
      obtain ⟨d, h1, h2⟩ := ihr s2 g4 (fun y hy z hz => hβ y (hr0 y hy) z (hr0 z hz)) hxr
      refine ⟨d, by simp only [BinaryTree.delete, hk, hk', ite_true, ite_false, h1], ?_⟩
      rcases h2 with ⟨rfl, y, hy, h2, h3⟩ | h2
      · refine Or.inl ⟨rfl, y, hr0 y hy, ?_, h3⟩
        have hy1 := s4 y hy
        unfold NB at h2 ⊢
        cases d
        · simp only [Bool.not_false, ite_true] at h2 ⊢
          refine ⟨h2.1, fun z hz hxz => ?_⟩
          rw [mem_node] at hz
          rcases hz with rfl | hz | hz
          · omega
          · have := s3 z hz; omega
          · exact h2.2 z hz hxz
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h2 ⊢
          refine ⟨h2.1, fun z hz hxz => ?_⟩
          rw [mem_node] at hz
          rcases hz with rfl | hz | hz
          · omega
          · have := s3 z hz; omega
          · exact h2.2 z hz hxz
      · right
        intro y hy hb
        rw [mem_node] at hy
        rcases hy with rfl | hy | hy
        · exact g2 x hxr
        · have hy1 := s3 y hy
          exfalso
          unfold NB at hb
          cases d
          · simp only [Bool.false_eq_true, ite_false] at hb; have := hb.2 k hk0 hk'; omega
          · simp only [ite_true] at hb; omega
        · refine h2 y hy ?_
          unfold NB at hb ⊢
          cases d
          · simp only [Bool.false_eq_true, ite_false] at hb ⊢
            exact ⟨hb.1, fun z hz => hb.2 z (hr0 z hz)⟩
          · simp only [ite_true] at hb ⊢
            exact ⟨hb.1, fun z hz => hb.2 z (hr0 z hz)⟩
    obtain rfl : x = k := by omega
    cases l with
    | nil =>
      refine ⟨false, by simp [BinaryTree.delete, textbookJoin, fullJoin, leftJoin], Or.inr ?_⟩
      intro y hy hb
      unfold NB at hb
      simp only [Bool.false_eq_true, ite_false] at hb
      rw [mem_node] at hy
      rcases hy with rfl | hy | hy
      · omega
      · simp [keys] at hy
      · have := s4 y hy; omega
    | node a b c =>
      cases r with
      | nil =>
        refine ⟨true, by simp [BinaryTree.delete, textbookJoin, fullJoin, rightJoin], Or.inr ?_⟩
        intro y hy hb
        unfold NB at hb
        simp only [ite_true] at hb
        rw [mem_node] at hy
        rcases hy with rfl | hy | hy
        · omega
        · have := s3 y hy; omega
        · simp [keys] at hy
      | node a' b' c' =>
        refine ⟨e, by simp [BinaryTree.delete, textbookJoin], Or.inl ⟨rfl, ?_⟩⟩
        cases e
        · have hm := keys_minKey (l := b') (r := c') (k := a')
          have hm1 : minKey (node a' b' c') ∈ (node a' b' c').keys := by rw [hm]; simp
          refine ⟨_, hr0 _ hm1, ?_, lt_of_le_of_ne (g2 _ hm1) fun h => ?_⟩
          · unfold NB; simp only [Bool.not_false, ite_true]
            refine ⟨s4 _ hm1, fun z hz hzx => ?_⟩
            rw [mem_node] at hz
            rcases hz with rfl | hz | hz
            · omega
            · have := s3 z hz; omega
            · rw [hm, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact le_rfl
              · rw [Sorted, hm, List.pairwise_cons] at s2
                exact (s2.1 z hz).le
          · have := hβ _ hk0 _ (hr0 _ hm1) h
            have := s4 _ hm1; omega
        · have hm := keys_maxKey (l := b) (r := c) (k := a)
          have hm1 : maxKey (node a b c) ∈ (node a b c).keys := by rw [hm]; simp
          refine ⟨_, hl0 _ hm1, ?_, lt_of_le_of_ne (g1 _ hm1) fun h => ?_⟩
          · unfold NB; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            refine ⟨s3 _ hm1, fun z hz hzx => ?_⟩
            rw [mem_node] at hz
            rcases hz with rfl | hz | hz
            · omega
            · rw [hm, List.mem_append, List.mem_singleton] at hz
              rcases hz with hz | rfl
              · rw [Sorted, hm, List.pairwise_append] at s1
                exact (s1.2.2 z hz _ (by simp)).le
              · exact le_rfl
            · have := s4 z hz; omega
          · have := hβ _ hk0 _ (hl0 _ hm1) h
            have := s3 _ hm1; omega

/-! ### The sum of the depths -/

lemma depthSum_add (d : ℕ) (t : BinaryTree ℕ) :
    t.depthSum d = d * t.keys.length + t.depthSum 0 := by
  induction t generalizing d with
  | nil => simp [depthSum, keys]
  | node k l r ihl ihr =>
    simp only [depthSum, keys, List.length_append, List.length_cons]
    rw [ihl (d + 1), ihr (d + 1), ihl (0 + 1), ihr (0 + 1)]
    ring

lemma depthSum_node (k : ℕ) (l r : BinaryTree ℕ) :
    (node k l r).depthSum 0 = l.keys.length + r.keys.length + l.depthSum 0 + r.depthSum 0 := by
  rw [depthSum, depthSum_add (0 + 1) l, depthSum_add (0 + 1) r]; ring

/-- The pairs of a key and a key above it. -/
def above : BinaryTree ℕ → Finset (ℕ × ℕ)
  | nil => ∅
  | node k l r => (l.keys ++ r.keys).toFinset ×ˢ {k} ∪ (above l ∪ above r)

lemma mem_above {t : BinaryTree ℕ} {q : ℕ × ℕ} (h : q ∈ above t) : q.1 ∈ t.keys ∧ q.2 ∈ t.keys := by
  induction t with
  | nil => simp [above] at h
  | node k l r ihl ihr =>
    simp only [above, Finset.mem_union, Finset.mem_product, List.mem_toFinset, List.mem_append,
      Finset.mem_singleton] at h
    simp only [mem_node]
    rcases h with h | h | h
    · tauto
    · have := ihl h; tauto
    · have := ihr h; tauto

lemma card_above {t : BinaryTree ℕ} (h : Sorted t) : (above t).card = t.depthSum 0 := by
  induction t with
  | nil => rfl
  | node k l r ihl ihr =>
    have h0 := h
    rw [sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hnd : (l.keys ++ r.keys).Nodup := by
      have : (node k l r).keys.Nodup := List.Pairwise.imp (fun h => h.ne) h0
      rw [keys] at this
      exact this.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    rw [above, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, ihl h1, ihr h2,
      Finset.card_product, List.toFinset_card_of_nodup hnd, List.length_append, depthSum_node,
      Finset.card_singleton]
    · ring
    · rw [Finset.disjoint_left]
      intro q hq hq'
      have a1 := h3 _ (mem_above hq).1
      have a2 := h4 _ (mem_above hq').1
      omega
    · rw [Finset.disjoint_left]
      intro q hq hq'
      rw [Finset.mem_product, Finset.mem_singleton] at hq
      rcases Finset.mem_union.1 hq' with h5 | h5
      · have := h3 _ (mem_above h5).2; omega
      · have := h4 _ (mem_above h5).2; omega

/-- A key above another one is the oldest key from one to the other. -/
lemma Heap.above {β : ℕ → ℕ} {t : BinaryTree ℕ} (hs : Sorted t) (h : Heap β t) {q : ℕ × ℕ}
    (hq : q ∈ above t) : ∀ y ∈ t.keys, min q.1 q.2 ≤ y → y ≤ max q.1 q.2 → β q.2 ≤ β y := by
  induction t with
  | nil => simp [BinaryTree.above] at hq
  | node k l r ihl ihr =>
    rw [sorted_node] at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    obtain ⟨g1, g2, g3, g4⟩ := h
    simp only [BinaryTree.above, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hq
    intro y hy h1 h2
    rw [mem_node] at hy
    rcases hq with hq | hq | hq
    · rw [hq.2]
      rcases hy with rfl | hy | hy
      · exact le_rfl
      · exact g1 y hy
      · exact g2 y hy
    · obtain ⟨a1, a2⟩ := mem_above hq
      have a3 := s3 _ a1
      have a4 := s3 _ a2
      rcases hy with rfl | hy | hy
      · omega
      · exact ihl s1 g3 hq y hy h1 h2
      · have := s4 y hy; omega
    · obtain ⟨a1, a2⟩ := mem_above hq
      have a3 := s4 _ a1
      have a4 := s4 _ a2
      rcases hy with rfl | hy | hy
      · omega
      · have := s3 y hy; omega
      · exact ihr s2 g4 hq y hy h1 h2

end BinaryTree
