import conjectures.hibbard_deletion.Statement
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Facts about search trees: keys, the left spine, and the sum of the depths. -/

namespace BinaryTree

/-- The keys on the left spine: the root, its left child, and so on. -/
def spine : BinaryTree ℕ → List ℕ
  | nil => []
  | node k l _ => k :: spine l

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

lemma keys_hibbardJoin (l r : BinaryTree ℕ) : (hibbardJoin l r).keys = l.keys ++ r.keys := by
  cases r with
  | nil => simp [hibbardJoin, keys]
  | node b a c => rw [hibbardJoin, keys, ← keys_minKey]

lemma keys_textbookJoin (l r : BinaryTree ℕ) : (textbookJoin l r).keys = l.keys ++ r.keys := by
  cases l with
  | nil => simp [textbookJoin, keys]
  | node b a c => rw [textbookJoin, keys_hibbardJoin]

/-- A rule for the root that keeps the order of the keys. -/
def Keeps (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) : Prop :=
  ∀ l r, (join l r).keys = l.keys ++ r.keys

lemma keys_delete {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : Keeps join) {x : ℕ}
    {t : BinaryTree ℕ} (h : Sorted t) : (t.delete join x).keys = t.keys.erase x := by
  induction t with
  | nil => simp [delete, keys]
  | node k l r ihl ihr =>
    rw [sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [delete]
    split_ifs with hk hk'
    · have hr : x ∉ k :: r.keys := by
        simp only [List.mem_cons, not_or]
        exact ⟨hk.ne, fun hx => absurd (h4 x hx) (by omega)⟩
      by_cases hx : x ∈ l.keys
      · rw [keys, ihl h1, keys, List.erase_append_left _ hx]
      · rw [keys, ihl h1, keys, List.erase_append_right _ hx, List.erase_of_not_mem hx,
          List.erase_of_not_mem hr]
    · have hl : x ∉ l.keys := fun hx => absurd (h3 x hx) (by omega)
      rw [keys, ihr h2, keys, List.erase_append_right _ hl, List.erase_cons_tail]
      simpa using hk'.ne
    · obtain rfl : x = k := by omega
      have hl : x ∉ l.keys := fun hx => absurd (h3 x hx) (by omega)
      rw [hj, keys, List.erase_append_right _ hl, List.erase_cons_head]

lemma sorted_delete {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : Keeps join) {x : ℕ}
    {t : BinaryTree ℕ} (h : Sorted t) : Sorted (t.delete join x) := by
  rw [Sorted, keys_delete hj h]
  exact h.sublist List.erase_sublist

lemma mem_keys_delete {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : Keeps join) {x y : ℕ}
    {t : BinaryTree ℕ} (h : Sorted t) : y ∈ (t.delete join x).keys ↔ y ≠ x ∧ y ∈ t.keys := by
  rw [keys_delete hj h]
  exact List.Nodup.mem_erase_iff (h.imp fun h => h.ne)

/-! ### The left spine -/

lemma spine_subset {t : BinaryTree ℕ} {s : ℕ} (h : s ∈ t.spine) : s ∈ t.keys := by
  induction t with
  | nil => simp [spine] at h
  | node k l r ihl _ =>
    simp only [spine, List.mem_cons] at h
    simp only [keys, List.mem_append, List.mem_cons]
    tauto

lemma mem_spine_insert {x s : ℕ} {t : BinaryTree ℕ} (h : Sorted t) (hx : x ∉ t.keys) :
    s ∈ (t.insert x).spine ↔ s ∈ t.spine ∨ (s = x ∧ ∀ y ∈ t.keys, x < y) := by
  induction t with
  | nil => simp [insert, spine, keys]
  | node k l r ihl _ =>
    rw [sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [keys, List.mem_append, List.mem_cons, not_or] at hx
    simp only [insert]
    split_ifs with hk
    · simp only [spine, List.mem_cons, ihl h1 hx.1, keys, List.mem_append]
      have : (∀ y ∈ l.keys, x < y) ↔ (∀ y, y ∈ l.keys ∨ y = k ∨ y ∈ r.keys → x < y) := by
        constructor
        · rintro h y (hy | rfl | hy)
          · exact h y hy
          · exact hk
          · exact hk.trans (h4 y hy)
        · exact fun h y hy => h y (Or.inl hy)
      rw [this]
      tauto
    · simp only [spine, List.mem_cons, keys, List.mem_append]
      constructor
      · exact Or.inl
      · rintro (h | ⟨rfl, h⟩)
        · exact h
        · exact absurd (h k (Or.inr (Or.inl rfl))) hk

/-- `s` is the next key after `x` in the list `L`. -/
def IsNext (L : List ℕ) (x s : ℕ) : Prop := s ∈ L ∧ x < s ∧ ∀ y ∈ L, x < y → s ≤ y

lemma isNext_minKey {l : BinaryTree ℕ} {k c : ℕ} {b d : BinaryTree ℕ}
    (h : Sorted (node k l (node c b d))) {s : ℕ} :
    IsNext (node k l (node c b d)).keys k s ↔ s = minKey (node c b d) := by
  rw [sorted_node] at h
  obtain ⟨_, h2, h3, h4⟩ := h
  have hm := keys_minKey (l := b) (r := d) (k := c)
  have hm1 : minKey (node c b d) ∈ (node c b d).keys := by rw [hm]; simp
  have hm2 : ∀ y ∈ (node c b d).keys, minKey (node c b d) ≤ y := by
    intro y hy
    rw [Sorted, hm, List.pairwise_cons] at h2
    rw [hm, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · exact (h2.1 y hy).le
  constructor
  · rintro ⟨h5, h6, h7⟩
    rw [keys, List.mem_append, List.mem_cons] at h5
    have h8 : s ∈ (node c b d).keys := by
      rcases h5 with h5 | rfl | h5
      · exact absurd (h3 s h5) (by omega)
      · omega
      · exact h5
    have h9 := h7 (minKey (node c b d)) (by rw [keys]; simp [hm1]) (h4 _ hm1)
    exact le_antisymm h9 (hm2 s h8)
  · rintro rfl
    refine ⟨by rw [keys]; simp [hm1], h4 _ hm1, ?_⟩
    intro y hy hy'
    rw [keys, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact absurd (h3 y hy) (by omega)
    · omega
    · exact hm2 y hy

lemma minKey_mem_spine : ∀ {l r : BinaryTree ℕ} {k : ℕ},
    minKey (node k l r) ∈ (node k l r).spine
  | nil, r, k => by simp [minKey, spine]
  | node b a c, r, k => by
    have h := minKey_mem_spine (l := a) (r := c) (k := b)
    rw [spine, List.mem_cons]
    exact Or.inr h

lemma mem_spine_delete {x s : ℕ} {t : BinaryTree ℕ} (h : Sorted t) :
    s ∈ (t.delete hibbardJoin x).spine ↔
      (s ∈ t.spine ∧ s ≠ x) ∨ (x ∈ t.spine ∧ IsNext t.keys x s) := by
  induction t with
  | nil => simp [delete, spine]
  | node k l r ihl _ =>
    have h0 := h
    rw [sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [delete]
    split_ifs with hk hk'
    · rw [spine, spine, List.mem_cons, List.mem_cons, List.mem_cons, ihl h1]
      have e1 : IsNext l.keys x s → IsNext (node k l r).keys x s := by
        rintro ⟨a1, a2, a3⟩
        refine ⟨by simp [keys, a1], a2, ?_⟩
        intro y hy hxy
        rw [keys, List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact a3 y hy hxy
        · exact (h3 s a1).le
        · exact ((h3 s a1).trans (h4 y hy)).le
      have e2 : IsNext (node k l r).keys x s → s = k ∨ IsNext l.keys x s := by
        rintro ⟨a1, a2, a3⟩
        have a4 := a3 k (by simp [keys]) hk
        rw [keys, List.mem_append, List.mem_cons] at a1
        rcases a1 with a1 | rfl | a1
        · exact Or.inr ⟨a1, a2, fun y hy => a3 y (by simp [keys, hy])⟩
        · exact Or.inl rfl
        · exact absurd (h4 s a1) (by omega)
      have e3 : s = k → s ≠ x := by omega
      have e4 : x ≠ k := by omega
      constructor
      · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact Or.inl ⟨Or.inl h, e3 h⟩
        · exact Or.inl ⟨Or.inr h, h'⟩
        · exact Or.inr ⟨Or.inr h, e1 h'⟩
      · rintro (⟨h | h, h'⟩ | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · rcases e2 h' with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨h.resolve_left e4, h2⟩)
    · have hx : x ∉ (node k l r).spine := by
        rw [spine, List.mem_cons]
        rintro (rfl | hx)
        · omega
        · exact absurd (h3 x (spine_subset hx)) (by omega)
      have : s ∈ (node k l r).spine → s ≠ x := by
        rintro hs rfl; exact hx hs
      have e : (node k l (delete hibbardJoin x r)).spine = (node k l r).spine := rfl
      rw [e]
      exact ⟨fun h => Or.inl ⟨h, this h⟩, fun h => h.elim (fun h => h.1) fun h => absurd h.1 hx⟩
    · obtain rfl : x = k := by omega
      have e : ∀ s ∈ l.spine, s ≠ x := fun s hs => (h3 s (spine_subset hs)).ne
      cases r with
      | nil =>
        have : ¬ IsNext (node x l nil).keys x s := by
          rintro ⟨a1, a2, _⟩
          simp only [keys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at a1
          rcases a1 with a1 | rfl
          · exact absurd (h3 s a1) (by omega)
          · omega
        simp only [hibbardJoin, spine, List.mem_cons]
        constructor
        · exact fun h => Or.inl ⟨Or.inr h, e s h⟩
        · rintro (⟨h, h'⟩ | ⟨_, h⟩)
          · exact h.resolve_left h'
          · exact absurd h this
      | node c b d =>
        rw [isNext_minKey h0]
        simp only [hibbardJoin, spine, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inr ⟨Or.inl trivial, h⟩
          · exact Or.inl ⟨Or.inr h, e s h⟩
        · rintro (⟨h, h'⟩ | ⟨_, h⟩)
          · exact Or.inr (h.resolve_left h')
          · exact Or.inl h

lemma mem_spine_delete_textbook {x s : ℕ} {t : BinaryTree ℕ} (h : Sorted t)
    (hs : (s ∈ t.spine ∧ s ≠ x) ∨ (x ∈ t.spine ∧ IsNext t.keys x s)) :
    s ∈ (t.delete textbookJoin x).spine := by
  induction t with
  | nil => simp [spine] at hs
  | node k l r ihl _ =>
    by_cases hx : x = k ∧ l = nil
    · obtain ⟨rfl, rfl⟩ := hx
      cases r with
      | nil =>
        rcases hs with ⟨a, b⟩ | ⟨_, a, b, _⟩
        · simp [spine] at a; exact absurd a b
        · simp [keys] at a; omega
      | node c b d =>
        have e : (node x nil (node c b d)).delete textbookJoin x = node c b d := by
          simp [delete, textbookJoin]
        rw [e]
        rcases hs with ⟨a, b⟩ | ⟨_, a⟩
        · simp [spine] at a; exact absurd a b
        · rw [isNext_minKey h] at a
          rw [a]
          exact minKey_mem_spine
    · by_cases hk : x < k
      · have h0 := h
        rw [sorted_node] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        simp only [delete, hk, ite_true]
        rw [spine, List.mem_cons]
        by_cases hsk : s = k
        · exact Or.inl hsk
        · right
          apply ihl h1
          rcases hs with ⟨a, b⟩ | ⟨a, a1, a2, a3⟩
          · rw [spine, List.mem_cons] at a
            exact Or.inl ⟨a.resolve_left hsk, b⟩
          · rw [spine, List.mem_cons] at a
            refine Or.inr ⟨a.resolve_left hk.ne, ?_⟩
            have a4 := a3 k (by simp [keys]) hk
            rw [keys, List.mem_append, List.mem_cons] at a1
            rcases a1 with a1 | rfl | a1
            · exact ⟨a1, a2, fun y hy => a3 y (by simp [keys, hy])⟩
            · exact absurd rfl hsk
            · exact absurd (h4 s a1) (by omega)
      · rw [← mem_spine_delete h] at hs
        by_cases hk' : k < x
        · simp only [delete, hk, hk', ite_true, ite_false, spine] at hs ⊢
          exact hs
        · obtain rfl : x = k := by omega
          have : l ≠ nil := fun hl => hx ⟨rfl, hl⟩
          cases l with
          | nil => exact absurd rfl this
          | node b a c => simpa [delete, textbookJoin] using hs

/-! ### The sum of the depths -/

lemma depthSum_add (d : ℕ) (t : BinaryTree ℕ) :
    t.depthSum d = d * t.keys.length + t.depthSum 0 := by
  induction t generalizing d with
  | nil => simp [depthSum, keys]
  | node k l r ihl ihr =>
    simp only [depthSum, keys, List.length_append, List.length_cons]
    rw [ihl (d + 1), ihr (d + 1), ihl (0 + 1), ihr (0 + 1)]
    ring

lemma depthSum_node (l r : BinaryTree ℕ) (k : ℕ) : (node k l r).depthSum 0 =
    l.keys.length + r.keys.length + l.depthSum 0 + r.depthSum 0 := by
  simp only [depthSum]
  rw [depthSum_add (0 + 1) l, depthSum_add (0 + 1) r]
  ring

lemma depthSum_le_sq (t : BinaryTree ℕ) : t.depthSum 0 ≤ t.keys.length ^ 2 := by
  induction t with
  | nil => simp [depthSum]
  | node k l r ihl ihr =>
    rw [depthSum_node]
    simp only [keys, List.length_append, List.length_cons]
    nlinarith [Nat.zero_le (l.keys.length * r.keys.length)]

lemma le_depthSum (t : BinaryTree ℕ) : t.keys.length ≤ t.depthSum 0 + 1 := by
  induction t with
  | nil => simp [keys]
  | node k l r ihl ihr =>
    rw [depthSum_node]
    simp only [keys, List.length_append, List.length_cons]
    omega

/-- Many keys below many spine keys make the sum of the depths large. -/
lemma mul_le_depthSum (h : ℕ) {t : BinaryTree ℕ} (ht : Sorted t) :
    t.keys.countP (· < h) * t.spine.countP (h ≤ ·) ≤ t.depthSum 0 := by
  induction t with
  | nil => simp [keys]
  | node k l r ihl _ =>
    rw [sorted_node] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    by_cases hk : h ≤ k
    · have e : r.keys.countP (· < h) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        have := h4 a ha
        simp; omega
      have e2 := ihl h1
      have e3 : l.keys.countP (· < h) ≤ l.keys.length := List.countP_le_length
      rw [depthSum_node]
      simp only [keys, spine, List.countP_append, List.countP_cons, e, decide_eq_true_eq, hk,
        ite_true, not_lt.2 hk, ite_false, Nat.add_zero, mul_add, mul_one]
      omega
    · have e : l.spine.countP (h ≤ ·) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        have := h3 a (spine_subset ha)
        simp; omega
      simp [spine, e, hk]

/-- The sum of the squared sizes of the right subtrees of the spine. -/
def blocks : BinaryTree ℕ → ℕ
  | nil => 0
  | node _ l r => blocks l + r.keys.length ^ 2

lemma depthSum_le (t : BinaryTree ℕ) :
    t.depthSum 0 ≤ t.keys.length * t.spine.length + t.blocks := by
  induction t with
  | nil => simp [depthSum]
  | node k l r ihl _ =>
    have := depthSum_le_sq r
    rw [depthSum_node]
    simp only [keys, spine, blocks, List.length_append, List.length_cons]
    nlinarith [Nat.zero_le (r.keys.length * l.spine.length)]

/-- The pairs of keys with no spine key strictly between them. -/
def closePairs (t : BinaryTree ℕ) : Finset (ℕ × ℕ) :=
  (t.keys.toFinset ×ˢ t.keys.toFinset).filter
    fun p => ∀ s ∈ t.spine, ¬ (min p.1 p.2 < s ∧ s < max p.1 p.2)

lemma mem_closePairs {t : BinaryTree ℕ} {a b : ℕ} : (a, b) ∈ t.closePairs ↔
    (a ∈ t.keys ∧ b ∈ t.keys) ∧ ∀ s ∈ t.spine, ¬ (min a b < s ∧ s < max a b) := by
  simp [closePairs]

lemma blocks_le {t : BinaryTree ℕ} (ht : Sorted t) : t.blocks ≤ t.closePairs.card := by
  induction t with
  | nil => simp [blocks]
  | node k l r ihl _ =>
    rw [sorted_node] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    have hd : Disjoint l.closePairs (r.keys.toFinset ×ˢ r.keys.toFinset) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      rw [mem_closePairs] at ha
      simp only [Finset.mem_product, List.mem_toFinset] at hb
      have := h3 a ha.1.1
      have := h4 a hb.1
      omega
    have hs : l.closePairs ∪ r.keys.toFinset ×ˢ r.keys.toFinset ⊆ (node k l r).closePairs := by
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_union, mem_closePairs, Finset.mem_product, List.mem_toFinset,
        List.mem_toFinset] at hab
      rw [mem_closePairs, keys, spine]
      simp only [List.mem_append, List.mem_cons]
      rcases hab with ⟨⟨ha, hb⟩, hab⟩ | ⟨ha, hb⟩
      · refine ⟨⟨Or.inl ha, Or.inl hb⟩, ?_⟩
        rintro s (rfl | hs)
        · have := h3 a ha
          have := h3 b hb
          omega
        · exact hab s hs
      · refine ⟨⟨Or.inr (Or.inr ha), Or.inr (Or.inr hb)⟩, ?_⟩
        have := h4 a ha
        have := h4 b hb
        rintro s (rfl | hs)
        · omega
        · have := h3 s (spine_subset hs)
          omega
    calc blocks (node k l r) = l.blocks + r.keys.length ^ 2 := rfl
      _ ≤ l.closePairs.card + (r.keys.toFinset ×ˢ r.keys.toFinset).card := by
        rw [Finset.card_product, List.toFinset_card_of_nodup (h2.imp fun h => h.ne), sq]
        exact Nat.add_le_add_right (ihl h1) _
      _ = (l.closePairs ∪ r.keys.toFinset ×ˢ r.keys.toFinset).card :=
        (Finset.card_union_of_disjoint hd).symm
      _ ≤ _ := Finset.card_le_card hs

lemma spine_sorted {t : BinaryTree ℕ} (ht : Sorted t) : t.spine.Pairwise (· > ·) := by
  induction t with
  | nil => simp [spine]
  | node k l r ihl _ =>
    rw [sorted_node] at ht
    rw [spine, List.pairwise_cons]
    exact ⟨fun a ha => ht.2.2.1 a (spine_subset ha), ihl ht.1⟩

/-! ### Changing the names of the keys -/

lemma keys_map (e : ℕ → ℕ) (t : BinaryTree ℕ) : (t.map e).keys = t.keys.map e := by
  induction t with
  | nil => simp [map, keys]
  | node k l r ihl ihr => simp [map, keys, ihl, ihr]

lemma depthSum_map (e : ℕ → ℕ) (t : BinaryTree ℕ) (d : ℕ) :
    (t.map e).depthSum d = t.depthSum d := by
  induction t generalizing d with
  | nil => simp [map, depthSum]
  | node k l r ihl ihr => simp [map, depthSum, ihl, ihr]

lemma map_insert {e : ℕ → ℕ} (he : StrictMono e) (x : ℕ) (t : BinaryTree ℕ) :
    (t.insert x).map e = (t.map e).insert (e x) := by
  induction t with
  | nil => simp [map, insert]
  | node k l r ihl ihr =>
    simp only [map, insert, he.lt_iff_lt]
    split_ifs <;> simp [map, ihl, ihr]

lemma minKey_map (e : ℕ → ℕ) : ∀ (l r : BinaryTree ℕ) (k : ℕ),
    minKey ((node k l r).map e) = e (minKey (node k l r))
  | nil, r, k => by simp [map, minKey]
  | node b a c, r, k => by
    have h := minKey_map e a c b
    simpa [map, minKey] using h

lemma deleteMin_map (e : ℕ → ℕ) : ∀ (l r : BinaryTree ℕ) (k : ℕ),
    deleteMin ((node k l r).map e) = (deleteMin (node k l r)).map e
  | nil, r, k => by simp [map, deleteMin]
  | node b a c, r, k => by
    have h := deleteMin_map e a c b
    simp only [map, deleteMin] at h ⊢
    rw [h]

/-- A rule for the root that does not look at the names of the keys. -/
def Blind (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) : Prop :=
  ∀ e l r, (join l r).map e = join (l.map e) (r.map e)

lemma blind_hibbardJoin : Blind hibbardJoin := by
  intro e l r
  cases r with
  | nil => simp [map, hibbardJoin]
  | node b a c =>
    have h1 := minKey_map e a c b
    have h2 := deleteMin_map e a c b
    simp only [map] at h1 h2
    simp only [hibbardJoin, map, h1, h2]

lemma blind_textbookJoin : Blind textbookJoin := by
  intro e l r
  cases l with
  | nil => simp [map, textbookJoin]
  | node b a c =>
    have := blind_hibbardJoin e (node b a c) r
    simpa [map, textbookJoin] using this

lemma map_delete {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} (hj : Blind join) {e : ℕ → ℕ}
    (he : StrictMono e) (x : ℕ) (t : BinaryTree ℕ) :
    (t.delete join x).map e = (t.map e).delete join (e x) := by
  induction t with
  | nil => simp [map, delete]
  | node k l r ihl ihr =>
    simp only [map, delete, he.lt_iff_lt]
    split_ifs
    · simp [map, ihl]
    · simp [map, ihr]
    · exact hj e l r

end BinaryTree
