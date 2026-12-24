import conjectures.hibbard_deletion.Runs
import conjectures.hibbard_deletion.Trees

/-! What a run does to the left spine: every new spine key is the end of a walker. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-! ### Walkers sit on keys, and never overtake each other -/

/-- A key of the configuration, or the place above all keys. -/
def Pos (M : ℕ) (c : Fin n → ℕ) (x : ℕ) : Prop := (∃ k, c k = x) ∨ x = M + 1

lemma pos_nxt (c : Fin n → ℕ) (x : ℕ) : Pos M c (nxt M c x) := by
  rcases le_or_gt (nxt M c x) M with h | h
  · obtain ⟨k, _, hk⟩ := nxt_eq h
    exact Or.inl ⟨k, hk⟩
  · exact Or.inr (le_antisymm nxt_le h)

lemma pos_hop1 {c : Fin n → ℕ} (i : Fin n) (u : ℕ) {x : ℕ} (hx : Pos M c x) :
    Pos M (update c i u) (hop1 M c i x) := by
  unfold hop1
  split_ifs with h
  · rcases le_or_gt (nxt M c x) M with h' | h'
    · obtain ⟨k, hk1, hk⟩ := nxt_eq h'
      refine Or.inl ⟨k, ?_⟩
      rw [update_of_ne (by rintro rfl; omega), hk]
    · exact Or.inr (le_antisymm nxt_le h')
  · rcases hx with ⟨k, hk⟩ | rfl
    · refine Or.inl ⟨k, ?_⟩
      rw [update_of_ne (by rintro rfl; exact h hk), hk]
    · exact Or.inr rfl

lemma le_hop1 {c : Fin n → ℕ} (hc : ∀ k, c k ≤ M) (i : Fin n) (x : ℕ) : x ≤ hop1 M c i x := by
  unfold hop1
  split_ifs with h
  · exact (self_lt_nxt (by rw [← h]; exact hc i)).le
  · exact le_rfl

lemma hop1_mono {c : Fin n → ℕ} (hc : ∀ k, c k ≤ M) (i : Fin n) {x y : ℕ} (hxy : x ≤ y)
    (hy : Pos M c y) : hop1 M c i x ≤ hop1 M c i y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  refine le_trans ?_ (le_hop1 hc i y)
  unfold hop1
  split_ifs with h
  · rcases hy with ⟨k, rfl⟩ | rfl
    · exact nxt_le_key hxy
    · exact nxt_le
  · exact hxy.le

lemma range_update {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M) {p : Fin n × ℕ}
    (hp : p.2 ∈ Icc 1 M) : ∀ k, update c p.1 p.2 k ∈ Icc 1 M := by
  intro k
  by_cases hk : k = p.1
  · subst hk; simpa using hp
  · simpa [hk] using hc k

lemma Fits.head {p : Fin n × ℕ} {l : List (Fin n × ℕ)} (h : Fits M (p :: l)) : p.2 ∈ Icc 1 M :=
  h p List.mem_cons_self

lemma Fits.tail {p : Fin n × ℕ} {l : List (Fin n × ℕ)} (h : Fits M (p :: l)) : Fits M l :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

lemma go_pos {c : Fin n → ℕ} {x : ℕ} (hx : Pos M c x) (l : List (Fin n × ℕ)) :
    Pos M (run c l) (go (hop1 M) c x l) := by
  induction l generalizing c x with
  | nil => exact hx
  | cons p l ih => exact ih (pos_hop1 p.1 p.2 hx)

lemma go_mono {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l)
    {x y : ℕ} (hxy : x ≤ y) (hy : Pos M c y) :
    go (hop1 M) c x l ≤ go (hop1 M) c y l := by
  induction l generalizing c x y with
  | nil => exact hxy
  | cons p l ih =>
    exact ih (range_update hc hl.head) hl.tail
      (hop1_mono (fun k => (mem_Icc.1 (hc k)).2) p.1 hxy hy) (pos_hop1 p.1 p.2 hy)

/-! ### The first key above a level, after an update -/

lemma lt_hop_min {c : Fin n → ℕ} (hi : Injective c) (hc : ∀ k, c k ∈ Icc 1 M) {a : ℕ}
    (ha : a ≤ M) (i : Fin n) (x : ℕ) :
    x < hop1 M c i (nxt M c a) ↔ x ≤ M ∧ ∀ k, k ≠ i → a < c k → x < c k := by
  have hM : ∀ k, c k ≤ M := fun k => (mem_Icc.1 (hc k)).2
  have hmin : ∀ k, a < c k → nxt M c a ≤ c k := fun k hk => nxt_le_key hk
  have ham := self_lt_nxt (M := M) (c := c) ha
  unfold hop1
  split_ifs with h
  · rw [lt_nxt]
    refine and_congr_right fun _ => ⟨fun h2 k hk hak => h2 k ?_, fun h2 k hk => h2 k ?_ ?_⟩
    · exact lt_of_le_of_ne (hmin k hak) fun h3 => hk (hi (h3.symm.trans h.symm))
    · rintro rfl; omega
    · omega
  · rw [lt_nxt]
    refine and_congr_right fun _ => ⟨fun h2 k _ hak => h2 k hak, fun h2 k hak => ?_⟩
    by_cases hk : k = i
    · subst hk
      obtain ⟨k', hk1, hk'⟩ := nxt_eq (M := M) (c := c) (x := a) ((hmin k hak).trans (hM k))
      have := h2 k' (by rintro rfl; exact h hk') hk1
      have := hmin k hak
      omega
    · exact h2 k hk hak

/-- After an update the first key above `a` is the new key, or the place of the old walker. -/
lemma min_step {c : Fin n → ℕ} (hi : Injective c) (hc : ∀ k, c k ∈ Icc 1 M) {a : ℕ}
    (ha : a ≤ M) {i : Fin n} {u : ℕ} (hi' : Injective (update c i u)) (hu : u ∈ Icc 1 M) :
    (nxt M (update c i u) a = u ∧ u < hop1 M c i (nxt M c a) ∧
        nxt M (update c i u) u = hop1 M c i (nxt M c a)) ∨
      (nxt M (update c i u) a ≠ u ∧ nxt M (update c i u) a = hop1 M c i (nxt M c a)) := by
  set m := hop1 M c i (nxt M c a) with hm
  have hchar := lt_hop_min hi hc ha i
  rw [← hm] at hchar
  rw [mem_Icc] at hu
  have hne : u ≠ m := by
    intro h
    have h1 : ¬ m < m := lt_irrefl m
    rw [hchar] at h1
    push Not at h1
    obtain ⟨k, hk, hak, hk'⟩ := h1 (by omega)
    have h2 := ((hchar (m - 1)).1 (by omega)).2 k hk hak
    have h3 : c k = u := by omega
    exact hk (hi' (by rw [update_of_ne hk, update_self, h3]))
  have h1 : ∀ x, x < nxt M (update c i u) a ↔ (a < u → x < u) ∧ x < m := by
    intro x
    rw [lt_nxt, hchar]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨fun hau => by simpa using h3 i (by rwa [update_self]), h2, fun k hk hak => ?_⟩
      have := h3 k (by simpa [hk] using hak)
      simpa [hk] using this
    · rintro ⟨h2, h3, h4⟩
      refine ⟨h3, fun k hak => ?_⟩
      by_cases hk : k = i
      · subst hk
        rw [update_self] at hak ⊢
        exact h2 hak
      · rw [update_of_ne hk] at hak ⊢
        exact h4 k hk hak
  by_cases h : a < u ∧ u < m
  · left
    refine ⟨eq_of_forall_lt_iff fun x => ?_, h.2, eq_of_forall_lt_iff fun x => ?_⟩
    · rw [h1]
      exact ⟨fun h2 => h2.1 h.1, fun h2 => ⟨fun _ => h2, h2.trans h.2⟩⟩
    · rw [lt_nxt, hchar]
      refine and_congr_right fun _ => ⟨fun h2 k hk hak => ?_, fun h2 k hk => ?_⟩
      · have h3 := ((hchar u).1 h.2).2 k hk hak
        have := h2 k (by simpa [hk] using h3)
        simpa [hk] using this
      · by_cases hki : k = i
        · subst hki; simp at hk
        · rw [update_of_ne hki] at hk ⊢
          exact h2 k hki (h.1.trans hk)
  · right
    have h2 : nxt M (update c i u) a = m := eq_of_forall_lt_iff fun x => by
      rw [h1]
      exact ⟨fun h3 => h3.2, fun h3 => ⟨fun h4 => by omega, h3⟩⟩
    exact ⟨by rw [h2]; exact hne.symm, h2⟩

/-! ### The walkers from the first keys above a level -/

/-- The ends of all walkers that start at the first key above `a`, at any time of the run. -/
def Qs (M a : ℕ) (c : Fin n → ℕ) : List (Fin n × ℕ) → Finset ℕ
  | [] => {nxt M c a}
  | p :: l => insert (go (hop1 M) c (nxt M c a) (p :: l)) (Qs M a (update c p.1 p.2) l)

lemma head_mem_Qs (a : ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    go (hop1 M) c (nxt M c a) l ∈ Qs M a c l := by
  cases l with
  | nil => simp [Qs, go]
  | cons p l => exact mem_insert_self _ _

lemma Qs_pos (a : ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : ∀ q ∈ Qs M a c l, Pos M (run c l) q := by
  induction l generalizing c with
  | nil =>
    intro q hq
    rw [Qs, mem_singleton] at hq
    subst hq; exact pos_nxt c a
  | cons p l ih =>
    intro q hq
    rw [Qs, mem_insert] at hq
    rcases hq with rfl | hq
    · exact go_pos (pos_nxt c a) (p :: l)
    · exact ih _ q hq

lemma card_Qs_le (a : ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : (Qs M a c l).card ≤ n + 1 := by
  have h : Qs M a c l ⊆ insert (M + 1) (univ.image (run c l)) := by
    intro q hq
    rcases Qs_pos a c l q hq with ⟨k, hk⟩ | rfl
    · exact mem_insert_of_mem (mem_image.2 ⟨k, mem_univ k, hk⟩)
    · exact mem_insert_self _ _
  refine (card_le_card h).trans ((card_insert_le _ _).trans ?_)
  have := card_image_le (s := univ) (f := run c l)
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- How often a new first key above `a` comes in whose walker stays apart from the next one. -/
noncomputable def fresh (M a B : ℕ) (c : Fin n → ℕ) : List (Fin n × ℕ) → ℝ
  | [] => 0
  | p :: l => (if update c p.1 p.2 p.1 = nxt M (update c p.1 p.2) a then
      apart B (go (hop2 M) (update c p.1 p.2) (nxt M (update c p.1 p.2) a,
        nxt M (update c p.1 p.2) (nxt M (update c p.1 p.2) a)) l) else 0) +
      fresh M a B (update c p.1 p.2) l

lemma fresh_nonneg (a B : ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) : 0 ≤ fresh M a B c l := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons p l ih =>
    refine add_nonneg ?_ (ih _)
    split_ifs
    · exact apart_nonneg _ _
    · exact le_rfl

lemma card_Qs_fresh {a B : ℕ} (ha : a ≤ M) {c : Fin n → ℕ} (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)}
    (hl : Fits M l) (hg : Good c l) (hB : go (hop1 M) c (nxt M c a) l ≤ B) :
    ((Qs M a c l).card : ℝ) ≤ 1 + fresh M a B c l := by
  induction l generalizing c with
  | nil => simp [Qs, fresh]
  | cons p l ih =>
    have hc' := range_update hc hl.head
    have hstep := min_step hg.1 hc ha hg.2.inj hl.head
    simp only [go] at hB
    rw [Qs, fresh]
    simp only [go]
    set c' := update c p.1 p.2 with hcdef
    set m := hop1 M c p.1 (nxt M c a) with hm
    have hpm : Pos M c' m := pos_hop1 p.1 p.2 (pos_nxt c a)
    rcases hstep with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have h4 : go (hop1 M) c' (nxt M c' a) l ≤ go (hop1 M) c' m l :=
        go_mono hc' hl.tail (by rw [h1]; exact h2.le) hpm
      have h5 := ih hc' hl.tail hg.2 (h4.trans hB)
      have h6 : c' p.1 = nxt M c' a := by rw [h1, hcdef, update_self]
      rw [if_pos h6, h1, h3, go_hop2]
      by_cases h7 : go (hop1 M) c' m l = go (hop1 M) c' (nxt M c' a) l
      · rw [insert_eq_of_mem (by rw [h7]; exact head_mem_Qs a c' l)]
        have := apart_nonneg B (go (hop1 M) c' p.2 l, go (hop1 M) c' m l)
        linarith
      · have h8 : apart B (go (hop1 M) c' p.2 l, go (hop1 M) c' m l) = 1 := by
          unfold apart
          rw [if_pos]
          exact ⟨by rw [← h1]; exact fun h => h7 h.symm, hB⟩
        rw [h8]
        have h9 : ((insert (go (hop1 M) c' m l) (Qs M a c' l)).card : ℝ) ≤ (Qs M a c' l).card + 1 := by
          exact_mod_cast card_insert_le _ _
        linarith
    · have h6 : ¬ c' p.1 = nxt M c' a := by rw [hcdef, update_self]; exact fun h => h1 h.symm
      rw [if_neg h6, ← h2, insert_eq_of_mem (head_mem_Qs a c' l), zero_add]
      exact ih hc' hl.tail hg.2 (by rw [h2]; exact hB)

/-! ### The tree -/

/-- The tree holds the keys of the configuration. -/
def Inv (t : BinaryTree ℕ) (c : Fin n → ℕ) : Prop := t.Sorted ∧ ∀ a, a ∈ t.keys ↔ ∃ k, c k = a

/-- The tree after the updates in the list. -/
def trun (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (t : BinaryTree ℕ) (c : Fin n → ℕ) :
    List (Fin n × ℕ) → BinaryTree ℕ
  | [] => t
  | p :: l => trun join ((t.delete join (c p.1)).insert p.2) (update c p.1 p.2) l

variable {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ} {t : BinaryTree ℕ}

lemma trun_append (c : Fin n → ℕ) (l l' : List (Fin n × ℕ)) :
    trun join t c (l ++ l') = trun join (trun join t c l) (run c l) l' := by
  induction l generalizing c t with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, run, trun, ih]

lemma new_notMem (hj : BinaryTree.Keeps join) {c : Fin n → ℕ} (h : Inv t c) {i : Fin n} {u : ℕ}
    (hi' : Injective (update c i u)) : u ∉ (t.delete join (c i)).keys := by
  rw [BinaryTree.mem_keys_delete hj h.1, h.2]
  rintro ⟨h1, k, hk⟩
  have hki : k ≠ i := by rintro rfl; exact h1 hk.symm
  exact hki (hi' (by rw [update_of_ne hki, update_self, hk]))

lemma inv_step (hj : BinaryTree.Keeps join) {c : Fin n → ℕ} (h : Inv t c) (hi : Injective c)
    {i : Fin n} {u : ℕ} (hi' : Injective (update c i u)) :
    Inv ((t.delete join (c i)).insert u) (update c i u) := by
  refine ⟨BinaryTree.sorted_insert (BinaryTree.sorted_delete hj h.1) (new_notMem hj h hi'), ?_⟩
  intro a
  rw [BinaryTree.mem_keys_insert, BinaryTree.mem_keys_delete hj h.1, h.2]
  constructor
  · rintro (rfl | ⟨h1, k, hk⟩)
    · exact ⟨i, update_self _ _ _⟩
    · have hki : k ≠ i := by rintro rfl; exact h1 hk.symm
      exact ⟨k, by rw [update_of_ne hki, hk]⟩
  · rintro ⟨k, hk⟩
    by_cases hki : k = i
    · subst hki; left; simpa using hk.symm
    · right
      rw [update_of_ne hki] at hk
      exact ⟨by rw [← hk]; exact fun h => hki (hi h), k, hk⟩

lemma inv_run (hj : BinaryTree.Keeps join) {c : Fin n → ℕ} (h : Inv t c)
    {l : List (Fin n × ℕ)} (hg : Good c l) : Inv (trun join t c l) (run c l) := by
  induction l generalizing c t with
  | nil => exact h
  | cons p l ih => exact ih (inv_step hj h hg.1 hg.2.inj) hg.2

lemma isNext_iff {c : Fin n → ℕ} (h : Inv t c) (hc : ∀ k, c k ∈ Icc 1 M) {x s : ℕ} :
    BinaryTree.IsNext t.keys x s ↔ s ≤ M ∧ nxt M c x = s := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨k, rfl⟩ := (h.2 s).1 h1
    have hk := (mem_Icc.1 (hc k)).2
    exact ⟨hk, nxt_eq_of hk h2 fun l hl => h3 _ ((h.2 _).2 ⟨l, rfl⟩) hl⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨k, hk1, hk⟩ := nxt_eq h1
    refine ⟨(h.2 _).2 ⟨k, hk⟩, by rw [← hk]; exact hk1, fun y hy hxy => ?_⟩
    obtain ⟨l, rfl⟩ := (h.2 y).1 hy
    exact nxt_le_key hxy

/-- The deletion rules keep the walkers on the spine. -/
def Walks (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) : Prop :=
  ∀ (t : BinaryTree ℕ) (x s : ℕ), t.Sorted →
    ((s ∈ t.spine ∧ s ≠ x) ∨ (x ∈ t.spine ∧ BinaryTree.IsNext t.keys x s)) →
      s ∈ (t.delete join x).spine

lemma walks_hibbard : Walks BinaryTree.hibbardJoin :=
  fun _ _ _ h hs => (BinaryTree.mem_spine_delete h).2 hs

lemma walks_textbook : Walks BinaryTree.textbookJoin :=
  fun _ _ _ h hs => BinaryTree.mem_spine_delete_textbook h hs

/-- A walker that starts on the spine stays there. -/
lemma go_mem_spine (hj : BinaryTree.Keeps join) (hw : Walks join) {c : Fin n → ℕ} (h : Inv t c)
    (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l) (hg : Good c l) {x : ℕ}
    (hx : x ∈ t.spine ∨ M < x) :
    go (hop1 M) c x l ∈ (trun join t c l).spine ∨ M < go (hop1 M) c x l := by
  induction l generalizing c t x with
  | nil => exact hx
  | cons p l ih =>
    refine ih (inv_step hj h hg.1 hg.2.inj) (range_update hc hl.head) hl.tail hg.2 ?_
    rcases hx with hx | hx
    · unfold hop1
      have hmem := BinaryTree.mem_spine_insert (x := p.2) (s := hop1 M c p.1 x)
        (BinaryTree.sorted_delete hj h.1) (new_notMem hj h hg.2.inj)
      unfold hop1 at hmem
      split_ifs at hmem ⊢ with h1
      · rcases le_or_gt (nxt M c x) M with h2 | h2
        · left
          rw [hmem]
          left
          refine hw t _ _ h.1 (Or.inr ?_)
          rw [h1]
          exact ⟨hx, (isNext_iff h hc).2 ⟨h2, rfl⟩⟩
        · exact Or.inr h2
      · left
        rw [hmem]
        exact Or.inl (hw t _ _ h.1 (Or.inl ⟨hx, fun h => h1 h.symm⟩))
    · right
      exact lt_of_lt_of_le hx (le_hop1 (fun k => (mem_Icc.1 (hc k)).2) p.1 x)

lemma min_mem_spine {t : BinaryTree ℕ} (h : t.Sorted) {x : ℕ} (hx : x ∈ t.keys)
    (hm : ∀ y ∈ t.keys, x ≤ y) : x ∈ t.spine := by
  induction t with
  | nil => simp [BinaryTree.keys] at hx
  | node k l r ihl _ =>
    rw [BinaryTree.sorted_node] at h
    simp only [BinaryTree.keys, List.mem_append, List.mem_cons] at hx hm
    rw [BinaryTree.spine, List.mem_cons]
    rcases hx with hx | rfl | hx
    · exact Or.inr (ihl h.1 hx fun y hy => hm y (Or.inl hy))
    · exact Or.inl rfl
    · have h1 := h.2.2.2 x hx
      have h2 := hm k (Or.inr (Or.inl rfl))
      omega

lemma nxt_mem_spine {c : Fin n → ℕ} (h : Inv t c) (hc : ∀ k, c k ∈ Icc 1 M) :
    nxt M c 0 ∈ t.spine ∨ M < nxt M c 0 := by
  rcases le_or_gt (nxt M c 0) M with h1 | h1
  · have h2 := (isNext_iff h hc).2 ⟨h1, rfl⟩
    left
    refine min_mem_spine h.1 h2.1 fun y hy => h2.2.2 y hy ?_
    obtain ⟨k, rfl⟩ := (h.2 y).1 hy
    exact (mem_Icc.1 (hc k)).1
  · exact Or.inr h1

/-- Where new spine keys come from, when the key `x` is deleted: from the walkers, or, if `x` is
the smallest key, from the keys below all other spine keys. -/
def Adds (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) : Prop :=
  ∀ (t : BinaryTree ℕ) (x s : ℕ), t.Sorted → s ∈ (t.delete join x).spine →
    (s ∈ t.spine ∧ s ≠ x) ∨ (x ∈ t.spine ∧ BinaryTree.IsNext t.keys x s) ∨
      ((∀ y ∈ t.keys, x ≤ y) ∧ ∀ y ∈ t.spine, y = x ∨ s < y)

lemma adds_hibbard : Adds BinaryTree.hibbardJoin :=
  fun _ _ _ h hs => ((BinaryTree.mem_spine_delete h).1 hs).imp_right Or.inl

lemma adds_textbook : Adds BinaryTree.textbookJoin := by
  intro t x s h hs
  induction t with
  | nil => simp [BinaryTree.delete, BinaryTree.spine] at hs
  | node k l r ihl _ =>
    have h0 := h
    rw [BinaryTree.sorted_node] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [BinaryTree.delete] at hs
    split_ifs at hs with hk hk'
    · rw [BinaryTree.spine, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact Or.inl ⟨by simp [BinaryTree.spine], by omega⟩
      · have hsl : s ∈ l.keys :=
          ((BinaryTree.mem_keys_delete BinaryTree.keys_textbookJoin h1).1
            (BinaryTree.spine_subset hs)).2
        rcases ihl h1 hs with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
        · exact Or.inl ⟨by simp [BinaryTree.spine, a1], a2⟩
        · refine Or.inr (Or.inl ⟨by simp [BinaryTree.spine, a1], by simp [BinaryTree.keys, a2], a3,
            fun y hy hxy => ?_⟩)
          rw [BinaryTree.keys, List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | hy
          · exact a4 y hy hxy
          · exact (h3 s hsl).le
          · exact ((h3 s hsl).trans (h4 y hy)).le
        · refine Or.inr (Or.inr ⟨fun y hy => ?_, fun y hy => ?_⟩)
          · rw [BinaryTree.keys, List.mem_append, List.mem_cons] at hy
            rcases hy with hy | rfl | hy
            · exact a1 y hy
            · exact hk.le
            · exact (hk.trans (h4 y hy)).le
          · rw [BinaryTree.spine, List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact Or.inr (h3 s hsl)
            · exact a2 y hy
    · refine Or.inl ⟨hs, ?_⟩
      rw [BinaryTree.spine, List.mem_cons] at hs
      rcases hs with rfl | hs
      · omega
      · have := h3 s (BinaryTree.spine_subset hs); omega
    · obtain rfl : x = k := by omega
      cases l with
      | nil =>
        refine Or.inr (Or.inr ⟨fun y hy => ?_, fun y hy => ?_⟩)
        · simp only [BinaryTree.keys, List.nil_append, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact le_rfl
          · exact (h4 y hy).le
        · left; simpa [BinaryTree.spine] using hy
      | node b a c =>
        have h5 : s ∈ ((BinaryTree.node x (BinaryTree.node b a c) r).delete
            BinaryTree.hibbardJoin x).spine := by
          simpa [BinaryTree.delete, BinaryTree.textbookJoin] using hs
        exact ((BinaryTree.mem_spine_delete h0).1 h5).imp_right Or.inl

/-- No spine key between the smallest key and the level `a`. -/
def Bad (M a : ℕ) (t : BinaryTree ℕ) (c : Fin n → ℕ) : Prop := ∀ y ∈ t.spine, y = nxt M c 0 ∨ a < y

open Classical in
/-- The ends of all walkers that may start above `a` when the smallest key is deleted. -/
noncomputable def Ks (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (M a : ℕ) (t : BinaryTree ℕ)
    (c : Fin n → ℕ) : List (Fin n × ℕ) → Finset ℕ
  | [] => ∅
  | p :: l => (if c p.1 = nxt M c 0 ∧ Bad M a t c then
      univ.image (fun k => go (hop1 M) c (c k) (p :: l)) else ∅) ∪
      Ks join M a ((t.delete join (c p.1)).insert p.2) (update c p.1 p.2) l

open Classical in
/-- The bound for their number. -/
noncomputable def tags (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (M a : ℕ) (t : BinaryTree ℕ)
    (c : Fin n → ℕ) : List (Fin n × ℕ) → ℝ
  | [] => 0
  | p :: l => (if c p.1 = nxt M c 0 ∧ Bad M a t c then (n : ℝ) else 0) +
      tags join M a ((t.delete join (c p.1)).insert p.2) (update c p.1 p.2) l

lemma tags_nonneg (a : ℕ) (t : BinaryTree ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    0 ≤ tags join M a t c l := by
  induction l generalizing t c with
  | nil => exact le_rfl
  | cons p l ih =>
    refine add_nonneg ?_ (ih _ _)
    split_ifs <;> positivity

lemma card_Ks (a : ℕ) (t : BinaryTree ℕ) (c : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    ((Ks join M a t c l).card : ℝ) ≤ tags join M a t c l := by
  induction l generalizing t c with
  | nil => simp [Ks, tags]
  | cons p l ih =>
    rw [Ks, tags]
    refine le_trans (Nat.cast_le.2 (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add ?_ (ih _ _)
    split_ifs
    · have := card_image_le (s := (univ : Finset (Fin n)))
        (f := fun k => go (hop1 M) c (c k) (p :: l))
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    · simp

lemma tags_append (a : ℕ) (t : BinaryTree ℕ) (c : Fin n → ℕ) (l l' : List (Fin n × ℕ)) :
    tags join M a t c (l ++ l') =
      tags join M a t c l + tags join M a (trun join t c l) (run c l) l' := by
  induction l generalizing t c with
  | nil => simp [tags, trun, run]
  | cons p l ih => simp only [List.cons_append, tags, trun, run, ih]; ring

/-- Every spine key above `a` at the end is the end of a walker that starts above `a` on the old
spine, or at a first key above `a` later on, or when the smallest key is deleted. -/
lemma spine_sub (hj : BinaryTree.Keeps join) (hadd : Adds join) {a : ℕ} {c : Fin n → ℕ}
    (h : Inv t c) (hc : ∀ k, c k ∈ Icc 1 M) {l : List (Fin n × ℕ)} (hl : Fits M l)
    (hg : Good c l) {s : ℕ} (hs : s ∈ (trun join t c l).spine) (has : a < s) :
    (∃ x ∈ t.spine, a < x ∧ s = go (hop1 M) c x l) ∨ s ∈ Qs M a c l ∨ s ∈ Ks join M a t c l := by
  induction l generalizing c t with
  | nil => exact Or.inl ⟨s, hs, has, rfl⟩
  | cons p l ih =>
    have hi' := hg.2.inj
    have hinv := inv_step hj h hg.1 hi'
    have hc' := range_update hc hl.head
    rcases ih hinv hc' hl.tail hg.2 hs with ⟨x, hx, hax, rfl⟩ | h1 | h1
    · rw [BinaryTree.mem_spine_insert (BinaryTree.sorted_delete hj h.1) (new_notMem hj h hi')] at hx
      rcases hx with hx | ⟨rfl, h2⟩
      · obtain ⟨hxne, hxk⟩ :=
          (BinaryTree.mem_keys_delete hj h.1).1 (BinaryTree.spine_subset hx)
        have hstay : hop1 M c p.1 x = x := by
          unfold hop1; rw [ite_eq_right fun h => hxne h.symm]
        rcases hadd t _ x h.1 hx with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨x, h1, hax, by simp only [go]; rw [hstay]⟩
        · have h3 := ((isNext_iff h hc).1 h2).2
          rcases lt_or_ge a (c p.1) with h4 | h4
          · left
            refine ⟨c p.1, h1, h4, ?_⟩
            simp only [go, hop1, ite_true]
            rw [h3]
          · right; left
            have h5 : nxt M c a = x := by
              obtain ⟨k, rfl⟩ := (h.2 x).1 hxk
              refine nxt_eq_of (mem_Icc.1 (hc k)).2 hax fun k' hk' => ?_
              exact h2.2.2 _ ((h.2 _).2 ⟨k', rfl⟩) (lt_of_le_of_lt h4 hk')
            have h6 := head_mem_Qs (M := M) a c (p :: l)
            simp only [go, h5, hstay] at h6
            exact h6
        · right; right
          have h3 : nxt M c 0 = c p.1 :=
            nxt_eq_of (mem_Icc.1 (hc _)).2 (mem_Icc.1 (hc _)).1 fun k _ =>
              h1 _ ((h.2 _).2 ⟨k, rfl⟩)
          obtain ⟨k, hk⟩ := (h.2 x).1 hxk
          have h4 : c p.1 = nxt M c 0 ∧ Bad M a t c :=
            ⟨h3.symm, fun y hy => (h2 y hy).imp (fun h => h.trans h3.symm) hax.trans⟩
          rw [Ks, mem_union, ite_eq_left h4]
          left
          refine mem_image.2 ⟨k, mem_univ k, ?_⟩
          simp only [go]
          rw [hk, hstay]
      · right; left
        have h3 : nxt M (update c p.1 p.2) a = p.2 := by
          have h4 : update c p.1 p.2 p.1 = p.2 := update_self _ _ _
          have h5 := mem_Icc.1 hl.head
          refine (nxt_eq_of (k := p.1) (by rw [h4]; exact h5.2) (by rw [h4]; exact hax)
            fun k _ => ?_).trans h4
          rw [h4]
          by_cases hk : k = p.1
          · rw [hk, h4]
          · rw [update_of_ne hk]
            refine (h2 _ ?_).le
            rw [BinaryTree.mem_keys_delete hj h.1]
            exact ⟨fun h => hk (hg.1 h), (h.2 _).2 ⟨k, rfl⟩⟩
        have h6 := head_mem_Qs (M := M) a (update c p.1 p.2) l
        rw [h3] at h6
        exact mem_insert_of_mem h6
    · exact Or.inr (Or.inl (mem_insert_of_mem h1))
    · exact Or.inr (Or.inr (by rw [Ks]; exact mem_union_right _ h1))

/-- The length of the spine after two windows of updates. -/
lemma spine_card (hj : BinaryTree.Keeps join) (hadd : Adds join) (a : ℕ) {c : Fin n → ℕ}
    (h : Inv t c) (hc : ∀ k, c k ∈ Icc 1 M)
    {l l' : List (Fin n × ℕ)} (hl : Fits M l) (hl' : Fits M l') (hg : Good c (l ++ l')) :
    ((trun join t c (l ++ l')).spine.length : ℝ) ≤
      (univ.filter fun k => run c (l ++ l') k ≤ a).card +
      (univ.filter fun k => go (hop1 M) c (nxt M c 0) (l ++ l') ≤ run c (l ++ l') k).card +
        (Qs M a c l).card + (Qs M a (run c l) l').card + tags join M a t c (l ++ l') := by
  classical
  obtain ⟨hg1, hg2⟩ := good_append.1 hg
  have hinv := inv_run hj h hg
  have hinv1 := inv_run hj h hg1
  have hfit : Fits M (l ++ l') := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hl p hp
    · exact hl' p hp
  have hnd : (trun join t c (l ++ l')).spine.Nodup :=
    (BinaryTree.spine_sorted hinv.1).imp fun h => h.ne'
  rw [← List.toFinset_card_of_nodup hnd]
  set c1 := run c l with hc1
  set f : ℕ → ℕ := fun x => go (hop1 M) c1 x l' with hf
  have hsub : (trun join t c (l ++ l')).spine.toFinset ⊆
      ((((univ.filter fun k => run c (l ++ l') k ≤ a).image (run c (l ++ l')) ∪
        (univ.filter fun k => go (hop1 M) c (nxt M c 0) (l ++ l') ≤ run c (l ++ l') k).image
          (run c (l ++ l'))) ∪ (Qs M a c l).image f) ∪ Qs M a c1 l') ∪
          ((Ks join M a t c l).image f ∪ Ks join M a (trun join t c l) c1 l') := by
    intro s hs
    rw [List.mem_toFinset] at hs
    obtain ⟨k, hk⟩ := (hinv.2 s).1 (BinaryTree.spine_subset hs)
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    rcases le_or_gt s a with has | has
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨k, by rw [hk]; exact has, hk⟩)))
    rw [trun_append] at hs
    rcases spine_sub hj hadd hinv1 (run_mem hc hl) hl' hg2 hs has with ⟨x, hx, hax, rfl⟩ | h1 | h1
    · rcases spine_sub hj hadd h hc hl hg1 hx hax with ⟨y, hy, _, rfl⟩ | h1 | h1
      · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨k, ?_, hk⟩)))
        rw [hk, ← go_append]
        have hy' := BinaryTree.spine_subset hy
        obtain ⟨k', hk'⟩ := (h.2 y).1 hy'
        refine go_mono hc hfit ?_ (Or.inl ⟨k', hk'⟩)
        rw [← hk']
        exact nxt_le_key (mem_Icc.1 (hc k')).1
      · exact Or.inl (Or.inl (Or.inr ⟨x, h1, rfl⟩))
      · exact Or.inr (Or.inl ⟨x, h1, rfl⟩)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inr h1)
  have h1 := card_le_card hsub
  have h2 := h1.trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) card_image_le)) le_rfl))
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl))))
  have h3 := card_Ks (join := join) (M := M) a t c l
  have h4 := card_Ks (join := join) (M := M) a (trun join t c l) c1 l'
  rw [tags_append]
  refine le_trans (Nat.cast_le.2 h2) ?_
  push_cast
  linarith

end HD
