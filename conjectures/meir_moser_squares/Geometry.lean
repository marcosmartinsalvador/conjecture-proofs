import conjectures.meir_moser_squares.Statement

/-!
States and moves. A state is a multiset of free boxes, given by their two sides only. A move places a
finite set of squares and leaves a new state. `packing_of_chain`: an infinite chain of moves gives a
packing.
-/

namespace MeirMoser

/-- The closed box `[x, x + w] × [y, y + h]`. -/
structure Box where
  (x y w h : ℝ)

/-- A vertical or horizontal line separates the two boxes. -/
def Sep (A B : Box) : Prop :=
  A.x + A.w ≤ B.x ∨ B.x + B.w ≤ A.x ∨ A.y + A.h ≤ B.y ∨ B.y + B.h ≤ A.y

/-- `A` lies inside `C`. -/
def In (A C : Box) : Prop :=
  C.x ≤ A.x ∧ A.x + A.w ≤ C.x + C.w ∧ C.y ≤ A.y ∧ A.y + A.h ≤ C.y + C.h

/-- The sides of the box are the two numbers in `s`, in some order. -/
def HasSize (A : Box) (s : ℝ × ℝ) : Prop := (A.w = s.1 ∧ A.h = s.2) ∨ (A.w = s.2 ∧ A.h = s.1)

theorem Sep.symm {A B : Box} (h : Sep A B) : Sep B A := by unfold Sep at *; tauto

theorem In.trans {A B C : Box} (h : In A B) (k : In B C) : In A C := by
  unfold In at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2, k.1, k.2.1, k.2.2.1, k.2.2.2]

theorem Sep.mono {A B C D : Box} (h : Sep C D) (h1 : In A C) (h2 : In B D) : Sep A B := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  rcases h with h | h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- The square with label `n` at the point `p`. -/
noncomputable def sq (n : ℕ) (p : ℝ × ℝ) : Box := ⟨p.1, p.2, 1 / n, 1 / n⟩

/-- The squares `n ∈ A`, at the points `p n`, and the free boxes `B` lie in `C` without overlaps. -/
structure Placed (C : Box) (A : Finset ℕ) (p : ℕ → ℝ × ℝ) (B : List Box) : Prop where
  sqIn : ∀ n ∈ A, In (sq n (p n)) C
  boxIn : ∀ b ∈ B, In b C
  sqSq : ∀ m ∈ A, ∀ n ∈ A, m ≠ n → Sep (sq m (p m)) (sq n (p n))
  sqBox : ∀ n ∈ A, ∀ b ∈ B, Sep (sq n (p n)) b
  boxBox : B.Pairwise Sep

/-- The total area of a state. -/
def area (S : Multiset (ℝ × ℝ)) : ℝ := (S.map fun s => s.1 * s.2).sum

/-- The total area of the squares in `A`. -/
noncomputable def sqArea (A : Finset ℕ) : ℝ := ∑ n ∈ A, 1 / (n : ℝ) ^ 2

@[simp] theorem area_zero : area 0 = 0 := rfl
@[simp] theorem area_cons (s : ℝ × ℝ) (S) : area (s ::ₘ S) = s.1 * s.2 + area S := by simp [area]
@[simp] theorem area_add (S T) : area (S + T) = area S + area T := by simp [area]
@[simp] theorem area_singleton (s : ℝ × ℝ) : area {s} = s.1 * s.2 := by simp [area]
@[simp] theorem sqArea_empty : sqArea ∅ = 0 := rfl

/-- However the free boxes of `S` lie in a container, together with other squares, the squares of `A`
can be placed in them so that the free boxes that remain have the sizes in `S'`. Areas add up. -/
def Move (S : Multiset (ℝ × ℝ)) (A : Finset ℕ) (S' : Multiset (ℝ × ℝ)) : Prop :=
  area S = sqArea A + area S' ∧
  ∀ (C : Box) (U : Finset ℕ) (p : ℕ → ℝ × ℝ) (B : List Box), Disjoint U A → Placed C U p B →
    Multiset.Rel HasSize (B : Multiset Box) S →
    ∃ p' B', Placed C (U ∪ A) p' B' ∧ Multiset.Rel HasSize (B' : Multiset Box) S' ∧ ∀ n ∈ U, p' n = p n

theorem Move.refl (S) : Move S ∅ S :=
  ⟨by simp, fun C U p B _ h hr => ⟨p, B, by simpa using h, hr, fun _ _ => rfl⟩⟩

theorem Move.trans {S T V A A'} (h : Move S A T) (k : Move T A' V) (hd : Disjoint A A') :
    Move S (A ∪ A') V := by
  refine ⟨?_, fun C U p B hU hp hr => ?_⟩
  · rw [h.1, k.1, sqArea, sqArea, sqArea, Finset.sum_union hd]; ring
  · obtain ⟨p1, B1, h1, r1, e1⟩ := h.2 C U p B (Finset.disjoint_of_subset_right Finset.subset_union_left hU) hp hr
    obtain ⟨p2, B2, h2, r2, e2⟩ := k.2 C (U ∪ A) p1 B1
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_right Finset.subset_union_right hU, hd⟩) h1 r1
    refine ⟨p2, B2, by simpa [Finset.union_assoc] using h2, r2, fun n hn => ?_⟩
    rw [e2 n (Finset.mem_union_left _ hn), e1 n hn]

/-- The box `w × h` can be filled with the squares of `A` and free boxes of the sizes `L`. -/
def Fill (w h : ℝ) (A : Finset ℕ) (L : Multiset (ℝ × ℝ)) : Prop :=
  w * h = sqArea A + area L ∧
  ∃ p B, Placed ⟨0, 0, w, h⟩ A p B ∧ Multiset.Rel HasSize (B : Multiset Box) L

/-- Move the box by `(u, v)`. -/
def shift (u v : ℝ) (b : Box) : Box := ⟨b.x + u, b.y + v, b.w, b.h⟩
/-- Exchange the two axes. -/
def flip (b : Box) : Box := ⟨b.y, b.x, b.h, b.w⟩

theorem HasSize.shift {b s} (u v : ℝ) (h : HasSize b s) : HasSize (shift u v b) s := h
theorem HasSize.flip {b s} (h : HasSize b s) : HasSize (flip b) s := by
  unfold HasSize MeirMoser.flip at *; tauto

theorem Placed.shift {C A p B} (u v : ℝ) (h : Placed C A p B) :
    Placed (shift u v C) A (fun n => ((p n).1 + u, (p n).2 + v)) (B.map (shift u v)) := by
  have hI : ∀ {a c : Box}, In a c → In (MeirMoser.shift u v a) (MeirMoser.shift u v c) := by
    intro a c ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [MeirMoser.shift] <;> linarith
  have hS : ∀ {a c : Box}, Sep a c → Sep (MeirMoser.shift u v a) (MeirMoser.shift u v c) := by
    intro a c h
    simp only [Sep, MeirMoser.shift] at *
    rcases h with h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  refine ⟨fun n hn => hI (h.sqIn n hn), ?_, fun m hm n hn e => hS (h.sqSq m hm n hn e), ?_, ?_⟩
  · simp only [List.mem_map]; rintro _ ⟨b, hb, rfl⟩; exact hI (h.boxIn b hb)
  · intro n hn; simp only [List.mem_map]; rintro _ ⟨b, hb, rfl⟩; exact hS (h.sqBox n hn b hb)
  · exact List.pairwise_map.2 (h.boxBox.imp hS)

theorem Placed.flip {C A p B} (h : Placed C A p B) :
    Placed (flip C) A (fun n => ((p n).2, (p n).1)) (B.map flip) := by
  have hI : ∀ {a c : Box}, In a c → In (MeirMoser.flip a) (MeirMoser.flip c) := by
    intro a c h; simp only [In, MeirMoser.flip] at *; tauto
  have hS : ∀ {a c : Box}, Sep a c → Sep (MeirMoser.flip a) (MeirMoser.flip c) := by
    intro a c h; simp only [Sep, MeirMoser.flip] at *; tauto
  refine ⟨fun n hn => hI (h.sqIn n hn), ?_, fun m hm n hn e => hS (h.sqSq m hm n hn e), ?_, ?_⟩
  · simp only [List.mem_map]; rintro _ ⟨b, hb, rfl⟩; exact hI (h.boxIn b hb)
  · intro n hn; simp only [List.mem_map]; rintro _ ⟨b, hb, rfl⟩; exact hS (h.sqBox n hn b hb)
  · exact List.pairwise_map.2 (h.boxBox.imp hS)

theorem rel_map {B : List Box} {L : Multiset (ℝ × ℝ)} (f : Box → Box) (hf : ∀ b s, HasSize b s → HasSize (f b) s)
    (h : Multiset.Rel HasSize (B : Multiset Box) L) : Multiset.Rel HasSize ((B.map f : List Box) : Multiset Box) L := by
  rw [← Multiset.map_coe, Multiset.rel_map_left]
  exact h.mono fun b _ s _ hs => hf b s hs

/-- A filling can be put in any box of the same size. -/
theorem Fill.placed {w h A L} (hF : Fill w h A L) (C : Box) (hC : HasSize C (w, h)) :
    ∃ p B, Placed C A p B ∧ Multiset.Rel HasSize (B : Multiset Box) L := by
  obtain ⟨_, p, B, hp, hr⟩ := hF
  rcases hC with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hp.shift C.x C.y
    refine ⟨fun n => ((p n).1 + C.x, (p n).2 + C.y), _, ?_,
      rel_map (MeirMoser.shift C.x C.y) (fun _ _ => HasSize.shift _ _) hr⟩
    simp only [shift, zero_add] at this
    obtain ⟨x, y, w', h'⟩ := C
    simp only at h1 h2; subst h1; subst h2; exact this
  · have := hp.flip.shift C.x C.y
    refine ⟨fun n => ((p n).2 + C.x, (p n).1 + C.y), _, ?_, rel_map (MeirMoser.shift C.x C.y) (fun _ _ => HasSize.shift _ _)
      (rel_map MeirMoser.flip (fun _ _ => HasSize.flip) hr)⟩
    simp only [shift, flip, zero_add] at this
    obtain ⟨x, y, w', h'⟩ := C
    simp only at h1 h2; subst h1; subst h2; exact this

theorem Fill.swap {w h A L} (hF : Fill w h A L) : Fill h w A L :=
  ⟨by rw [mul_comm]; exact hF.1, hF.placed ⟨0, 0, h, w⟩ (Or.inr ⟨rfl, rfl⟩)⟩

/-- Fill one box of a state. -/
theorem Fill.move {w h A L} (hF : Fill w h A L) (R : Multiset (ℝ × ℝ)) : Move ((w, h) ::ₘ R) A (L + R) := by
  classical
  refine ⟨by rw [area_cons, area_add, hF.1]; ring, fun C U p B hU hp hr => ?_⟩
  obtain ⟨b, B0, hb, hr0, hB⟩ := Multiset.rel_cons_right.1 hr
  obtain ⟨l0, rfl⟩ := Quot.exists_rep B0
  have hperm : B.Perm (b :: l0) := Multiset.coe_eq_coe.1 (by simpa using hB)
  have hin : ∀ c ∈ b :: l0, In c C := fun c hc => hp.boxIn c (hperm.mem_iff.2 hc)
  have hsb : ∀ n ∈ U, ∀ c ∈ b :: l0, Sep (sq n (p n)) c := fun n hn c hc => hp.sqBox n hn c (hperm.mem_iff.2 hc)
  have hpw : (b :: l0).Pairwise Sep := (hperm.pairwise_iff (fun h => h.symm)).1 hp.boxBox
  obtain ⟨hpb, hp0⟩ := List.pairwise_cons.1 hpw
  obtain ⟨q, D, hq, hrD⟩ := hF.placed b hb
  have hUA : ∀ n ∈ A, n ∉ U := fun n hn hn' => (Finset.disjoint_left.1 hU hn') hn
  have hbC : In b C := hin b (by simp)
  have eU : ∀ n ∈ U, (if n ∈ U then p n else q n) = p n := fun n hn => ite_eq_left hn
  have eA : ∀ n ∈ A, (if n ∈ U then p n else q n) = q n := fun n hn => ite_eq_right (hUA n hn)
  have hrefl : ∀ a : Box, In a a := fun a => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨fun n => if n ∈ U then p n else q n, D ++ l0, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun n hn => eU n hn⟩
  · intro n hn
    rcases Finset.mem_union.1 hn with h | h
    · simp only [eU n h]; exact hp.sqIn n h
    · simp only [eA n h]; exact (hq.sqIn n h).trans hbC
  · intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact (hq.boxIn c h).trans hbC
    · exact hin c (List.mem_cons_of_mem _ h)
  · intro m hm n hn hmn
    rcases Finset.mem_union.1 hm with h | h <;> rcases Finset.mem_union.1 hn with k | k
    · simp only [eU m h, eU n k]; exact hp.sqSq m h n k hmn
    · simp only [eU m h, eA n k]; exact (hsb m h b (by simp)).mono (hrefl _) (hq.sqIn n k)
    · simp only [eA m h, eU n k]; exact ((hsb n k b (by simp)).mono (hrefl _) (hq.sqIn m h)).symm
    · simp only [eA m h, eA n k]; exact hq.sqSq m h n k hmn
  · intro n hn c hc
    rcases Finset.mem_union.1 hn with h | h <;> rcases List.mem_append.1 hc with k | k
    · simp only [eU n h]; exact (hsb n h b (by simp)).mono (hrefl _) (hq.boxIn c k)
    · simp only [eU n h]; exact hsb n h c (List.mem_cons_of_mem _ k)
    · simp only [eA n h]; exact hq.sqBox n h c k
    · simp only [eA n h]; exact (hpb c k).mono (hq.sqIn n h) (hrefl _)
  · exact List.pairwise_append.2 ⟨hq.boxBox, hp0, fun c hc d hd => (hpb d hd).mono (hq.boxIn c hc) (hrefl _)⟩
  · rw [← Multiset.coe_add]; exact Multiset.Rel.add hrD (by simpa using hr0)

/-- Change the order of the two sides of a free box. -/
theorem Move.swap (w h : ℝ) (R) : Move ((w, h) ::ₘ R) ∅ ((h, w) ::ₘ R) := by
  refine ⟨by simp [mul_comm], fun C U p B _ hp hr => ⟨p, B, by simpa using hp, ?_, fun _ _ => rfl⟩⟩
  obtain ⟨b, B0, hb, hr0, hB⟩ := Multiset.rel_cons_right.1 hr
  exact Multiset.rel_cons_right.2 ⟨b, B0, by unfold HasSize at *; tauto, hr0, hB⟩

/-- Cut a box in two. -/
theorem Fill.cut {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Fill (u + v) h ∅ {(u, h), (v, h)} := by
  refine ⟨by simp; ring, fun _ => (0, 0), [⟨0, 0, u, h⟩, ⟨u, 0, v, h⟩], ⟨by simp, ?_, by simp, by simp, ?_⟩, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · simp [Sep]
  · exact Multiset.rel_cons_right.2 ⟨_, _, Or.inl ⟨rfl, rfl⟩,
      Multiset.rel_cons_right.2 ⟨_, _, Or.inl ⟨rfl, rfl⟩, Multiset.Rel.zero, rfl⟩, rfl⟩

/-- Put the square `n` in a box of its size. -/
theorem Fill.square (n : ℕ) : Fill (1 / n) (1 / n) {n} 0 := by
  refine ⟨by simp [sqArea]; ring, fun _ => (0, 0), [], ⟨?_, by simp, ?_, by simp, by simp⟩, Multiset.Rel.zero⟩
  · intro m hm; rw [Finset.mem_singleton.1 hm]; simp [In, MeirMoser.sq]
  · intro m hm k hk e; exact absurd ((Finset.mem_singleton.1 hm).trans (Finset.mem_singleton.1 hk).symm) e

/-- Put the square `n` at the end of a row `W × H`: a gap above it and a shorter row are left. -/
theorem Move.place (n : ℕ) {W H : ℝ} (hW : 1 / (n : ℝ) ≤ W) (hH : 1 / (n : ℝ) ≤ H) (R) :
    Move ((W, H) ::ₘ R) {n} ((W - 1 / n, H) ::ₘ (1 / (n : ℝ), H - 1 / n) ::ₘ R) := by
  have hn : (0 : ℝ) ≤ 1 / n := by positivity
  have a1 := (Fill.cut (h := H) hn (sub_nonneg.2 hW)).move R
  have a2 := (Fill.cut (h := 1 / (n : ℝ)) hn (sub_nonneg.2 hH)).swap.move ((W - 1 / n, H) ::ₘ R)
  have a3 := (Fill.square n).move ((H - 1 / n, 1 / (n : ℝ)) ::ₘ (W - 1 / n, H) ::ₘ R)
  have a4 := Move.swap (H - 1 / n) (1 / (n : ℝ)) ((W - 1 / n, H) ::ₘ R)
  rw [add_sub_cancel] at a1 a2
  have b1 : Move ((W, H) ::ₘ R) ∅ ((1 / (n : ℝ), H) ::ₘ (W - 1 / n, H) ::ₘ R) := by
    convert a1 using 1; simp [← Multiset.singleton_add, add_assoc]
  have b2 : Move ((1 / (n : ℝ), H) ::ₘ (W - 1 / n, H) ::ₘ R) ∅
      ((1 / (n : ℝ), 1 / (n : ℝ)) ::ₘ (H - 1 / n, 1 / (n : ℝ)) ::ₘ (W - 1 / n, H) ::ₘ R) := by
    convert a2 using 1; simp [← Multiset.singleton_add, add_assoc]
  have b3 : Move ((1 / (n : ℝ), 1 / (n : ℝ)) ::ₘ (H - 1 / n, 1 / (n : ℝ)) ::ₘ (W - 1 / n, H) ::ₘ R) {n}
      ((H - 1 / n, 1 / (n : ℝ)) ::ₘ (W - 1 / n, H) ::ₘ R) := by simpa using a3
  have := ((b1.trans b2 (by simp)).trans b3 (by simp)).trans a4 (by simp)
  rw [Multiset.cons_swap]
  simpa using this

/-- An infinite chain of moves that places every `n ≥ 2` exactly once gives a packing. -/
theorem packing_of_chain (a b : ℝ) (S : ℕ → Multiset (ℝ × ℝ)) (A : ℕ → Finset ℕ) (h0 : S 0 = {(a, b)})
    (hS : ∀ i, Move (S i) (A i) (S (i + 1))) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ∀ n, 2 ≤ n → ∃ i, n ∈ A i) : ∃ x y : ℕ → ℝ,
    (∀ n, 2 ≤ n → 0 ≤ x n ∧ x n + 1 / n ≤ a ∧ 0 ≤ y n ∧ y n + 1 / n ≤ b) ∧
    ∀ m n, 2 ≤ m → 2 ≤ n → m ≠ n →
      x m + 1 / m ≤ x n ∨ x n + 1 / n ≤ x m ∨ y m + 1 / m ≤ y n ∨ y n + 1 / n ≤ y m := by
  classical
  let C : Box := ⟨0, 0, a, b⟩
  let U : ℕ → Finset ℕ := fun i => (Finset.range i).biUnion A
  have hU : ∀ i, U (i + 1) = U i ∪ A i := fun i => by
    simp only [U, Finset.range_add_one, Finset.biUnion_insert]; exact Finset.union_comm _ _
  have hd : ∀ i, Disjoint (U i) (A i) := fun i => by
    simp only [U, Finset.disjoint_biUnion_left]
    exact fun j hj => hA (Finset.mem_range.1 hj).ne
  let St : ℕ → Type := fun i => {q : (ℕ → ℝ × ℝ) × List Box // Placed C (U i) q.1 q.2 ∧ Multiset.Rel HasSize (q.2 : Multiset Box) (S i)}
  have step : ∀ i (q : St i), ∃ q' : St (i + 1), ∀ n ∈ U i, q'.1.1 n = q.1.1 n := fun i q => by
    obtain ⟨p', B', h1, h2, h3⟩ := (hS i).2 C (U i) q.1.1 q.1.2 (hd i) q.2.1 q.2.2
    exact ⟨⟨(p', B'), by rw [hU]; exact h1, h2⟩, h3⟩
  have start : St 0 := ⟨(fun _ => (0, 0), [C]), ⟨by simp [U], by simp [In], by simp [U], by simp [U], by simp⟩, by
    rw [h0]; exact Multiset.rel_cons_right.2 ⟨_, _, Or.inl ⟨rfl, rfl⟩, Multiset.Rel.zero, rfl⟩⟩
  choose f hf using step
  let q : ∀ i, St i := fun i => Nat.rec start (fun i s => f i s) i
  have hq : ∀ i, ∀ n ∈ U i, (q (i + 1)).1.1 n = (q i).1.1 n := fun i => hf i (q i)
  have mono : ∀ i k, U i ⊆ U (i + k) := fun i k => Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
  have hst : ∀ i k, ∀ n ∈ U i, (q (i + k)).1.1 n = (q i).1.1 n := by
    intro i k n hn
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih]; exact hq (i + k) n (mono i k hn)
  have hex : ∀ n, 2 ≤ n → ∃ i, n ∈ U i := fun n hn => by
    obtain ⟨i, hi⟩ := hc n hn
    exact ⟨i + 1, by rw [hU]; exact Finset.mem_union_right _ hi⟩
  choose! t ht using hex
  let P : ℕ → ℝ × ℝ := fun n => (q (t n)).1.1 n
  have hP : ∀ n, 2 ≤ n → ∀ k, (q (t n + k)).1.1 n = P n := fun n hn k => hst (t n) k n (ht n hn)
  refine ⟨fun n => (P n).1, fun n => (P n).2, fun n hn => ?_, fun m n hm hn hmn => ?_⟩
  · have := (q (t n)).2.1.sqIn n (ht n hn)
    simpa [In, MeirMoser.sq, C, P] using this
  · have h1 : n ∈ U (t m + t n) := by rw [add_comm]; exact mono _ _ (ht n hn)
    have := (q (t m + t n)).2.1.sqSq m (mono _ _ (ht m hm)) n h1 hmn
    rw [hP m hm, add_comm (t m), hP n hn] at this
    simpa [Sep, MeirMoser.sq] using this

end MeirMoser
