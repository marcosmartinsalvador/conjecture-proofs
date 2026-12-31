import conjectures.polyomino_upper_procedure.Statement

/-! Connected sets of cells: moves, translations, size. -/

namespace KlarnerRivest

theorem Adj.symm {a b : Cell} (h : Adj a b) : Adj b a := by
  unfold Adj at *; rw [abs_sub_comm b.1, abs_sub_comm b.2]; exact h

theorem Adj.le {a b : Cell} (h : Adj a b) : |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1 := by
  unfold Adj at h; have := abs_nonneg (a.1 - b.1); have := abs_nonneg (a.2 - b.2)
  constructor <;> omega

/-- `b` can be reached from `a` inside `X`. -/
abbrev Reach (X : Finset Cell) : Cell → Cell → Prop := Relation.ReflTransGen fun u v => Adj u v ∧ v ∈ X

theorem Reach.mem {X : Finset Cell} {a b : Cell} (h : Reach X a b) (ha : a ∈ X) : b ∈ X := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, h⟩
  · exact h ▸ ha
  · exact h.2

theorem Reach.symm {X : Finset Cell} {a b : Cell} (h : Reach X a b) (ha : a ∈ X) : Reach X b a := by
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact .head ⟨h2.1.symm, Reach.mem h1 ha⟩ ih

theorem Reach.mono {X Y : Finset Cell} (hXY : X ⊆ Y) {a b : Cell} (h : Reach X a b) : Reach Y a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, hXY h.2⟩) _ _ h

/-- A function that changes by at most one at each move takes all values between. -/
theorem Reach.between {X : Finset Cell} {a b : Cell} (h : Reach X a b) (ha : a ∈ X) (f : Cell → ℤ)
    (hf : ∀ u v, Adj u v → f v ≤ f u + 1) (j : ℤ) (h1 : f a ≤ j) (h2 : j ≤ f b) :
    ∃ c ∈ X, f c = j := by
  induction h with
  | refl => exact ⟨a, ha, by omega⟩
  | @tail b c h3 h4 ih =>
    rcases le_or_gt j (f b) with h | h
    · exact ih h
    · exact ⟨c, h4.2, by have := hf _ _ h4.1; omega⟩

theorem connected_of_reach {X : Finset Cell} {a : Cell} (ha : a ∈ X) (h : ∀ b ∈ X, Reach X a b) :
    Connected X := fun b hb c hc => (Reach.symm (h b hb) ha).trans (h c hc)

theorem Connected.insert {X : Finset Cell} (h : Connected X) {a v : Cell} (ha : a ∈ X) (hv : Adj a v) :
    Connected (insert v X) := by
  refine connected_of_reach (a := a) (by simp [ha]) fun b hb => ?_
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact .single ⟨hv, by simp⟩
  · exact Reach.mono (Finset.subset_insert _ _) (h a ha b hb)

theorem Connected.image {X : Finset Cell} (h : Connected X) (g : Cell → Cell)
    (hg : ∀ u v, Adj u v → Adj (g u) (g v)) : Connected (X.image g) := by
  intro a' ha' b' hb'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
  exact Relation.ReflTransGen.lift g (fun u v h => ⟨hg _ _ h.1, Finset.mem_image_of_mem _ h.2⟩) _ _ (h a ha b hb)

/-- The translate of `X` by `t`. -/
def tr (t : Cell) (X : Finset Cell) : Finset Cell := X.image (· + t)

theorem mem_tr {t : Cell} {X : Finset Cell} {c : Cell} : c ∈ tr t X ↔ c - t ∈ X := by
  simp only [tr, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨c - t, h, by abel⟩

theorem adj_add {u v : Cell} (t : Cell) (h : Adj u v) : Adj (u + t) (v + t) := by
  unfold Adj at *; simpa using h

theorem Connected.tr {X : Finset Cell} (h : Connected X) (t : Cell) : Connected (tr t X) :=
  h.image _ fun _ _ => adj_add t

theorem card_tr (t : Cell) (X : Finset Cell) : (tr t X).card = X.card :=
  Finset.card_image_of_injective _ (add_left_injective t)

theorem tr_tr (s t : Cell) (X : Finset Cell) : tr s (tr t X) = tr (s + t) X := by
  ext c; simp only [mem_tr, sub_sub]

theorem tr_union (t : Cell) (X Y : Finset Cell) : tr t (X ∪ Y) = tr t X ∪ tr t Y := Finset.image_union ..

/-- Two placed translates are the same. -/
theorem placed_unique {X : Finset Cell} {t : Cell} (h1 : Placed X) (h2 : Placed (tr t X)) : t = 0 := by
  have a := h2.2.2 t (mem_tr.2 (by rw [sub_self]; exact h1.2.1))
  have b := h1.2.2 (0 - t) (mem_tr.1 h2.2.1)
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at b
  ext <;> simp <;> omega

/-- Every connected set has a placed translate; the translation starts from a cell of the set. -/
theorem exists_placed {X : Finset Cell} (h : Connected X) (hne : X.Nonempty) :
    ∃ v ∈ X, Placed (tr (-v) X) := by
  obtain ⟨v, hv, hm⟩ := X.exists_min_image (fun c => toLex (c.2, c.1)) hne
  refine ⟨v, hv, h.tr _, mem_tr.2 (by rw [sub_neg_eq_add]; show (0 : Cell) + v ∈ X; rwa [zero_add]), fun c hc => ?_⟩
  have := hm _ (mem_tr.1 hc)
  rw [Prod.Lex.le_iff] at this
  simp at this
  omega

/-- The largest difference of a coordinate between two cells of `X`. -/
def D (X : Finset Cell) : ℕ :=
  (X ×ˢ X).sup fun p => max (p.1.1 - p.2.1).natAbs (p.1.2 - p.2.2).natAbs

/-- The larger difference of a coordinate. -/
def ds (a b : Cell) : ℕ := max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

theorem ds_le {X : Finset Cell} {a b : Cell} (ha : a ∈ X) (hb : b ∈ X) : ds a b ≤ D X :=
  Finset.le_sup (f := fun p : Cell × Cell => max (p.1.1 - p.2.1).natAbs (p.1.2 - p.2.2).natAbs)
    (b := (a, b)) (by simp [ha, hb])

theorem exists_ds {X : Finset Cell} (h : X.Nonempty) : ∃ a ∈ X, ∃ b ∈ X, ds a b = D X := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := Finset.exists_mem_eq_sup (X ×ˢ X) (h.product h)
    fun p => max (p.1.1 - p.2.1).natAbs (p.1.2 - p.2.2).natAbs
  rw [Finset.mem_product] at h1
  exact ⟨a, h1.1, b, h1.2, h2.symm⟩

theorem D_mono {X Y : Finset Cell} (h : X ⊆ Y) : D X ≤ D Y :=
  Finset.sup_mono (Finset.product_subset_product h h)

theorem D_tr (t : Cell) {X : Finset Cell} : D (tr t X) = D X := by
  have key : ∀ (t : Cell) (X : Finset Cell), D (tr t X) ≤ D X := by
    intro t X
    refine Finset.sup_le fun p hp => ?_
    rw [Finset.mem_product, mem_tr, mem_tr] at hp
    have := ds_le hp.1 hp.2
    simpa [ds] using this
  refine le_antisymm (key t X) ?_
  have := key (-t) (tr t X)
  rw [tr_tr] at this
  simpa [tr] using this

/-- The placed polyominoes of size between `2 ^ k` and `2 ^ (k + 1)`. -/
def Cl (k : ℕ) : Set (Finset Cell) := {X | Placed X ∧ 2 ^ k ≤ D X ∧ D X < 2 ^ (k + 1)}

theorem Cl_finite (k : ℕ) : (Cl k).Finite := by
  let M : ℤ := 2 ^ (k + 1)
  refine Set.Finite.subset (Finset.finite_toSet (Finset.powerset (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M))) ?_
  rintro X ⟨h1, -, h2⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro c hc
  have h := ds_le hc h1.2.1
  have h3 : ((D X : ℕ) : ℤ) < M := by simp only [M]; exact_mod_cast h2
  simp only [ds, sub_zero] at h
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

/-- The same as a finite set. -/
noncomputable def ClF (k : ℕ) : Finset (Finset Cell) := (Cl_finite k).toFinset

theorem mem_ClF {k : ℕ} {X : Finset Cell} : X ∈ ClF k ↔ Placed X ∧ 2 ^ k ≤ D X ∧ D X < 2 ^ (k + 1) := by
  simp [ClF, Cl]

theorem Placed.nonempty {X : Finset Cell} (h : Placed X) : X.Nonempty := ⟨_, h.2.1⟩

end KlarnerRivest
