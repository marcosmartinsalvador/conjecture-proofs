import conjectures.polyomino_upper_procedure.Shapes
import conjectures.polyomino_upper_procedure.End

/-! A placed polyomino of size `D` gives at least `D` rooted sets with two cells more (up to four symmetries). -/

namespace KlarnerRivest
open scoped ENNReal

/-- The first cells of the rows for which the row below does not start further to the left. -/
def E (Z : Finset Cell) : Finset Cell :=
  Z.filter fun u => ∀ c ∈ Z, c.2 = u.2 ∨ c.2 = u.2 - 1 → u.1 ≤ c.1

/-- `Z` moved so that `u` comes to `(2, 0)`, with the cells `(0, 0)` and `(1, 0)`. -/
def Y (Z : Finset Cell) (u : Cell) : Finset Cell := insert (0, 0) (insert (1, 0) (tr ((2, 0) - u) Z))

theorem mem_E {Z : Finset Cell} {u : Cell} :
    u ∈ E Z ↔ u ∈ Z ∧ ∀ c ∈ Z, c.2 = u.2 ∨ c.2 = u.2 - 1 → u.1 ≤ c.1 := Finset.mem_filter

theorem low {Z : Finset Cell} {u : Cell} (hu : u ∈ E Z) {c : Cell} (hc : c ∈ tr ((2, 0) - u) Z)
    (h : c.2 = 0 ∨ c.2 = -1) : 2 ≤ c.1 := by
  have := (mem_E.1 hu).2 _ (mem_tr.1 hc)
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  omega

theorem Y_notMem {Z : Finset Cell} {u : Cell} (hu : u ∈ E Z) :
    (0, 0) ∉ insert (1, 0) (tr ((2, 0) - u) Z) ∧ (1, 0) ∉ tr ((2, 0) - u) Z := by
  constructor
  · rw [Finset.mem_insert, not_or]
    exact ⟨by simp, fun h => by have := low hu h (Or.inl rfl); simp at this⟩
  · exact fun h => by have := low hu h (Or.inl rfl); simp at this

theorem Y_card {Z : Finset Cell} {u : Cell} (hu : u ∈ E Z) : (Y Z u).card = Z.card + 2 := by
  rw [Y, Finset.card_insert_of_notMem (Y_notMem hu).1, Finset.card_insert_of_notMem (Y_notMem hu).2, card_tr]

theorem Y_back {Z : Finset Cell} {u : Cell} (hu : u ∈ E Z) :
    ((Y Z u).erase (0, 0)).erase (1, 0) = tr ((2, 0) - u) Z := by
  rw [Y, Finset.erase_insert (Y_notMem hu).1, Finset.erase_insert (Y_notMem hu).2]

theorem Y_rooted {Z : Finset Cell} (hZ : Connected Z) {u : Cell} (hu : u ∈ E Z) : Rooted (Y Z u) := by
  have h2 : ((2, 0) : Cell) ∈ tr ((2, 0) - u) Z := mem_tr.2 (by simpa using (mem_E.1 hu).1)
  refine ⟨((hZ.tr _).insert h2 (v := (1, 0)) (by simp [Adj])).insert (a := (1, 0)) (by simp) (by simp [Adj]),
    by simp [Y], ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Y, Finset.mem_insert, not_or]
    refine ⟨by simp, by simp, fun h => ?_⟩
    have := low hu h (by simp)
    simp at this

/-- The four symmetries. -/
def flip : Cell ≃+ Cell :=
  { toFun := fun c => (c.1, -c.2), invFun := fun c => (c.1, -c.2), left_inv := fun c => by simp,
    right_inv := fun c => by simp, map_add' := fun a b => by ext <;> simp; ring }

def swap : Cell ≃+ Cell := AddEquiv.prodComm

def Sym (g : Cell ≃+ Cell) : Prop := ∀ u v, Adj u v → Adj (g u) (g v)

theorem sym_flip : Sym flip := by
  intro u v h; simp only [Adj, flip] at *
  show |u.1 - v.1| + |-u.2 - -v.2| = 1
  rw [← h, ← abs_neg (-u.2 - -v.2)]; congr 2; ring

theorem sym_swap : Sym swap := by
  intro u v h; unfold Adj at *
  show |u.2 - v.2| + |u.1 - v.1| = 1
  rw [← h, add_comm]

/-- For one symmetry: the rooted sets are different, so there are as many closed words. -/
theorem one_sym {g : Cell ≃+ Cell} (hg : Sym g) (P : Finset (Finset Cell)) (hP : ∀ X ∈ P, Placed X) {N : ℕ}
    (hN : ∀ X ∈ P, X.card + 2 ≤ N) (y : ℝ≥0∞) :
    ∑ X ∈ P, ((E (X.image g)).card : ℝ≥0∞) * y ^ (X.card + 2) ≤ G N y := by
  classical
  have hr : ∀ p ∈ P.sigma fun X => E (X.image g), Rooted (Y (p.1.image g) p.2) := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    exact Y_rooted ((hP _ hp.1).1.image g hg) hp.2
  choose! W hW using fun X (h : Rooted X) => rooted_word h
  have hcard : ∀ X : Finset Cell, (X.image g).card = X.card := fun X =>
    Finset.card_image_of_injective _ g.injective
  have hinj : Set.InjOn (fun p : (_ : Finset Cell) × Cell => W (Y (p.1.image g) p.2))
      (P.sigma fun X => E (X.image g) : Finset _) := by
    rintro ⟨X, u⟩ hp ⟨X', u'⟩ hp' e
    have r := hr _ hp
    have r' := hr _ hp'
    rw [Finset.mem_coe, Finset.mem_sigma] at hp hp'
    have e1 : Y (X.image g) u = Y (X'.image g) u' := by
      rw [← (hW _ r).2.2, ← (hW _ r').2.2]; exact congrArg _ e
    have e2 := Y_back hp.2
    rw [e1, Y_back hp'.2] at e2
    have e3 : X' = tr (g.symm (u' - u)) X := by
      ext c
      rw [mem_tr]
      have h1 : c ∈ X' ↔ g c + ((2, 0) - u') ∈ tr ((2, 0) - u') (X'.image g) := by
        rw [mem_tr, add_sub_cancel_right, Finset.mem_image]
        exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨d, hd, h⟩ => g.injective h ▸ hd⟩
      rw [h1, e2, mem_tr, Finset.mem_image]
      constructor
      · rintro ⟨d, hd, h⟩
        have : d = c - g.symm (u' - u) := by
          apply g.injective
          rw [h, map_sub, g.apply_symm_apply]; abel
        exact this ▸ hd
      · intro h
        exact ⟨_, h, by rw [map_sub, g.apply_symm_apply]; abel⟩
    have e4 := placed_unique (hP _ hp.1) (e3 ▸ hP _ hp'.1)
    have e5 : u' = u := by
      have := congrArg g e4
      rw [g.apply_symm_apply, map_zero, sub_eq_zero] at this; exact this
    subst e5
    have : X' = X := by rw [e3, e4]; simp [tr]
    subst this; rfl
  calc ∑ X ∈ P, ((E (X.image g)).card : ℝ≥0∞) * y ^ (X.card + 2)
      = ∑ p ∈ P.sigma fun X => E (X.image g), y ^ (p.1.card + 2) := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun X _ => by dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p ∈ P.sigma fun X => E (X.image g), y ^ (W (Y (p.1.image g) p.2)).length := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have := hr p hp
        rw [Finset.mem_sigma] at hp
        rw [(hW _ this).2.1, Y_card hp.2, hcard]
    _ = ∑ w ∈ (P.sigma fun X => E (X.image g)).image fun p => W (Y (p.1.image g) p.2), y ^ w.length :=
        (Finset.sum_image (f := fun w : List L => y ^ w.length) hinj).symm
    _ ≤ G N y := by
        refine Finset.sum_le_sum_of_subset fun w hw => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
        have h := hW _ (hr p hp)
        rw [Finset.mem_sigma] at hp
        exact mem_CF.2 ⟨by rw [h.2.1, Y_card hp.2, hcard]; exact hN _ hp.1, h.1⟩

/-- Rows from `a` to `b`: each is counted for `Z` or for its mirror image. -/
theorem rows {Z : Finset Cell} (hZ : Connected Z) {a b : Cell} (ha : a ∈ Z) (hb : b ∈ Z) :
    (b.2 - a.2).natAbs ≤ (E Z).card + (E (Z.image flip)).card := by
  classical
  wlog h : a.2 ≤ b.2 generalizing a b
  · have := this hb ha (by omega); rwa [← Int.natAbs_neg, neg_sub] at this
  have row : ∀ j, a.2 ≤ j → j ≤ b.2 → ∃ u ∈ Z, u.2 = j ∧ ∀ c ∈ Z, c.2 = j → u.1 ≤ c.1 := by
    intro j h1 h2
    obtain ⟨c, hc, hj⟩ := Reach.between (hZ a ha b hb) ha (fun c => c.2)
      (fun u v h => by have := h.le.2; rw [abs_le] at this; omega) j h1 h2
    obtain ⟨u, hu, hm⟩ := (Z.filter fun c => c.2 = j).exists_min_image (fun c => c.1) ⟨c, by simp [hc, hj]⟩
    simp only [Finset.mem_filter] at hu hm
    exact ⟨u, hu.1, hu.2, fun c hc hj => hm c ⟨hc, hj⟩⟩
  have hsub : Finset.Ioc a.2 b.2 ⊆ (E Z).image (fun u => u.2) ∪ (E (Z.image flip)).image fun u => 1 - u.2 := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    obtain ⟨u, hu, hj1, hum⟩ := row j (by omega) (by omega)
    obtain ⟨v, hv, hj2, hvm⟩ := row (j - 1) (by omega) (by omega)
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_or_gt u.1 v.1 with h | h
    · refine Or.inl ⟨u, mem_E.2 ⟨hu, fun c hc h' => ?_⟩, hj1⟩
      rcases h' with h' | h'
      · exact hum c hc (by omega)
      · exact h.trans (hvm c hc (by omega))
    · refine Or.inr ⟨flip v, mem_E.2 ⟨Finset.mem_image_of_mem _ hv, fun c hc h' => ?_⟩, ?_⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        change -d.2 = -v.2 ∨ -d.2 = -v.2 - 1 at h'
        change v.1 ≤ d.1
        rcases h' with h' | h'
        · exact hvm d hd (by omega)
        · exact h.le.trans (hum d hd (by omega))
      · change 1 - -v.2 = j; omega
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Int.card_Ioc] at this
  have := Finset.card_image_le (s := E Z) (f := fun u => u.2)
  have := Finset.card_image_le (s := E (Z.image flip)) (f := fun u => 1 - u.2)
  omega

theorem D_le {X : Finset Cell} (hX : Placed X) :
    D X ≤ (E (X.image (AddEquiv.refl Cell))).card + (E (X.image flip)).card +
      ((E (X.image swap)).card + (E (X.image (swap.trans flip))).card) := by
  obtain ⟨a, ha, b, hb, h⟩ := exists_ds hX.nonempty
  have e1 : X.image (AddEquiv.refl Cell) = X := by ext c; simp
  have e2 : X.image (swap.trans flip) = (X.image swap).image flip := by rw [Finset.image_image]; rfl
  rw [e1, e2, ← h, ds]
  have h1 := rows hX.1 hb ha
  have h2 := rows (hX.1.image swap sym_swap) (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem swap ha)
  change (a.1 - b.1).natAbs ≤ _ at h2
  omega

/-- **Closed twigs against sizes.** -/
theorem size_le (P : Finset (Finset Cell)) (hP : ∀ X ∈ P, Placed X) {N : ℕ}
    (hN : ∀ X ∈ P, X.card + 2 ≤ N) (y : ℝ≥0∞) :
    ∑ X ∈ P, (D X : ℝ≥0∞) * y ^ (X.card + 2) ≤ 4 * G N y := by
  have h1 := one_sym (g := AddEquiv.refl Cell) (fun _ _ h => h) P hP hN y
  have h2 := one_sym sym_flip P hP hN y
  have h3 := one_sym sym_swap P hP hN y
  have h4 := one_sym (g := swap.trans flip) (fun _ _ h => sym_flip _ _ (sym_swap _ _ h)) P hP hN y
  calc _ ≤ ∑ X ∈ P, ((((E (X.image (AddEquiv.refl Cell))).card : ℝ≥0∞) * y ^ (X.card + 2) +
          ((E (X.image flip)).card : ℝ≥0∞) * y ^ (X.card + 2)) +
          (((E (X.image swap)).card : ℝ≥0∞) * y ^ (X.card + 2) +
          ((E (X.image (swap.trans flip))).card : ℝ≥0∞) * y ^ (X.card + 2))) := by
        refine Finset.sum_le_sum fun X hX => ?_
        rw [← add_mul, ← add_mul, ← add_mul]
        exact mul_le_mul_left (by exact_mod_cast D_le (hP X hX)) _
    _ ≤ (G N y + G N y) + (G N y + G N y) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = _ := by ring

/-- There are at most `5 ^ n` polyominoes with `n` cells. -/
theorem t_le (n : ℕ) : t n ≤ 5 ^ n := by
  classical
  have hr : ∀ X, Placed X → Rooted X := by
    intro X h
    refine ⟨h.1, h.2.1, ?_, ?_, ?_, ?_⟩ <;> intro hc <;> have := h.2.2 _ hc <;> simp at this
  choose! W hW using fun X (h : Rooted X) => rooted_word h
  have h1 : t n ≤ {w : List L | w.length = n}.encard := by
    refine Set.encard_le_encard_of_injOn (f := W) (fun X hX => ?_) fun X hX X' hX' e => ?_
    · exact ((hW X (hr X hX.1)).2.1).trans hX.2
    · rw [← (hW X (hr X hX.1)).2.2, ← (hW X' (hr X' hX'.1)).2.2, e]
  have h2 : {w : List L | w.length = n}.encard = 5 ^ n := by
    change ENat.card (List.Vector L n) = _
    rw [ENat.card_eq_coe_fintype_card, card_vector]
    have : Fintype.card L = 5 := rfl
    rw [this]; push_cast; rfl
  exact h1.trans h2.le

theorem theta_ne_top : θ ≠ ⊤ := by
  have : θ ≤ 5 := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have h1 : ((t n : ℕ∞) : ℝ≥0∞) ≤ 5 ^ n := by exact_mod_cast ENat.toENNReal_le.2 (t_le n)
    calc _ ≤ ((5 : ℝ≥0∞) ^ n) ^ (1 / (n : ℝ)) := ENNReal.rpow_le_rpow h1 (by positivity)
      _ = 5 := by rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]
  exact (this.trans_lt (by simp)).ne

end KlarnerRivest
