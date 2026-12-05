import conjectures.schwartz_eisenstein_isoperimetric.Main
import conjectures.schwartz_eisenstein_isoperimetric.Statement

/-!
# Attainment: the two-sided colouring of `𝒯(n)` has exactly `3n` folds

The plane is tiled by the big triangles of side `n`. A unit face is black if it lies in a
big up triangle: with `rx = x mod n`, `ry = y mod n`, the up face `(x, y, false)` is black
iff `rx + ry + 1 ≤ n`, the down face `(x, y, true)` iff `rx + ry + 2 ≤ n`. The colouring is
invariant under `G_(n,0)`, good, and every fold class is the class of one of the `3n` unit
edges on the sides of the big triangle with corners `0`, `n`, `nα`.
-/

namespace Schwartz

/-- The colour of a face of `𝒯` in the two-sided colouring with big triangles of side `N`. -/
def attainColF (N : ℤ) (f : FIdx) : Bool :=
  if f.2.2 = false then decide (f.1 % N + f.2.1 % N + 1 ≤ N)
  else decide (f.1 % N + f.2.1 % N + 2 ≤ N)

theorem attain_emod_eq {N a r : ℤ} (q : ℤ) (h0 : 0 ≤ r) (h1 : r < N) (h : a = r + N * q) :
    a % N = r := by
  subst h
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem attain_emod_pred {N : ℤ} (hN : 0 < N) (x : ℤ) :
    ((x - 1) % N = x % N - 1 ∧ 1 ≤ x % N) ∨ ((x - 1) % N = N - 1 ∧ x % N = 0) := by
  have hx := Int.emod_add_mul_ediv x N
  have h0 := Int.emod_nonneg x hN.ne'
  have h1 := Int.emod_lt_of_pos x hN
  by_cases h : 1 ≤ x % N
  · left
    exact ⟨attain_emod_eq (x / N) (by omega) (by omega) (by linear_combination (-1 : ℤ) * hx), h⟩
  · right
    have h' : x % N = 0 := by omega
    exact ⟨attain_emod_eq (x / N - 1) (by omega) (by omega)
      (by linear_combination (-1 : ℤ) * hx + h'), h'⟩

theorem attain_colF_trans (N x y a b : ℤ) (s : Bool) :
    attainColF N (x + N * a, y + N * b, s) = attainColF N (x, y, s) := by
  simp only [attainColF, Int.add_mul_emod_self_left]

theorem attain_colF_rot {N : ℤ} (hN : 0 < N) (f : FIdx) :
    attainColF N (rotF1 f) = attainColF N f := by
  obtain ⟨x, y, s⟩ := f
  have hx := Int.emod_add_mul_ediv x N
  have hy := Int.emod_add_mul_ediv y N
  have hx0 := Int.emod_nonneg x hN.ne'
  have hy0 := Int.emod_nonneg y hN.ne'
  have hx1 := Int.emod_lt_of_pos x hN
  have hy1 := Int.emod_lt_of_pos y hN
  cases s
  · have e : rotF1 (x, y, false) = (-x - y - 1, x, false) := rfl
    rw [e]
    simp only [attainColF, ite_true]
    by_cases h : x % N + y % N + 1 ≤ N
    · have : (-x - y - 1) % N = N - x % N - y % N - 1 :=
        attain_emod_eq (-1 - x / N - y / N) (by omega) (by omega)
          (by linear_combination hx + hy)
      rw [this, decide_eq_decide]
      clear hx hy this
      omega
    · have : (-x - y - 1) % N = 2 * N - x % N - y % N - 1 :=
        attain_emod_eq (-2 - x / N - y / N) (by omega) (by omega)
          (by linear_combination hx + hy)
      rw [this, decide_eq_decide]
      clear hx hy this
      omega
  · have e : rotF1 (x, y, true) = (-x - y - 2, x, true) := rfl
    rw [e]
    simp only [attainColF, Bool.true_eq_false, ite_false]
    by_cases h : x % N + y % N + 2 ≤ N
    · have : (-x - y - 2) % N = N - x % N - y % N - 2 :=
        attain_emod_eq (-1 - x / N - y / N) (by omega) (by omega)
          (by linear_combination hx + hy)
      rw [this, decide_eq_decide]
      clear hx hy this
      omega
    · have : (-x - y - 2) % N = 2 * N - x % N - y % N - 2 :=
        attain_emod_eq (-2 - x / N - y / N) (by omega) (by omega)
          (by linear_combination hx + hy)
      rw [this, decide_eq_decide]
      clear hx hy this
      omega

theorem attain_t_eq (N : ℤ) (v : Pt) :
    emul (emul (2, -1) (N, 0)) v = (N * (2 * v.1 + v.2), N * (v.2 - v.1)) := by
  obtain ⟨v1, v2⟩ := v
  simp only [emul]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem attain_colF_gF {N : ℤ} (hN : 0 < N) {g : GE} (hg : InG (N, 0) g) (f : FIdx) :
    attainColF N (gF g f) = attainColF N f := by
  obtain ⟨v, hv⟩ := hg
  obtain ⟨k, t⟩ := g
  simp only at hv
  rw [attain_t_eq] at hv
  subst hv
  rcases group_fin3_cases k with rfl | rfl | rfl
  · rw [group_gF_0]
    exact attain_colF_trans N f.1 f.2.1 _ _ f.2.2
  · rw [group_gF_1, attain_colF_trans]
    exact attain_colF_rot hN f
  · rw [group_gF_2, attain_colF_trans]
    exact (attain_colF_rot hN (rotF1 f)).trans (attain_colF_rot hN f)

/-- The colour of a finite set of points: black iff it is a black face. -/
noncomputable def attainColS (N : ℤ) (s : Finset Pt) : Bool :=
  @decide (∃ f, s = faceSet f ∧ attainColF N f = true) (Classical.propDecidable _)

theorem attain_colS_iff (N : ℤ) (s : Finset Pt) :
    attainColS N s = true ↔ ∃ f, s = faceSet f ∧ attainColF N f = true := by
  unfold attainColS
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem attain_colS_image {N : ℤ} (hN : 0 < N) {g : GE} (hg : InG (N, 0) g)
    (s : Finset Pt) : attainColS N (s.image (gact g)) = attainColS N s := by
  rw [Bool.eq_iff_iff, attain_colS_iff, attain_colS_iff]
  constructor
  · rintro ⟨f, hf, hc⟩
    refine ⟨gF (ginv g) f, ?_, ?_⟩
    · rw [faceSet_gF, ← hf, group_image_ginv]
    · rw [attain_colF_gF hN (InG_ginv hg)]
      exact hc
  · rintro ⟨f, rfl, hc⟩
    exact ⟨gF g f, (faceSet_gF g f).symm, by rw [attain_colF_gF hN hg]; exact hc⟩

theorem attain_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn

/-- The two-sided colouring of `𝒯(n)`. -/
noncomputable def attainCol (n : ℕ) (hn : 1 ≤ n) : Cell ((n : ℤ), (0 : ℤ)) → Bool :=
  Quot.lift (attainColS (n : ℤ)) (fun s t h => by
    obtain ⟨u, rfl⟩ := h
    have e : rot (emul ((n : ℤ), (0 : ℤ)) u) = gact (rotAt (emul ((n : ℤ), (0 : ℤ)) u)) :=
      funext fun z => (gact_rotAt _ z).symm
    rw [e]
    exact (attain_colS_image (attain_pos hn) (InG_rotAt _ u) s).symm)

theorem attain_col_face (n : ℕ) (hn : 1 ≤ n) (f : FIdx) :
    attainCol n hn (cls _ (faceSet f)) = attainColF (n : ℤ) f := by
  show attainColS (n : ℤ) (faceSet f) = _
  rw [Bool.eq_iff_iff, attain_colS_iff]
  constructor
  · rintro ⟨f', hf, hc⟩
    rwa [faceSet_injective hf]
  · intro hc
    exact ⟨f, rfl, hc⟩

/-! ## Good -/

theorem attain_good6 {N : ℤ} (hN : 0 < N) (p : Pt) :
    (Finset.univ.filter (fun i : Fin 6 => attainColF N (faceAround p i) = true)).card % 3
      = 0 := by
  obtain ⟨x, y⟩ := p
  rw [Finset.card_filter, Fin.sum_univ_six]
  have e0 : faceAround (x, y) 0 = (x, y, false) := rfl
  have e1 : faceAround (x, y) 1 = (x - 1, y, true) := rfl
  have e2 : faceAround (x, y) 2 = (x - 1, y, false) := rfl
  have e3 : faceAround (x, y) 3 = (x - 1, y - 1, true) := rfl
  have e4 : faceAround (x, y) 4 = (x, y - 1, false) := rfl
  have e5 : faceAround (x, y) 5 = (x, y - 1, true) := rfl
  rw [e0, e1, e2, e3, e4, e5]
  simp only [attainColF, ite_true, Bool.true_eq_false, ite_false, decide_eq_true_eq]
  have hx0 := Int.emod_nonneg x hN.ne'
  have hy0 := Int.emod_nonneg y hN.ne'
  have hx1 := Int.emod_lt_of_pos x hN
  have hy1 := Int.emod_lt_of_pos y hN
  rcases attain_emod_pred hN x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
    rcases attain_emod_pred hN y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
    rw [hx, hy] <;>
    generalize x % N = a at * <;> generalize y % N = b at * <;>
    split_ifs <;> omega

theorem attain_pair {γ : Type*} (c : γ → Bool) {a b : γ} (hab : a ≠ b) (hc : c a ≠ c b) :
    ((({a, b} : Set γ) ∩ {q | c q = true}).ncard : ℤ) ≡
      ((({a, b} : Set γ) ∩ {q | c q = false}).ncard : ℤ) [ZMOD 3] := by
  have key : ∀ x : Bool, (({a, b} : Set γ) ∩ {q | c q = x}).ncard = 1 := by
    intro x
    rw [Set.ncard_eq_one]
    by_cases hx : c a = x
    · refine ⟨a, ?_⟩
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd (hx.trans h.symm) hc
      · rintro rfl
        exact ⟨Or.inl rfl, hx⟩
    · refine ⟨b, ?_⟩
      have hb : c b = x := by
        cases x <;> cases h1 : c a <;> cases h2 : c b <;> simp_all
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd h hx
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hb⟩
  rw [key true, key false]

theorem attain_ne_zero {n : ℕ} (hn : 1 ≤ n) : ((n : ℤ), (0 : ℤ)) ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp only [Prod.fst_zero] at this
  omega

theorem attain_good (n : ℕ) (hn : 1 ≤ n) : Good ((n : ℤ), (0 : ℤ)) (attainCol n hn) := by
  have hβ := attain_ne_zero hn
  have hN := attain_pos hn
  have hcol : ∀ p i, colAround _ (attainCol n hn) p i = attainColF (n : ℤ) (faceAround p i) :=
    fun p i => attain_col_face n hn _
  intro v
  by_cases hp : IsCone ((n : ℤ), (0 : ℤ)) v
  · rw [local_facesAt_pair hβ hp 0]
    apply attain_pair
    · rw [Ne, cls_faceAround_eq hβ]
      rintro (h | ⟨_, h⟩) <;> revert h <;> decide
    · obtain ⟨u, rfl⟩ := hp
      have e0 := hcol (emul ((n : ℤ), (0 : ℤ)) u) 0
      have e1 := hcol (emul ((n : ℤ), (0 : ℤ)) u) (0 + 1)
      unfold colAround at e0 e1
      rw [e0, e1]
      obtain ⟨u1, u2⟩ := u
      have ev : emul ((n : ℤ), (0 : ℤ)) (u1, u2) = ((n : ℤ) * u1, (n : ℤ) * u2) := by
        simp only [emul]
        refine Prod.ext ?_ ?_ <;> simp only <;> ring
      rw [ev]
      have f0 : faceAround ((n : ℤ) * u1, (n : ℤ) * u2) 0 = ((n : ℤ) * u1, (n : ℤ) * u2, false) :=
        rfl
      have f1 : faceAround ((n : ℤ) * u1, (n : ℤ) * u2) (0 + 1) =
          ((n : ℤ) * u1 - 1, (n : ℤ) * u2, true) := rfl
      rw [f0, f1]
      have h1 : (n : ℤ) * u1 % (n : ℤ) = 0 := Int.mul_emod_right _ _
      have h2 : (n : ℤ) * u2 % (n : ℤ) = 0 := Int.mul_emod_right _ _
      have h3 : ((n : ℤ) * u1 - 1) % (n : ℤ) = (n : ℤ) - 1 := by
        rcases attain_emod_pred hN ((n : ℤ) * u1) with ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact h
      simp only [attainColF, ite_true, Bool.true_eq_false, ite_false, h1, h2, h3, ne_eq,
        decide_eq_decide]
      omega
  · rw [local_ncard_noncone hβ _ hp true, local_ncard_noncone hβ _ hp false]
    have h6 := attain_good6 hN v
    have hsum := local_card_tf (colAround _ (attainCol n hn) v)
    simp only [hcol] at hsum ⊢
    unfold Int.ModEq
    omega

/-! ## Folds -/

/-- The `3N` unit edges on the sides of the big triangle with corners `0`, `N`, `Nα`. -/
def attainS (N : ℤ) : Finset EIdx :=
  (Finset.Ico 0 N).image (fun i : ℤ => ((i, 0, 0) : EIdx)) ∪
    (Finset.Ico 0 N).image (fun i : ℤ => ((0, i, 1) : EIdx)) ∪
    (Finset.Ico 0 N).image (fun i : ℤ => ((N - 1 - i, i, 2) : EIdx))

theorem attain_card_S (N : ℤ) : (attainS N).card ≤ 3 * N.toNat := by
  unfold attainS
  have u1 := Finset.card_union_le ((Finset.Ico 0 N).image (fun i : ℤ => ((i, 0, 0) : EIdx)) ∪
    (Finset.Ico 0 N).image (fun i : ℤ => ((0, i, 1) : EIdx)))
    ((Finset.Ico 0 N).image (fun i : ℤ => ((N - 1 - i, i, 2) : EIdx)))
  have u2 := Finset.card_union_le ((Finset.Ico 0 N).image (fun i : ℤ => ((i, 0, 0) : EIdx)))
    ((Finset.Ico 0 N).image (fun i : ℤ => ((0, i, 1) : EIdx)))
  have h : ∀ f : ℤ → EIdx, ((Finset.Ico 0 N).image f).card ≤ N.toNat := fun f =>
    Finset.card_image_le.trans (le_of_eq (by rw [Int.card_Ico, sub_zero]))
  have := h (fun i : ℤ => ((i, 0, 0) : EIdx))
  have := h (fun i : ℤ => ((0, i, 1) : EIdx))
  have := h (fun i : ℤ => ((N - 1 - i, i, 2) : EIdx))
  omega

/-- A fold of class `0` lies on a horizontal big edge. -/
theorem attain_fold0 (n : ℕ) (hn : 1 ≤ n) (x y : ℤ)
    (h : foldE _ (attainCol n hn) (x, y, 0)) : y % (n : ℤ) = 0 := by
  have hN := attain_pos hn
  unfold foldE at h
  have eu : upOf (x, y, (0 : Fin 3)) = (x, y, false) := rfl
  have ed : downOf (x, y, (0 : Fin 3)) = (x, y - 1, true) := rfl
  rw [eu, ed, attain_col_face, attain_col_face] at h
  simp only [attainColF, ite_true, Bool.true_eq_false, ite_false, ne_eq, decide_eq_decide] at h
  rcases attain_emod_pred hN y with ⟨hy, _⟩ | ⟨_, hy⟩
  · rw [hy] at h
    exact absurd (by omega) h
  · exact hy

/-- A class-`0` edge on a horizontal big edge is in the class of an edge of `attainS`. -/
theorem attain_rep0 (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) (hy : y % (n : ℤ) = 0) :
    ∃ e' ∈ attainS (n : ℤ), cls ((n : ℤ), (0 : ℤ)) (edgeSet e') =
      cls ((n : ℤ), (0 : ℤ)) (edgeSet (x, y, 0)) := by
  have hN := attain_pos hn
  set N : ℤ := (n : ℤ) with hNdef
  have hx := Int.emod_add_mul_ediv x N
  have hy' := Int.emod_add_mul_ediv y N
  have hx0 := Int.emod_nonneg x hN.ne'
  have hx1 := Int.emod_lt_of_pos x hN
  set a := x % N
  set A := x / N
  set B := y / N
  rw [hy, zero_add] at hy'
  have hm := Int.emod_add_mul_ediv (A - B) 3
  have hr0 := Int.emod_nonneg (A - B) (by norm_num : (3 : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos (A - B) (by norm_num : (0 : ℤ) < 3)
  set r := (A - B) % 3
  set m := (A - B) / 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr | hr
  · -- translation
    have hg : InG (N, 0) ((0 : Fin 3), (-(N * A), -(N * B))) := by
      refine ⟨(-m, -B - m), ?_⟩
      rw [attain_t_eq]
      refine Prod.ext ?_ ?_ <;> simp only
      · linear_combination N * hm - N * hr
      · ring
    refine ⟨(a, 0, 0), ?_, ?_⟩
    · unfold attainS
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      exact Or.inl (Or.inl ⟨a, ⟨hx0, hx1⟩, rfl⟩)
    · rw [← cls_edgeSet_gE hg (x, y, 0)]
      congr 2
      symm
      rw [group_gE_0]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
      · linear_combination (-1 : ℤ) * hx
      · linear_combination (-1 : ℤ) * hy'
  · -- rotation by `ω`
    have hg : InG (N, 0) ((1 : Fin 3), (N * (A + B + 1), -(N * A))) := by
      refine ⟨(B + 2 * m + 1, -m), ?_⟩
      rw [attain_t_eq]
      refine Prod.ext ?_ ?_ <;> simp only
      · linear_combination (-N) * hm + N * hr
      · linear_combination N * hm - N * hr
    refine ⟨(N - 1 - a, a, 2), ?_, ?_⟩
    · unfold attainS
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      exact Or.inr ⟨a, ⟨hx0, hx1⟩, rfl⟩
    · rw [← cls_edgeSet_gE hg (x, y, 0)]
      congr 2
      symm
      rw [group_gE_1]
      simp only [rotE1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
      · linear_combination hx + hy'
      · linear_combination -hx
      · decide
  · -- rotation by `ω²`
    have hg : InG (N, 0) ((2 : Fin 3), (-(N * B), N * (A + B + 1))) := by
      refine ⟨(-B - m - 1, B + 2 * m + 2), ?_⟩
      rw [attain_t_eq]
      refine Prod.ext ?_ ?_ <;> simp only
      · ring
      · linear_combination (-N) * hm + N * hr
    refine ⟨(0, N - 1 - a, 1), ?_, ?_⟩
    · unfold attainS
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      exact Or.inl (Or.inr ⟨N - 1 - a, ⟨by omega, by omega⟩, rfl⟩)
    · rw [← cls_edgeSet_gE hg (x, y, 0)]
      congr 2
      symm
      rw [group_gE_2]
      simp only [rotE1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
      · linear_combination (-1 : ℤ) * hy'
      · linear_combination hx + hy'
      · decide

/-- Every fold class is the class of an edge of `attainS`. -/
theorem attain_rep (n : ℕ) (hn : 1 ≤ n) (e : EIdx) (h : foldE _ (attainCol n hn) e) :
    ∃ e' ∈ attainS (n : ℤ), cls ((n : ℤ), (0 : ℤ)) (edgeSet e') =
      cls ((n : ℤ), (0 : ℤ)) (edgeSet e) := by
  have hg : InG ((n : ℤ), (0 : ℤ)) (e.2.2, 0) := ⟨0, (emul_zero _).symm⟩
  have hcls := gE_class (e.2.2, 0) e
  simp only [sub_self] at hcls
  have hf := (foldE_gE (attainCol n hn) hg e).2 h
  rcases he' : gE (e.2.2, 0) e with ⟨x, y, d⟩
  rw [he'] at hcls hf
  simp only at hcls
  subst hcls
  obtain ⟨e', hS, hc⟩ := attain_rep0 n hn x y (attain_fold0 n hn x y hf)
  refine ⟨e', hS, ?_⟩
  rw [hc, ← he', cls_edgeSet_gE hg]

theorem attain_upper (n : ℕ) (hn : 1 ≤ n) :
    foldCount ((n : ℤ), (0 : ℤ)) (attainCol n hn) ≤ 3 * n := by
  classical
  unfold foldCount
  have hsub : {q | IsFold ((n : ℤ), (0 : ℤ)) (attainCol n hn) q} ⊆
      (((attainS (n : ℤ)).image (fun e => cls ((n : ℤ), (0 : ℤ)) (edgeSet e)) :
        Finset (Cell ((n : ℤ), (0 : ℤ)))) : Set (Cell ((n : ℤ), (0 : ℤ)))) := by
    intro q hq
    rw [Set.mem_ofPred_eq, isFold_iff] at hq
    obtain ⟨e, rfl, hf⟩ := hq
    obtain ⟨e', hS, hc⟩ := attain_rep n hn e hf
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨e', hS, hc⟩
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ((attain_card_S _).trans ?_)
  simp

theorem attain_claim : AttainClaim := by
  intro n hn
  refine ⟨attainCol n hn, attain_good n hn, le_antisymm (attain_upper n hn) ?_⟩
  have h := (claim_holds ((n : ℤ), (0 : ℤ)) (attain_ne_zero hn) (attainCol n hn)
    (attain_good n hn)).1
  have hh : hnorm ((n : ℤ), (0 : ℤ)) = n := by simp [hnorm]
  rw [hh] at h
  exact h

end Schwartz
