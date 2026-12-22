import conjectures.tree_drawing_area.Trees

/-! The gluing steps of the construction. -/

namespace TreeDrawingArea

variable {V : Type*} {f g : V → ℤ × ℤ} {S S' : Set (V × V)}

/-- one function from two that agree on the overlap -/
theorem glue_fun (A B : V → Prop) (f1 f2 : V → ℤ × ℤ) (h : ∀ u, A u → B u → f1 u = f2 u) :
    ∃ f : V → ℤ × ℤ, (∀ u, A u → f u = f1 u) ∧ (∀ u, B u → f u = f2 u) := by
  classical
  refine ⟨fun u => if A u then f1 u else f2 u, fun u hu => by simp [hu], fun u hu => ?_⟩
  by_cases hA : A u
  · simp [hA, h u hA hu]
  · simp [hA]

/-- two forests at `a` on different sides of a line through `a` -/
theorem Pl.halfplane {a : V} {l l' : List (Tr V)} (p q : ℝ)
    (h1 : Pl f (star a l)) (h2 : Pl f (star a l'))
    (hl : ∀ u ∈ vsF l, p * (f a).1 + q * (f a).2 < p * (f u).1 + q * (f u).2)
    (hl' : ∀ u ∈ vsF l', p * (f u).1 + q * (f u).2 < p * (f a).1 + q * (f a).2) :
    Pl f (star a (l ++ l')) := by
  rw [star_append]
  refine h1.union h2 ?_
  intro e he e' he' _ z hz hz'
  -- z is on the line, hence is `a`
  have k1 : p * (f a).1 + q * (f a).2 ≤ p * z.1 + q * z.2 := by
    rcases star_mem he with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact sg_ge hz p q _ le_rfl le_rfl
    · exact sg_ge hz p q _ (by rw [h]) (hl _ h').le
    · exact sg_ge hz p q _ (hl _ h).le (hl _ h').le
  have k2 : p * z.1 + q * z.2 ≤ p * (f a).1 + q * (f a).2 := by
    have : -(p * (f a).1 + q * (f a).2) ≤ (-p) * z.1 + (-q) * z.2 := by
      rcases star_mem he' with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact sg_ge hz' (-p) (-q) _ (by simp) (by simp)
      · exact sg_ge hz' (-p) (-q) _ (by rw [h]; linarith) (by have := hl' _ h'; linarith)
      · exact sg_ge hz' (-p) (-q) _ (by have := hl' _ h; linarith) (by have := hl' _ h'; linarith)
    linarith
  have ha : (a = e.1 ∨ a = e.2) ∧ z = toPlane (f a) := by
    rcases star_mem he with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨Or.inl rfl, sg_diag hz⟩
    · refine ⟨Or.inl h.symm, ?_⟩
      rw [← h]
      exact sg_eq_left hz p q (by rw [h]; exact hl _ h') (by rw [h]; exact k2)
    · exact absurd (sg_gt hz p q _ (hl _ h) (hl _ h')) (not_lt.2 k2)
  have ha' : (a = e'.1 ∨ a = e'.2) := by
    rcases star_mem he' with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl rfl
    · exact Or.inl h.symm
    · have := sg_gt hz' (-p) (-q) (-(p * (f a).1 + q * (f a).2)) (by have := hl' _ h; linarith)
        (by have := hl' _ h'; linarith)
      linarith
  exact ⟨a, ha.1, ha', ha.2⟩

/-- one more tree, whose root is next to the column of `a` and below everything so far -/
theorem Pl.addKid {a : V} {l : List (Tr V)} {t : Tr V} (c : ℤ)
    (h1 : Pl f (star a l)) (h2 : Pl f (itT t)) (hac : (f a).2 ≤ c)
    (hl : ∀ u ∈ vsF l, (f a).1 + 1 ≤ (f u).1 ∧ (f u).2 ≤ c)
    (ht : ∀ u ∈ vsT t, (f a).1 + 1 ≤ (f u).1 ∧ c + 1 ≤ (f u).2)
    (hr : f t.root = ((f a).1 + 1, c + 1)) :
    Pl f (star a (l ++ [t])) := by
  have hr1 : ((f t.root).1 : ℝ) = (f a).1 + 1 := by rw [hr]; push_cast; ring
  have hr2 : ((f t.root).2 : ℝ) = c + 1 := by rw [hr]; push_cast; ring
  have hacR : ((f a).2 : ℝ) ≤ c := by exact_mod_cast hac
  have hlR : ∀ u ∈ vsF l, ((f a).1 : ℝ) + 1 ≤ (f u).1 ∧ ((f u).2 : ℝ) ≤ c := fun u hu =>
    ⟨by exact_mod_cast (hl u hu).1, by exact_mod_cast (hl u hu).2⟩
  have htR : ∀ u ∈ vsT t, ((f a).1 : ℝ) + 1 ≤ (f u).1 ∧ (c : ℝ) + 1 ≤ (f u).2 := fun u hu =>
    ⟨by exact_mod_cast (ht u hu).1, by exact_mod_cast (ht u hu).2⟩
  -- a point of the new edge with first coordinate at least `a + 1` is the root
  have edge : ∀ z, z ∈ sg f (a, t.root) → ((f a).1 : ℝ) + 1 ≤ z.1 → z = toPlane (f t.root) := by
    intro z hz h
    have := sg_eq_right hz (-1) 0 (by simp only [hr1]; linarith) (by simp only [hr1]; linarith)
    exact this
  -- the new edge and the old forest
  have old : ∀ e ∈ star a l, e ≠ (a, t.root) → Ok f e (a, t.root) := by
    intro e he _ z hz hz'
    have hc : ∀ (h : z = toPlane (f t.root)), False := by
      intro h
      have h3 : -(c : ℝ) ≤ 0 * z.1 + (-1) * z.2 := by
        rcases star_mem he with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact sg_ge hz 0 (-1) _ (by simpa using hacR) (by simpa using hacR)
        · exact sg_ge hz 0 (-1) _ (by rw [h]; simpa using hacR) (by have := (hlR _ h').2; linarith)
        · exact sg_ge hz 0 (-1) _ (by have := (hlR _ h).2; linarith)
            (by have := (hlR _ h').2; linarith)
      rw [h] at h3
      simp only [toPlane, hr2] at h3
      linarith
    rcases star_mem he with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨a, Or.inl rfl, Or.inl rfl, sg_diag hz⟩
    · -- two edges at `a`
      refine ⟨a, Or.inl h.symm, Or.inl rfl, ?_⟩
      obtain ⟨s, s0, s1, sx, sy⟩ := mem_sg.1 hz
      obtain ⟨t', t0, t1, tx, ty⟩ := mem_sg.1 hz'
      rw [h] at sx sy
      simp only [hr1, hr2] at tx ty
      obtain ⟨k1, k2⟩ := hlR _ h'
      -- s = 0
      have hs : s = 0 := by
        by_contra hne
        have hpos : 0 < s := lt_of_le_of_ne s0 (Ne.symm hne)
        have e1 : t' = s * ((f e.2).1 - (f a).1) := by linarith
        have e2 : t' * (c + 1 - (f a).2) = s * ((f e.2).2 - (f a).2) := by linarith
        have e3 : s ≤ t' := by rw [e1]; nlinarith
        have e4 : s * ((f e.2).2 - (f a).2) ≤ s * (c - (f a).2) :=
          mul_le_mul_of_nonneg_left (by linarith) s0
        have e5 : s * (c + 1 - (f a).2) ≤ t' * (c + 1 - (f a).2) :=
          mul_le_mul_of_nonneg_right e3 (by linarith)
        nlinarith
      subst hs
      ext
      · simp [toPlane, sx]
      · simp [toPlane, sy]
    · exfalso
      refine hc (edge z hz' ?_)
      have := sg_ge hz 1 0 ((f a).1 + 1) (by have := (hlR _ h).1; linarith)
        (by have := (hlR _ h').1; linarith)
      linarith
  rw [star_append]
  have h3 : Pl f (star a [t]) := by
    have : star a [t] = {(a, a)} ∪ ({(a, t.root)} ∪ itT t) := by simp [star]
    rw [this]
    refine Pl.union ?_ (Pl.union ?_ h2 ?_) ?_
    · rintro e rfl e' rfl hne; exact absurd rfl hne
    · rintro e rfl e' rfl hne; exact absurd rfl hne
    · rintro e rfl e' he' hne z hz hz'
      have hv := itT_mem he'
      have hz1 := edge z hz (by
        have := sg_ge hz' 1 0 ((f a).1 + 1) (by have := (htR _ hv.1).1; linarith)
          (by have := (htR _ hv.2).1; linarith)
        linarith)
      refine ⟨t.root, Or.inr rfl, ?_, hz1⟩
      by_cases heq : e' = (t.root, t.root)
      · subst heq; exact Or.inl rfl
      · obtain ⟨u, hu, hu', _⟩ := h2 _ (root_mem_itT t) e' he' (Ne.symm heq) z
          (by rw [hz1]; exact left_mem_sg _) hz'
        have : u = t.root := by rcases hu with h | h <;> exact h
        rw [← this]; exact hu'
    · rintro e rfl e' he' hne z hz hz'
      rcases he' with rfl | he'
      · exact ⟨a, Or.inl rfl, Or.inl rfl, sg_diag hz⟩
      · exfalso
        have hv := itT_mem he'
        have := sg_ge hz' 1 0 ((f a).1 + 1) (by have := (htR _ hv.1).1; linarith)
          (by have := (htR _ hv.2).1; linarith)
        rw [sg_diag hz] at this
        simp only [toPlane] at this
        linarith
  refine h1.union h3 ?_
  intro e he e' he' hne
  have : star a [t] = {(a, a)} ∪ ({(a, t.root)} ∪ itT t) := by simp [star]
  rw [this] at he'
  rcases he' with rfl | rfl | he'
  · -- the vertex `a`
    exact h1 e he (a, a) (self_mem_star _ _) hne
  · exact old e he hne
  · intro z hz hz'
    exfalso
    have hv := itT_mem he'
    have h4 := sg_ge hz' 0 1 (c + 1) (by have := (htR _ hv.1).2; linarith)
      (by have := (htR _ hv.2).2; linarith)
    have h3 : -(c : ℝ) ≤ 0 * z.1 + (-1) * z.2 := by
      rcases star_mem he with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact sg_ge hz 0 (-1) _ (by simpa using hacR) (by simpa using hacR)
      · exact sg_ge hz 0 (-1) _ (by rw [h]; simpa using hacR) (by have := (hlR _ h').2; linarith)
      · exact sg_ge hz 0 (-1) _ (by have := (hlR _ h).2; linarith)
          (by have := (hlR _ h').2; linarith)
    linarith

/-- joining two drawings, side by side, by an edge along a row that is free -/
theorem Pl.addLink {A A' : V → Prop} {v v' : V} (c : ℤ)
    (h1 : Pl f S) (h2 : Pl f S') (hS : ∀ e ∈ S, A e.1 ∧ A e.2) (hS' : ∀ e ∈ S', A' e.1 ∧ A' e.2)
    (hv : A v) (hv' : (v', v') ∈ S') (hrow : (f v').2 = (f v).2)
    (hA : ∀ u, A u → (f u).1 ≤ c) (hA' : ∀ u, A' u → c + 1 ≤ (f u).1)
    (hr : ∀ u, A u → u ≠ v → (f v).2 < (f u).2 ∨ ((f v).2 = (f u).2 ∧ (f u).1 < (f v).1))
    (hr' : (∀ u, A' u → (f v').1 ≤ (f u).1) ∨ (∀ u, A' u → u ≠ v' → (f v).2 < (f u).2)) :
    Pl f (S ∪ {(v, v')} ∪ S') := by
  have hvv : ((f v).1 : ℝ) < (f v').1 := by
    have := hA v hv
    have := hA' v' (hS' _ hv').1
    exact_mod_cast (by omega : (f v).1 < (f v').1)
  have hrowR : ((f v').2 : ℝ) = (f v).2 := by exact_mod_cast hrow
  -- a slightly turned row through `v` has everything else of the left part above it
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / ((c : ℝ) - (f v).1 + 1) := ⟨_, rfl⟩
  have hvc : ((f v).1 : ℝ) ≤ c := by exact_mod_cast hA v hv
  have hδ0 : 0 < δ := by rw [hδ]; apply one_div_pos.2; linarith
  have hδ1 : δ * ((c : ℝ) - (f v).1 + 1) = 1 := by
    rw [hδ]; apply one_div_mul_cancel; linarith
  have hrR : ∀ u, A u → u ≠ v →
      (-δ) * (f v).1 + 1 * (f v).2 < (-δ) * (f u).1 + 1 * ((f u).2 : ℝ) := by
    intro u h h'
    have huc : ((f u).1 : ℝ) ≤ c := by exact_mod_cast hA u h
    rcases hr u h h' with k | ⟨k, k'⟩
    · have : ((f v).2 : ℝ) + 1 ≤ (f u).2 := by exact_mod_cast k
      nlinarith
    · have k1 : ((f v).2 : ℝ) = (f u).2 := by exact_mod_cast k
      have k2 : ((f u).1 : ℝ) < (f v).1 := by exact_mod_cast k'
      nlinarith
  have linkx : ∀ z, z ∈ sg f (v, v') → ((f v).1 : ℝ) ≤ z.1 := by
    intro z hz
    have := sg_ge hz 1 0 ((f v).1 : ℝ) (by simp) (by simp only; linarith)
    linarith
  -- the row of the new edge
  have link : ∀ z, z ∈ sg f (v, v') → z.2 = (f v).2 := by
    intro z hz
    obtain ⟨t, _, _, _, hy⟩ := mem_sg.1 hz
    simp only [hrowR] at hy
    linarith
  -- items whose vertices other than `w` are above the row meet the row in `w` only
  have meet : ∀ (w : V) (e : V × V) (z : ℝ × ℝ), ((f w).2 : ℝ) = (f v).2 →
      (e.1 ≠ w → ((f v).2 : ℝ) < (f e.1).2) → (e.2 ≠ w → ((f v).2 : ℝ) < (f e.2).2) →
      z ∈ sg f e → z.2 = (f v).2 → (w = e.1 ∨ w = e.2) ∧ z = toPlane (f w) := by
    intro w e z hw h1 h2 hz hz2
    by_cases k1 : e.1 = w
    · by_cases k2 : e.2 = w
      · have : e = (w, w) := Prod.ext k1 k2
        subst this
        exact ⟨Or.inl rfl, sg_diag hz⟩
      · refine ⟨Or.inl k1.symm, ?_⟩
        rw [← k1]
        exact sg_eq_left hz 0 1 (by rw [k1, hw]; have := h2 k2; linarith)
          (by rw [k1, hw]; linarith)
    · by_cases k2 : e.2 = w
      · refine ⟨Or.inr k2.symm, ?_⟩
        rw [← k2]
        exact sg_eq_right hz 0 1 (by rw [k2, hw]; have := h1 k1; linarith)
          (by rw [k2, hw]; linarith)
      · exfalso
        have := sg_gt hz 0 1 _ (by have := h1 k1; linarith : ((f v).2 : ℝ) < _)
          (by have := h2 k2; linarith)
        linarith
  have hone : Pl f ({(v, v')} : Set (V × V)) := by
    rintro e rfl e' rfl hne; exact absurd rfl hne
  refine Pl.union (h1.union hone ?_) h2 ?_
  · rintro e he e' rfl _ z hz hz'
    have l1 := link z hz'
    have l2 := linkx z hz'
    have l3 : (-δ) * z.1 + 1 * z.2 ≤ (-δ) * (f v).1 + 1 * (f v).2 := by rw [l1]; nlinarith
    by_cases k1 : e.1 = v
    · by_cases k2 : e.2 = v
      · have : e = (v, v) := Prod.ext k1 k2
        subst this
        exact ⟨v, Or.inl rfl, Or.inl rfl, sg_diag hz⟩
      · refine ⟨v, Or.inl k1.symm, Or.inl rfl, ?_⟩
        rw [← k1]
        exact sg_eq_left hz (-δ) 1 (by rw [k1]; exact hrR _ (hS e he).2 k2) (by rw [k1]; exact l3)
    · by_cases k2 : e.2 = v
      · refine ⟨v, Or.inr k2.symm, Or.inl rfl, ?_⟩
        rw [← k2]
        exact sg_eq_right hz (-δ) 1 (by rw [k2]; exact hrR _ (hS e he).1 k1) (by rw [k2]; exact l3)
      · exact absurd (sg_gt hz (-δ) 1 _ (hrR _ (hS e he).1 k1) (hrR _ (hS e he).2 k2)) (not_lt.2 l3)
  · rintro e (he | rfl) e' he' hne z hz hz'
    · exfalso
      have k1 := sg_ge hz (-1) 0 (-(c : ℝ))
        (by have : ((f e.1).1 : ℝ) ≤ c := by exact_mod_cast hA _ (hS e he).1
            linarith)
        (by have : ((f e.2).1 : ℝ) ≤ c := by exact_mod_cast hA _ (hS e he).2
            linarith)
      have k2 := sg_ge hz' 1 0 ((c : ℝ) + 1)
        (by have : (c : ℝ) + 1 ≤ (f e'.1).1 := by exact_mod_cast hA' _ (hS' e' he').1
            linarith)
        (by have : (c : ℝ) + 1 ≤ (f e'.2).1 := by exact_mod_cast hA' _ (hS' e' he').2
            linarith)
      linarith
    · rcases hr' with hr' | hr'
      · have hz1 : z = toPlane (f v') := by
          refine sg_eq_right hz (-1) 0 (by simp only; linarith) ?_
          have := sg_ge hz' 1 0 ((f v').1 : ℝ)
            (by have : ((f v').1 : ℝ) ≤ (f e'.1).1 := by exact_mod_cast hr' _ (hS' e' he').1
                linarith)
            (by have : ((f v').1 : ℝ) ≤ (f e'.2).1 := by exact_mod_cast hr' _ (hS' e' he').2
                linarith)
          simp only; linarith
        refine ⟨v', Or.inr rfl, ?_, hz1⟩
        by_cases heq : e' = (v', v')
        · subst heq; exact Or.inl rfl
        · obtain ⟨u, hu, hu', _⟩ := h2 _ hv' e' he' (Ne.symm heq) z
            (by rw [hz1]; exact left_mem_sg _) hz'
          have : u = v' := by rcases hu with h | h <;> exact h
          rw [← this]; exact hu'
      · have hrR' : ∀ u, A' u → u ≠ v' → ((f v).2 : ℝ) < (f u).2 :=
          fun u h h' => by exact_mod_cast hr' u h h'
        obtain ⟨a, b⟩ := meet v' e' z hrowR (hrR' _ (hS' e' he').1) (hrR' _ (hS' e' he').2) hz'
          (link z hz)
        exact ⟨v', Or.inr rfl, a, b⟩

end TreeDrawingArea
