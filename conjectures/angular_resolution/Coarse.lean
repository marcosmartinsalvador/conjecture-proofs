import conjectures.angular_resolution.Prob
import conjectures.angular_resolution.Star

/-!
The coarse places: there is a choice of places without any of the five bad patterns.
-/

open Finset Function

namespace AngRes

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {T : V → V → V → Prop} {D E N : ℕ} {δ γ : ℝ}

/-- In an active triple the two near points are close to each other. -/
theorem Act.close (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ : 384 * δ ≤ γ ^ 2) (hN : 64 ≤ γ * N)
    {a b c : Fin N × Fin N} (h : Act δ γ a b c) : |tt a - tt b| < γ / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast a.1.pos
  have hg : 0 < γ / 2 := by linarith
  have hg2 : 2 * δ ≤ (γ / 2) ^ 2 := by nlinarith
  have h1 := AngRes.close (ha := hh δ a) hg hg2 (hh_sub_le hδ0 b c) h.1 h.2.1
  have h2 := h.2.2
  have h3 : 4 / (N : ℝ) ≤ γ / 16 := by rw [div_le_iff₀ hN0]; linarith
  have h4 : 2 * |hh δ a - hh δ b| / (γ / 2) ≤ γ / 96 := by
    rw [div_le_iff₀ (by linarith)]
    have := hh_sub_le hδ0 a b
    nlinarith
  linarith

/-- The load of the five families at one point. -/
noncomputable def Load (D E N t : ℕ) (δ γ : ℝ) : ℝ :=
  3 * D * (P1 N δ γ * 2 ^ 3) + (4 * (D * E) * (17 * SS N δ / N ^ 2 * 2 ^ 4) +
    (4 * (D * E) * ((17 / N) ^ 2 * 2 ^ 4) +
    (6 * (D * D * E) * (17 / N * (17 * SS N δ / N ^ 2) * 2 ^ 6) +
    (D.choose t + 2 * (D * D.choose (t - 1))) * ((17 / N) ^ t * 2 ^ (2 * t + 1)))))

theorem coarse [NeZero N] (h : Triples T D E) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hδ : 384 * δ ≤ γ ^ 2) (hN : 64 ≤ γ * N) (t : ℕ) (hload : Load D E N t δ γ ≤ 1) :
    ∃ f : V → Fin N × Fin N,
      (∀ a b c, T a b c → ¬ Near δ γ (f a) (f b) (f c)) ∧
      (∀ a b c c', T a b c → T a b c' → Act δ γ (f a) (f b) (f c) → Act δ γ (f a) (f b) (f c') →
        c = c') ∧
      (∀ a b b' c, T a b c → T a b' c → Act δ γ (f a) (f b) (f c) → Act δ γ (f a) (f b') (f c) →
        b = b') ∧
      (∀ p q r x y z, T q p x → T q r y → T p r z → Act δ γ (f q) (f p) (f x) →
        Act δ γ (f q) (f r) (f y) → ¬ Act δ γ (f p) (f r) (f z)) ∧
      (∀ v (S : Finset (V × V)), (∀ p ∈ S, T v p.1 p.2) →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) →
        (∀ p ∈ S, Act δ γ (f v) (f p.1) (f p.2)) → #S ≠ t) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hSS := SS_nonneg (N := N) hδ0
  have hP1 : 0 ≤ P1 N δ γ := by unfold P1; positivity
  let F1 : Fam V (Fin N × Fin N) := Fam.mk' (V × V × V) (fun i => T i.1 i.2.1 i.2.2)
    (fun i => {i.1, i.2.1, i.2.2}) (fun i f => Near δ γ (f i.1) (f i.2.1) (f i.2.2)) (P1 N δ γ)
    (by
      rintro ⟨a, b, c⟩ f g h hb
      dsimp only at h hb ⊢
      rwa [← h a (by simp), ← h b (by simp), ← h c (by simp)])
    (fun i => insert_nonempty _ _)
    (by
      rintro ⟨a, b, c⟩ hT
      exact prob_near hγ hδ0 hδ (h.ne hT) (h.ne23 hT) (h.ne13 hT))
  let F2 : Fam V (Fin N × Fin N) := Fam.mk' (V × V × V × V)
    (fun i => (T i.1 i.2.1 i.2.2.1 ∧ T i.1 i.2.1 i.2.2.2) ∧ i.2.2.1 ≠ i.2.2.2)
    (fun i => {i.1, i.2.1, i.2.2.1, i.2.2.2})
    (fun i f => Act δ γ (f i.1) (f i.2.1) (f i.2.2.1) ∧ Act δ γ (f i.1) (f i.2.1) (f i.2.2.2))
    (17 * SS N δ / N ^ 2)
    (by
      rintro ⟨a, b, c, d⟩ f g h hb
      dsimp only at h hb ⊢
      rwa [← h a (by simp), ← h b (by simp), ← h c (by simp), ← h d (by simp)])
    (fun i => insert_nonempty _ _)
    (by
      rintro ⟨a, b, c, d⟩ hT
      exact prob_two_far hγ hγ1 hδ0 hδ (h.ne hT.1.1) (h.ne23 hT.1.1) (h.ne13 hT.1.2)
        (h.ne23 hT.1.2) hT.2)
  -- `(a, c, b, b')`
  let F3 : Fam V (Fin N × Fin N) := Fam.mk' (V × V × V × V)
    (fun i => (T i.1 i.2.1 i.2.2.1 ∧ T i.1 i.2.1 i.2.2.2) ∧ i.2.2.1 ≠ i.2.2.2)
    (fun i => {i.1, i.2.1, i.2.2.1, i.2.2.2})
    (fun i f => Act δ γ (f i.1) (f i.2.2.1) (f i.2.1) ∧ Act δ γ (f i.1) (f i.2.2.2) (f i.2.1))
    ((17 / N) ^ 2)
    (by
      rintro ⟨a, b, c, d⟩ f g h hb
      dsimp only at h hb ⊢
      rwa [← h a (by simp), ← h b (by simp), ← h c (by simp), ← h d (by simp)])
    (fun i => insert_nonempty _ _)
    (by
      rintro ⟨a, b, c, d⟩ hT
      exact prob_two_pairs hγ hδ0 hδ (h.ne13 hT.1.1) (h.ne23 hT.1.1).symm (h.ne13 hT.1.2)
        (h.ne23 hT.1.2).symm hT.2)
  let F4 : Fam V (Fin N × Fin N) := Fam.mk' (V × V × V × V × V × V)
    (fun i => (T i.2.1 i.1 i.2.2.2.1 ∧ T i.2.1 i.2.2.1 i.2.2.2.2.1 ∧ T i.1 i.2.2.1 i.2.2.2.2.2) ∧
      (i.2.2.2.1 ≠ i.2.2.2.2.1 ∧ i.2.2.2.1 ≠ i.2.2.2.2.2 ∧ i.2.2.2.2.1 ≠ i.2.2.2.2.2) ∧
      i.1 ≠ i.2.2.2.2.1 ∧ i.2.1 ≠ i.2.2.2.2.2 ∧ i.2.2.1 ≠ i.2.2.2.1)
    (fun i => {i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2})
    (fun i f => (Act δ γ (f i.2.1) (f i.1) (f i.2.2.2.1) ∧
      Act δ γ (f i.2.1) (f i.2.2.1) (f i.2.2.2.2.1)) ∧
      Act δ γ (f i.1) (f i.2.2.1) (f i.2.2.2.2.2))
    (17 / N * (17 * SS N δ / N ^ 2))
    (by
      rintro ⟨p, q, r, x, y, z⟩ f g h hb
      dsimp only at h hb ⊢
      rwa [← h p (by simp), ← h q (by simp), ← h r (by simp), ← h x (by simp), ← h y (by simp),
        ← h z (by simp)])
    (fun i => insert_nonempty _ _)
    (by
      rintro ⟨p, q, r, x, y, z⟩ ⟨⟨t1, t2, t3⟩, ⟨e1, e2, e3⟩, e4, e5, e6⟩
      exact prob_triangle hγ hγ1 hδ0 hδ (h.ne t1).symm (h.ne t3) (h.ne t2) e1 e2 e3
        (h.ne23 t1) e4 (h.ne13 t3) (h.ne13 t1) (h.ne13 t2) e5 e6 (h.ne23 t2) (h.ne23 t3))
  let F5 : Fam V (Fin N × Fin N) := Fam.mk' (V × Finset (V × V))
    (fun i => (#i.2 = t ∧ ∀ p ∈ i.2, T i.1 p.1 p.2) ∧
      (∀ p ∈ i.2, ∀ q ∈ i.2, p ≠ q → p.1 ≠ q.1) ∧ ∀ p ∈ i.2, ∀ q ∈ i.2, p.1 ≠ q.2)
    (fun i => insert i.1 (i.2.image Prod.fst ∪ i.2.image Prod.snd))
    (fun i f => ∀ p ∈ i.2, Act δ γ (f i.1) (f p.1) (f p.2))
    ((17 / N) ^ t)
    (by
      rintro ⟨v, S⟩ f g h hb p hp
      dsimp only at h hb hp ⊢
      have e1 := h v (mem_insert_self _ _)
      have e2 := h p.1 (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hp)))
      have e3 := h p.2 (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hp)))
      rw [← e1, ← e2, ← e3]
      exact hb p hp)
    (fun i => insert_nonempty _ _)
    (by
      rintro ⟨v, S⟩ ⟨⟨c1, c2⟩, c3, c4⟩
      dsimp only at c1 c2 c3 c4 ⊢
      have := prob_star (N := N) hγ hδ0 hδ v S (fun p hp => (h.ne (c2 p hp)).symm) c3 c4
      rwa [c1] at this)
  have c1 : ∀ v, F1.load v ≤ 3 * D * (P1 N δ γ * 2 ^ 3) := fun v =>
    Fam.load_mk' _ _ _ _ _ _ _ _ hP1 3 (fun i _ => card_le_three) v _
      (fun S hS => by exact_mod_cast h.count1 v S hS)
  have c2 : ∀ v, F2.load v ≤ 4 * (D * E) * (17 * SS N δ / N ^ 2 * 2 ^ 4) := fun v =>
    Fam.load_mk' _ _ _ _ _ _ _ _ (by positivity) 4 (fun i _ => card_le_four) v _
      (fun S hS => by exact_mod_cast h.count2 v S fun i hi => ⟨(hS i hi).1.1, (hS i hi).2⟩)
  have c3 : ∀ v, F3.load v ≤ 4 * (D * E) * ((17 / N) ^ 2 * 2 ^ 4) := fun v =>
    Fam.load_mk' _ _ _ _ _ _ _ _ (by positivity) 4 (fun i _ => card_le_four) v _
      (fun S hS => by exact_mod_cast h.count2 v S fun i hi => ⟨(hS i hi).1.1, (hS i hi).2⟩)
  have c4 : ∀ v, F4.load v ≤ 6 * (D * D * E) * (17 / N * (17 * SS N δ / N ^ 2) * 2 ^ 6) := fun v =>
    Fam.load_mk' _ _ _ _ _ _ _ _ (by positivity) 6 (fun i _ => card_le_six) v _
      (fun S hS => by exact_mod_cast h.count3 v S fun i hi => ⟨(hS i hi).1.1, (hS i hi).2⟩)
  have c5 : ∀ v, F5.load v ≤ (D.choose t + 2 * (D * D.choose (t - 1))) *
      ((17 / N) ^ t * 2 ^ (2 * t + 1)) := fun v =>
    Fam.load_mk' _ _ _ _ _ _ _ _ (by positivity) (2 * t + 1) (fun i hi => by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans ?_))
      have h1 : #(i.2.image Prod.fst) ≤ t := card_image_le.trans hi.1.1.le
      have h2 : #(i.2.image Prod.snd) ≤ t := card_image_le.trans hi.1.1.le
      omega) v _
      (fun S hS => by exact_mod_cast h.count_star t v S fun i hi => ⟨(hS i hi).1.1, (hS i hi).2⟩)
  obtain ⟨f, hf⟩ := (F1.add (F2.add (F3.add (F4.add F5)))).avoid (by
    intro v
    simp only [Fam.load_add]
    refine le_trans ?_ hload
    unfold Load
    exact add_le_add (c1 v) (add_le_add (c2 v) (add_le_add (c3 v) (add_le_add (c4 v) (c5 v)))))
  have g1 : ∀ i, ¬ F1.bad i f := fun i => hf (Sum.inl i)
  have g2 : ∀ i, ¬ F2.bad i f := fun i => hf (Sum.inr (Sum.inl i))
  have g3 : ∀ i, ¬ F3.bad i f := fun i => hf (Sum.inr (Sum.inr (Sum.inl i)))
  have g4 : ∀ i, ¬ F4.bad i f := fun i => hf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  have g5 : ∀ i, ¬ F5.bad i f := fun i => hf (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have hfar : ∀ {a b c x : V}, Act δ γ (f a) (f b) (f c) → Act δ γ (f a) (f x) (f b) → False := by
    intro a b c x k1 k2
    have := k1.close hγ hδ0.le hδ hN
    linarith [k2.1]
  have p3 : ∀ a b b' c, T a b c → T a b' c → Act δ γ (f a) (f b) (f c) →
      Act δ γ (f a) (f b') (f c) → b = b' := by
    intro a b b' c t1 t2 k1 k2
    by_contra hne
    exact g3 (a, c, b, b') ⟨⟨⟨h.rot t1, h.rot t2⟩, hne⟩, k1, k2⟩
  refine ⟨f, fun a b c t1 k => g1 (a, b, c) ⟨t1, k⟩, ?_, p3, ?_, ?_⟩
  · intro a b c c' t1 t2 k1 k2
    by_contra hne
    exact g2 (a, b, c, c') ⟨⟨⟨t1, t2⟩, hne⟩, k1, k2⟩
  · intro p q r x y z t1 t2 t3 k1 k2 k3
    have e1 : x ≠ y := by
      rintro rfl; exact h.ne t3 (p3 q p r x t1 t2 k1 k2)
    have e2 : x ≠ z := by
      rintro rfl; exact h.ne t2 (p3 p q r x (h.swap t1) t3 k1.symm k3)
    have e3 : y ≠ z := by
      rintro rfl; exact (h.ne t1) (p3 r q p y (h.swap t2) (h.swap t3) k2.symm k3.symm)
    have e4 : p ≠ y := by rintro rfl; exact hfar k1 k2
    have e5 : q ≠ z := by rintro rfl; exact hfar k1.symm k3
    have e6 : r ≠ x := by rintro rfl; exact hfar k2 k1
    exact g4 (p, q, r, x, y, z) ⟨⟨⟨t1, t2, t3⟩, ⟨e1, e2, e3⟩, e4, e5, e6⟩, ⟨k1, k2⟩, k3⟩
  · intro v S s1 s2 s3 hS
    refine g5 (v, S) ⟨⟨⟨hS, s1⟩, s2, ?_⟩, s3⟩
    intro p hp q hq e
    have k1 := s3 p hp
    have k2 := s3 q hq
    rw [← e] at k2
    exact hfar k1 k2

end AngRes
