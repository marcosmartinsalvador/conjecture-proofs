import conjectures.infinite_chess_undecidable.FastMoves

namespace InfiniteChess
namespace Rays

theorem quiet_sound {L : Lines} {w k a b u : ℕ} (h : quiet L w k a b = true) : att L ⟨w, k, a, b, u⟩ true = false := by
  unfold quiet at h
  simp only [fc] at h
  rw [show Nat.mul 4 k = 4 * k from rfl] at h
  simp only [an_eq, Bool.and_eq_true] at h
  obtain ⟨g1, g2, g3, ⟨g4, g5⟩, g6⟩ := h
  have hw := full_of g1
  have hk := I3_spec g2
  have hk1 : Inner 1 k := by unfold Inner at hk ⊢; omega
  have hk2 : Inner 2 k := by unfold Inner at hk ⊢; omega
  rw [beq_eq, decide_eq_true_eq] at g3
  obtain ⟨k1, k2⟩ := guard_spec hk2 g3 (by simpa using g4) (by simpa using g5)
  have H := fst8_mem (oc := occ w) (hi := high8 w) (i := 4 * k) (f := fun l D r => bi (sees L w a b l D) [bad] r)
    (G := fun l D _ => sees L w a b l D = false) (fun _ _ _ _ _ h => h) (r := []) (fun l D r => by
      rw [bi_eq]
      split_ifs with h
      · exact Or.inl (List.mem_singleton.2 rfl)
      · exact Or.inr ⟨List.Subset.refl _, by simpa using h⟩)
  generalize fst8 (occ w) (high8 w) (4 * k) (fun l D r => bi (sees L w a b l D) [bad] r) [] = R at H g6
  cases R with
  | cons x R => exact absurd g6 (by simp)
  | nil =>
    rcases H with H | ⟨-, H⟩
    · simp at H
    unfold att
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false, List.any_eq_false]
    refine ⟨fun D hD h => ?_, fun D hD => by simpa using k1 D hD, fun D hD => by simpa using k2 D hD⟩
    obtain ⟨j, h1, h2, h3⟩ := sees_bit hw hD hk1 h
    have h4 := H D hD _ h1 h2
    simp only at h3 h4
    rw [h4] at h3; simp at h3

theorem ray_reach {w : ℕ} (hw : Full w) {s t : ℕ} (hs : Inner 1 s) {D : Dir} (hD : D ∈ dirs)
    (h : (ray (occ w) (4 * s) D).testBit (4 * t) = true) : reach w D t 32 s = true := by
  obtain ⟨m, hm⟩ := (ray_iff hD hs.lt).1 h
  exact reach_of hw hD 32 m s (by have := hm.2.1; omega) hs hm

theorem shapeF_sound {w s t : ℕ} (hs : Inner 2 s) (h : shapeF w (occ w) (cell w s) (4 * s) (4 * t) = true) :
    shape w (cell w s) s t = true ∧ cell w s ≠ 0 ∧ cell w s ≤ 6 := by
  have hs1 : Inner 1 s := by unfold Inner at hs ⊢; omega
  have hd : ∀ D ∈ diag, D ∈ dirs := by decide
  have ho : ∀ D ∈ orth, D ∈ dirs := by decide
  have full : fullF (occ w) = true → Full w := full_of
  unfold shapeF at h
  simp only [bi_eq, fc, nb_eq, bt_eq, an_eq, beq_eq, decide_eq_true_eq] at h
  unfold shape
  by_cases h1 : cell w s = 1
  · rw [h1] at h ⊢
    simp only [↓reduceIte] at h ⊢
    refine ⟨?_, by norm_num, by norm_num⟩
    unfold Inner at hs
    rw [decide_eq_true_eq]
    split_ifs at h with h2
    · rw [decide_eq_true_eq] at h
      have h : 4 * t + 128 = 4 * s := h
      left
      refine ⟨?_, h2⟩
      simp only [stp]; omega
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      have h : 4 * t + 132 = 4 * s ∨ 4 * t + 124 = 4 * s := h
      right
      refine ⟨h2, ?_⟩
      simp only [stp]; omega
  rw [if_neg h1] at h ⊢
  by_cases h1 : cell w s = 2
  · rw [h1] at h ⊢
    simp only [↓reduceIte] at h ⊢
    refine ⟨?_, by norm_num, by norm_num⟩
    obtain ⟨D, hD, h⟩ := (hop_iff hs).1 h
    exact List.any_eq_true.2 ⟨D, hD, decide_eq_true h⟩
  rw [if_neg h1] at h ⊢
  by_cases h1 : cell w s = 3
  · rw [h1] at h ⊢
    simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
    refine ⟨?_, by norm_num, by norm_num⟩
    obtain ⟨D, hD, h7⟩ := (t_diagR _ _ _).1 h.2
    exact List.any_eq_true.2 ⟨D, hD, ray_reach (full h.1) hs1 (hd D hD) h7⟩
  rw [if_neg h1] at h ⊢
  by_cases h1 : cell w s = 4
  · rw [h1] at h ⊢
    simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
    refine ⟨?_, by norm_num, by norm_num⟩
    obtain ⟨D, hD, h7⟩ := (t_orthR _ _ _).1 h.2
    exact List.any_eq_true.2 ⟨D, hD, ray_reach (full h.1) hs1 (ho D hD) h7⟩
  rw [if_neg h1] at h ⊢
  by_cases h1 : cell w s = 5
  · rw [h1] at h ⊢
    simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
    refine ⟨?_, by norm_num, by norm_num⟩
    obtain ⟨D, hD, h7⟩ := (t_allR _ _ _).1 h.2
    exact List.any_eq_true.2 ⟨D, hD, ray_reach (full h.1) hs1 hD h7⟩
  rw [if_neg h1] at h ⊢
  by_cases h1 : cell w s = 6
  · rw [if_pos h1] at h
    refine ⟨?_, by omega, by omega⟩
    obtain ⟨D, hD, h7⟩ := king_of hs h
    exact decide_eq_true ⟨h1, List.any_eq_true.2 ⟨D, hD, decide_eq_true h7⟩⟩
  · rw [if_neg h1] at h; simp at h

theorem put_two {w s t : ℕ} (h : t ≠ s) (c : ℕ) :
    put (put w s 0) t c = Nat.xor (Nat.xor w (Nat.shiftLeft (cell w s) (4 * s))) (Nat.shiftLeft (Nat.xor c (cell w t)) (4 * t)) := by
  have e1 : put w s 0 = Nat.xor w (Nat.shiftLeft (cell w s) (4 * s)) := by unfold put; rw [Nat.xor_zero]; rfl
  have e2 : cell (put w s 0) t = cell w t := cell_put_ne (by norm_num) h
  rw [← e1]
  generalize put w s 0 = v at e2 ⊢
  unfold put
  rw [e2, Nat.xor_comm (cell w t) c]; rfl

theorem ansF_sound {m : St} {s t : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (h : ansF m s t f = true) :
    f (rep m s t).w (rep m s t).k (rep m s t).a (rep m s t).b (rep m s t).u = true ∧
      ∀ L, att L (rep m s t) true = false → ans L m s t = true := by
  obtain ⟨w, k, a, b, u⟩ := m
  unfold ansF at h
  simp only [fc, an_eq, Bool.and_eq_true] at h
  rw [show Nat.mul 4 s = 4 * s from rfl, show Nat.mul 4 t = 4 * t from rfl, nb_eq, nb_eq] at h
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  have hs := I2_spec g1
  obtain ⟨h1, h2, h3⟩ := shapeF_sound hs g3
  have h4 : cell w t = 0 ∨ 9 ≤ cell w t := by
    rw [bi_eq, beq_eq] at g2
    split_ifs at g2 with h5
    · exact Or.inl (of_decide_eq_true h5)
    · exact Or.inr (Nat.le_of_ble_eq_true g2)
  have h5 : s ≠ t := by rintro rfl; omega
  have e : rep ⟨w, k, a, b, u⟩ s t = ⟨Nat.xor (Nat.xor w (Nat.shiftLeft (cell w s) (4 * s))) (Nat.shiftLeft (Nat.xor (cell w s) (cell w t)) (4 * t)),
      bi (Nat.beq (cell w s) 6) t k, bi (Nat.beq a (Nat.add 100 t)) 0 a, bi (Nat.beq b (Nat.add 100 t)) 0 b, u⟩ := by
    unfold rep
    simp only [bi_eq, beq_eq, decide_eq_true_eq]
    rw [put_two (Ne.symm h5)]
    rfl
  rw [e]
  refine ⟨g5, fun L hL => ?_⟩
  unfold ans
  rw [decide_eq_true_eq, e]
  exact ⟨hs, I3_spec g4, h4, h1, hL⟩

/-- White's check that led to `m` has a right answer. -/
def Fine (L : Lines) (T : List St) (m : St) : Prop :=
  ∃ s t, ans L m s t = true ∧ (rep m s t ∈ T ∨ ∃ c, check L T c (moves L (rep m s t)) = true)

theorem not_bad (L : Lines) (T : List St) : ¬ Fine L T bad := by
  rintro ⟨s, t, h, -⟩
  unfold ans at h
  rw [decide_eq_true_eq] at h
  have h1 := h.2.2.2.1
  have h2 : cell bad.w s = 0 := by simp [bad, cell]
  rw [h2] at h1
  simp [shape] at h1

theorem same_self (x : St) : same x x = true := by unfold same; simp

theorem check_of (L : Lines) (T : List St) : ∀ ms : List St, (∀ m ∈ ms, Fine L T m) → ∃ c, check L T c ms = true := by
  intro ms
  induction ms with
  | nil => intro _; exact ⟨.nil, rfl⟩
  | cons m ms ih =>
    intro h
    obtain ⟨r, hr⟩ := ih fun m' hm => h m' (List.mem_cons_of_mem _ hm)
    obtain ⟨s, t, h1, h2 | ⟨c, h2⟩⟩ := h m List.mem_cons_self
    · obtain ⟨i, hi, h3⟩ := List.mem_iff_getElem.1 h2
      refine ⟨.stop s t i r, ?_⟩
      unfold check
      rw [h1, hr, Bool.and_true, Bool.true_and, List.any_eq_true]
      refine ⟨(T[i], i), ?_, ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
      · rw [h3, decide_eq_true_eq]; exact ⟨rfl, same_self _⟩
    · refine ⟨.go s t c r, ?_⟩
      unfold check
      rw [h1, h2, hr]; rfl

theorem sameF_eq {x y : St} (h : sameF x y = true) : x = y := by
  obtain ⟨w, k, a, b, u⟩ := x
  obtain ⟨w', k', a', b', u'⟩ := y
  unfold sameF at h
  simp only [an_eq, Bool.and_eq_true, beq_eq, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem nth_mem : ∀ (T : List St) (i : ℕ) (m : St), nth T i m = true → m ∈ T := by
  intro T
  induction T with
  | nil => intro i m h; exact absurd h (by simp [nth])
  | cons x T ih =>
    intro i m h
    cases i with
    | zero => rw [← sameF_eq (x := x) (y := m) h]; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih i m h)

theorem checkF_sound {L : Lines} {T : List St} (hT : ∀ y ∈ T, att L y true = false) : ∀ (c : Cert) (ms : List St),
    checkF L T c ms = true → ∀ m ∈ ms, Fine L T m := by
  intro c
  induction c with
  | nil =>
    intro ms h m hm
    cases ms with
    | nil => simp at hm
    | cons x ms => exact absurd h (by simp [checkF])
  | stop s t i r ih =>
    intro ms h m hm
    cases ms with
    | nil => simp at hm
    | cons x ms =>
      have h' : an (ansF x s t fun w k a b u => nth T i ⟨w, k, a, b, u⟩) (checkF L T r ms) = true := h
      rw [an_eq, Bool.and_eq_true] at h'
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨h1, h2⟩ := ansF_sound h'.1
        have h3 := nth_mem T i _ h1
        exact ⟨s, t, h2 L (hT _ h3), Or.inl h3⟩
      · exact ih ms h'.2 m hm
  | go s t c r ih1 ih2 =>
    intro ms h m hm
    cases ms with
    | nil => simp at hm
    | cons x ms =>
      have h' : an (ansF x s t fun w k a b u => checkF L T c (movesF L w k a b u)) (checkF L T r ms) = true := h
      rw [an_eq, Bool.and_eq_true] at h'
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨h1, h2⟩ := ansF_sound h'.1
        have h3 := ih1 _ h1
        rcases movesF_sound L (rep m s t).w (rep m s t).k (rep m s t).a (rep m s t).b (rep m s t).u with h4 | ⟨h4, h5⟩
        · exact absurd (h3 _ h4) (not_bad L T)
        · exact ⟨s, t, h2 L h4, Or.inr (check_of L T _ fun x hx => h3 x (h5 hx))⟩
      · exact ih2 ms h'.2 m hm

theorem all_of {p : St → Bool} (T : List St) (h : List.rec (motive := fun _ => Bool) true (fun y _ ih => an (p y) ih) T = true) :
    ∀ y ∈ T, p y = true := by
  induction T with
  | nil => intro y hy; simp at hy
  | cons x T ih =>
    simp only [an_eq, Bool.and_eq_true] at h ih
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact ih h.2 y hy

/-- Not by `rfl`, so that the kernel does not compare the two sides by computing. -/
theorem fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

/-- **The fast check is right.** -/
theorem planF_ok {P : Plan} (c : Cert) (h : planF P c = true) : P.Ok := by
  obtain ⟨L, ⟨w, k, a, b, u⟩, T⟩ := P
  unfold planF at h
  dsimp only at h
  rw [an_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [fc_eq] at h1
  have hT : ∀ y ∈ T, att L y true = false := fun y hy => quiet_sound (all_of (p := fun y => quiet L y.w y.k y.a y.b) T h1 y hy)
  have h3 := checkF_sound hT c _ h2
  rcases movesF_sound L w k a b u with h4 | ⟨-, h4⟩
  · exact absurd (h3 _ h4) (not_bad L T)
  · exact check_of L T _ fun x hx => h3 x (h4 hx)

end Rays
end InfiniteChess
