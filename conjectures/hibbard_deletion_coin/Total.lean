import conjectures.hibbard_deletion_coin.KeyNum

/-! The new constant: the keys between a new key and its older neighbour, summed over the new keys. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

lemma alL_cases (y : Fin 3 → ℤ) : (alL n y = 1 ∧ slot n (y 0) ≠ slot n (y 1) ∧ slot n (y 1) ≠ slot n (y 2)) ∨
    alL n y = 0 := by
  unfold alL
  split_ifs with h
  · exact Or.inl ⟨rfl, h.1, h.2.1⟩
  · exact Or.inr rfl

/-- The gains of the new keys add up to at most `n log n` and little more. -/
lemma births_gain (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    ∑ i ∈ range l.length, alL n (bs c l i) * lgain (xl M (bs c l i)) (yl M (bs c l i)) ≤
      n * Real.log n + 1 + 2 * ∑ i ∈ range l.length, alL n (bs c l i) * 1 := by
  classical
  set S := (range l.length).filter fun i => alL n (bs c l i) = 1 with hS
  have hz : ∀ i, i ∈ range l.length → i ∉ S → alL n (bs c l i) = 0 := by
    intro i hi h
    rcases alL_cases (n := n) (bs c l i) with h1 | h1
    · exact absurd (mem_filter.2 ⟨hi, h1.1⟩) h
    · exact h1
  have hone : ∀ i ∈ S, alL n (bs c l i) = 1 := fun i hi => (mem_filter.1 hi).2
  have hsub : S ⊆ range l.length := filter_subset _ _
  have e1 : ∑ i ∈ range l.length, alL n (bs c l i) * lgain (xl M (bs c l i)) (yl M (bs c l i)) =
      ∑ i ∈ S, lgain (((bs c l i 1 : ℝ) - bs c l i 0) / M) (((bs c l i 2 : ℝ) - bs c l i 1) / M) := by
    rw [← sum_subset hsub fun i hi h => by rw [hz i hi h, zero_mul]]
    exact sum_congr rfl fun i hi => by rw [hone i hi, one_mul]; rfl
  have e2 : ∑ i ∈ range l.length, alL n (bs c l i) * 1 = S.card := by
    rw [← sum_subset hsub fun i hi h => by rw [hz i hi h, zero_mul],
      sum_congr rfl fun i hi => by rw [hone i hi], sum_const, nsmul_eq_mul]; ring
  rw [e1, e2]
  refine arcs_sum (a := fun i => bs c l i 0) (v := fun i => bs c l i 1) (b := fun i => bs c l i 2)
    (Nat.pos_of_neZero n) (Nat.pos_of_neZero M) S ?_ ?_
  · intro k hk
    obtain ⟨-, h1, h2, h3⟩ := bs_order hn c l k
    have h4 := hone k hk
    rcases alL_cases (n := n) (bs c l k) with h5 | h5
    · refine ⟨lt_of_le_of_ne h1 fun h => h5.2.1 (by rw [h]), lt_of_le_of_ne h2 fun h => h5.2.2 (by rw [h]), ?_⟩
      push_cast; linarith
    · rw [h5] at h4; norm_num at h4
  · intro j _ k hk hjk z hz
    have hk' := mem_range.1 (hsub hk)
    have hout := bs_out hn c l hjk hk'
    obtain ⟨r1, a1, a2⟩ := hz
    push_cast at a1 a2
    have key : ∀ m m' : Fin 3, Inn (n * M) (bs c l j m) (bs c l j m') z →
        bs c l k 2 - bs c l k 0 ≤ bs c l j m' - bs c l j m := by
      rintro m m' ⟨r2, b1, b2⟩
      push_cast at b1 b2
      have e : (n * M : ℤ) * (r1 - r2) = n * M * r1 - n * M * r2 := by ring
      have h1 := hout m (r1 - r2)
      have h2 := hout m' (r1 - r2)
      rw [e] at h1 h2
      have h3 : bs c l j m + (n * M * r1 - n * M * r2) ≤ bs c l k 0 := by
        rcases h1 with h | h
        · exact h
        · linarith
      have h4 : bs c l k 2 ≤ bs c l j m' + (n * M * r1 - n * M * r2) := by
        rcases h2 with h | h
        · linarith
        · exact h
      linarith
    exact ⟨key 0 1, key 1 2⟩

lemma lgain_symm (X Y : ℝ) : lgain X Y = lgain Y X := by unfold lgain; rw [add_comm X Y]; ring

end

lemma total_alg {η A S L G D N c1 c2 c3 R : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 64) (hA0 : 0 ≤ A) (hS0 : 0 ≤ S)
    (hN : 0 ≤ N) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (hA : A ≤ η * (A + S) + c2) (hL : L ≤ η * (A + S) + c1) (hG : G ≤ N + 1 + 2 * A)
    (hS : S ≤ L + 15 / 8 * G + 3 * A) (hD : D ≤ 2 * (η * (A + S) + c3)) (hR : R ≤ S + 6 * A + D) :
    R ≤ (15 / 8 + 64 * η) * N + 100 * (c1 + c2 + c3 + 1) := by
  have a0 : η * A ≤ 1 / 64 * A := by gcongr
  have a0' : 0 ≤ η * S := by positivity
  have a1 : A ≤ 1.02 * (η * S + c2) := by linarith
  set B := c1 + 7.14 * c2 + 15 / 8 * (N + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  have a2 : S ≤ B + 8.14 * (η * S) := by rw [hB]; linarith
  have a3 : S ≤ (1 + 10 * η) * B := by
    have e1 : 0 < 1 - 8.14 * η := by linarith
    have e2 : S * (1 - 8.14 * η) ≤ B := by linarith
    have e3 : 1 ≤ (1 + 10 * η) * (1 - 8.14 * η) := by nlinarith
    have e4 : S * (1 - 8.14 * η) ≤ (1 + 10 * η) * B * (1 - 8.14 * η) := by
      calc _ ≤ 1 * B := by linarith
        _ ≤ (1 + 10 * η) * (1 - 8.14 * η) * B := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right e4 e1
  have a4 : R ≤ (1 + 8.2 * η) * S + 6.2 * c2 + 2 * c3 := by linarith
  have a5 : (1 + 8.2 * η) * S ≤ (1 + 19.5 * η) * B := by
    calc _ ≤ (1 + 8.2 * η) * ((1 + 10 * η) * B) := by gcongr
      _ = ((1 + 8.2 * η) * (1 + 10 * η)) * B := by ring
      _ ≤ _ := by gcongr; nlinarith
  have a6 : (1 + 19.5 * η) * B ≤ (15 / 8 + 64 * η) * N + 1.31 * (c1 + 7.14 * c2 + 15 / 8) := by
    have e1 : (1 + 19.5 * η) * (c1 + 7.14 * c2 + 15 / 8) ≤ 1.31 * (c1 + 7.14 * c2 + 15 / 8) := by
      gcongr; linarith
    have e2 : 0 ≤ η * N := by positivity
    have e3 : (1 + 19.5 * η) * B = (1 + 19.5 * η) * (c1 + 7.14 * c2 + 15 / 8) +
        (15 / 8 * N + 36.5625 * (η * N)) := by rw [hB]; ring
    rw [e3]; linarith
  linarith

/-- The bound for one tree side: both sides together have the constant `15 / 8`. -/
theorem births_total {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ δ C : ℝ, ∃ n1 : ℕ, 0 < δ ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M → ∀ (o : Way) (W : ℕ), (W : ℝ) ≤ δ * n ^ 3 →
      av (n := n) (M := M) o W (fun c l => ∑ i ∈ range W, alL n (bs c l i) * kn (crun c l) (bs c l i)) +
      av (n := n) (M := M) o.sw W (fun c l => ∑ i ∈ range W, alL n (bs c l i) * kn (crun c l) (bs c l i)) ≤
        (15 / 8 + ε) * (n * Real.log n) + C * n := by
  set η := ε / 64 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, C1, n1, hδ, hC1, H1⟩ := circle_small hη0
  obtain ⟨C2, hC2, H2⟩ := SS_one hη0
  obtain ⟨C3, hC3, H3⟩ := SS_DD hη0
  obtain ⟨C0, hC0, H0⟩ := St_In
  refine ⟨δ, 100 * ((C1 + C2 + C3) * C0 + 1), max n1 (max N0 8), hδ, by positivity, ?_⟩
  intro n M _ _ hn hnM o W hW
  have hn1 : n1 ≤ n := (le_max_left _ _).trans hn
  have hnN : N0 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn8 : 8 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : 2 ≤ n := by omega
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnp
  have hI := H0 n M (by omega) hnM o
  set sX := ∑ w ∈ range W, Fw (n := n) (M := M) o w (fun _ y => alL n y * xl M y) with hsX
  set sY := ∑ w ∈ range W, Fw (n := n) (M := M) o w (fun _ y => alL n y * yl M y) with hsY
  set sA := ∑ w ∈ range W, Fw (n := n) (M := M) o w (fun _ y => alL n y * 1) with hsA
  set sG := ∑ w ∈ range W, Fw (n := n) (M := M) o w (fun _ y => alL n y * lgain (xl M y) (yl M y)) with hsG
  -- the sums as averages of sums over ages
  have eA : sA = St (n := n) (M := M) o (SS o W fun _ _ _ => 1) := sum_Fw_St hn2 o W fun _ => 1
  have eX : sX = St (n := n) (M := M) o (SS o W fun _ _ s => xd M s) := sum_Fw_St hn2 o W _
  have eY : sY = St (n := n) (M := M) o (SS o W fun _ _ s => yd M s) := sum_Fw_St hn2 o W _
  have eG : sG = St (n := n) (M := M) o (SS o W fun _ _ s => lgain (xd M s) (yd M s)) :=
    sum_Fw_St hn2 o W _
  have eZ : St (n := n) (M := M) o (SS o W fun _ _ s => zz M s) = sA + sX + sY := by
    rw [eA, eX, eY, ← St_add, ← St_add]
    refine St_congr hn2 o fun A s _ => ?_
    rw [← SS_add, ← SS_add]
    congr 1
    funext _ _ s
    rw [zz_eq]
  have hZsw : St (n := n) (M := M) o.sw (SS o.sw W fun _ _ s => zz M s) =
      St (n := n) (M := M) o (SS o W fun _ _ s => zz M s) := by
    have h1 := sum_Fw_St (M := M) hn2 o W fun y => 1 + xl M y + yl M y
    have h2 := sum_Fw_St (M := M) hn2 o.sw W fun y => 1 + xl M y + yl M y
    have h3 : (fun (_ : ℕ) (_ : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) => zz M s) =
        fun _ _ s => 1 + xl M (fun i => (s i).loc) + yl M fun i => (s i).loc := by
      funext _ _ s; rw [zz_eq]; rfl
    rw [h3, ← h1, ← h2]
    refine sum_congr rfl fun w _ => ?_
    rw [Fw_mir (mir_fun fun x y => 1 + x + y)]
    simp only [add_right_comm (1 : ℝ)]
  -- few triples are alive
  have hA : sA ≤ η * (sA + (sX + sY)) + C2 * (n * C0) := by
    rw [← add_assoc, ← eZ, eA, ← St_mul]
    calc _ ≤ St (n := n) (M := M) o (fun A s => η * SS o W (fun _ _ s => zz M s) A s + (C2 * n) * In A s) :=
          St_mono hn2 o fun A s hs => (H2 n M hnN hnM o W A s hs).trans (le_of_eq (by ring))
      _ ≤ _ := by rw [St_add, St_mul o (C2 * n)]; nlinarith [mul_pos hC2 (by linarith : (0:ℝ) < n)]
  -- the main theorem on the circle
  have hL : St (n := n) (M := M) o (SS o W fun _ _ s => lam (xd M s) (yd M s)) ≤
      η * (sA + (sX + sY)) + C1 * (n * C0) := by
    rw [← add_assoc, ← eZ, ← St_mul]
    calc _ ≤ St (n := n) (M := M) o (fun A s => η * SS o W (fun _ _ s => zz M s) A s + (C1 * n) * In A s) :=
          St_mono hn2 o fun A s hs => (H1 n M hn1 hnM o W A s hs hW).trans (le_of_eq (by ring))
      _ ≤ _ := by rw [St_add, St_mul o (C1 * n)]; nlinarith [mul_pos hC1 (by linarith : (0:ℝ) < n)]
  -- what is known
  have hD : St (n := n) (M := M) o (SS o W fun _ A s => DD A s) +
      St (n := n) (M := M) o.sw (SS o.sw W fun _ A s => DD A s) ≤ 2 * (η * (sA + (sX + sY)) + C3 * (n * C0)) := by
    have h1 : ∀ o : Way, St (n := n) (M := M) o (SS o W fun _ A s => DD A s) ≤
        η * St (n := n) (M := M) o (SS o W fun _ _ s => zz M s) + C3 * (n * C0) := by
      intro o
      have hI := H0 n M (by omega) hnM o
      rw [← St_mul]
      calc _ ≤ St (n := n) (M := M) o (fun A s => η * SS o W (fun _ _ s => zz M s) A s + (C3 * n) * In A s) :=
            St_mono hn2 o fun A s hs => (H3 n M hnN hnM o W A s hs).trans (le_of_eq (by ring))
        _ ≤ _ := by rw [St_add, St_mul o (C3 * n)]; nlinarith [mul_pos hC3 (by linarith : (0:ℝ) < n)]
    have h2 := h1 o
    have h3 := h1 o.sw
    rw [hZsw] at h3
    rw [eZ, add_assoc] at h2 h3
    linarith
  -- the arcs
  have hG : sG ≤ n * Real.log n + 1 + 2 * sA := by
    have m1 : Mir n M (fun y => alL n y * lgain (xl M y) (yl M y)) fun y => alL n y * lgain (xl M y) (yl M y) := by
      have := mir_fun (n := n) (M := M) lgain
      simpa only [lgain_symm (yl M _)] using this
    have m2 : Mir n M (fun y => alL n y * 1) fun y => alL n y * 1 := mir_fun fun _ _ => 1
    rw [hsG, hsA, ← sum_Fw m1, ← sum_Fw m2, ← av_births, ← av_births, ← av_const (n := n) (M := M) o W
      ((n : ℝ) * Real.log n + 1), ← av_mul, ← av_add]
    refine av_mono fun c l hl => ?_
    rw [← hl]
    exact births_gain hn2 c l
  -- from the main theorem to the sum of the lengths
  have hS : sX + sY ≤ St (n := n) (M := M) o (SS o W fun _ _ s => lam (xd M s) (yd M s)) + 15 / 8 * sG + 3 * sA := by
    rw [eX, eY, eG, eA, ← St_mul, ← St_mul, ← St_add, ← St_add, ← St_add]
    refine St_mono hn2 o fun A s hs => ?_
    rw [← SS_mul, ← SS_mul, ← SS_add, ← SS_add, ← SS_add]
    refine SS_mono hn2 o W (fun _ _ A s hs ha => ?_) hs
    have hM := M_pos' (M := M)
    have x0 : 0 < xd M s := by
      refine div_pos (sub_pos.2 ?_) hM
      exact_mod_cast lt_of_le_of_ne hs.l01 fun h => ha.1 (by rw [h])
    have y0 : 0 < yd M s := by
      refine div_pos (sub_pos.2 ?_) hM
      exact_mod_cast lt_of_le_of_ne hs.l12 fun h => ha.2.1 (by rw [h])
    have h1 := lam_ge x0.le y0.le
    have h2 := lgain_ge x0 y0
    have h3 : xd M s * yd M s / (1 + xd M s + yd M s) ≤ xd M s * yd M s / (xd M s + yd M s) := by
      gcongr; linarith
    linarith
  -- both sides
  set φ : ℕ → Way → ℝ := fun w o => Fw (n := n) (M := M) o w (fun _ y => alL n y * xl M y) +
    3 * Fw (n := n) (M := M) o w (fun _ y => alL n y * 1) +
      St (n := n) (M := M) o (fun A s => (itr T o w fun A s => al n s * DD A s) A s) with hφ
  have hR : av (n := n) (M := M) o W (fun c l => ∑ i ∈ range W, alL n (bs c l i) * kn (crun c l) (bs c l i)) +
      av (n := n) (M := M) o.sw W (fun c l => ∑ i ∈ range W, alL n (bs c l i) * kn (crun c l) (bs c l i)) ≤
      (sX + sY) + 6 * sA + (St (n := n) (M := M) o (SS o W fun _ A s => DD A s) +
        St (n := n) (M := M) o.sw (SS o.sw W fun _ A s => DD A s)) := by
    rw [av_births o W fun c y => alL n y * kn c y, av_births o.sw W fun c y => alL n y * kn c y,
      ← sum_add_distrib]
    have h1 : ∀ i ∈ range W, Fw (n := n) (M := M) (o.at (i + 1)) (W - 1 - i) (fun c y => alL n y * kn c y) +
        Fw (n := n) (M := M) (o.sw.at (i + 1)) (W - 1 - i) (fun c y => alL n y * kn c y) ≤
        φ (W - 1 - i) o + φ (W - 1 - i) o.sw := by
      intro i _
      rw [← pair_at (φ (W - 1 - i)) o (i + 1)]
      exact add_le_add (Fw_kn hn2 _ _) (Fw_kn hn2 _ _)
    refine (sum_le_sum h1).trans ?_
    rw [sum_range_reflect (fun w => φ w o + φ w o.sw) W]
    have h2 : ∀ w, φ w o + φ w o.sw = (Fw (n := n) (M := M) o w (fun _ y => alL n y * xl M y) +
        Fw (n := n) (M := M) o w (fun _ y => alL n y * yl M y) +
        6 * Fw (n := n) (M := M) o w (fun _ y => alL n y * 1)) +
        (St (n := n) (M := M) o (fun A s => (itr T o w fun A s => al n s * DD A s) A s) +
        St (n := n) (M := M) o.sw (fun A s => (itr T o.sw w fun A s => al n s * DD A s) A s)) := by
      intro w
      simp only [hφ]
      rw [Fw_mir (mir_fun fun x _ => x), Fw_mir (mir_fun fun _ _ => 1)]
      ring
    rw [sum_congr rfl fun w _ => h2 w, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← St_sum, ← St_sum]
    exact le_rfl
  have hsA0 : 0 ≤ sA := by
    rw [eA, ← St_const (n := n) (M := M) o 0]
    exact St_mono hn2 o fun A s hs => SS_nonneg hn2 o W (fun _ _ _ _ _ _ => zero_le_one) hs
  have hsS0 : 0 ≤ sX + sY := by
    rw [eX, eY, ← St_add, ← St_const (n := n) (M := M) o 0]
    exact St_mono hn2 o fun A s hs => add_nonneg (SS_nonneg hn2 o W (fun _ _ _ _ h _ => h.xd_nonneg) hs)
      (SS_nonneg hn2 o W (fun _ _ _ _ h _ => h.yd_nonneg) hs)
  have hfin := total_alg hη0 (by rw [hη]; linarith) hsA0 hsS0 (by positivity) (by positivity) (by positivity)
    (by positivity) hA hL hG hS hD hR
  refine hfin.trans ?_
  have e1 : 64 * η = ε := by rw [hη]; ring
  rw [e1]
  nlinarith

end Coin
