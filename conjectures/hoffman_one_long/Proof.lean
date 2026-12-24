import conjectures.hoffman_one_long.Statement
import conjectures.hoffman_one_long.Core

namespace HoffmanOneLong

variable {n : ℕ}

/-- place of the long box on the line in direction `k` through `x` -/
noncomputable def h (x : Fin n → Fin n) (k : Fin n) : ℕ := (At_exists x k).choose

lemma h_lt (x : Fin n → Fin n) (k : Fin n) : h x k < n := (At_exists x k).choose_spec.1

lemma h_At (x : Fin n → Fin n) (k : Fin n) : At x k (h x k) := (At_exists x k).choose_spec.2

lemma At_congr {x x' : Fin n → Fin n} {k : Fin n} (hx : ∀ j, j ≠ k → x j = x' j) (t : ℕ) (ht : At x k t) :
    At x' k t := by
  refine ⟨fun y hy => ?_, fun y hy hy' => ?_⟩
  · rw [← H_congr hx, ← H_congr hx]; exact ht.1 y hy
  · rw [← H_congr hx, ← H_congr hx]; exact ht.2 y hy hy'

/-- axis `i` has the least value of `G` -/
def Long (x : Fin n → Fin n) (i : Fin n) : Prop := ∀ y ≤ n * n, G x (Q x i) ≤ G x y

lemma G_zero (x : Fin n → Fin n) : G x 0 = 0 := by simp [G, cntA]

lemma G_end (x : Fin n → Fin n) : G x (n * n) = 0 := by
  have h : (Finset.univ.filter fun j => Q x j < n * n) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => Q_lt x j
  unfold G cntA
  rw [h, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

lemma Long_exists (hn : 0 < n) (x : Fin n → Fin n) : ∃ i, Long x i := by
  obtain ⟨y1, hy1, hmin⟩ := Finset.exists_min_image (Finset.range (n * n)) (G x) ⟨0, by simp; omega⟩
  simp only [Finset.mem_range] at hy1 hmin
  have hall : ∀ y ≤ n * n, G x y1 ≤ G x y := by
    intro y hy
    rcases lt_or_eq_of_le hy with h | h
    · exact hmin y h
    · rw [h, G_end, ← G_zero x]; exact hmin 0 (by positivity)
  by_contra hc
  push Not at hc
  have hno : ∀ j, Q x j ≠ y1 := by
    intro j hj
    apply hc j
    intro y hy
    rw [hj]; exact hall y hy
  have h1 := G_succ x y1 hno
  have h2 := hall (y1 + 1) hy1
  linarith

noncomputable def ax (hn : 0 < n) (x : Fin n → Fin n) : Fin n := (Long_exists hn x).choose

lemma ax_long (hn : 0 < n) (x : Fin n → Fin n) : Long x (ax hn x) := (Long_exists hn x).choose_spec

lemma dvd_G (x : Fin n → Fin n) (y : ℕ) : (n : ℤ) ∣ G x y + y := by
  exact ⟨cntA x y, by unfold G; ring⟩

lemma eq_of_dvd {i k : Fin n} {a b : ℕ} (ha : a % n = i) (hb : b % n = k) (hd : (n : ℤ) ∣ (a : ℤ) - b) :
    i = k := by
  have h2 : (b : ℤ) ≡ (a : ℤ) [ZMOD n] := Int.modEq_iff_dvd.2 hd
  have h3 : b ≡ a [MOD n] := (Int.natCast_modEq_iff).1 h2
  have h4 : b % n = a % n := h3
  apply Fin.ext
  rw [← ha, ← hb, h4]

lemma Long_unique {x : Fin n → Fin n} {i k : Fin n} (hi : Long x i) (hk : Long x k) : i = k := by
  have h1 := le_antisymm (hi _ (Q_lt x k).le) (hk _ (Q_lt x i).le)
  apply eq_of_dvd (Q_mod x i) (Q_mod x k)
  have := dvd_sub (dvd_G x (Q x i)) (dvd_G x (Q x k))
  rw [h1] at this
  convert this using 1; ring

lemma At_of_Long {x : Fin n → Fin n} {i : Fin n} (hi : Long x i) : At x i (x i) := by
  have e : G x (Q x i) = H x i (Q x i) := by rw [G_eq x i]; simp
  refine ⟨fun y hy => ?_, fun y hy hy' => ?_⟩
  · change H x i (Q x i) ≤ _
    have h1 := hi y (hy.trans (Q_lt x i).le)
    rw [e, G_eq x i, ite_eq_right (by exact not_lt.2 hy)] at h1
    linarith
  · change H x i (Q x i) ≤ _
    have h1 := hi y hy
    rw [e, G_eq x i, ite_eq_left (by exact hy')] at h1
    exact h1

lemma h_eq_of_Long {x : Fin n → Fin n} {i : Fin n} (hi : Long x i) : h x i = x i :=
  At_unique (h_lt x i) (x i).2 (h_At x i) (At_of_Long hi)

/-- if the long box of the line is not before the cell, every value of `G` is at least the value there -/
lemma le_G {x : Fin n → Fin n} {k : Fin n} (hk : (x k : ℕ) ≤ h x k) (y : ℕ) (hy : y ≤ n * n) :
    H x k (n * h x k + k) ≤ G x y := by
  have hQ : Q x k ≤ n * h x k + k := by unfold Q; gcongr
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [G_eq x k]
  rcases le_or_gt y (n * h x k + k) with h1 | h1
  · have := (h_At x k).1 y h1
    split_ifs <;> linarith
  · have := (h_At x k).2 y hy h1
    rw [ite_eq_left (by omega)]
    exact this

lemma Long_of_h {x : Fin n → Fin n} {k : Fin n} (hk : h x k = x k) : Long x k := by
  intro y hy
  have h1 := le_G hk.ge y hy
  have e : G x (Q x k) = H x k (Q x k) := by rw [G_eq x k]; simp
  rw [e]
  rw [hk] at h1
  exact h1

lemma G_at {x : Fin n → Fin n} {k : Fin n} (hk : h x k ≤ x k) :
    G x (n * h x k + k) = H x k (n * h x k + k) := by
  have hQ : n * h x k + k ≤ Q x k := by unfold Q; gcongr
  rw [G_eq x k, ite_eq_right (by omega)]; ring

/-- if the long box of the line is at the cell or before it, the least value of `G` is taken at `Q x k` or before -/
lemma ax_le {x : Fin n → Fin n} {k l : Fin n} (hl : Long x l) (hk : h x k ≤ x k) : Q x l ≤ Q x k := by
  rcases lt_or_eq_of_le hk with h1 | h1
  · by_contra hc
    push Not at hc
    have hQ : n * h x k + k + 1 ≤ Q x k := by unfold Q; have := k.pos; nlinarith
    have h2 := (h_At x k).2 _ (Q_lt x l).le (by omega)
    have h3 := hl (n * h x k + k + 1) (hQ.trans (Q_lt x k).le)
    rw [G_eq x k, ite_eq_left hc, G_eq x k (n * h x k + k + 1), ite_eq_right (by omega), H_succ x k _ (pt_mod k _)] at h3
    linarith
  · rw [Long_unique hl (Long_of_h h1)]

lemma Q_lt_Q {c v : Fin n → Fin n} {k : Fin n} (hk : c k < v k) : Q c k < Q v k := by
  have hn := k.pos
  have : (c k : ℕ) < v k := hk
  unfold Q; nlinarith

lemma core {c v : Fin n → Fin n} {lc lv : Fin n} (hc : Long c lc) (hv : Long v lv)
    (hU : ∀ k, c k < v k → h c k ≤ c k ∧ (v k : ℕ) ≤ h v k)
    (hL : ∀ k, v k < c k → h v k ≤ v k ∧ (c k : ℕ) ≤ h c k)
    (hne : ∃ k, c k < v k) (hz : (∃ k, v k < c k) → Q c lc ≤ Q v lv) : False := by
  classical
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => c k < v k) (Q v)
    (by obtain ⟨k, hk⟩ := hne; exact ⟨k, by simpa using hk⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  obtain ⟨hk1, hk2⟩ := hU k hk
  have hQk := Q_lt_Q hk
  -- `G` takes the same value for `c` and `v` at the point of the long axis of `c`
  have e1 : G v (Q c lc) = G c (Q c lc) := by
    have : cntA v (Q c lc) = cntA c (Q c lc) := by
      unfold cntA
      congr 1
      apply Finset.filter_congr
      intro j _
      rcases lt_trichotomy (c j) (v j) with hj | hj | hj
      · have h1 := ax_le hc (hU j hj).1
        have h2 := Q_lt_Q hj
        constructor <;> intro <;> omega
      · have : Q v j = Q c j := by unfold Q; rw [hj]
        rw [this]
      · have h1 := ax_le hv (hL j hj).1
        have h2 := Q_lt_Q hj
        have h3 := hz ⟨j, hj⟩
        constructor <;> intro <;> omega
    unfold G; rw [this]
  set T := n * h c k + (k : ℕ) with hT
  set T' := n * h v k + (k : ℕ) with hT'
  have hTQ : T ≤ Q c k := by rw [hT]; unfold Q; gcongr
  have hTQ' : Q v k ≤ T' := by rw [hT']; unfold Q; gcongr
  have hT'lt : T' < n * n := pt_lt k (h_lt v k)
  -- comparison after the point of `k` in `v`
  have e2 : H c k (T' + 1) ≤ H v k (T' + 1) := by
    have h1 : cntA c (T' + 1) ≤ cntA v (T' + 1) := by
      apply Finset.card_le_card
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hj
      rcases lt_trichotomy (c j) (v j) with h | h | h
      · have := hmax j h; omega
      · have : Q v j = Q c j := by unfold Q; rw [h]
        omega
      · have := Q_lt_Q h; omega
    have h2 : G c (T' + 1) ≤ G v (T' + 1) := by
      unfold G
      have : (n : ℤ) * cntA c (T' + 1) ≤ n * cntA v (T' + 1) := by gcongr
      linarith
    rw [G_eq c k, G_eq v k, ite_eq_left (by omega), ite_eq_left (by omega)] at h2
    linarith
  have e3 : H c k T ≤ H v k T' := by
    apply le_of_dvd (dvd_pts c v k _ _)
    have h1 := (h_At c k).2 (T' + 1) (by omega) (by omega)
    have h2 := H_succ v k T' (pt_mod k _)
    linarith
  have e4 : G c (Q c lc) ≤ H c k T := by
    rw [← G_at hk1]; exact hc _ (hTQ.trans (Q_lt c k).le)
  have e5 : H v k T' ≤ G v (Q c lc) := le_G hk2 _ (Q_lt c lc).le
  -- so all are equal and `k` is the long axis of `c`
  have e6 : G c (Q c lc) = H c k T := by linarith
  have e7 : lc = k := by
    apply eq_of_dvd (Q_mod c lc) (pt_mod k (h c k))
    have := dvd_sub (dvd_G c (Q c lc)) (emod_H c k T)
    rw [e6] at this
    have h9 : ((Q c lc : ℕ) : ℤ) - (T : ℕ) = H c k T + (Q c lc : ℕ) - (H c k T + (T : ℕ)) := by ring
    rw [← hT, h9]; exact this
  have e8 : ∀ j, Q v j ≠ Q c lc := by
    intro j hj
    have h1 := Q_inj hj
    rw [h1, e7] at hj
    omega
  have e9 := le_G hk2 (Q c lc + 1) (Q_lt c lc)
  rw [G_succ v _ e8] at e9
  linarith

/-- two different cells do not look away from each other on every axis where they differ -/
lemma apart {c v : Fin n → Fin n} (hcv : c ≠ v)
    (hU : ∀ k, c k < v k → h c k ≤ c k ∧ (v k : ℕ) ≤ h v k)
    (hL : ∀ k, v k < c k → h v k ≤ v k ∧ (c k : ℕ) ≤ h c k) : False := by
  obtain ⟨k0, hk0⟩ := Function.ne_iff.1 hcv
  have hn := k0.pos
  have hc := ax_long hn c
  have hv := ax_long hn v
  by_cases h1 : ∃ k, c k < v k
  · by_cases h2 : ∃ k, v k < c k
    · rcases le_total (Q c (ax hn c)) (Q v (ax hn v)) with h3 | h3
      · exact core hc hv hU hL h1 fun _ => h3
      · exact core hv hc hL hU h2 fun _ => h3
    · exact core hc hv hU hL h1 fun h => absurd h h2
  · have h2 : ∃ k, v k < c k := by
      push Not at h1
      exact ⟨k0, lt_of_le_of_ne (h1 k0) (Ne.symm hk0)⟩
    exact core hv hc hL hU h2 fun h => absurd h h1

/-- the wall before cell `x` on axis `k` -/
noncomputable def lo (a b : ℝ) (x : Fin n → Fin n) (k : Fin n) : ℝ :=
  a * (x k : ℕ) + if h x k < x k then b - a else 0

/-- the side of the box of cell `x` on axis `k` -/
noncomputable def side (a b : ℝ) (x : Fin n → Fin n) (k : Fin n) : ℝ :=
  a + if h x k = x k then b - a else 0

lemma lo_add_side (a b : ℝ) (x : Fin n → Fin n) (k : Fin n) :
    lo a b x k + side a b x k = a * ((x k : ℕ) + 1) + if h x k ≤ x k then b - a else 0 := by
  unfold lo side
  rcases lt_trichotomy (h x k) (x k) with h1 | h1 | h1
  · rw [ite_eq_left h1, ite_eq_right h1.ne, ite_eq_left h1.le]; ring
  · rw [ite_eq_right h1.not_lt, ite_eq_left h1, ite_eq_left h1.le]; ring
  · rw [ite_eq_right h1.not_gt, ite_eq_right h1.ne', ite_eq_right (not_le.2 h1)]; ring

lemma walls {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {c v : Fin n → Fin n} {k : Fin n} (hk : c k < v k)
    (hw : lo a b v k < lo a b c k + side a b c k) : h c k ≤ c k ∧ (v k : ℕ) ≤ h v k := by
  rw [lo_add_side] at hw
  unfold lo at hw
  have h1 : ((c k : ℕ) : ℝ) + 1 ≤ (v k : ℕ) := by exact_mod_cast hk
  have h2 : a * (((c k : ℕ) : ℝ) + 1) ≤ a * (v k : ℕ) := by gcongr
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  rcases hc with hc | hc
  · rw [ite_eq_right (not_le.2 hc)] at hw
    split_ifs at hw <;> linarith
  · rw [ite_eq_left hc] at hw
    split_ifs at hw <;> linarith

end HoffmanOneLong

open HoffmanOneLong in
theorem result : Claim := by
  classical
  intro n s a j ha hs hj
  have hn : 0 < n := j.pos
  have hs' : ∀ i, s i = a + if i = j then s j - a else 0 := by
    intro i
    by_cases hi : i = j
    · rw [hi, ite_eq_left rfl]; ring
    · rw [ite_eq_right hi, hs i hi]; ring
  have hsum : ∑ i, s i = a * n + (s j - a) := by
    rw [Finset.sum_congr rfl fun i _ => hs' i, Finset.sum_add_distrib]
    simp [mul_comm]
  let e : Fin (n ^ n) ≃ (Fin n → Fin n) := finFunctionFinEquiv.symm
  have hside : ∀ (x : Fin n → Fin n) k, s (Equiv.swap (ax hn x) j k) = side a (s j) x k := by
    intro x k
    rw [hs']
    unfold side
    congr 1
    have h1 : (Equiv.swap (ax hn x) j k = j) ↔ h x k = x k := by
      constructor
      · intro h1
        have : k = ax hn x := by
          have := congrArg (Equiv.swap (ax hn x) j) h1
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        rw [this]; exact h_eq_of_Long (ax_long hn x)
      · intro h1
        rw [Long_unique (Long_of_h h1) (ax_long hn x), Equiv.swap_apply_left]
    simp only [h1]
  refine ⟨fun m k => lo a (s j) (e m) k, fun m => Equiv.swap (ax hn (e m)) j, ?_, ?_⟩
  · intro m k
    rw [hside, lo_add_side, hsum]
    constructor
    · change 0 ≤ lo a (s j) (e m) k
      unfold lo
      have : 0 ≤ a * ((e m k : ℕ) : ℝ) := by positivity
      split_ifs <;> linarith
    · have h1 : ((e m k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e m k).2
      have h2 : a * (((e m k : ℕ) : ℝ) + 1) ≤ a * n := by gcongr
      split_ifs <;> linarith
  · intro m m' hmm
    rw [Set.disjoint_left]
    intro q hq hq'
    simp only [Set.mem_univ_pi, Set.mem_Ioo, hside] at hq hq'
    refine apart (e.injective.ne hmm) (fun k hk => ?_) (fun k hk => ?_)
    · exact walls ha hj hk ((hq' k).1.trans (hq k).2)
    · exact walls ha hj hk ((hq k).1.trans (hq' k).2)
