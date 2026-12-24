import conjectures.hibbard_deletion_coin.SpineAv
import conjectures.hibbard_deletion_coin.Total

/-! The pairs of keys with the sharp constant: few new keys, then windows, then old ones. -/

namespace Coin

open Finset Function

section Grid

variable {n M : ℕ} [NeZero n] [NeZero M]

/-! ### Stamps with a later clock -/

lemma brun_shift {m t : ℕ} (l : List (Fin n × Bool × ℕ)) : ∀ (θ : ℕ) (c b b' : Fin n → ℕ), m ≤ θ →
    (∀ v, (m ≤ b' v → b v = b' v + t) ∧ (b' v < m → b v < m + t)) →
    ∀ v, (m ≤ brun θ c b' l v → brun (θ + t) c b l v = brun θ c b' l v + t) ∧
      (brun θ c b' l v < m → brun (θ + t) c b l v < m + t) := by
  induction l with
  | nil => intro θ c b b' _ h; exact h
  | cons p l ih =>
    intro θ c b b' hθ h
    simp only [brun]
    have e : θ + t + 1 = θ + 1 + t := by omega
    rw [e]
    refine ih _ _ _ _ (by omega) fun v => ?_
    have h1 := h v
    have h2 := h p.1
    unfold bstep
    split_ifs
    · omega
    · omega
    · exact h1

/-- Only what happens after the first updates matters for the new keys. -/
lemma gone_shift (c : Fin n → Fin M) (l0 l : List (Fin n × Bool × Fin M)) :
    gone false (fun x => n + l0.length ≤ x) c (l0 ++ l) ≤ gone false (fun x => n ≤ x) (crun c l0) l := by
  classical
  have key : ∀ v, (n ≤ stamp (crun c l0) l v → stamp c (l0 ++ l) v = stamp (crun c l0) l v + l0.length) ∧
      (stamp (crun c l0) l v < n → stamp c (l0 ++ l) v < n + l0.length) := by
    have h1 : stamp c (l0 ++ l) = brun (n + l0.length) (ky (crun c l0)) (stamp c l0) (l.map gk) := by
      unfold stamp
      rw [List.map_append, brun_append, List.length_map, ky_crun]
    rw [h1]
    refine brun_shift (m := n) (l.map gk) n _ _ _ le_rfl fun v => ⟨fun h => ?_, fun _ => stamp_lt c l0 v⟩
    exact absurd v.2 (by omega)
  unfold gone cnt
  rw [Nat.cast_le]
  refine card_le_card fun q hq => ?_
  simp only [mem_filter, mem_univ, true_and] at hq ⊢
  rw [crun_append] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  change n + l0.length ≤ stamp c (l0 ++ l) q.2 at h2
  change ∀ x, _ → _ → stamp c (l0 ++ l) q.2 ≤ stamp c (l0 ++ l) x at h3
  have h4 : n ≤ stamp (crun c l0) l q.2 := by
    by_contra h
    have := (key q.2).2 (by omega)
    omega
  refine ⟨h1, h4, fun x hx1 hx2 => ?_⟩
  have h5 := h3 x hx1 hx2
  have h6 := (key q.2).1 h4
  change stamp (crun c l0) l q.2 ≤ stamp (crun c l0) l x
  by_cases h7 : n ≤ stamp (crun c l0) l x
  · have h8 := (key x).1 h7
    omega
  · have h8 := (key x).2 (by omega)
    omega

/-! ### The left spine -/

/-- The pairs with an age in the first `K` windows. -/
lemma spine_windows {A : ℝ} (o : Way) (T : ℕ) (H : ∀ (o : Way) (t m w : ℕ), m ≤ w + n → w ≤ T →
      av (n := n) (M := M) o (t + (m + w)) (spP fun y => n + t ≤ y ∧ y < n + (t + m)) ≤ A) : ∀ K : ℕ,
    av (n := n) (M := M) o T (spP fun x => n + (T - wd n T K) ≤ x) ≤ K * A
  | 0 => by
    have h : av (n := n) (M := M) o T (spP fun x => n + (T - wd n T 0) ≤ x) ≤ av o T fun _ _ => 0 :=
      av_mono fun c l hl => by
        refine (spP_zero c l fun x hx => ?_).le
        have : wd n T 0 = 0 := by simp [wd]
        rw [this]; omega
    rw [av_const] at h
    simpa using h
  | K + 1 => by
    obtain ⟨h1, h2⟩ := wd_succ (n := n) T K
    have h3 : wd n T (K + 1) ≤ T := min_le_left _ _
    have h4 := H o (T - wd n T (K + 1)) (wd n T (K + 1) - wd n T K) (wd n T K)
      (by omega) (min_le_left _ _)
    have e1 : T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K + wd n T K) = T := by omega
    rw [e1] at h4
    have h5 : av (n := n) (M := M) o T (spP fun x => n + (T - wd n T (K + 1)) ≤ x) ≤
        av (n := n) (M := M) o T (spP fun x => n + (T - wd n T (K + 1)) ≤ x ∧
          x < n + (T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K))) +
        av (n := n) (M := M) o T (spP fun x => n + (T - wd n T K) ≤ x) := by
      rw [← av_add]
      refine av_mono fun c l _ => spP_le_add (fun x hx => ?_) c l
      by_cases h : x < n + (T - wd n T (K + 1) + (wd n T (K + 1) - wd n T K))
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (by omega)
    have h6 := spine_windows o T H K
    push_cast
    linarith

end Grid

/-- The left spine has few pairs. -/
theorem spine_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ δ C : ℝ, ∃ n1 : ℕ, 0 < δ ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M → ∀ (o : Way) (W : ℕ), (W : ℝ) ≤ δ * n ^ 3 →
      av (n := n) (M := M) o W (fun c l => ((spine c l).card : ℝ)) ≤ ε * (n * Real.log n) + C * n := by
  have hC := Ce_pos
  set β := min 1 (ε / (32 * Ce)) with hβ
  have hβ0 : 0 < β := lt_min one_pos (by positivity)
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβ2 : 32 * Ce * β ≤ ε := by
    have h1 : β ≤ ε / (32 * Ce) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 / β) (8 * (Ce * (2 + 1 / β)) / ε))
  refine ⟨β ^ 4, 1, max N (max N0 2), by positivity, one_pos, fun n M _ _ hn hnM o W hW => ?_⟩
  have hn1 : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : N0 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : 4 ≤ β * n := by
    have h2 := ((le_max_left _ _).trans hN).trans hNn
    rw [div_le_iff₀ hβ0] at h2; linarith
  have h2 : Ce * (2 + 1 / β) ≤ ε / 8 * n := by
    have h2 := ((le_max_right _ _).trans hN).trans hNn
    rw [div_le_iff₀ hε] at h2; linarith
  have H : ∀ (o : Way) (t m w : ℕ), m ≤ w + n → w ≤ W →
      av (n := n) (M := M) o (t + (m + w)) (spP fun y => n + t ≤ y ∧ y < n + (t + m)) ≤ ε / 4 * n := by
    intro o t m w hm hw
    refine (spP_av hn2 hnM hβ0 (by linarith) o t m w hm).trans ?_
    have h3 : tt n w ≤ β ^ 2 * n + 1 := by
      unfold tt
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h4 : (w : ℝ) ≤ β ^ 4 * n ^ 3 := le_trans (by exact_mod_cast hw) hW
      have h5 : (w : ℝ) / n ≤ β ^ 4 * n ^ 2 := by
        rw [div_le_iff₀ hnp]; linarith [pow_succ (n : ℝ) 2]
      have h6 : 0 ≤ β ^ 2 * n := by positivity
      nlinarith
    have h4 : tt n w / β ≤ β * n + 1 / β := by
      rw [div_le_iff₀ hβ0]
      have : (β * n + 1 / β) * β = β ^ 2 * n + 1 := by field_simp
      rw [this]; exact h3
    have h5 : β ^ 2 * n ≤ β * n := by
      have : β ^ 2 ≤ β := by nlinarith
      gcongr
    calc Ce * (tt n w + (β * n + 1) + tt n w / β) ≤ Ce * ((β * n + 1) + (β * n + 1) + (β * n + 1 / β)) := by
          gcongr
          linarith
      _ = (32 * Ce * β) * (3 / 32 * n) + Ce * (2 + 1 / β) := by ring
      _ ≤ ε * (3 / 32 * n) + ε / 8 * n := by gcongr
      _ ≤ ε / 4 * n := by nlinarith
  set K := 2 * Nat.log 2 n + 3 with hK
  have hK1 : n ^ 2 + 1 ≤ 2 ^ K := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : 2 ^ K = 2 * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by rw [hK]; ring
    rw [h2]; nlinarith
  have hK2 : (K : ℝ) ≤ 4 * Real.log n + 3 := by
    have := log_two_le (n := n) (by omega)
    rw [hK]; push_cast; linarith
  have hWn : W ≤ n ^ 3 := by
    have : (W : ℝ) ≤ (n : ℝ) ^ 3 := by
      refine hW.trans ?_
      have : β ^ 4 ≤ 1 := pow_le_one₀ hβ0.le hβ1
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith
    exact_mod_cast this
  have hw : wd n W K = W := by
    refine min_eq_left (hWn.trans ?_)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 := spine_windows (M := M) o W H K
  rw [hw, Nat.sub_self, Nat.add_zero] at h3
  have h4 : av (n := n) (M := M) o W (fun c l => ((spine c l).card : ℝ)) ≤
      av (n := n) (M := M) o W (spP fun x => n ≤ x) := by
    classical
    refine av_mono fun c l _ => ?_
    unfold spP
    rw [Nat.cast_le]
    refine card_le_card fun q hq => ?_
    have h5 := hq
    rw [spine, mem_filter] at h5
    simp only [mem_filter]
    exact ⟨hq, h5.2.2.1⟩
  refine h4.trans (h3.trans ?_)
  calc (K : ℝ) * (ε / 4 * n) ≤ (4 * Real.log n + 3) * (ε / 4 * n) := by gcongr
    _ = ε * (n * Real.log n) + 3 / 4 * ε * n := by ring
    _ ≤ _ := by nlinarith

/-- The pairs of the last updates, with the sharp constant. -/
theorem recent_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ δ C : ℝ, ∃ n1 : ℕ, 0 < δ ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M → ∀ (o : Way) (W : ℕ), (W : ℝ) ≤ δ * n ^ 3 →
      av (n := n) (M := M) o W (gone false fun x => n ≤ x) +
        av (n := n) (M := M) o.sw W (gone false fun x => n ≤ x) ≤
        (15 / 8 + ε) * (n * Real.log n) + C * n := by
  obtain ⟨δ1, C1, N1, hδ1, hC1, H1⟩ := births_total (ε := ε / 3) (by positivity) (by linarith)
  obtain ⟨δ2, C2, N2, hδ2, hC2, H2⟩ := spine_small (ε := ε / 3) (by positivity) (by linarith)
  refine ⟨min δ1 δ2, C1 + 2 * C2 + 2, max 2 (max N1 N2), lt_min hδ1 hδ2, by positivity,
    fun n M _ _ hn hnM o W hW => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn3 : N1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : N2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have hW1 : (W : ℝ) ≤ δ1 * n ^ 3 := hW.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h3)
  have hW2 : (W : ℝ) ≤ δ2 * n ^ 3 := hW.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h3)
  have key : ∀ o : Way, av (n := n) (M := M) o W (gone false fun x => n ≤ x) ≤
      n + (ε / 3 * (n * Real.log n) + C2 * n) +
        av (n := n) (M := M) o W (fun c l => ∑ i ∈ range W, alL n (bs c l i) * kn (crun c l) (bs c l i)) := by
    intro o
    have h4 : av (n := n) (M := M) o W (gone false fun x => n ≤ x) ≤ av (n := n) (M := M) o W
        (fun c l => (fun c l => (fun _ _ => (n : ℝ)) c l + (fun c l => ((spine c l).card : ℝ)) c l) c l +
          (fun c l => ∑ i ∈ range W, alL n (bs c l i) * kn (crun c l) (bs c l i)) c l) := by
      refine av_mono fun c l hl => ?_
      have := gone_split hn2 c l
      rw [hl] at this
      exact this
    refine h4.trans ?_
    rw [av_add, av_add, av_const]
    have h5 := H2 n M hn4 hnM o W hW2
    linarith
  have h5 := H1 n M hn3 hnM o W hW1
  have h6 := key o
  have h7 := key o.sw
  linarith

/-! ### All ages -/

section Grid

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The windows of the middle ages. -/
lemma middle (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) (T W : ℕ) (hW : W ≤ T) : ∀ J : ℕ,
    av (n := n) (M := M) o T (gone false fun x => n + (T - min T (2 ^ J * W)) ≤ x) ≤
      av (n := n) (M := M) o T (gone false fun x => n + (T - W) ≤ x) + J * (Cwin * n)
  | 0 => by
    rw [pow_zero, one_mul, min_eq_right hW]; simp
  | J + 1 => by
    have ih := middle hn hnM o T W hW J
    set a := min T (2 ^ J * W) with ha
    set b := min T (2 ^ (J + 1) * W) with hb
    have e2 : 2 ^ (J + 1) * W = 2 * (2 ^ J * W) := by ring
    have h1 : a ≤ b := by rw [ha, hb, e2]; omega
    have h2 : b ≤ 2 * a + n := by rw [ha, hb, e2]; omega
    have h3 : b ≤ T := min_le_left _ _
    have h4 := window_av hn hnM o (T - b) (b - a) a (by omega)
    have e1 : T - b + (b - a + a) = T := by omega
    rw [e1] at h4
    have h5 : av (n := n) (M := M) o T (gone false fun x => n + (T - b) ≤ x) ≤
        av (n := n) (M := M) o T (gone false fun x => n + (T - b) ≤ x ∧ x < n + (T - b + (b - a))) +
        av (n := n) (M := M) o T (gone false fun x => n + (T - a) ≤ x) := by
      rw [← av_add]
      refine av_mono fun c l _ => gone_le_add (fun x hx => ?_) c l
      by_cases h : x < n + (T - b + (b - a))
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (by omega)
    push_cast
    linarith

end Grid

/-- All pairs, with the sharp constant. -/
theorem pairs_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C : ℝ, ∃ n1 : ℕ, 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M → ∀ (o : Way) (T : ℕ), n ^ 3 ≤ T →
      av (n := n) (M := M) o T (gone false fun _ => True) +
        av (n := n) (M := M) o.sw T (gone false fun _ => True) ≤
        (15 / 8 + ε) * (n * Real.log n) + C * n := by
  obtain ⟨δ', C, N1, hδ', hC, H⟩ := recent_small hε hε1
  set δ := min δ' 1 with hδe
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 / δ) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (2 / δ)
  have hCw := Cwin_pos
  have hCo := Cold_pos
  refine ⟨C + 2 * (J * Cwin) + 2 * Cold, max N0 (max N1 (max N2 1)), by positivity,
    fun n M _ _ hn hnM o T hT => ?_⟩
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn1 : N1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : N2 ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn3 : 1 ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  set W := ⌊δ * (n : ℝ) ^ 3⌋₊ with hW
  have hW1 : (W : ℝ) ≤ δ * (n : ℝ) ^ 3 := Nat.floor_le (by positivity)
  have hW2 : δ * (n : ℝ) ^ 3 < W + 1 := Nat.lt_floor_add_one _
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have hWT : W ≤ T := by
    have : (W : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    exact le_trans (by exact_mod_cast this) hT
  have h4 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hnp) (sub_nonneg.2 hnp)]
  have h5 : 2 ≤ δ * (n : ℝ) ^ 3 := by
    have h6 : 2 / δ ≤ (n : ℝ) ^ 3 := (hN2.trans (by exact_mod_cast hn2)).trans h4
    rw [div_le_iff₀ hδ] at h6; linarith
  have hJW : n ^ 3 ≤ 2 ^ J * W := by
    have h6 : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ J * (W : ℝ) := by
      have h7 : δ * (n : ℝ) ^ 3 / 2 ≤ W := by linarith
      calc (n : ℝ) ^ 3 = 2 / δ * (δ * (n : ℝ) ^ 3 / 2) := by field_simp
        _ ≤ (2 : ℝ) ^ J * (W : ℝ) := by gcongr
    exact_mod_cast h6
  have key : ∀ o : Way, av (n := n) (M := M) o T (gone false fun _ => True) ≤
      av (n := n) (M := M) (o.at (T - W)) W (gone false fun x => n ≤ x) + J * (Cwin * n) + Cold * n := by
    intro o
    set b := min T (2 ^ J * W) with hb
    have hb1 : n ^ 3 ≤ b := le_min hT hJW
    have hb2 : b ≤ T := min_le_left _ _
    have a1 := old_av hn0 hnM o (T - b) b hb1
    rw [Nat.sub_add_cancel hb2] at a1
    have a2 := middle hn0 hnM o T W hWT J
    rw [← hb] at a2
    have a3 : av (n := n) (M := M) o T (gone false fun _ => True) ≤
        av (n := n) (M := M) o T (gone false fun x => x < n + (T - b)) +
        av (n := n) (M := M) o T (gone false fun x => n + (T - b) ≤ x) := by
      rw [← av_add]
      exact av_mono fun c l _ => gone_le_add (fun x _ => lt_or_ge _ _) c l
    have a4 : av (n := n) (M := M) o T (gone false fun x => n + (T - W) ≤ x) ≤
        av (n := n) (M := M) (o.at (T - W)) W (gone false fun x => n ≤ x) := by
      rw [← av_drop o (T - W) W, Nat.sub_add_cancel hWT]
      refine av_mono fun c l hl => ?_
      have a5 := gone_shift c (l.take (T - W)) (l.drop (T - W))
      rw [List.take_append_drop, List.length_take, hl, min_eq_left (by omega)] at a5
      exact a5
    linarith
  have h6 := H n M hn1 hnM (o.at (T - W)) W (hW1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h3))
  have h7 := key o
  have h8 := key o.sw
  have e : o.sw.at (T - W) = (o.at (T - W)).sw := by rw [← Way.at_succ, Way.at_succ']
  rw [e] at h8
  linarith

end Coin
