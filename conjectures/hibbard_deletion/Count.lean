import conjectures.hibbard_deletion.Flow

/-! How many walkers there are, and where they are, on average. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-- Averages of what a walker sees. -/
lemma EE_val {S : Type*} (hop : (Fin n → ℕ) → Fin n → S → S) (ψ : S → ℝ) (w : ℕ)
    (s : (Fin n → ℕ) → S) :
    EE n M w (fun c l => ψ (go hop c (s c) l)) =
      cav (full n M) (fun c => val M hop ψ w c (s c)) := by
  unfold EE
  congr 1; ext c
  rw [val_eq_lav]

/-- Take the first update out of an average. -/
lemma EE_step (hM : 0 < M) (w : ℕ)
    {F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ} {G : Fin n → (Fin n → ℕ) → List (Fin n × ℕ) → ℝ}
    (hFG : ∀ c p l, F c (p :: l) ≤ G p.1 (update c p.1 p.2) l) (hG : ∀ i c l, 0 ≤ G i c l) :
    EE n M (w + 1) F ≤ (∑ i, EE n M w (G i)) / n := by
  classical
  have h1 : ∀ c : Fin n → ℕ, lav n M (w + 1) (fun l => if Good c l then F c l else 0) ≤
      (1 / n) * ∑ i, (∑ u ∈ Icc 1 M, (fun c' => lav n M w
        (fun l => if Good c' l then G i c' l else 0)) (update c i u)) / M := by
    intro c
    rw [lav, div_eq_mul_one_div, mul_comm]
    gcongr with i _ u _
    refine lav_mono fun l _ _ => ?_
    split_ifs with h1 h2 h2
    · exact hFG c (i, u) l
    · exact absurd h1.2 h2
    · exact hG _ _ _
    · exact le_rfl
  unfold EE
  refine (cav_mono fun c _ => h1 c).trans (le_of_eq ?_)
  rw [cav_const_mul, cav_sum, one_div, inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact refresh hM i (fun c' => lav n M w (fun l => if Good c' l then G i c' l else 0))

/-- The average number of new first keys above `a` whose walker stays apart. -/
lemma EE_fresh (hn : 2 ≤ n) (hM : 16 * n ≤ M) {a₀ : ℕ} (ha₀ : a₀ ≤ M) {B : ℕ} (hB : 4 * B ≤ 3 * M) (w : ℕ) :
    EE n M w (fresh M a₀ B) ≤ (1 + 32784 * √n * √w) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM0 : 0 < M := by omega
  induction w with
  | zero =>
    have h1 : EE n M 0 (fresh M a₀ B) ≤ EE n M 0 (fun _ _ => 0) := by
      refine EE_mono fun c l _ hl _ _ => ?_
      rw [List.length_eq_zero_iff] at hl
      subst hl; exact le_rfl
    refine h1.trans ((EE_const_le (by omega) hM0 0 le_rfl).trans (by positivity))
  | succ w ih =>
    set a : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ := fun c l =>
      apart B (go (hop2 M) c (nxt M c a₀, nxt M c (nxt M c a₀)) l) with ha
    have ha0 : ∀ c l, 0 ≤ a c l := fun c l => apart_nonneg _ _
    have h1 := EE_step (F := fresh M a₀ B)
      (G := fun i c l => (if c i = nxt M c a₀ then a c l else 0) + fresh M a₀ B c l) hM0 w
      (fun c p l => le_of_eq (by simp only [fresh, ha]))
      (fun i c l => add_nonneg (by split_ifs; exacts [ha0 _ _, le_rfl]) (fresh_nonneg _ _ _ _))
    have h2 : ∑ i, EE n M w (fun c l => (if c i = nxt M c a₀ then a c l else 0) + fresh M a₀ B c l) ≤
        EE n M w a + n * EE n M w (fresh M a₀ B) := by
      rw [← EE_sum, ← EE_const_mul, ← EE_add]
      refine EE_mono fun c l _ _ _ hg => ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      by_cases h : ∃ i, c i = nxt M c a₀
      · obtain ⟨i, hi⟩ := h
        rw [sum_eq_single i]
        · rw [ite_eq_left hi]
        · intro j _ hj
          rw [ite_eq_right]
          exact fun h => hj (hg.inj (h.trans hi.symm))
        · exact fun h => absurd (mem_univ i) h
      · push Not at h
        rw [sum_eq_zero fun i _ => ite_eq_right (h i)]
        exact ha0 _ _
    have h3 : EE n M w a = cav (full n M) (fun c => val M (hop2 M) (apart B) w c
        (nxt M c a₀, nxt M c (nxt M c a₀))) :=
      EE_val (hop2 M) (apart B) w (fun c => (nxt M c a₀, nxt M c (nxt M c a₀)))
    refine h1.trans ?_
    rw [le_div_iff₀ hn0] at ih
    have h4 : EE n M w a + (1 + 32784 * √n * √w) ≤ 1 + 32784 * √n * √((w + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · have h5 : EE n M 0 a ≤ 1 := by
          refine (EE_mono fun c l _ _ _ _ => apart_le _ _).trans
            (EE_const_le (by omega) hM0 0 zero_le_one)
        have h6 : (1 : ℝ) ≤ √n := by
          rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add, Nat.cast_one, Real.sqrt_one,
          mul_one]
        linarith
      · have hw' : (0 : ℝ) < w := by exact_mod_cast hw
        have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
        have h5 := meet0 hn hM ha₀ hB hw
        rw [← h3, Real.sqrt_div hn0.le] at h5
        have h6 : 1 / √(w : ℝ) ≤ 4 * (√((w + 1 : ℕ) : ℝ) - √w) := by
          have h7 : 0 < √(w : ℝ) := Real.sqrt_pos.2 hw'
          have h8 : √(w : ℝ) ^ 2 = w := Real.sq_sqrt hw'.le
          have h9 : √((w + 1 : ℕ) : ℝ) ^ 2 = w + 1 := by
            rw [Real.sq_sqrt (by positivity)]; push_cast; ring
          have h10 : √((w + 1 : ℕ) : ℝ) ≤ 2 * √w := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, h8]; push_cast; linarith
          have h11 : 0 ≤ √((w + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
          rw [div_le_iff₀ h7]
          generalize √((w + 1 : ℕ) : ℝ) = p at *
          generalize √(w : ℝ) = q at *
          have h12 : (p - q) * (p + q) = 1 := by ring_nf; linarith
          have h13 : 0 ≤ p - q := by nlinarith
          nlinarith
        have h7 : 8196 * (√(n : ℝ) / √w) = 8196 * √n * (1 / √w) := by ring
        rw [h7] at h5
        have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 8196 * √(n : ℝ))
        linarith
    gcongr
    linarith

/-- The average number of different walkers from first keys above `a`, in a window of `n ^ 2 / 2`. -/
lemma EE_Qs (hn : 16 ≤ n) (hM : n ^ 2 ≤ M) {a₀ : ℕ} (ha₀ : 16 * a₀ ≤ M) {w : ℕ} (hw : 2 * w ≤ n ^ 2 + 1) :
    EE n M w (fun c l => ((Qs M a₀ c l).card : ℝ)) ≤ 100000 * √n := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM1 : 16 * n ≤ M := le_trans (by nlinarith) hM
  have hM0 : 0 < M := by omega
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hwn : w ≤ n ^ 2 := by nlinarith
  have hw' : 2 * (w : ℝ) ≤ n ^ 2 + 1 := by exact_mod_cast hw
  set B : ℕ := 3 * M / 4 with hB
  have hB1 : 4 * B ≤ 3 * M := Nat.mul_div_le _ _
  have hB2 : 3 * M ≤ 4 * (B + 1) := by omega
  have hB2' : 3 * (M : ℝ) ≤ 4 * ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hB2
  have h1 : EE n M w (fun c l => ((Qs M a₀ c l).card : ℝ)) ≤ EE n M w (fun c l =>
      (1 + fresh M a₀ B c l) + (n + 1) *
        (if B + 1 ≤ go (hop1 M) c (nxt M c a₀) l then 1 else 0)) := by
    refine EE_mono fun c l hc _ hl hg => ?_
    split_ifs with h
    · have h2 : ((Qs M a₀ c l).card : ℝ) ≤ n + 1 := by exact_mod_cast card_Qs_le a₀ c l
      have := fresh_nonneg (M := M) a₀ B c l
      linarith
    · have := card_Qs_fresh (by omega : a₀ ≤ M) hc hl hg (by omega : go (hop1 M) c (nxt M c a₀) l ≤ B)
      linarith
  refine h1.trans ?_
  rw [EE_add, EE_add, EE_const_mul]
  have h2 := EE_const_le (n := n) (M := M) (by omega) hM0 w zero_le_one
  have h3 := EE_fresh (by omega : 2 ≤ n) hM1 (by omega : a₀ ≤ M) hB1 w
  have h4 := EE_val (M := M) (hop1 M) (fun y : ℕ => if B + 1 ≤ y then (1 : ℝ) else 0) w
    (fun c : Fin n → ℕ => nxt M c a₀)
  have h5 := fastP hn hM (by omega : a₀ ≤ M) hwn (b := B + 1 - a₀) (d := 1 / 8) (by norm_num) (by norm_num) (by
    have h6 : (w : ℝ) / n ^ 2 ≤ 1 / 2 + 1 / 512 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h7 : 16 * (a₀ : ℝ) ≤ M := by exact_mod_cast ha₀
    rw [Nat.cast_sub (by omega)]
    calc _ ≤ (1 / 2 + 1 / 512 + 1 / 8) * (M : ℝ) := by gcongr
      _ ≤ _ := by linarith)
  rw [Nat.add_sub_cancel' (by omega : a₀ ≤ B + 1), ← h4] at h5
  have h6 : √(w : ℝ) ≤ n := by
    rw [Real.sqrt_le_left hn0.le]; exact_mod_cast hwn
  have h7 : 1 ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; linarith
  have h8 : (1 + 32784 * √(n : ℝ) * √w) / n ≤ 1 + 32784 * √n := by
    rw [div_le_iff₀ hn0]
    have : 32784 * √(n : ℝ) * √w ≤ 32784 * √n * n := by gcongr
    nlinarith
  have h9 : ((n : ℝ) + 1) * (500 / (n * (1 / 8) ^ 2)) ≤ 34000 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h10 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ n + 1)
  linarith

/-- Outside of the block between `a L` and `b L`. -/
noncomputable def out (L a b : ℕ) (y : ℕ) : ℝ := if a * L < y ∧ y ≤ b * L then 0 else 1

lemma out_nonneg (L a b y : ℕ) : 0 ≤ out L a b y := by unfold out; split_ifs <;> simp

lemma out_le (L a b y : ℕ) : out L a b y ≤ 1 := by unfold out; split_ifs <;> simp

/-- For every block there is a time from which the walker mostly ends in it. -/
lemma hit (hn : 16 ≤ n) (hM : n ^ 2 ≤ M) {G L a b : ℕ} (hML : M = G * L) (hG : 4 * G ≤ n ^ 2)
    (hab : a < b) (hbG : b ≤ G) :
    ∃ w ≤ n ^ 2, EE n M w (fun c l => out L a b (go (hop1 M) c (nxt M c 0) l)) ≤
      2500 * (G : ℝ) ^ 2 / (n * ((b : ℝ) - a) ^ 2) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hG0 : 0 < G := by omega
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · omega
    · exact h
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG0
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hML' : (M : ℝ) = G * L := by exact_mod_cast hML
  have hG4 : 4 * (G : ℝ) ≤ n ^ 2 := by exact_mod_cast hG
  have hab' : (1 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hbG' : (b : ℝ) ≤ G := by exact_mod_cast hbG
  have ha0 : (0 : ℝ) ≤ a := by positivity
  set w : ℕ := n ^ 2 * (a + b) / (2 * G) with hwdef
  have hw1 : 2 * G * w ≤ n ^ 2 * (a + b) := Nat.mul_div_le _ _
  have hw2 : n ^ 2 * (a + b) < 2 * G * (w + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hw1' : 2 * (G : ℝ) * w ≤ n ^ 2 * (a + b) := by exact_mod_cast hw1
  have hw2' : (n : ℝ) ^ 2 * (a + b) ≤ 2 * G * (w + 1) := by exact_mod_cast hw2.le
  have hwn : w ≤ n ^ 2 := by
    rw [hwdef]
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]
    gcongr
    omega
  refine ⟨w, hwn, ?_⟩
  set s : ℝ := (b : ℝ) - a with hs
  have hcap : ∀ y : ℕ, out L a b y ≤ (if (y : ℝ) ≤ a * L then (1 : ℝ) else 0) +
      (if b * L + 1 ≤ y then (1 : ℝ) else 0) := by
    intro y
    have e : ((y : ℝ) ≤ a * L) ↔ y ≤ a * L := by exact_mod_cast Iff.rfl
    unfold out
    by_cases h1 : y ≤ a * L
    · rw [ite_eq_left (e.2 h1)]; split_ifs <;> norm_num
    · by_cases h2 : b * L + 1 ≤ y
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      · rw [ite_eq_left (⟨by omega, by omega⟩ : a * L < y ∧ y ≤ b * L)]
        split_ifs <;> norm_num
  have h1 := slowP (by omega : 2 ≤ n) hM hwn (a := a * L) (d := s / 4 * L) (by positivity) (by
    have h2 : (w : ℝ) * (M / n ^ 2) = w * G * L / n ^ 2 := by rw [hML']; ring
    rw [h2, le_div_iff₀ (by positivity)]
    have h3 : (n : ℝ) ^ 2 * (a + b) - 2 * G ≤ 2 * (w * G) := by linarith
    have h4 : (a + s / 4) * (n : ℝ) ^ 2 ≤ w * G := by
      have : (n : ℝ) ^ 2 * 1 ≤ n ^ 2 * s := by gcongr
      have e : (n : ℝ) ^ 2 * (a + b) = n ^ 2 * (2 * a) + n ^ 2 * s := by rw [hs]; ring
      rw [e] at h3
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hL'.le
    linarith)
  have h2 := fastP hn hM (Nat.zero_le M) hwn (b := b * L + 1) (d := s / (2 * G)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) (by
    have h3 : (w : ℝ) / n ^ 2 ≤ (a + b) / (2 * G) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc _ ≤ ((a + b) / (2 * G) + s / (2 * G)) * (M : ℝ) := by gcongr
      _ = b * L := by rw [hML', hs]; field_simp; ring
      _ ≤ _ := by push_cast; linarith)
  rw [← EE_val (M := M) (hop1 M) (fun y : ℕ => if (y : ℝ) ≤ a * L then (1 : ℝ) else 0) w
    (fun c : Fin n → ℕ => nxt M c 0)] at h1
  simp only [Nat.zero_add] at h2
  rw [← EE_val (M := M) (hop1 M) (fun y : ℕ => if b * L + 1 ≤ y then (1 : ℝ) else 0) w
    (fun c : Fin n → ℕ => nxt M c 0)] at h2
  refine (EE_mono fun c l _ _ _ _ => hcap _).trans ?_
  rw [EE_add]
  have h3 : 30 * (M : ℝ) ^ 2 / (n * (s / 4 * L) ^ 2) = 480 * (G : ℝ) ^ 2 / (n * s ^ 2) := by
    rw [hML']; field_simp; norm_num
  have h4 : 500 / (n * (s / (2 * G)) ^ 2) = 2000 * (G : ℝ) ^ 2 / (n * s ^ 2) := by
    field_simp; norm_num
  rw [h3] at h1
  rw [h4] at h2
  have h5 : 0 ≤ (G : ℝ) ^ 2 / (n * s ^ 2) := by positivity
  calc _ ≤ 480 * (G : ℝ) ^ 2 / (n * s ^ 2) + 2000 * (G : ℝ) ^ 2 / (n * s ^ 2) := add_le_add h1 h2
    _ = 2480 * ((G : ℝ) ^ 2 / (n * s ^ 2)) := by ring
    _ ≤ 2500 * ((G : ℝ) ^ 2 / (n * s ^ 2)) := by gcongr; norm_num
    _ = _ := by ring

/-- What is seen of the final keys only. -/
lemma EE_final (hn : 0 < n) (hM : 0 < M) (T : ℕ) {F : (Fin n → ℕ) → ℝ} (hF : ∀ c, 0 ≤ F c) :
    EE n M T (fun c l => F (run c l)) ≤ cav (full n M) F := by
  classical
  unfold EE
  rw [← stat hn hM T F]
  refine cav_mono fun c _ => lav_mono fun l _ _ => ?_
  split_ifs
  · exact le_rfl
  · exact hF _

end HD
