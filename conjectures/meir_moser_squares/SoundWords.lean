import conjectures.meir_moser_squares.SoundBasic
import conjectures.meir_moser_squares.Load

/-!
**The checker is right, part 2**: finding bins, and the load words.
-/

namespace MeirMoser.Check

open Finset

/-! ### Cube roots and bins -/

/-- One Newton step never falls below the whole cube root. -/
theorem newton {Q x : ℕ} (hx : 1 ≤ x ∨ Q = 0) : Q < ((2 * x + Q / (x * x)) / 3 + 1) ^ 3 ∧ (1 ≤ (2 * x + Q / (x * x)) / 3 ∨ Q = 0) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact ⟨by positivity, Or.inr rfl⟩
  have hx1 : 1 ≤ x := by rcases hx with h | h <;> omega
  have h1 : Q < x * x * (Q / (x * x) + 1) := Nat.lt_mul_div_succ Q (Nat.mul_pos hx1 hx1)
  generalize hq : Q / (x * x) = q at *
  have h2 : 2 * x + q + 1 ≤ 3 * ((2 * x + q) / 3 + 1) := by omega
  constructor
  · generalize (2 * x + q) / 3 + 1 = z at *
    zify at *
    nlinarith [mul_nonneg (sq_nonneg ((z : ℤ) - x)) (by positivity : (0 : ℤ) ≤ z + 2 * x), mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ (x : ℤ) * x)]
  · left
    rcases Nat.lt_or_ge x 2 with h | h
    · have : x = 1 := by omega
      subst this
      have : 1 ≤ q := by omega
      omega
    · omega

theorem nw_sound {Q x : ℕ} (hx : 1 ≤ x) : Q < (nw Q x + 1) ^ 3 ∧ (1 ≤ nw Q x ∨ Q = 0) := newton (Or.inl hx)
theorem nw2_sound {Q x : ℕ} (hx : 1 ≤ x) : Q < (nw2 Q x + 1) ^ 3 ∧ (1 ≤ nw2 Q x ∨ Q = 0) := newton (nw_sound hx).2

theorem lt_cube_of_div {lo J : ℕ} (hlo : 1 ≤ lo) (h : B0 / lo < (J + 1) ^ 3) : B0 < lo * (J + 1) ^ 3 := by
  have := Nat.lt_mul_div_succ B0 (show 0 < lo by omega)
  exact this.trans_le (Nat.mul_le_mul_left _ h)

theorem B0_U : (B0 : ℝ) = 4096 * U := by rw [B0_eq, U_eq]

theorem b_lt_of {lo J : ℕ} {h : ℝ} (hJ : B0 < lo * (J + 1) ^ 3) (hh : (lo : ℝ) ≤ U * h) : b (J + 1) < h := by
  have h1 : (B0 : ℝ) < lo * ((J + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hJ
  have h0 : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) ^ 3 := by positivity
  have h2 : (B0 : ℝ) < U * h * ((J + 1 : ℕ) : ℝ) ^ 3 := h1.trans_le (mul_le_mul_of_nonneg_right hh h0.le)
  rw [B0_U] at h2
  unfold b
  rw [div_lt_iff₀ h0]
  refine lt_of_mul_lt_mul_left ?_ U_pos.le
  linarith

theorem le_b_of {hi J : ℕ} {h : ℝ} (hJ1 : 1 ≤ J) (hJ : hi * J ^ 3 ≤ B0) (hh : U * h ≤ (hi : ℝ)) : h ≤ b J := by
  have h1 : (hi : ℝ) * (J : ℝ) ^ 3 ≤ B0 := by exact_mod_cast hJ
  have h0 : (0 : ℝ) < (J : ℝ) ^ 3 := by have : (0 : ℝ) < J := by exact_mod_cast hJ1
                                        positivity
  have h2 : U * h * (J : ℝ) ^ 3 ≤ B0 := (mul_le_mul_of_nonneg_right hh h0.le).trans h1
  rw [B0_U] at h2
  unfold b
  rw [le_div_iff₀ h0]
  refine le_of_mul_le_mul_left ?_ U_pos
  linarith

/-- Rows are at most `2^-33` high, so their bins are large. -/
theorem big_bin {lo J : ℕ} (hlo : lo ≤ TT) (hJ : B0 < lo * (J + 1) ^ 3) : 32768 ≤ J := by
  by_contra hc
  have h1 : (J + 1) ^ 3 ≤ 32768 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : lo * (J + 1) ^ 3 ≤ TT * 32768 ^ 3 := Nat.mul_le_mul hlo h1
  have h3 : TT * 32768 ^ 3 = B0 := by norm_num [TT, B0]
  omega

/-! ### Words -/

/-- The size of a field. -/
abbrev Y : ℕ := 2 ^ 96

/-- What the words hold: points, starts and ends of charges, starts and ends of densities, all by bins. -/
structure Ld where
  (p s x a z : ℕ → ℕ)

instance : Add Ld := ⟨fun L M => ⟨L.p + M.p, L.s + M.s, L.x + M.x, L.a + M.a, L.z + M.z⟩⟩
instance : Zero Ld := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- The 32 fields of one group in the word `i`. -/
def blk32 (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ m ∈ range 32, f (32 * i + m) * Y ^ m

/-- The word `i`: in the lowest field the sum of all points and charges of the word, then the five groups. -/
def Ld.word (L : Ld) (i : ℕ) : ℕ :=
  ∑ m ∈ range 32, (L.p (32 * i + m) + L.s (32 * i + m) + L.x (32 * i + m)) +
    Y * (blk32 L.p i + Y ^ 32 * blk32 L.s i + Y ^ 64 * blk32 L.x i + Y ^ 96 * blk32 L.a i + Y ^ 128 * blk32 L.z i)

theorem blk32_add (f g : ℕ → ℕ) (i : ℕ) : blk32 (f + g) i = blk32 f i + blk32 g i := by
  simp only [blk32, Pi.add_apply, add_mul, sum_add_distrib]
@[simp] theorem blk32_zero (i : ℕ) : blk32 0 i = 0 := by simp [blk32]

theorem Ld.word_add (L M : Ld) (i : ℕ) : (L + M).word i = L.word i + M.word i := by
  show ∑ m ∈ range 32, ((L.p + M.p) (32 * i + m) + (L.s + M.s) (32 * i + m) + (L.x + M.x) (32 * i + m)) +
    Y * (blk32 (L.p + M.p) i + Y ^ 32 * blk32 (L.s + M.s) i + Y ^ 64 * blk32 (L.x + M.x) i + Y ^ 96 * blk32 (L.a + M.a) i
    + Y ^ 128 * blk32 (L.z + M.z) i) = _
  simp only [blk32_add, Ld.word, Pi.add_apply, sum_add_distrib]; ring
@[simp] theorem Ld.word_zero (i : ℕ) : (0 : Ld).word i = 0 := by
  show ∑ m ∈ range 32, ((0 : ℕ → ℕ) (32 * i + m) + (0 : ℕ → ℕ) (32 * i + m) + (0 : ℕ → ℕ) (32 * i + m)) +
    Y * (blk32 0 i + Y ^ 32 * blk32 0 i + Y ^ 64 * blk32 0 i + Y ^ 96 * blk32 0 i + Y ^ 128 * blk32 0 i) = 0
  simp only [blk32_zero, mul_zero, add_zero, Pi.zero_apply, sum_const_zero]

/-- `v` in the bin `J`. -/
def one (J v : ℕ) : ℕ → ℕ := fun j => if j = J then v else 0

theorem blk32_one (J v i : ℕ) : blk32 (one J v) i = if i = J / 32 then v * Y ^ (J % 32) else 0 := by
  unfold blk32 one
  split_ifs with h
  · rw [sum_eq_single (J % 32)]
    · rw [ite_eq_left (by omega)]
    · intro m hm hne
      have := mem_range.1 hm
      rw [ite_eq_right (by omega), zero_mul]
    · intro hn; exact absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) hn
  · refine sum_eq_zero fun m hm => ?_
    have := mem_range.1 hm
    rw [ite_eq_right (by omega), zero_mul]

/-! ### Updates -/

/-- What a list of updates adds to the word `j`. -/
def Up.val : Up → ℕ → ℕ
  | .nil => fun _ => 0
  | .cons i v r => fun j => (if j = i then v else 0) + r.val j

@[simp] theorem Up.val_nil (j : ℕ) : Up.nil.val j = 0 := rfl
theorem Up.val_cons (i v : ℕ) (r : Up) (j : ℕ) : (Up.cons i v r).val j = (if j = i then v else 0) + r.val j := rfl

/-- The tree holds the numbers `f i`, `lo ≤ i < hi`. -/
def Rep : Tr → ℕ → ℕ → (ℕ → ℕ) → Prop
  | .lf n, lo, hi, f => hi = lo + 1 ∧ f lo = n
  | .nd m l r, lo, hi, f => lo < m ∧ m < hi ∧ Rep l lo m f ∧ Rep r m hi f

theorem Rep.congr {t : Tr} : ∀ {lo hi : ℕ} {f g : ℕ → ℕ}, Rep t lo hi f → (∀ i, lo ≤ i → i < hi → f i = g i) → Rep t lo hi g := by
  induction t with
  | lf n => intro lo hi f g h hfg; exact ⟨h.1, by rw [← hfg lo le_rfl (by have := h.1; omega)]; exact h.2⟩
  | nd m l r ihl ihr =>
    intro lo hi f g ⟨h1, h2, h3, h4⟩ hfg
    exact ⟨h1, h2, ihl h3 fun i a b => hfg i a (by omega), ihr h4 fun i a b => hfg i (by omega) b⟩

theorem Rep.lt {t : Tr} : ∀ {lo hi : ℕ} {f : ℕ → ℕ}, Rep t lo hi f → lo < hi := by
  cases t with
  | lf n => intro lo hi f h; have := h.1; omega
  | nd m l r => intro lo hi f h; have := h.1; have := h.2.1; omega

theorem adds_lf (n hi : ℕ) (u : Up) (c) : (Tr.lf n).adds hi u c = match u with | .nil => false | .cons _ v u' => c (Tr.lf (n + v)) u' := by
  cases u with
  | nil => rfl
  | cons i v u' => rfl

theorem adds_nd (m : ℕ) (l r : Tr) (hi : ℕ) (u : Up) (c) : (Tr.nd m l r).adds hi u c = match u with
    | .nil => false
    | .cons i _ _ => if Nat.ble m i then r.adds hi u (fun r' u' => c (Tr.nd m l r') u') else l.adds m u fun l' u' => match u' with
      | .nil => c (Tr.nd m l' r) Up.nil
      | .cons j _ _ => if Nat.ble hi j then c (Tr.nd m l' r) u' else if Nat.ble m j then r.adds hi u' fun r' u'' => c (Tr.nd m l' r') u'' else false := by
  cases u with
  | nil => rfl
  | cons i v u' =>
    show br _ _ _ = _
    rw [br_eq]
    congr 1
    show l.adds m _ _ = _
    congr 1
    funext l' u'
    cases u' with
    | nil => rfl
    | cons j _ _ => show br _ _ (br _ _ _) = _; rw [br_eq, br_eq]; rfl

/-- The updates for `[lo, hi)` are added, the others are handed on. -/
theorem adds_sound {t : Tr} : ∀ {lo hi : ℕ} {f : ℕ → ℕ} {i v : ℕ} {u : Up} {c : Tr → Up → Bool}, Rep t lo hi f → lo ≤ i → i < hi →
    t.adds hi (Up.cons i v u) c = true → ∃ t' u' g, c t' u' = true ∧ Rep t' lo hi (f + g) ∧ (∀ j, (j < lo ∨ hi ≤ j) → g j = 0) ∧
      ∀ j, (Up.cons i v u).val j = g j + u'.val j := by
  induction t with
  | lf n =>
    intro lo hi f i v u c h h1 h2 hc
    rw [adds_lf] at hc
    have : i = lo := by have := h.1; omega
    subst this
    refine ⟨_, _, fun j => if j = i then v else 0, hc, ⟨h.1, by simp [h.2]⟩, fun j hj => ?_, fun j => rfl⟩
    have := h.1
    exact ite_eq_right (by omega)
  | nd m l r ihl ihr =>
    intro lo hi f i v u c h h1 h2 hc
    obtain ⟨a1, a2, a3, a4⟩ := h
    rw [adds_nd] at hc
    simp only at hc
    split_ifs at hc with hm
    · obtain ⟨r', u', g, b1, b2, b3, b4⟩ := ihr a4 (ble_iff.1 hm) h2 hc
      exact ⟨_, _, g, b1, ⟨a1, a2, a3.congr fun j _ hj => by simp [b3 j (Or.inl hj)], b2⟩, fun j hj => b3 j (by omega), b4⟩
    · have hm' : i < m := by rw [ble_iff] at hm; omega
      obtain ⟨l', u', g, b1, b2, b3, b4⟩ := ihl a3 h1 hm' hc
      have hr : Rep r m hi (f + g) := a4.congr fun j hj _ => by simp [b3 j (Or.inr hj)]
      cases u' with
      | nil => exact ⟨_, _, g, b1, ⟨a1, a2, b2, hr⟩, fun j hj => b3 j (by omega), b4⟩
      | cons j w u' =>
        simp only at b1
        split_ifs at b1 with k1 k2
        · exact ⟨_, _, g, b1, ⟨a1, a2, b2, hr⟩, fun j hj => b3 j (by omega), b4⟩
        · obtain ⟨r', u'', g', d1, d2, d3, d4⟩ := ihr hr (ble_iff.1 k2) (by rw [ble_iff] at k1; omega) b1
          refine ⟨_, _, g + g', d1, ⟨a1, a2, b2.congr fun j _ hj => by simp [d3 j (Or.inl hj)], by rw [← add_assoc]; exact d2⟩, fun j hj => ?_, fun j => ?_⟩
          · simp [b3 j (by omega), d3 j (by omega)]
          · rw [b4, d4]; simp [add_assoc]

theorem add_sound {t : Tr} {f : ℕ → ℕ} {u : Up} {c : Tr → Bool} (h : Rep t 1024 9216 f) (hc : t.add c u = true) :
    ∃ t', c t' = true ∧ Rep t' 1024 9216 (f + u.val) ∧ ∀ i < 1024, u.val i = 0 := by
  cases u with
  | nil => exact absurd hc (by simp [Tr.add])
  | cons i v u =>
    have hc' : br (Nat.ble 0x400 i) (br (Nat.ble 0x2400 i) false
      (Tr.adds t 0x2400 (Up.cons i v u) fun t' u' => Up.rec (motive := fun _ => Bool) (c t') (fun _ _ _ _ => false) u')) false = true := hc
    rw [br_and, br_eq] at hc'
    obtain ⟨h1, h2⟩ := hc'
    split_ifs at h2 with h3
    rw [ble_iff] at h1 h3
    obtain ⟨t', u', g, b1, b2, b3, b4⟩ := adds_sound h h1 (by omega) h2
    cases u' with
    | nil => exact ⟨t', b1, b2.congr fun j _ _ => by simp [b4 j], fun j hj => by simp [b4 j, b3 j (Or.inl hj)]⟩
    | cons j w u' => exact absurd b1 (by simp)

/-- One update. -/
theorem upd_sound {t : Tr} : ∀ {lo hi : ℕ} {f : ℕ → ℕ} {i v : ℕ} {c : Tr → Bool}, Rep t lo hi f → lo ≤ i → i < hi → t.upd i v c = true →
    ∃ t', c t' = true ∧ Rep t' lo hi (fun j => f j + if j = i then v else 0) := by
  induction t with
  | lf n =>
    intro lo hi f i v c h h1 h2 hc
    have : i = lo := by have := h.1; omega
    subst this
    exact ⟨Tr.lf (n + v), hc, h.1, by simp [h.2]⟩
  | nd m l r ihl ihr =>
    intro lo hi f i v c h h1 h2 hc
    obtain ⟨a1, a2, a3, a4⟩ := h
    have hc' : br (Nat.ble m i) (r.upd i v fun r' => c (Tr.nd m l r')) (l.upd i v fun l' => c (Tr.nd m l' r)) = true := hc
    rw [br_eq] at hc'
    split_ifs at hc' with hm
    · rw [ble_iff] at hm
      obtain ⟨r', b1, b2⟩ := ihr a4 hm h2 hc'
      exact ⟨_, b1, a1, a2, a3.congr fun j _ hj => by rw [ite_eq_right (by omega), add_zero], b2⟩
    · rw [ble_iff] at hm
      obtain ⟨l', b1, b2⟩ := ihl a3 h1 (by omega) hc'
      exact ⟨_, b1, a1, a2, b2, a4.congr fun j hj _ => by rw [ite_eq_right (by omega), add_zero]⟩

theorem zero_eq (d lo : ℕ) (c : Tr → Bool) : ∃ t, Tr.zero d lo c = c t ∧ Rep t lo (lo + 2 ^ d) fun i => i := by
  induction d generalizing lo c with
  | zero => exact ⟨Tr.lf lo, rfl, rfl, rfl⟩
  | succ d ih =>
    have e : Tr.zero (d + 1) lo c = Tr.zero d lo fun l => Tr.zero d (lo + 2 ^ d) fun r => c (Tr.nd (lo + 2 ^ d) l r) := rfl
    obtain ⟨l, h1, h2⟩ := ih lo fun l => Tr.zero d (lo + 2 ^ d) fun r => c (Tr.nd (lo + 2 ^ d) l r)
    obtain ⟨r, h3, h4⟩ := ih (lo + 2 ^ d) fun r => c (Tr.nd (lo + 2 ^ d) l r)
    have : 0 < 2 ^ d := by positivity
    refine ⟨Tr.nd (lo + 2 ^ d) l r, by rw [e, h1, h3], ?_⟩
    rw [pow_succ, mul_two, ← add_assoc]
    exact ⟨by omega, by omega, h2, h4⟩

end MeirMoser.Check
