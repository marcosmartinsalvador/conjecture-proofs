import conjectures.meir_moser_squares.SoundWalk
import conjectures.meir_moser_squares.SoundState
import conjectures.meir_moser_squares.Window

/-!
**The checker is right, part 8**: the end of a part, and what is handed on to the next one.
-/

namespace MeirMoser.Check

open Finset

/-! ### From the words to the load -/

theorem blk32_eq_zero {f : ℕ → ℕ} {i : ℕ} (h : blk32 f i = 0) {m : ℕ} (hm : m < 32) : f (32 * i + m) = 0 := by
  have := (sum_eq_zero_iff.1 h) m (mem_range.2 hm)
  rcases Nat.mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (pow_pos Y_pos m).ne'

theorem word_eq_zero {L : Ld} {i : ℕ} (h : L.word i = 0) {g : ℕ} (hg : g < 5) {m : ℕ} (hm : m < 32) : L.grp g (32 * i + m) = 0 := by
  unfold Ld.word at h
  have h2 := (Nat.mul_eq_zero.1 (Nat.add_eq_zero_iff.1 h).2).resolve_left Y_pos.ne'
  obtain ⟨h2, h7⟩ := Nat.add_eq_zero_iff.1 h2
  obtain ⟨h2, h6⟩ := Nat.add_eq_zero_iff.1 h2
  obtain ⟨h2, h5⟩ := Nat.add_eq_zero_iff.1 h2
  obtain ⟨h3, h4⟩ := Nat.add_eq_zero_iff.1 h2
  have k : ∀ {a b : ℕ}, Y ^ a * b = 0 → b = 0 := fun h => (Nat.mul_eq_zero.1 h).resolve_left (pow_pos Y_pos _).ne'
  interval_cases g
  · exact blk32_eq_zero h3 hm
  · exact blk32_eq_zero (k h4) hm
  · exact blk32_eq_zero (k h5) hm
  · exact blk32_eq_zero (k h6) hm
  · exact blk32_eq_zero (k h7) hm

theorem LOk.small {R : Multiset (ℝ × ℝ)} {L : Ld} {V D : ℕ} (h : LOk R L V D) (h0 : ∀ i < 1024, L.word i = 0) (hV : V ≤ 2 ^ 56) (hD : D ≤ 2 ^ 56) : Small L := by
  refine ⟨fun g hg n => ?_, fun g hg j hj => ?_⟩
  · have a0 := h.hp n; have a1 := h.hs n; have a2 := h.hx n; have a3 := h.ha n; have a4 := h.dn n
    interval_cases g
    · exact a0.trans (by omega)
    · exact a1.trans (by omega)
    · exact a2.trans (by omega)
    · exact a3.trans (by omega)
    · exact a4.trans (a3.trans (by omega))
  · have := word_eq_zero (h0 (j / 32) (by omega)) hg (show j % 32 < 32 by omega)
    rwa [show 32 * (j / 32) + j % 32 = j by omega] at this

/-- The cap for the window from `l`; `C` has one number of 80 bits for each word. -/
noncomputable def capR (C : List ℕ) (l : ℕ) : ℝ := if l < 269312 then (capf (C.getD (l / 32 - 1024) 0) (l % 32) : ℝ) / 2 ^ 26 else 0

theorem P364_eq : (P364 : ℝ) = 3 * 2 ^ 64 := by norm_num [P364]

theorem win_load {R : Multiset (ℝ × ℝ)} {L : Ld} {V D l o w : ℕ} (h : LOk R L V D) (hl : 2 ^ 15 ≤ l) (hw : Win L (bet (l / 32)) l o w) :
    widthIn R l + (o : ℝ) / 2 ^ 26 ≤ (w : ℝ) / 2 ^ 26 := by
  have h1 := h.acc l hl
  have hk : 1024 ≤ l / 32 := by omega
  generalize hkk : l / 32 = k at *
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  -- the factor
  have hb : (3 * 2 ^ 64 : ℝ) / (k : ℝ) ^ 4 ≤ bet k := by
    have e : bet k = P364 / (k * k * (k * k)) + 1 := rfl
    have := lt_div_succ P364 (k * k * (k * k)) (by positivity)
    rw [e]
    refine le_trans (le_of_eq ?_) this.le
    rw [P364_eq]; push_cast; congr 1; ring
  have hstep : ∀ j ∈ Ico l (l + 16), 2 ^ 68 * (16 * (b j - b (j + 1))) ≤ bet k := by
    intro j hj
    have hj := (mem_Ico.1 hj).1
    have a1 := b_sub_le (i := j) (d := 1) (by omega)
    have a2 : (32 * k : ℝ) ≤ j := by exact_mod_cast (by omega : 32 * k ≤ j)
    have a3 : 12288 / (j : ℝ) ^ 4 ≤ 12288 / (32 * k : ℝ) ^ 4 := by gcongr
    refine le_trans ?_ hb
    have a4 : 2 ^ 68 * (16 * (12288 / (32 * k : ℝ) ^ 4)) = (3 * 2 ^ 64 : ℝ) / (k : ℝ) ^ 4 := by
      rw [mul_pow]; field_simp; norm_num
    rw [← a4]
    push_cast at a1
    linarith
  have hd : ∀ j, 0 ≤ ((cum L.a (j + 1) : ℕ) : ℝ) - (cum L.z (j + 1) : ℕ) := fun j => sub_nonneg.2 (by exact_mod_cast h.dn (j + 1))
  have h2 : 2 ^ 68 * ∑ j ∈ Ico l (l + 16), (L.dens j * (b j - b (j + 1)) + L.pnt j) ≤
      ∑ j ∈ Ico l (l + 16), ((bet k : ℝ) * (((cum L.a (j + 1) : ℕ) : ℝ) - (cum L.z (j + 1) : ℕ)) + 2 ^ 24 * (L.p j : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have a1 := mul_le_mul_of_nonneg_right (hstep j hj) (hd j)
    have e1 : L.dens j = 16 * (((cum L.a (j + 1) : ℕ) : ℝ) - (cum L.z (j + 1) : ℕ)) := rfl
    have e2 : L.pnt j = (L.p j : ℝ) / P44 := rfl
    have e3 : (2 : ℝ) ^ 68 * ((L.p j : ℝ) / P44) = 2 ^ 24 * (L.p j : ℝ) := by
      rw [show (P44 : ℝ) = 2 ^ 44 by norm_num [P44]]; ring
    rw [mul_add, e1, e2, e3]
    linarith
  have e4 : (2 : ℝ) ^ 68 * L.chg l = 2 ^ 24 * (((cum L.s (l + 16) : ℕ) : ℝ) - (cum L.x (l + 1) : ℕ)) := by
    have : L.chg l = (((cum L.s (l + 16) : ℕ) : ℝ) - (cum L.x (l + 1) : ℕ)) / P44 := rfl
    rw [this, show (P44 : ℝ) = 2 ^ 44 by norm_num [P44]]; ring
  have h3 : (2 : ℝ) ^ 24 * (cum L.s (l + 16) + ∑ j ∈ range 16, (L.p (l + j) : ℝ)) + (bet k * ∑ j ∈ range 16, (cum L.a (l + j + 1) : ℝ) + 2 ^ 42 * o) ≤
    2 ^ 24 * cum L.x (l + 1) + (bet k * ∑ j ∈ range 16, (cum L.z (l + j + 1) : ℝ) + 2 ^ 42 * w) := by exact_mod_cast hw
  have h4 : ∑ j ∈ Ico l (l + 16), ((bet k : ℝ) * (((cum L.a (j + 1) : ℕ) : ℝ) - (cum L.z (j + 1) : ℕ)) + 2 ^ 24 * (L.p j : ℝ)) =
      bet k * ∑ j ∈ range 16, (cum L.a (l + j + 1) : ℝ) - bet k * ∑ j ∈ range 16, (cum L.z (l + j + 1) : ℝ) + 2 ^ 24 * ∑ j ∈ range 16, (L.p (l + j) : ℝ) := by
    rw [sum_Ico_eq_sum_range, show l + 16 - l = 16 by omega, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, mul_sub]
  rw [h4] at h2
  have h5 : (2 : ℝ) ^ 68 * widthIn R l ≤ 2 ^ 42 * w - 2 ^ 42 * o := by
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ 68 by positivity)
    rw [mul_add, e4] at this
    linarith
  norm_num at h5 ⊢
  linarith

/-- Rows are never lower than `61 / 2^48`, so the far windows are empty. -/
theorem widthIn_far {R : Multiset (ℝ × ℝ)} (h : RowsOk R) {l : ℕ} (hl : 269312 ≤ l) : widthIn R l = 0 := by
  have h1 : b l < 61 / 2 ^ 48 := (b_anti (by norm_num) hl).trans_lt (by norm_num [b])
  unfold widthIn
  rw [Multiset.filter_eq_nil.2 fun r hr hc => ?_]
  · simp
  · have := (h r hr).2.1; have := hc.2; linarith

/-! ### Packed boxes -/

/-- `k` boxes read from `x`. -/
def unb1 : ℕ → ℕ → Stk → Stk
  | 0, _, s => s
  | k + 1, x, s => if Nat.beq x 0 then s else unb1 k (x / Y1 / Y1 / P64) (Stk.box (x % Y1) (x / Y1 % Y1) (x / Y1 / Y1 % P64) s)
/-- The stack of a list of packed boxes. -/
def unS : List ℕ → Stk → Stk
  | [], s => s
  | x :: L, s => unS L (unb1 8 x s)

theorem unb_eq (k : ℕ) (c : Stk → Bool) (x : ℕ) (s : Stk) : unb k c x s = c (unb1 k x s) := by
  induction k generalizing x s with
  | zero => rfl
  | succ k ih =>
    show br (Nat.beq x 0) (c s) (frc (Nat.mod x Y1) fun w => frc (Nat.div x Y1) fun x => frc (Nat.mod x Y1) fun h => frc (Nat.div x Y1) fun x =>
        frc (Nat.mod x P64) fun e => frc (Nat.div x P64) fun x => unb k c x (Stk.box w h e s)) = _
    rw [br_eq, unb1]
    split_ifs
    · rfl
    · simp only [frc_eq]; exact ih _ _

theorem unB_eq (L : List ℕ) (c : Stk → Bool) (s : Stk) : unB L c s = c (unS L s) := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih =>
    show unb 8 (fun s' => unB L c s') x s = _
    rw [unb_eq]; exact ih _

theorem eqS_sound {s : Stk} : ∀ {s' : Stk}, eqS s true s' = true → s = s' := by
  induction s with
  | nil => intro s' h; cases s' with
    | nil => rfl
    | box => exact absurd h (by simp [eqS])
  | box w h e s ih => intro s' hc; cases s' with
    | nil => exact absurd hc (by simp [eqS])
    | box w' h' e' s' =>
      have hc' : br (Nat.beq w w') (br (Nat.beq h h') (br (Nat.beq e e') (eqS s true s') false) false) false = true := hc
      rw [br_and, br_and, br_and, beq_iff, beq_iff, beq_iff] at hc'
      obtain ⟨rfl, rfl, rfl, h4⟩ := hc'
      rw [ih h4]

/-! ### From part to part -/

/-- What holds between two parts: the boxes are those of the literal state, `C` are the caps for the load of all rows so far. -/
def Mid (T : Tab) (S₀ : Multiset (ℝ × ℝ)) (C : List ℕ) (w h e : ℕ) (B : List ℕ) (t A : ℕ) : Prop :=
  1 ≤ t ∧ ∃ W H S R E La, Near e w W ∧ Near e h H ∧ 0 ≤ W ∧ 0 ≤ H ∧ StkR (unS B Stk.nil) S ∧ Move S₀ La (((W, H) ::ₘ S) + (R + E)) ∧ Used T t La ∧
    RowsOk R ∧ EndsOk E ∧ U * ((R.map Prod.snd).sum + (E.map Prod.fst).sum) ≤ A ∧ ∀ l, 2 ^ 15 ≤ l → widthIn R l ≤ capR C l

theorem stop_sound {T : Tab} {S₀ : Multiset (ℝ × ℝ)} {w' h' e' : ℕ} {B' : List ℕ} {t' A' : ℕ} {co cn : List ℕ}
    (hr : Reach T S₀ (capR (unC co)) (stop w' h' e' B' t' A' co cn)) : Mid T S₀ (unC cn) w' h' e' B' t' A' := by
  obtain ⟨w, h, e, s, t, A, cur, tp, V, tr, hc, W, H, S, L, hL, a1, a2, a3, a4, a5, ht, Rw, E, La, h1, h2, R₀, R, rfl, h3, h4, h5, h6, h7, h8⟩ := hr
  unfold stop at hc
  rw [br_and, br_and, br_and, br_and, br_and, br_and, br_and, beq_iff, beq_iff, beq_iff, beq_iff, ble_iff, ble_iff, unB_eq] at hc
  obtain ⟨rfl, rfl, rfl, rfl, hA, hV, hs, hw⟩ := hc
  have hs := eqS_sound hs
  subst hs
  have hV := hV.trans (show P56 ≤ 2 ^ 56 by norm_num [P56])
  have hsm := h8.small hL.2 hV hV
  have hw' : walk tr (fun _ _ _ _ _ _ _ _ => true) 1023 0 0 0 0 0 (rdc (unC co) 1023) (rdc (unC cn) 1023) = true := hw
  have hW := (walk_sound hsm hL.1 rfl (by norm_num) (St.zero hsm) hw').1
  refine ⟨ht, W, H, S, R₀ + R, E, La, a1, a2, a3, a4, a5, h1, h2, h3.add h4, h5, h6.trans (by exact_mod_cast hA), fun l hl => ?_⟩
  rw [widthIn_add]
  by_cases hl2 : l < 269312
  · have k1 := hW (l / 32) (by omega) (by omega) (by omega) (by omega) (l % 32) (by omega)
    rw [show 32 * (l / 32) + l % 32 = l by omega] at k1
    have k2 := win_load h8 hl k1
    have k3 := h7 l hl
    unfold capR at k3 ⊢
    rw [ite_eq_left hl2] at k3 ⊢
    linarith
  · rw [widthIn_far h3 (by omega), widthIn_far h4 (by omega)]
    unfold capR; rw [ite_eq_right hl2]; simp

/-- The start of a part. -/
theorem Mid.good {T : Tab} {S₀ : Multiset (ℝ × ℝ)} {C : List ℕ} {w h e : ℕ} {B : List ℕ} {t A : ℕ} (g : Mid T S₀ C w h e B t A) {tr : Tr}
    (htr : Rep tr 1024 9216 fun i => i) : Good T S₀ (capR C) w h e (unS B Stk.nil) t A 0 tr := by
  obtain ⟨ht, W, H, S, R, E, La, a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6⟩ := g
  exact ⟨W, H, S, 0, ⟨htr.congr fun i _ _ => by rw [Ld.word_zero, add_zero], fun i _ => Ld.word_zero i⟩, a1, a2, a3, a4, a5, ht, R, E, La, h1, h2, R, 0,
    by simp, h3, fun r hr => absurd hr (Multiset.notMem_zero r), h4, by simpa using h5, h6, LOk.zero⟩

end MeirMoser.Check
