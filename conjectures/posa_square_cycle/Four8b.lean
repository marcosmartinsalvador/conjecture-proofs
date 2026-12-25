import conjectures.posa_square_cycle.Four8

/-!
Four joined points outside a longest square cycle on `c ≥ 9` places see at most `39c/16` places
together.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

namespace Win4

open Win (Inf)

theorem Inf.sub {p : ℕ → V} {m q t : ℕ} (h : Inf G f 4 p m t) (hq : q &&& m = q) : Inf G f 4 p q t := by
  intro b hb
  apply h b
  rw [← hq, Nat.testBit_and, Bool.and_eq_true] at hb
  exact hb.2

theorem Inf.shr {p : ℕ → V} {m t : ℕ} (h : Inf G f 4 p m t) : Inf G f 4 p (m >>> 4) (t + 1) := by
  intro b hb
  rw [Nat.testBit_shiftRight] at hb
  have := h _ hb
  rwa [show (4 + b) % 4 = b % 4 by omega, show t + (4 + b) / 4 = t + 1 + b / 4 by omega] at this

theorem Inf.shl {p : ℕ → V} {m t s : ℕ} (h : Inf G f 4 p (m <<< (4 * s)) t) : Inf G f 4 p m (t + s) := by
  intro b hb
  have := h (4 * s + b) (by rw [Nat.testBit_shiftLeft]; simp [hb])
  rwa [show (4 * s + b) % 4 = b % 4 by omega, show t + (4 * s + b) / 4 = t + s + b / 4 by omega] at this

/-- point `i` goes to point `im s i` -/
def im (s i : ℕ) : ℕ := s / 4 ^ i % 4

theorem mask_bit : ∀ j < 9, (0x111111111 : ℕ).testBit (4 * j) = true := by decide

theorem prm_bit {s P b : ℕ} (hb : b < 36) (h : P.testBit b = true) :
    (prm s P).testBit (4 * (b / 4) + im s (b % 4)) = true := by
  have key : ∀ i, b % 4 = i →
      (((P >>> i) &&& 0x111111111) <<< (im s i)).testBit (4 * (b / 4) + im s i) = true := by
    intro i hi
    rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, Nat.testBit_and, mask_bit _ (by omega),
      Nat.testBit_shiftRight, show i + 4 * (b / 4) = b by omega, h]
    simp
  have h4 : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold prm
  simp only [Nat.testBit_or, Bool.or_eq_true]
  obtain h0 | h0 | h0 | h0 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  · have := key 0 h0; rw [h0]; simp only [im, pow_zero, Nat.div_one, Nat.shiftRight_zero] at this ⊢
    exact .inl (.inl (.inl this))
  · have := key 1 h0; rw [h0]; simp only [im, pow_one] at this ⊢
    exact .inl (.inl (.inr this))
  · have := key 2 h0; rw [h0]; simp only [im, show 4 ^ 2 = 16 from rfl] at this ⊢
    exact .inl (.inr this)
  · have := key 3 h0; rw [h0]; simp only [im, show 4 ^ 3 = 64 from rfl] at this ⊢
    exact .inr this

theorem Inf.prm {p : ℕ → V} {P s t : ℕ} (hP : P < 2 ^ 36) (h : Inf G f 4 p (prm s P) t) :
    Inf G f 4 (fun i => p (im s i)) P t := by
  intro b hb
  have hb36 : b < 36 := by
    by_contra hcon
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hP (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hb
    exact absurd hb (by simp)
  have h1 := h _ (prm_bit (s := s) hb36 hb)
  have h2 : im s (b % 4) < 4 := Nat.mod_lt _ (by norm_num)
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt h2,
    Nat.add_zero] at h1

theorem isp_inj {s i j : ℕ} (h : isp s = true) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    im s i ≠ im s j := by
  simp only [isp, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  interval_cases i <;> interval_cases j <;> simp only [im, pow_zero, pow_one, Nat.div_one,
    show 4 ^ 2 = 16 from rfl, show 4 ^ 3 = 64 from rfl] <;> omega

theorem sum_im {s : ℕ} (h : isp s = true) (r : ℕ → ℕ) :
    r (im s 0) + r (im s 1) + r (im s 2) + r (im s 3) = r 0 + r 1 + r 2 + r 3 := by
  have h01 := isp_inj h (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  have h02 := isp_inj h (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have h03 := isp_inj h (i := 0) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have h12 := isp_inj h (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have h13 := isp_inj h (i := 1) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have h23 := isp_inj h (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have g0 : im s 0 < 4 := Nat.mod_lt _ (by norm_num)
  have g1 : im s 1 < 4 := Nat.mod_lt _ (by norm_num)
  have g2 : im s 2 < 4 := Nat.mod_lt _ (by norm_num)
  have g3 : im s 3 < 4 := Nat.mod_lt _ (by norm_num)
  generalize im s 0 = a at *
  generalize im s 1 = b at *
  generalize im s 2 = d at *
  generalize im s 3 = e at *
  interval_cases a <;> interval_cases b <;> try exact absurd rfl h01
  all_goals interval_cases d <;> try first | exact absurd rfl h02 | exact absurd rfl h12
  all_goals interval_cases e <;>
    first | exact absurd rfl h03 | exact absurd rfl h13 | exact absurd rfl h23 | omega

theorem chk_one {i a : ℕ} (hi : i < NS) (ha : a < 16) : chk1 i a = true := by
  have h := chk_all
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.ble_eq] at h
  have hn : NS = 2043 := rfl
  have := h (i / 64) (by omega) (i % 64) (by omega) a ha
  rw [show 64 * (i / 64) + i % 64 = i by omega] at this
  rcases this with h | h
  · omega
  · exact h

/-- the column of place `s` as a number -/
noncomputable def col (G : SimpleGraph V) (f p : ℕ → V) (s : ℕ) : ℕ :=
  row G f (p 0) s + 2 * row G f (p 1) s + 4 * row G f (p 2) s + 8 * row G f (p 3) s

theorem col_lt (p : ℕ → V) (s : ℕ) : col G f p s < 16 := by
  have h0 := row_le (G := G) (f := f) (p 0) s
  have h1 := row_le (G := G) (f := f) (p 1) s
  have h2 := row_le (G := G) (f := f) (p 2) s
  have h3 := row_le (G := G) (f := f) (p 3) s
  unfold col; omega

theorem pop_col (p : ℕ → V) (s : ℕ) : pop (col G f p s) =
    row G f (p 0) s + row G f (p 1) s + row G f (p 2) s + row G f (p 3) s := by
  have h0 := row_le (G := G) (f := f) (p 0) s
  have h1 := row_le (G := G) (f := f) (p 1) s
  have h2 := row_le (G := G) (f := f) (p 2) s
  have h3 := row_le (G := G) (f := f) (p 3) s
  unfold pop col; omega

theorem col_bit (p : ℕ → V) (s i : ℕ) (h : (col G f p s).testBit i = true) :
    i < 4 ∧ G.Adj (p i) (f s) := by
  have h0 := row_le (G := G) (f := f) (p 0) s
  have h1 := row_le (G := G) (f := f) (p 1) s
  have h2 := row_le (G := G) (f := f) (p 2) s
  have h3 := row_le (G := G) (f := f) (p 3) s
  have hi : i < 4 := by
    by_contra hcon
    rw [Nat.testBit_lt_two_pow] at h
    · exact absurd h (by simp)
    · calc _ < 2 ^ 4 := col_lt p s
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hi, row_one.1 ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
  unfold col at h
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals norm_num at h; omega

theorem Inf.add {p : ℕ → V} {m t : ℕ} (h : Inf G f 4 p m t) :
    Inf G f 4 p (m ||| (col G f p (t + 8) <<< 32)) t := by
  intro b hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact h b hb
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    have := col_bit p _ _ hb.2
    rw [show b % 4 = b - 32 by omega, show t + b / 4 = t + 8 by omega]
    exact this.2

theorem mv_lt (q : ℕ) : mv q < 2 ^ 36 := Nat.mod_lt _ (by norm_num)

theorem mv_ok {q : ℕ} (hq : q < NP) : ∃ m s w P, Win.okp 4 m w P = true ∧ m <<< (4 * s) = mv q := by
  have h := chkm_true
  rw [List.all_eq_true] at h
  have := h q (List.mem_range.2 hq)
  simp only [chkm, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨_, _, _, _, this.1, this.2⟩

theorem steps (hC : Opt G c f) (hc : 9 ≤ c) {p : ℕ → V}
    (hp : ∀ i j, i < 4 → j < 4 → i ≠ j → G.Adj (p i) (p j)) (ho : ∀ i < 4, ∀ t, f t ≠ p i) (t : ℕ) :
    ∃ q : ℕ → V, (∀ i j, i < 4 → j < 4 → i ≠ j → G.Adj (q i) (q j)) ∧ (∀ i < 4, ∀ t, f t ≠ q i) ∧
      (∀ s, pop (col G f q s) = pop (col G f p s)) ∧
      ∃ i < NS, Inf G f 4 q (ent i % 2 ^ 32) t ∧
      16 * ∑ s ∈ range t, pop (col G f p (s + 8)) + ent i / 2 ^ 32 ≤ 39 * t + ent 0 / 2 ^ 32 := by
  induction t with
  | zero =>
    refine ⟨p, hp, ho, fun _ => rfl, 0, by decide, ?_, by simp⟩
    have : ent 0 % 2 ^ 32 = 0 := by decide +kernel
    rw [this]; intro b hb; simp at hb
  | succ t ih =>
    obtain ⟨q, hq, hqo, hpop, i, hi, h1, h2⟩ := ih
    have h3 := chk_one hi (col_lt (G := G) (f := f) q (t + 8))
    have h4 := Inf.add h1
    unfold chk1 at h3
    simp only [Bool.and_eq_true] at h3
    obtain ⟨hs, h3⟩ := h3
    set s := tgt i (col G f q (t + 8)) / 8192
    have him : ∀ i, im s i < 4 := fun i => Nat.mod_lt _ (by norm_num)
    have gj : ∀ i j, i < 4 → j < 4 → i ≠ j → G.Adj (q (im s i)) (q (im s j)) :=
      fun i j hi hj hij => hq _ _ (him i) (him j) (isp_inj hs hi hj hij)
    have go : ∀ i < 4, ∀ t, f t ≠ q (im s i) := fun i _ t => hqo _ (him i) t
    split_ifs at h3 with h5
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq] at h3
      refine ⟨fun i => q (im s i), gj, go, fun r => ?_, _, h3.1.1,
        Inf.prm (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)) (Inf.sub (Inf.shr h4) h3.1.2), ?_⟩
      · rw [← hpop r, pop_col, pop_col]
        exact sum_im hs fun i => row G f (q i) r
      · rw [sum_range_succ, ← hpop (t + 8)]
        have := h3.2
        omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
      obtain ⟨m, s', w, P, g1, g2⟩ := mv_ok h3.1
      have h6 := Inf.prm (mv_lt _) (Inf.sub h4 h3.2)
      rw [← g2] at h6
      exact (Win.okp_sound hC gj go ((Win.okp_le g1).trans hc) g1 (Inf.shl h6)).elim

end Win4

/-- **The bound for four points.** -/
theorem Opt.four39 (hC : Opt G c f) (hc : 9 ≤ c) {x y z w : V} (hx : ∀ t, f t ≠ x) (hy : ∀ t, f t ≠ y)
    (hz : ∀ t, f t ≠ z) (hw : ∀ t, f t ≠ w) (xy : G.Adj x y) (xz : G.Adj x z) (xw : G.Adj x w)
    (yz : G.Adj y z) (yw : G.Adj y w) (zw : G.Adj z w) :
    16 * (deg G c f x + deg G c f y + deg G c f z + deg G c f w) ≤ 39 * c := by
  let p : ℕ → V := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else w
  have hp : ∀ i j, i < 4 → j < 4 → i ≠ j → G.Adj (p i) (p j) := by
    intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp_all [p, G.adj_comm]
  have ho : ∀ i < 4, ∀ t, f t ≠ p i := by
    intro i hi t
    interval_cases i <;> simp [p, hx, hy, hz, hw]
  obtain ⟨-, -, -, -, i, -, -, h⟩ := Win4.steps hC hc hp ho (c * 76)
  have h0 : Win4.ent 0 / 2 ^ 32 = 75 := by decide +kernel
  set g : ℕ → ℕ := fun s => row G f x s + row G f y s + row G f z s + row G f w s with hg
  have hgp : ∀ t, g (t + c) = g t := fun t => by simp only [hg, row_per hC.toCycF]
  have h1 : ∀ s, Win4.pop (Win4.col G f p s) = g s := fun s => by rw [Win4.pop_col]; rfl
  have h2 : ∀ n, ∑ s ∈ range (c * n), g (s + 8) = n * ∑ s ∈ range c, g s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
      congr 1
      rw [← sum_period hgp (c * n + 8)]
      exact sum_congr rfl fun s _ => by congr 1; ring
  simp only [h1, h2, h0] at h
  have h3 : ∑ s ∈ range c, g s = deg G c f x + deg G c f y + deg G c f z + deg G c f w := by
    simp only [hg, sum_add_distrib]; rfl
  rw [h3] at h
  omega

end Posa
