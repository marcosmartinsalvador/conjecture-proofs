import conjectures.meir_moser_squares.SoundState
import conjectures.meir_moser_squares.Stop

/-!
**The squares 2 to 1999**, placed one by one. The seed is a tree: each square is put in the corner of a box, and one cut leaves two boxes.
Sizes are exact fractions, or the height `y` of the rectangle less a fraction, so that boxes without area are seen as such.
-/

namespace MeirMoser.Check

open Finset

noncomputable section

/-- `box w h`: a box that is left, with its sizes in units of `2^-96`; `nil`: a box without area; `sq n c l r`: put the square `n` in the corner; the box
`l` is beside it (as high as the whole box if `c`, else as high as the square), the box `r` above it; `tn`: turn the box. -/
inductive Sd | box (w h : Nat) | nil | sq (n : Nat) (c : Bool) (l r : Sd) | tn (t : Sd)

/-- The error of the sizes that are left, `2^31`. -/
def E1 : Nat := 0x80000000

/-- Take `1/n` from a size. The size `(v, p, q)` is `p / q`, or `y - p / q` if `v`; `lo / 2^96 ≤ y`. -/
def sdS (lo : Nat) (v : Bool) (p q n : Nat) (c : Nat → Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (br (Nat.ble q (Nat.mul p n)) (c (Nat.sub (Nat.mul p n) q) (Nat.mul q n)) false)
    (br (Nat.ble (Nat.mul (Nat.add (Nat.mul p n) q) U) (Nat.mul lo (Nat.mul q n))) (c (Nat.add (Nat.mul p n) q) (Nat.mul q n)) false) v

/-- The size is `w / 2^96`, up to `2^31 / 2^96`; `lo ≤ 2^96 y ≤ hi`. -/
def sdN (lo hi : Nat) (v : Bool) (p q w : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (br (Nat.ble (Nat.mul p U) (Nat.mul (Nat.add w E1) q)) (Nat.ble (Nat.mul w q) (Nat.add (Nat.mul p U) (Nat.mul E1 q))) false)
    (br (Nat.ble (Nat.mul hi q) (Nat.add (Nat.mul (Nat.add w E1) q) (Nat.mul p U))) (Nat.ble (Nat.add (Nat.mul w q) (Nat.mul p U)) (Nat.mul (Nat.add lo E1) q)) false) v

/-- Go through the tree. `m`: the squares placed so far, as bits; `s`: the boxes left so far. -/
def sdR (lo hi : Nat) (t : Sd) : Bool → Nat → Nat → Bool → Nat → Nat → Nat → Stk → (Nat → Stk → Bool) → Bool :=
  Sd.rec (motive := fun _ => Bool → Nat → Nat → Bool → Nat → Nat → Nat → Stk → (Nat → Stk → Bool) → Bool)
    (fun w h v p q v' p' q' m s k => br (sdN lo hi v p q w) (br (sdN lo hi v' p' q' h) (k m (Stk.box w h E1 s)) false) false)
    (fun v p _ v' p' _ m s k => br (br v false (Nat.beq p 0)) (k m s) (br (br v' false (Nat.beq p' 0)) (k m s) false))
    (fun n c _ _ il ir v p q v' p' q' m s k => br (Nat.ble 1 n) (br (Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 0)
      (sdS lo v p q n fun p₁ q₁ => sdS lo v' p' q' n fun p₂ q₂ =>
        br c (il v p₁ q₁ v' p' q' (Nat.lor m (Nat.shiftLeft 1 n)) s fun m s => ir false 1 n v' p₂ q₂ m s k)
          (il v p₁ q₁ false 1 n (Nat.lor m (Nat.shiftLeft 1 n)) s fun m s => ir v p q v' p₂ q₂ m s k)) false) false)
    (fun _ it v p q v' p' q' => it v' p' q' v p q) t

/-- What a size stands for. -/
def sdV (y : ℝ) (v : Bool) (p q : ℕ) : ℝ := if v then y - (p : ℝ) / q else (p : ℝ) / q

theorem sdS_sound {lo n p q : ℕ} {y : ℝ} {v : Bool} {c : ℕ → ℕ → Bool} (hlo : (lo : ℝ) ≤ U * y) (hq : 0 < q) (hn : 0 < n)
    (h : sdS lo v p q n c = true) : ∃ p' q', c p' q' = true ∧ 0 < q' ∧ 1 / (n : ℝ) ≤ sdV y v p q ∧ sdV y v p' q' = sdV y v p q - 1 / n := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hU := U_pos
  cases v with
  | false =>
    have h' : br (Nat.ble q (Nat.mul p n)) (c (Nat.sub (Nat.mul p n) q) (Nat.mul q n)) false = true := h
    rw [br_and, ble_iff] at h'
    have h1 : q ≤ p * n := h'.1
    have h2 : (q : ℝ) ≤ p * n := by exact_mod_cast h1
    refine ⟨p * n - q, q * n, h'.2, Nat.mul_pos hq hn, ?_, ?_⟩
    · simp only [sdV, Bool.false_eq_true, ite_false]
      rw [div_le_div_iff₀ hn' hq']; linarith
    · simp only [sdV, Bool.false_eq_true, ite_false]
      push_cast [Nat.cast_sub h1]
      field_simp
  | true =>
    have h' : br (Nat.ble (Nat.mul (Nat.add (Nat.mul p n) q) U) (Nat.mul lo (Nat.mul q n))) (c (Nat.add (Nat.mul p n) q) (Nat.mul q n)) false = true := h
    rw [br_and, ble_iff] at h'
    have h1 : (p * n + q) * U ≤ lo * (q * n) := h'.1
    have h2 : ((p : ℝ) * n + q) * U ≤ lo * (q * n) := by exact_mod_cast h1
    have h3 : (p : ℝ) / q + 1 / n ≤ y := by
      have h4 : (lo : ℝ) * (q * n) ≤ U * y * (q * n) := mul_le_mul_of_nonneg_right hlo (by positivity)
      rw [div_add_div _ _ hq'.ne' hn'.ne', div_le_iff₀ (by positivity)]
      have h5 : ((p : ℝ) * n + q) * U ≤ y * (q * n) * U := by linarith
      have := le_of_mul_le_mul_right h5 hU
      linarith
    refine ⟨p * n + q, q * n, h'.2, Nat.mul_pos hq hn, ?_, ?_⟩
    · simp only [sdV, ite_true]; linarith
    · simp only [sdV, ite_true]
      push_cast
      field_simp
      ring

theorem sdN_sound {lo hi p q w : ℕ} {y : ℝ} {v : Bool} (hlo : (lo : ℝ) ≤ U * y) (hhi : U * y ≤ hi) (hq : 0 < q) (h : sdN lo hi v p q w = true) :
    Near E1 w (sdV y v p q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hU := U_pos
  cases v with
  | false =>
    have h' : br (Nat.ble (Nat.mul p U) (Nat.mul (Nat.add w E1) q)) (Nat.ble (Nat.mul w q) (Nat.add (Nat.mul p U) (Nat.mul E1 q))) false = true := h
    rw [br_and, ble_iff, ble_iff] at h'
    have h1 : (p : ℝ) * U ≤ (w + E1) * q := by exact_mod_cast h'.1
    have h2 : (w : ℝ) * q ≤ p * U + E1 * q := by exact_mod_cast h'.2
    simp only [sdV, Bool.false_eq_true, ite_false]
    have e : (U : ℝ) * (p / q) = p * U / q := by ring
    apply Near.mk
    · rw [e, le_div_iff₀ hq']; linarith
    · rw [e, div_le_iff₀ hq']; linarith
  | true =>
    have h' : br (Nat.ble (Nat.mul hi q) (Nat.add (Nat.mul (Nat.add w E1) q) (Nat.mul p U)))
      (Nat.ble (Nat.add (Nat.mul w q) (Nat.mul p U)) (Nat.mul (Nat.add lo E1) q)) false = true := h
    rw [br_and, ble_iff, ble_iff] at h'
    have h1 : (hi : ℝ) * q ≤ (w + E1) * q + p * U := by exact_mod_cast h'.1
    have h2 : (w : ℝ) * q + p * U ≤ (lo + E1) * q := by exact_mod_cast h'.2
    simp only [sdV, ite_true]
    have e : (p : ℝ) / q * q = p := by field_simp
    have k1 : (U : ℝ) * (p / q) * q = p * U := by rw [mul_assoc, e]; ring
    apply Near.mk
    · refine le_of_mul_le_mul_right ?_ hq'
      have := mul_le_mul_of_nonneg_right hlo hq'.le
      nlinarith
    · refine le_of_mul_le_mul_right ?_ hq'
      have := mul_le_mul_of_nonneg_right hhi hq'.le
      nlinarith

theorem bit_eq {m n : ℕ} : Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 0 = true ↔ m.testBit n = false := by
  rw [beq_iff]
  unfold Nat.testBit
  rw [bne_eq_false_iff_eq]
  exact Iff.rfl

theorem bit_set {m n i : ℕ} : (Nat.lor m (Nat.shiftLeft 1 n)).testBit i = true ↔ m.testBit i = true ∨ i = n := by
  show (m ||| 1 <<< n).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr_right eq_comm

/-- The squares placed by a tree. -/
theorem sdR_sound {lo hi : ℕ} {y : ℝ} (hlo : (lo : ℝ) ≤ U * y) (hhi : U * y ≤ hi) (t : Sd) :
    ∀ {v v' : Bool} {p q p' q' m : ℕ} {s : Stk} {S : Multiset (ℝ × ℝ)} {k : ℕ → Stk → Bool}, 0 < q → 0 < q' → 0 ≤ sdV y v p q → 0 ≤ sdV y v' p' q' →
      StkR s S → sdR lo hi t v p q v' p' q' m s k = true →
      ∃ m' s' S' A, k m' s' = true ∧ StkR s' S' ∧ Mv ((sdV y v p q, sdV y v' p' q') ::ₘ S) A S' ∧ (∀ i ∈ A, m.testBit i = false) ∧
        ∀ i, m'.testBit i = true ↔ m.testBit i = true ∨ i ∈ A := by
  induction t with
  | box w h =>
    intro v v' p q p' q' m s S k hq hq' h0 h0' hs hc
    have hc' : br (sdN lo hi v p q w) (br (sdN lo hi v' p' q' h) (k m (Stk.box w h E1 s)) false) false = true := hc
    rw [br_and, br_and] at hc'
    exact ⟨m, _, _, ∅, hc'.2.2, ⟨_, _, S, sdN_sound hlo hhi hq hc'.1, sdN_sound hlo hhi hq' hc'.2.1, h0, h0', hs, rfl⟩, Mv.refl _, by simp, by simp⟩
  | nil =>
    intro v v' p q p' q' m s S k hq hq' h0 h0' hs hc
    have hc' : br (br v false (Nat.beq p 0)) (k m s) (br (br v' false (Nat.beq p' 0)) (k m s) false) = true := hc
    have hz : k m s = true ∧ sdV y v p q * sdV y v' p' q' = 0 := by
      cases h1 : br v false (Nat.beq p 0) with
      | true =>
        rw [h1] at hc'
        refine ⟨hc', ?_⟩
        cases v with
        | true => exact absurd h1 (by simp)
        | false => rw [br_false, beq_iff] at h1; subst h1; simp [sdV]
      | false =>
        rw [h1, br_false, br_and] at hc'
        refine ⟨hc'.2, ?_⟩
        cases v' with
        | true => exact absurd hc'.1 (by simp)
        | false => have h2 := hc'.1; rw [br_false, beq_iff] at h2; subst h2; simp [sdV]
    refine ⟨m, s, S, ∅, hz.1, hs, fun R => ?_, by simp, by simp⟩
    rw [Multiset.cons_add]
    exact Move.drop hz.2 _
  | sq n c l r il ir =>
    intro v v' p q p' q' m s S k hq hq' h0 h0' hs hc
    have hc' : br (Nat.ble 1 n) (br (Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 0)
      (sdS lo v p q n fun p₁ q₁ => sdS lo v' p' q' n fun p₂ q₂ =>
        br c (sdR lo hi l v p₁ q₁ v' p' q' (Nat.lor m (Nat.shiftLeft 1 n)) s fun m s => sdR lo hi r false 1 n v' p₂ q₂ m s k)
          (sdR lo hi l v p₁ q₁ false 1 n (Nat.lor m (Nat.shiftLeft 1 n)) s fun m s => sdR lo hi r v p q v' p₂ q₂ m s k)) false) false = true := hc
    rw [br_and, br_and, ble_iff, bit_eq] at hc'
    obtain ⟨hn, hb, hc1⟩ := hc'
    obtain ⟨p₁, q₁, hc2, a1, a2, a3⟩ := sdS_sound hlo hq hn hc1
    obtain ⟨p₂, q₂, hc3, b1, b2, b3⟩ := sdS_sound hlo hq' hn hc2
    have hn' : (0 : ℝ) ≤ 1 / n := by positivity
    have e1 : sdV y false 1 n = 1 / n := by simp [sdV]
    -- the two trees one after the other
    have key : ∀ {v₁ v₂ v₃ v₄ : Bool} {i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ℕ}, 0 < j₁ → 0 < j₂ → 0 < j₃ → 0 < j₄ → 0 ≤ sdV y v₁ i₁ j₁ → 0 ≤ sdV y v₂ i₂ j₂ →
        0 ≤ sdV y v₃ i₃ j₃ → 0 ≤ sdV y v₄ i₄ j₄ →
        (sdR lo hi l v₁ i₁ j₁ v₂ i₂ j₂ (Nat.lor m (Nat.shiftLeft 1 n)) s fun m s => sdR lo hi r v₃ i₃ j₃ v₄ i₄ j₄ m s k) = true →
        (∀ R, Move ((sdV y v p q, sdV y v' p' q') ::ₘ R) {n} ((sdV y v₁ i₁ j₁, sdV y v₂ i₂ j₂) ::ₘ (sdV y v₃ i₃ j₃, sdV y v₄ i₄ j₄) ::ₘ R)) →
        ∃ m' s' S' A, k m' s' = true ∧ StkR s' S' ∧ Mv ((sdV y v p q, sdV y v' p' q') ::ₘ S) A S' ∧ (∀ i ∈ A, m.testBit i = false) ∧
          ∀ i, m'.testBit i = true ↔ m.testBit i = true ∨ i ∈ A := by
      intro v₁ v₂ v₃ v₄ i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ c1 c2 c3 c4 d1 d2 d3 d4 hk hm
      obtain ⟨m₁, s₁, S₁, A₁, k1, k2, k3, k4, k5⟩ := il c1 c2 d1 d2 hs hk
      obtain ⟨m₂, s₂, S₂, A₂, l1, l2, l3, l4, l5⟩ := ir c3 c4 d3 d4 k2 k1
      have dn : n ∉ A₁ := fun h => by have := k4 n h; rw [Bool.eq_false_iff] at this; exact this (bit_set.2 (Or.inr rfl))
      have dn2 : n ∉ A₂ := fun h => by have := l4 n h; rw [Bool.eq_false_iff] at this; exact this ((k5 n).2 (Or.inl (bit_set.2 (Or.inr rfl))))
      have dd : Disjoint A₁ A₂ := disjoint_left.2 fun i h1 h2 => by have := l4 i h2; rw [Bool.eq_false_iff] at this; exact this ((k5 i).2 (Or.inr h1))
      have m1 : Mv ((sdV y v p q, sdV y v' p' q') ::ₘ S) {n} ((sdV y v₁ i₁ j₁, sdV y v₂ i₂ j₂) ::ₘ (sdV y v₃ i₃ j₃, sdV y v₄ i₄ j₄) ::ₘ S) := fun R => by
        have := hm (S + R)
        simpa only [Multiset.cons_add] using this
      have m2 : Mv ((sdV y v₁ i₁ j₁, sdV y v₂ i₂ j₂) ::ₘ (sdV y v₃ i₃ j₃, sdV y v₄ i₄ j₄) ::ₘ S) A₁ ((sdV y v₃ i₃ j₃, sdV y v₄ i₄ j₄) ::ₘ S₁) := by
        have := k3.add (T := {(sdV y v₃ i₃ j₃, sdV y v₄ i₄ j₄)})
        convert this using 1
        · simp only [← Multiset.singleton_add]; ac_rfl
        · simp only [← Multiset.singleton_add]; ac_rfl
      refine ⟨m₂, s₂, S₂, ({n} ∪ A₁) ∪ A₂, l1, l2, (m1.trans m2 (disjoint_singleton_left.2 dn)).trans l3 (disjoint_union_left.2 ⟨disjoint_singleton_left.2 dn2, dd⟩), ?_, ?_⟩
      · intro i hi
        have hsub : ∀ i, m.testBit i = true → (Nat.lor m (Nat.shiftLeft 1 n)).testBit i = true := fun i h => bit_set.2 (Or.inl h)
        rw [Bool.eq_false_iff]
        intro h
        rcases mem_union.1 hi with h1 | h1
        · rcases mem_union.1 h1 with h2 | h2
          · rw [mem_singleton.1 h2, hb] at h; exact absurd h (by simp)
          · have := k4 i h2; rw [hsub i h] at this; exact absurd this (by simp)
        · have := l4 i h1; rw [(k5 i).2 (Or.inl (hsub i h))] at this; exact absurd this (by simp)
      · intro i
        rw [l5, k5, bit_set]
        simp only [mem_union, mem_singleton]
        tauto
    cases c with
    | true =>
      rw [br_true] at hc3
      refine key a1 hq' hn b1 (by rw [a3]; linarith) h0' (by rw [e1]; exact hn') (by rw [b3]; linarith) hc3 fun R => ?_
      rw [a3, b3, e1]
      exact Move.place n a2 b2 R
    | false =>
      rw [br_false] at hc3
      refine key a1 hn hq b1 (by rw [a3]; linarith) (by rw [e1]; exact hn') h0 (by rw [b3]; linarith) hc3 fun R => ?_
      rw [a3, b3, e1]
      have h1 := Move.swap (sdV y v p q) (sdV y v' p' q') R
      have h2 := Move.place n b2 a2 R
      have h3 := Move.swap (sdV y v' p' q' - 1 / n) (sdV y v p q) ((1 / (n : ℝ), sdV y v p q - 1 / n) ::ₘ R)
      have h4 := Move.swap (1 / (n : ℝ)) (sdV y v p q - 1 / n) ((sdV y v p q, sdV y v' p' q' - 1 / n) ::ₘ R)
      have h5 := ((h1.trans h2 (by simp)).trans h3 (by simp)).trans (by rw [Multiset.cons_swap]; exact h4) (by simp)
      simpa using h5
  | tn t it =>
    intro v v' p q p' q' m s S k hq hq' h0 h0' hs hc
    obtain ⟨m', s', S', A, k1, k2, k3, k4, k5⟩ := it hq' hq h0' h0 hs hc
    refine ⟨m', s', S', A, k1, k2, fun R => ?_, k4, k5⟩
    have := (Move.swap (sdV y v p q) (sdV y v' p' q') (S + R)).trans (by simpa only [Multiset.cons_add] using k3 R) (by simp)
    simpa only [Multiset.cons_add, empty_union] using this

/-- The whole seed: all squares from 2 to 1999 are placed; what is left is the box in hand `w h` and the boxes of the list `B`. -/
def seed (lo hi a b : Nat) (t : Sd) (w h : Nat) (B : List Nat) : Bool :=
  br (Nat.ble 1 b) (sdR lo hi t false a b true 0 1 0 Stk.nil fun m s => br (Nat.beq m (Nat.sub (Nat.shiftLeft 1 2000) 4))
    (unB B (fun s' => eqS s true (Stk.box w h E1 s')) Stk.nil) false) false

/-- The seed as a move. `hE` and `hB` are `eqS_sound` and `unB_eq` of `SoundPart.lean`. -/
theorem seed_sound {lo hi a b w h : ℕ} {t : Sd} {B : List ℕ} {sB : Stk} {y : ℝ} (hlo : (lo : ℝ) ≤ U * y) (hhi : U * y ≤ hi) (hy : 0 ≤ y)
    (hE : ∀ {s s' : Stk}, eqS s true s' = true → s = s') (hB : ∀ c, unB B c Stk.nil = c sB) (hc : seed lo hi a b t w h B = true) :
    ∃ W H S, Near E1 w W ∧ Near E1 h H ∧ 0 ≤ W ∧ 0 ≤ H ∧ StkR sB S ∧ Move {((a : ℝ) / b, y)} (Ico 2 2000) ((W, H) ::ₘ S) := by
  unfold seed at hc
  rw [br_and, ble_iff] at hc
  have e1 : sdV y false a b = (a : ℝ) / b := by simp [sdV]
  have e2 : sdV y true 0 1 = y := by simp [sdV]
  obtain ⟨m, s, S, A, k1, k2, k3, -, k5⟩ := sdR_sound hlo hhi t (S := 0) hc.1 Nat.one_pos (by rw [e1]; positivity) (by rw [e2]; exact hy)
    (show StkR Stk.nil 0 from rfl) hc.2
  rw [e1, e2] at k3
  rw [br_and, beq_iff, hB] at k1
  have hs := hE k1.2
  subst hs
  obtain ⟨W, H, S', a1, a2, a3, a4, a5, rfl⟩ := k2
  refine ⟨W, H, S', a1, a2, a3, a4, a5, ?_⟩
  have hA : A = Ico 2 2000 := by
    ext i
    have h1 := k5 i
    have h2 : m = (2 ^ 1998 - 1) <<< 2 := by
      rw [k1.1]; decide +kernel
    rw [h2, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h1
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [← h1, mem_Ico]
    omega
  rw [← hA]
  exact k3.move

end

end MeirMoser.Check
