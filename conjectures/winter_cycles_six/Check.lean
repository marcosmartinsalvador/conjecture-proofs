import conjectures.winter_cycles_six.Model

/-!
# A checker for the case trees, and its soundness

For one pattern `π` and one parity vector `p` of the chord lengths, a case tree proves that every
admissible `x` of that parity has a working configuration. A node names a configuration; if it
does not work, one of four linear inequalities holds, and the node has a child for each. A leaf
carries a Farkas certificate: a combination of the inequalities on its branch that no `x` meets.
Everything is computed with natural numbers, which Lean's kernel handles fast.
-/

namespace WinterSix

/-! ## Packing a vector of small numbers into one number

A list `l` of chords stands for the vector that counts how often each chord occurs in `l`. The
checker packs that vector into the single number `pkL l`, the sum of `Bw ^ e` over `e ∈ l`, so
that adding vectors is one addition of numbers. -/

/-- The base for packing. -/
def Bw : ℕ := 1048576

/-- `l` packed: the sum of `Bw ^ e` over the entries `e` of `l`. -/
def pkL (l : List ℕ) : ℕ := (l.map (Bw ^ ·)).sum

theorem one_lt_Bw : 1 < Bw := by decide

theorem sum_count (f : ℕ → ℕ) (n : ℕ) : ∀ l : List ℕ, (∀ e ∈ l, e < n) →
    (l.map f).sum = ∑ e ∈ Finset.range n, l.count e * f e
  | [], _ => by simp
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons,
        sum_count f n l (fun e he => h e (List.mem_cons_of_mem a he))]
      have ha : a ∈ Finset.range n := Finset.mem_range.mpr (h a List.mem_cons_self)
      simp only [List.count_cons, beq_iff_eq, add_mul, Finset.sum_add_distrib]
      simp [ha, add_comm]

/-- Digit `k` of a number written in base `Bw` with digits `c 0, c 1, ...`. -/
theorem digit (k : ℕ) : ∀ (n : ℕ) (c : ℕ → ℕ), k < n → (∀ e < n, c e < Bw) →
    (∑ e ∈ Finset.range n, c e * Bw ^ e) / Bw ^ k % Bw = c k := by
  induction k with
  | zero =>
    intro n c hk hc
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have : ∀ i ∈ Finset.range n, c (i + 1) * Bw ^ (i + 1) = Bw * (c (i + 1) * Bw ^ i) :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (hc 0 hk)
  | succ k ih =>
    intro n c hk hc
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : ∀ i ∈ Finset.range n, c (i + 1) * Bw ^ (i + 1) = Bw * (c (i + 1) * Bw ^ i) :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, pow_zero, mul_one, pow_succ',
      ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < Bw),
      Nat.div_eq_of_lt (hc 0 (by omega)), add_zero]
    exact ih n (fun e => c (e + 1)) (by omega) (fun e he => hc (e + 1) (by omega))

theorem pkL_eq (n : ℕ) (l : List ℕ) (h : ∀ e ∈ l, e < n) :
    pkL l = ∑ e ∈ Finset.range n, l.count e * Bw ^ e := sum_count _ n l h

/-- Two lists of chords below `n` with the same packing (and fewer than `Bw` entries) have the
same sum at every `x`. -/
theorem sumL_eq_of_pkL_eq (n : ℕ) (x : ℕ → ℕ) (l m : List ℕ) (hl : ∀ e ∈ l, e < n)
    (hm : ∀ e ∈ m, e < n) (hll : l.length < Bw) (hml : m.length < Bw) (h : pkL l = pkL m) :
    sumL x l = sumL x m := by
  have hc : ∀ k < n, l.count k = m.count k := fun k hk => by
    have h1 := digit k n (fun e => l.count e) hk
      (fun e _ => lt_of_le_of_lt List.count_le_length hll)
    have h2 := digit k n (fun e => m.count e) hk
      (fun e _ => lt_of_le_of_lt List.count_le_length hml)
    rw [← pkL_eq n l hl] at h1
    rw [← pkL_eq n m hm] at h2
    rw [← h1, ← h2, h]
  rw [sumL, sumL, sum_count x n l hl, sum_count x n m hm]
  exact Finset.sum_congr rfl (fun k hk => by rw [hc k (Finset.mem_range.mp hk)])

/-- `f 0 + f 1 * Bw + ... + f (n - 1) * Bw ^ (n - 1)`. -/
def pkF (f : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map (fun e => f e * Bw ^ e)).sum

theorem pkF_eq (f : ℕ → ℕ) (n : ℕ) : pkF f n = ∑ e ∈ Finset.range n, f e * Bw ^ e := by
  induction n with
  | zero => simp [pkF]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [pkF, List.range_succ]

theorem pkF_digit (f : ℕ → ℕ) (n e : ℕ) (he : e < n) (hf : ∀ e < n, f e < Bw) :
    pkF f n / Bw ^ e % Bw = f e := by
  rw [pkF_eq]; exact digit e n f he hf

/-! ## Inequalities -/

/-- `sum of x over pos + rn ≤ sum of x over neg + rp`. -/
structure Row where
  pos : List ℕ
  neg : List ℕ
  rp : ℕ
  rn : ℕ

/-- The row holds at `x`. -/
def Row.holds (r : Row) (x : ℕ → ℕ) : Prop := sumL x r.pos + r.rn ≤ sumL x r.neg + r.rp

/-- All chords named in the row are below `2 s`. -/
def Row.small (s : ℕ) (r : Row) : Prop := ∀ e ∈ r.pos ++ r.neg, e < 2 * s

theorem sumL_append (x : ℕ → ℕ) (l m : List ℕ) : sumL x (l ++ m) = sumL x l + sumL x m := by
  simp [sumL]

/-- The four ways for a configuration to fail. -/
def opt (s : ℕ) (c : Cfg) : ℕ → Row
  | 0 => ⟨c.z1.map (· / 2), c.z2.map (· / 2), 0, 2⟩
  | 1 => ⟨c.z1.map (· / 2) ++ c.z2.map (· / 2), List.range s ++ List.range s, 0, 2⟩
  | 2 => ⟨List.range s ++ List.range s ++ c.S.map (· / 2) ++ c.S.map (· / 2),
          c.z1.map (· / 2) ++ c.z2.map (· / 2), 0, 0⟩
  | _ => ⟨c.z2.map (· / 2) ++ c.F.map (· / 2) ++ c.F.map (· / 2), c.z1.map (· / 2), 0, 0⟩

theorem isCyc_lt {s : ℕ} {π : List ℕ} {Z : List ℕ} (h : isCyc s π Z = true) :
    ∀ δ ∈ Z, δ / 2 < 2 * s := by
  intro δ hδ
  simp only [isCyc, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  have := h.1.1.1.2 δ hδ
  omega

/-- What `valid` says, as propositions. -/
theorem valid_spec {s : ℕ} {π : List ℕ} {c : Cfg} (h : valid s π c = true) :
    isCyc s π c.z1 = true ∧ isCyc s π c.z2 = true ∧ 1 ≤ c.a ∧ c.a < c.z1.length ∧
    c.a < c.z2.length ∧ c.S = c.z2.drop (c.z2.length - c.a) ∧
    tl s π (c.z1.headD 0) = tl s π (c.z2.headD 0) ∧ 1 ≤ c.f ∧ c.f + c.a ≤ c.z1.length ∧
    (∀ δ ∈ c.F, δ / 2 ∉ c.z2.map (· / 2)) ∧ (∀ δ ∈ c.F.drop 1, tl s π δ ∉ c.z2.map (tl s π)) := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, eqN_iff,
    List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, memN_iff] at h
  tauto

theorem valid_lt {s : ℕ} {π : List ℕ} {c : Cfg} (h : valid s π c = true) :
    (∀ δ ∈ c.z1, δ / 2 < 2 * s) ∧ (∀ δ ∈ c.z2, δ / 2 < 2 * s) :=
  ⟨isCyc_lt (valid_spec h).1, isCyc_lt (valid_spec h).2.1⟩

theorem opt_small {s : ℕ} {π : List ℕ} {c : Cfg} (h : valid s π c = true) (t : ℕ) :
    (opt s c t).small s := by
  obtain ⟨h1, h2⟩ := valid_lt h
  have hS : ∀ δ ∈ c.S, δ / 2 < 2 * s := fun δ hδ => h1 δ (List.mem_of_mem_drop hδ)
  have hF : ∀ δ ∈ c.F, δ / 2 < 2 * s := fun δ hδ => h1 δ (List.mem_of_mem_take hδ)
  have hr : ∀ e ∈ List.range s, e < 2 * s := fun e he => by
    have := List.mem_range.mp he; omega
  rcases t with _ | _ | _ | t <;>
    simp only [Row.small, opt, List.forall_mem_append, List.forall_mem_map] <;>
    (repeat' constructor) <;> first | exact h1 | exact h2 | exact hS | exact hF | exact hr

/-- If a valid configuration of even total does not work, one of its four rows holds. -/
theorem fail_opt (s : ℕ) (c : Cfg) (x : ℕ → ℕ)
    (hpar : (len x c.z1 + len x c.z2) % 2 = 0) (hw : ¬ works s x c) :
    ∃ t < 4, (opt s c t).holds x := by
  simp only [works, not_and_or, not_le, not_lt] at hw
  unfold len at hw hpar
  rcases hw with h | h | h | h | h
  · exact ⟨0, by omega, by simp only [Row.holds, opt]; omega⟩
  · exact absurd hpar h
  · exact ⟨1, by omega, by simp only [Row.holds, opt, sumL_append]; omega⟩
  · exact ⟨2, by omega, by simp only [Row.holds, opt, sumL_append] at h ⊢; omega⟩
  · exact ⟨3, by omega, by simp only [Row.holds, opt, sumL_append] at h ⊢; omega⟩

end WinterSix
