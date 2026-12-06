import conjectures.tilted_r_polynomial_comparison.AfGroup

/-!
# Length of affine permutations (Theorem B job)

`affLen n f = Σ_{0≤i<j<n} |⌊(f j − f i)/n⌋|` (Shi; Björner-Brenti Prop. 8.3.1). We prove that the
same sum over any window `c, …, c+n-1` gives the same value, that `s_k` changes the length by
`±1`, and that `affLen` is the word length in the simple reflections.
-/

namespace TiltedCore

open Finset

/-- `|⌊d/n⌋|` -/
def affT (n : ℕ) (d : ℤ) : ℕ := (d / (n : ℤ)).natAbs

/-- the inversion sum of a finite sequence `x 0, …, x (m-1)` -/
def affD (n m : ℕ) (x : ℕ → ℤ) : ℕ :=
  ∑ a ∈ range m, ∑ b ∈ range m, if a < b then affT n (x b - x a) else 0

theorem affLen_eq_affD (n : ℕ) (f : Equiv.Perm ℤ) :
    affLen n f = affD n n (fun a => f (a : ℤ)) := rfl

theorem affD_congr {n m : ℕ} {x y : ℕ → ℤ} (h : ∀ a, a < m → x a = y a) :
    affD n m x = affD n m y := by
  unfold affD
  apply Finset.sum_congr rfl; intro a ha
  apply Finset.sum_congr rfl; intro b hb
  rw [mem_range] at ha hb
  rw [h a ha, h b hb]

theorem affD_succ_first (n m : ℕ) (x : ℕ → ℤ) :
    affD n (m + 1) x = affD n m (fun a => x (a + 1)) + ∑ b ∈ range m, affT n (x (b + 1) - x 0) := by
  unfold affD
  rw [Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_range_succ']
    simp
  · rw [Finset.sum_range_succ']
    simp

theorem affD_succ_last (n m : ℕ) (x : ℕ → ℤ) :
    affD n (m + 1) x = affD n m x + ∑ a ∈ range m, affT n (x m - x a) := by
  unfold affD
  rw [Finset.sum_range_succ]
  have h2 : ∑ b ∈ range (m + 1), (if m < b then affT n (x b - x m) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b hb; rw [mem_range] at hb
    rw [ite_eq_right (by omega)]
  rw [h2, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a ha
  rw [mem_range] at ha
  rw [Finset.sum_range_succ, ite_eq_left ha]

/-- swapping the first two entries -/
theorem affD_swap01 (n m : ℕ) (x y : ℕ → ℤ) (h0 : y 0 = x 1) (h1 : y 1 = x 0)
    (h2 : ∀ b, b < m → y (b + 2) = x (b + 2)) :
    affD n (m + 2) y + affT n (x 1 - x 0) = affD n (m + 2) x + affT n (x 0 - x 1) := by
  rw [affD_succ_first, affD_succ_first n m, Finset.sum_range_succ',
    affD_succ_first n (m + 1) x, affD_succ_first n m, Finset.sum_range_succ' _ m]
  simp only [h0, h1]
  rw [affD_congr (x := fun a => y (a + 1 + 1)) (y := fun a => x (a + 1 + 1)) (fun a ha => h2 a ha)]
  have e1 : ∑ b ∈ range m, affT n (y (b + 1 + 1) - x 0) = ∑ b ∈ range m, affT n (x (b + 1 + 1) - x 0) := by
    apply Finset.sum_congr rfl; intro b hb; rw [mem_range] at hb; rw [h2 b hb]
  have e2 : ∑ b ∈ range m, affT n (y (b + 1 + 1) - x 1) = ∑ b ∈ range m, affT n (x (b + 1 + 1) - x 1) := by
    apply Finset.sum_congr rfl; intro b hb; rw [mem_range] at hb; rw [h2 b hb]
  rw [e1, e2]
  ring

theorem affT_neg_of_pos {n : ℕ} (hn : 0 < n) {d : ℤ} (hd : 0 < d) (hnd : ¬ (n : ℤ) ∣ d) :
    affT n (-d) = affT n d + 1 := by
  unfold affT
  rw [Int.neg_ediv, ite_eq_right hnd, Int.sign_natCast_of_ne_zero (by omega)]
  have : 0 ≤ d / (n : ℤ) := Int.ediv_nonneg hd.le (by omega)
  omega

theorem affT_flip {n : ℕ} (hn : 0 < n) {d : ℤ} (hnd : ¬ (n : ℤ) ∣ d) :
    affT n (n - d) = affT n d := by
  unfold affT
  rw [show (n : ℤ) - d = -d + 1 * n by ring, Int.add_mul_ediv_right _ _ (by omega), Int.neg_ediv,
    ite_eq_right hnd, Int.sign_natCast_of_ne_zero (by omega)]
  omega

/-- values of a periodic permutation at distinct residues are incongruent -/
theorem IsPer.not_dvd_sub {n : ℕ} {f : Equiv.Perm ℤ} (hf : IsPer n f) (c : ℤ) {a : ℕ}
    (ha0 : 0 < a) (han : a < n) : ¬ (n : ℤ) ∣ f (c + a) - f c := by
  intro h
  have h0 : f c ≡ f (c + a) [ZMOD n] := Int.modEq_iff_dvd.2 h
  have h1 : f c % (n : ℤ) = f (c + a) % (n : ℤ) := h0
  rw [hf.emod_eq_iff] at h1
  have h2 : (n : ℤ) ∣ (c + a) - c := Int.ModEq.dvd h1
  rw [show c + (a : ℤ) - c = a by ring] at h2
  have := Int.le_of_dvd (by omega) h2
  omega

/-- the length computed in the window `c, …, c + n - 1` -/
def affLw (n : ℕ) (f : Equiv.Perm ℤ) (c : ℤ) : ℕ := affD n n (fun a => f (c + a))

theorem affLw_succ {n : ℕ} (hn : 0 < n) {f : Equiv.Perm ℤ} (hf : IsPer n f) (c : ℤ) :
    affLw n f (c + 1) = affLw n f c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold affLw
  rw [affD_succ_last (m + 1) m (fun a => f (c + 1 + a)), affD_succ_first (m + 1) m (fun a => f (c + a))]
  congr 1
  · apply affD_congr; intro a _; congr 1; push_cast; ring
  · apply Finset.sum_congr rfl; intro a ha; rw [mem_range] at ha
    have e : f (c + 1 + (m : ℕ)) = f (c + 0) + ((m + 1 : ℕ) : ℤ) := by
      rw [add_zero, ← hf c]; congr 1; push_cast; ring
    rw [e, show f (c + 1 + (a : ℕ)) = f (c + ((a + 1 : ℕ) : ℤ)) by congr 1; push_cast; ring]
    rw [show f (c + 0) + ((m + 1 : ℕ) : ℤ) - f (c + ((a + 1 : ℕ) : ℤ)) =
      ((m + 1 : ℕ) : ℤ) - (f (c + ((a + 1 : ℕ) : ℤ)) - f c) by rw [add_zero]; ring]
    rw [affT_flip hn (hf.not_dvd_sub c (by omega) (by omega))]
    congr 1; simp

theorem affLw_eq {n : ℕ} (hn : 0 < n) {f : Equiv.Perm ℤ} (hf : IsPer n f) (c : ℤ) :
    affLw n f c = affLen n f := by
  have h0 : affLw n f 0 = affLen n f := by
    unfold affLw; rw [affLen_eq_affD]; apply affD_congr; intros; simp
  induction c using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [affLw_succ hn hf, ih]
  | pred k ih => rw [← ih, ← affLw_succ hn hf]; congr 1; ring

/-! ## `s_k` changes the length by `±1` -/

theorem emod_add_ne {n : ℕ} (c : ℤ) {a : ℤ} (h0 : 0 < a) (h1 : a < n) :
    ¬ (c + a) % (n : ℤ) = c % (n : ℤ) := by
  intro h
  have h2 : (n : ℤ) ∣ c - (c + a) := Int.ModEq.dvd h
  rw [show c - (c + a) = -a by ring, Int.dvd_neg] at h2
  have := Int.le_of_dvd h0 h2
  omega

theorem affSimple_apply_self {n : ℕ} (hn : 2 ≤ n) (k : ℤ) : affSimple n k k = k + 1 := by
  rw [affSimple_apply hn]; unfold affSimpleFun; rw [ite_eq_left rfl]

theorem affSimple_apply_succ {n : ℕ} (hn : 2 ≤ n) (k : ℤ) : affSimple n k (k + 1) = k := by
  rw [affSimple_apply hn]; unfold affSimpleFun
  rw [ite_eq_right (emod_add_ne k one_pos (by omega)), ite_eq_left rfl]; ring

theorem affSimple_apply_other {n : ℕ} (hn : 2 ≤ n) (k : ℤ) {a : ℤ} (h2 : 2 ≤ a) (ha : a < n) :
    affSimple n k (k + a) = k + a := by
  rw [affSimple_apply hn]; unfold affSimpleFun
  rw [ite_eq_right (emod_add_ne k (by omega) ha)]
  rw [show k + a = (k + 1) + (a - 1) by ring, ite_eq_right (emod_add_ne (k + 1) (by omega) (by omega))]

/-- the exact change of length under right multiplication by `s_k` -/
theorem IsPer.affLen_mul_simple {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsPer n f) (k : ℤ) :
    affLen n (f * affSimple n k) + affT n (f (k + 1) - f k) =
      affLen n f + affT n (f k - f (k + 1)) := by
  have hfs : IsPer n (f * affSimple n k) := hf.mul (isAff_affSimple n k).per
  rw [← affLw_eq (by omega) hfs k, ← affLw_eq (by omega) hf k]
  unfold affLw
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := affD_swap01 (m + 2) m (fun a => f (k + a)) (fun a => (f * affSimple (m + 2) k) (k + a))
    (by simp only [Equiv.Perm.mul_apply]; push_cast; rw [add_zero, affSimple_apply_self hn])
    (by simp only [Equiv.Perm.mul_apply]; push_cast; rw [affSimple_apply_succ hn, add_zero])
    (fun b hb => by
      simp only [Equiv.Perm.mul_apply]
      rw [affSimple_apply_other hn k (by push_cast; omega) (by push_cast; omega)])
  simp only [Nat.cast_one, Nat.cast_zero, add_zero] at this
  exact this

theorem IsPer.affLen_mul_simple_of_lt {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsPer n f)
    {k : ℤ} (h : f k < f (k + 1)) : affLen n (f * affSimple n k) = affLen n f + 1 := by
  have e := hf.affLen_mul_simple hn k
  have hnd : ¬ (n : ℤ) ∣ f (k + 1) - f k := by
    have := hf.not_dvd_sub k (a := 1) one_pos (by omega); simpa using this
  rw [show f k - f (k + 1) = -(f (k + 1) - f k) by ring,
    affT_neg_of_pos (by omega) (by omega) hnd] at e
  omega

theorem IsPer.affLen_mul_simple_of_gt {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsPer n f)
    {k : ℤ} (h : f (k + 1) < f k) : affLen n (f * affSimple n k) + 1 = affLen n f := by
  have e := hf.affLen_mul_simple hn k
  have hnd : ¬ (n : ℤ) ∣ f k - f (k + 1) := by
    have := hf.not_dvd_sub k (a := 1) one_pos (by omega)
    intro h'; apply this; simpa using (Int.dvd_neg).2 h'
  rw [show f (k + 1) - f k = -(f k - f (k + 1)) by ring,
    affT_neg_of_pos (by omega) (by omega) hnd] at e
  omega

/-- `affLen (f s_k) = affLen f + 1` if `f k < f (k+1)` -/
theorem affLen_mul_simple_of_lt {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f)
    {k : ℤ} (h : f k < f (k + 1)) : affLen n (f * affSimple n k) = affLen n f + 1 :=
  hf.per.affLen_mul_simple_of_lt hn h

/-- `affLen (f s_k) + 1 = affLen f` if `f k > f (k+1)` -/
theorem affLen_mul_simple_of_gt {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f)
    {k : ℤ} (h : f (k + 1) < f k) : affLen n (f * affSimple n k) + 1 = affLen n f :=
  hf.per.affLen_mul_simple_of_gt hn h

/-- `affLen (f s_k) < affLen f ↔ f (k+1) < f k` -/
theorem affLen_mul_simple_lt_iff {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) (k : ℤ) :
    affLen n (f * affSimple n k) < affLen n f ↔ f (k + 1) < f k := by
  rcases lt_trichotomy (f k) (f (k + 1)) with h | h | h
  · have := affLen_mul_simple_of_lt hn hf h; constructor <;> intro <;> omega
  · exact absurd (f.injective h) (by omega)
  · have := affLen_mul_simple_of_gt hn hf h; constructor <;> intro <;> omega

theorem affLen_mul_simple_le {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) (k : ℤ) :
    affLen n (f * affSimple n k) ≤ affLen n f + 1 := by
  rcases lt_trichotomy (f k) (f (k + 1)) with h | h | h
  · rw [affLen_mul_simple_of_lt hn hf h]
  · exact absurd (f.injective h) (by omega)
  · have := affLen_mul_simple_of_gt hn hf h; omega

/-! ## Length zero, descents -/

theorem affLen_one (n : ℕ) : affLen n 1 = 0 := by
  unfold affLen
  apply Finset.sum_eq_zero; intro i hi
  apply Finset.sum_eq_zero; intro j hj
  rw [mem_range] at hi hj
  split_ifs with h
  · simp only [Equiv.Perm.one_apply]
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl
  · rfl

/-- an affine permutation with no descent in the window is the identity -/
theorem IsAff.eq_one_of_asc {n : ℕ} (hn : 0 < n) {f : Equiv.Perm ℤ} (hf : IsAff n f)
    (h : ∀ i : ℕ, i < n → f i < f (i + 1)) : f = 1 := by
  have h1 : ∀ p : ℤ, f p < f (p + 1) := by
    intro p
    have e := affRes_decomp n hn p
    set r := affRes n hn p
    have hr := h r r.2
    rw [e, show p / (n : ℤ) * n + ((r : ℕ) : ℤ) = ((r : ℕ) : ℤ) + p / (n : ℤ) * n by ring,
      show ((r : ℕ) : ℤ) + p / (n : ℤ) * n + 1 = (((r : ℕ) : ℤ) + 1) + p / (n : ℤ) * n by ring,
      hf.add_mul, hf.add_mul]
    linarith
  have hmono : StrictMono (fun p => f p) := strictMono_int_of_lt_succ h1
  have h2 : ∀ p : ℤ, f (p + 1) = f p + 1 := by
    intro p
    by_contra hne
    have hlt : f p + 1 < f (p + 1) := by have := h1 p; omega
    set q := f⁻¹ (f p + 1)
    have hq : f q = f p + 1 := perm_apply_inv f _
    rcases le_or_gt q p with hqp | hqp
    · have := hmono.monotone hqp; omega
    · have := hmono.monotone (show p + 1 ≤ q by omega); omega
  have h3 : ∀ p : ℤ, f p = p + f 0 := by
    intro p
    induction p using Int.induction_on with
    | zero => simp
    | succ k ih => rw [h2, ih]; ring
    | pred k ih =>
      have := h2 (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at this
      linarith
  have h4 : f 0 = 0 := by
    have := hf.2
    have e : ∀ i ∈ range n, f (i : ℤ) - (i : ℤ) = f 0 := fun i _ => by rw [h3 i]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_range, nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact h
  ext p
  rw [h3, h4, add_zero]; rfl

/-- a non-identity affine permutation has a right descent in the window -/
theorem IsAff.exists_descent {n : ℕ} (hn : 0 < n) {f : Equiv.Perm ℤ} (hf : IsAff n f)
    (h1 : f ≠ 1) : ∃ i : ℕ, i < n ∧ f ((i : ℤ) + 1) < f i := by
  by_contra hc
  push Not at hc
  apply h1
  apply hf.eq_one_of_asc hn
  intro i hi
  have := hc i hi
  have hne : f i ≠ f ((i : ℤ) + 1) := fun h => by
    have := f.injective h; omega
  omega

theorem affLen_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    affLen n f = 0 ↔ f = 1 := by
  constructor
  · intro h
    by_contra h1
    obtain ⟨i, _, hi⟩ := hf.exists_descent (by omega) h1
    have := affLen_mul_simple_of_gt hn hf hi
    omega
  · rintro rfl; exact affLen_one n

theorem affLen_pos_iff {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    0 < affLen n f ↔ f ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, Ne, affLen_eq_zero_iff hn hf]

/-! ## Words -/

/-- the product `s_{ω 0} ⋯ s_{ω (r-1)}` -/
def affWord (n : ℕ) (ω : List (Fin n)) : Equiv.Perm ℤ :=
  (ω.map fun i => affSimple n ((i : ℕ) : ℤ)).prod

theorem affWord_nil (n : ℕ) : affWord n [] = 1 := rfl

theorem affWord_cons (n : ℕ) (i : Fin n) (ω : List (Fin n)) :
    affWord n (i :: ω) = affSimple n ((i : ℕ) : ℤ) * affWord n ω := by
  simp [affWord]

theorem affWord_append (n : ℕ) (ω ω' : List (Fin n)) :
    affWord n (ω ++ ω') = affWord n ω * affWord n ω' := by
  simp [affWord]

theorem affWord_concat (n : ℕ) (ω : List (Fin n)) (i : Fin n) :
    affWord n (ω ++ [i]) = affWord n ω * affSimple n ((i : ℕ) : ℤ) := by
  simp [affWord]

theorem isAff_affWord (n : ℕ) (ω : List (Fin n)) : IsAff n (affWord n ω) := by
  induction ω with
  | nil => exact isAff_one n
  | cons i ω ih => rw [affWord_cons]; exact (isAff_affSimple n _).mul ih

theorem affWord_reverse (n : ℕ) (ω : List (Fin n)) : affWord n ω.reverse = (affWord n ω)⁻¹ := by
  induction ω with
  | nil => simp [affWord]
  | cons i ω ih => rw [List.reverse_cons, affWord_concat, ih, affWord_cons, mul_inv_rev, affSimple_inv]

theorem affLen_affWord_le {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) :
    affLen n (affWord n ω) ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil => rw [affWord_nil, affLen_one]; simp
  | append_singleton ω i ih =>
    rw [affWord_concat, List.length_append, List.length_singleton]
    have := affLen_mul_simple_le hn (isAff_affWord n ω) ((i : ℕ) : ℤ)
    omega

/-- every affine permutation is a product of `affLen n f` simple reflections -/
theorem exists_affWord {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    ∃ ω : List (Fin n), affWord n ω = f ∧ ω.length = affLen n f := by
  induction hm : affLen n f generalizing f with
  | zero => exact ⟨[], by rw [affWord_nil, ((affLen_eq_zero_iff hn hf).1 hm)], rfl⟩
  | succ m ih =>
    have h1 : f ≠ 1 := by rw [← affLen_pos_iff hn hf]; omega
    obtain ⟨i, hi, hd⟩ := hf.exists_descent (by omega) h1
    have hg := affLen_mul_simple_of_gt hn hf hd
    obtain ⟨ω, hω, hl⟩ := ih (hf.mul (isAff_affSimple n i)) (by omega)
    refine ⟨ω ++ [⟨i, hi⟩], ?_, by simp [hl]⟩
    rw [affWord_concat, hω]
    simp only
    rw [mul_assoc, affSimple_mul_self, mul_one]

/-- `affLen n f` is the least length of a word for `f` -/
theorem affLen_isLeast {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    IsLeast {m | ∃ ω : List (Fin n), affWord n ω = f ∧ ω.length = m} (affLen n f) := by
  refine ⟨exists_affWord hn hf, ?_⟩
  rintro m ⟨ω, rfl, rfl⟩
  exact affLen_affWord_le hn ω

theorem affLen_inv {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f) :
    affLen n f⁻¹ = affLen n f := by
  have key : ∀ g : Equiv.Perm ℤ, IsAff n g → affLen n g⁻¹ ≤ affLen n g := by
    intro g hg
    obtain ⟨ω, hω, hl⟩ := exists_affWord hn hg
    rw [← hl, ← hω, ← affWord_reverse]
    exact (affLen_affWord_le hn _).trans (by simp)
  apply le_antisymm (key f hf)
  have := key f⁻¹ hf.inv
  rwa [inv_inv] at this

/-- left multiplication: `affLen (s_k f) = affLen f + 1` if `f⁻¹ k < f⁻¹ (k+1)` -/
theorem affLen_simple_mul_of_lt {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f)
    {k : ℤ} (h : f⁻¹ k < f⁻¹ (k + 1)) : affLen n (affSimple n k * f) = affLen n f + 1 := by
  rw [← affLen_inv hn ((isAff_affSimple n k).mul hf), mul_inv_rev, affSimple_inv,
    affLen_mul_simple_of_lt hn hf.inv h, affLen_inv hn hf]

theorem affLen_simple_mul_of_gt {n : ℕ} (hn : 2 ≤ n) {f : Equiv.Perm ℤ} (hf : IsAff n f)
    {k : ℤ} (h : f⁻¹ (k + 1) < f⁻¹ k) : affLen n (affSimple n k * f) + 1 = affLen n f := by
  rw [← affLen_inv hn ((isAff_affSimple n k).mul hf), mul_inv_rev, affSimple_inv,
    affLen_mul_simple_of_gt hn hf.inv h, affLen_inv hn hf]

end TiltedCore
