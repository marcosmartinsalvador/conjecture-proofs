import Mathlib

/-!
The one-dimensional core of Lemma L of `PROOF.md` (Steps 2 to 5 of its proof). This file is
the part that was machine-checked first, on 2026-12-03, as the `Statement.lean` and
`Proof.lean` of this folder at that time. Statement and proof are unchanged; the statement is
now called `CoreClaim` and its proof `core`.
-/

/-- Length (number of edges) of a cluster of level `j`: `2^j` atoms of length `M * e`
in a row, two neighbouring clusters of level `i` being joined by a gap of `2^i * e`
edges. In closed form `clusterLen M e j = 2^j * (M * e) + j * 2^(j-1) * e`. -/
def clusterLen (M e : ℕ) : ℕ → ℕ
  | 0 => M * e
  | j + 1 => 2 * clusterLen M e j + 2 ^ j * e

/-- Every atom of the cluster of level `j` that starts at position `o` makes progress
at most `P` along the path: an atom occupies `[a, a + M * e]` and
`|p (a + M * e) - p a| ≤ P`. -/
def AtomProgress (M e P : ℕ) (p : ℕ → ℤ) : ℕ → ℕ → Prop
  | 0, o => |p (o + M * e) - p o| ≤ (P : ℤ)
  | j + 1, o => AtomProgress M e P p j o ∧
      AtomProgress M e P p j (o + clusterLen M e j + 2 ^ j * e)

/-- The one-dimensional core of Lemma L (`PROOF.md`, section 4, Step 5 for the string).

Hypotheses, on the positions `0..clusterLen M e M`:
* `p` changes by at most 1 per step, and only at steps both of whose ends have `d = 0`
  (property (P1));
* `d` changes by at most 1 per step;
* the count of Step 1: on every interval `[u, v]` on which `p` has range at most `R`,
  at most `K * (R + 2 * lam)` positions have `d ≤ lam`, for every `lam ≥ 1`;
* every atom makes progress at most `P`, where `32 * K * P ≤ M * e`.

Conclusion: the progress of `p` over the whole string is at most
`2^M * P + 3 * k * 2^(M-1) * e`, that is `η N s + 3 k N s / (2 M)`. -/
def CoreClaim : Prop :=
  ∀ (M e K k P : ℕ) (p : ℕ → ℤ) (d : ℕ → ℕ),
    1 ≤ e → 1 ≤ K → 528 * K ≤ 2 ^ k → 32 * k ≤ M → 24 * k * K ≤ M →
    32 * K * P ≤ M * e →
    (∀ x, x < clusterLen M e M → |p (x + 1) - p x| ≤ 1) →
    (∀ x, x < clusterLen M e M → p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) →
    (∀ x, x < clusterLen M e M → d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1) →
    (∀ u v lam R : ℕ, u ≤ v → v ≤ clusterLen M e M → 1 ≤ lam →
      (∀ x y, u ≤ x → x ≤ v → u ≤ y → y ≤ v → p y - p x ≤ (R : ℤ)) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ K * (R + 2 * lam)) →
    AtomProgress M e P p M 0 →
    |p (clusterLen M e M) - p 0| ≤ ((2 ^ M * P + 3 * k * 2 ^ (M - 1) * e : ℕ) : ℤ)

/-!
Proof of `Claim` (the one-dimensional core of Lemma L), following NOTES.md section 15:
facts B1-B3, V1-V3, R1-R2, D1-D3, Step 3 and the level-by-level induction.
Two small deviations from that text: the range bound used for Step 3 is
`2 * (G + 2^t P + s)` (from R2 alone, R3 is not needed), and the Step 3 inequality is
checked in the form `2 K (R + 2 c_j) ≤ 2^k c_j` directly.
-/

namespace TPLG

/-! ### Variation of `p` on a stretch of steps -/

def var (p : ℕ → ℤ) (a n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (p (a + i + 1) - p (a + i)).natAbs

lemma var_succ (p : ℕ → ℤ) (a n : ℕ) :
    var p a (n + 1) = var p a n + (p (a + n + 1) - p (a + n)).natAbs := by
  simp [var, Finset.sum_range_succ]

lemma var_le (p : ℕ → ℤ) (L a n : ℕ) (H1 : ∀ x, x < L → |p (x + 1) - p x| ≤ 1)
    (h : a + n ≤ L) : var p a n ≤ n := by
  induction n with
  | zero => simp [var]
  | succ n ih =>
    rw [var_succ]
    have h1 := H1 (a + n) (by omega)
    have := ih (by omega)
    rw [abs_le] at h1
    omega

lemma var_zero (p : ℕ → ℤ) (d : ℕ → ℕ) (L a n : ℕ)
    (H2 : ∀ x, x < L → p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0)
    (h : a + n ≤ L) (hd : ∀ x, a ≤ x → x < a + n → d x ≠ 0) : var p a n = 0 := by
  induction n with
  | zero => simp [var]
  | succ n ih =>
    rw [var_succ, ih (by omega) (fun x h1 h2 => hd x h1 (by omega))]
    have : p (a + n + 1) = p (a + n) := by
      by_contra hne
      exact hd (a + n) (by omega) (by omega) (H2 (a + n) (by omega) hne).1
    simp [this]

/-- (V3) -/
lemma var_bound (p : ℕ → ℤ) (a n x y : ℕ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ a + n) :
    |p y - p x| ≤ (var p a n : ℤ) := by
  induction n generalizing y with
  | zero =>
    have : x = y := by omega
    subst this; simp
  | succ n ih =>
    rw [var_succ]; push_cast
    have h0 := abs_nonneg (p (a + n + 1) - p (a + n))
    rcases Nat.lt_or_ge y (a + n + 1) with h | h
    · have := ih y hxy (by omega)
      linarith
    · have hy' : y = a + n + 1 := by omega
      subst hy'
      rcases Nat.eq_or_lt_of_le hxy with h2 | h2
      · subst h2; simp only [sub_self, abs_zero]; positivity
      · have := ih (a + n) (by omega) le_rfl
        have := abs_sub_le (p (a + n + 1)) (p (a + n)) (p x)
        linarith

/-- (B1) for `p` -/
lemma p_lip (p : ℕ → ℤ) (L : ℕ) (H1 : ∀ x, x < L → |p (x + 1) - p x| ≤ 1)
    (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ L) : |p y - p x| ≤ ((y - x : ℕ) : ℤ) := by
  have h1 := var_bound p x (y - x) x y le_rfl hxy (by omega)
  have h2 := var_le p L x (y - x) H1 (by omega)
  have : (var p x (y - x) : ℤ) ≤ ((y - x : ℕ) : ℤ) := by exact_mod_cast h2
  linarith

/-- (B1) for `d` -/
lemma d_lip (d : ℕ → ℕ) (L : ℕ)
    (H3 : ∀ x, x < L → d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1)
    (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ L) : d y ≤ d x + (y - x) ∧ d x ≤ d y + (y - x) := by
  induction y with
  | zero =>
    have : x = 0 := by omega
    subst this; simp
  | succ y ih =>
    rcases Nat.eq_or_lt_of_le hxy with h | h
    · subst h; simp
    · have := ih (by omega) (by omega)
      have := H3 y (by omega)
      omega

/-! ### Cluster lengths -/

lemma cl_succ (M e j : ℕ) : clusterLen M e (j + 1) = 2 * clusterLen M e j + 2 ^ j * e := rfl

lemma cl_zero (M e : ℕ) : clusterLen M e 0 = M * e := rfl

lemma cl_ge (M e j : ℕ) : 2 ^ j * (M * e) ≤ clusterLen M e j := by
  induction j with
  | zero => simp [clusterLen]
  | succ j ih =>
    rw [cl_succ, pow_succ]
    have : 2 ^ j * 2 * (M * e) = 2 * (2 ^ j * (M * e)) := by ring
    omega

lemma AP_succ (M e P : ℕ) (p : ℕ → ℤ) (j o : ℕ) :
    AtomProgress M e P p (j + 1) o ↔ AtomProgress M e P p j o ∧
      AtomProgress M e P p j (o + clusterLen M e j + 2 ^ j * e) := Iff.rfl

/-! ### Gap variation of a cluster -/

def gv (M e : ℕ) (p : ℕ → ℤ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, o => gv M e p j o + gv M e p j (o + clusterLen M e j + 2 ^ j * e) +
      var p (o + clusterLen M e j) (2 ^ j * e)

lemma gv_zero (M e : ℕ) (p : ℕ → ℤ) (o : ℕ) : gv M e p 0 o = 0 := rfl

lemma gv_succ (M e : ℕ) (p : ℕ → ℤ) (j o : ℕ) :
    gv M e p (j + 1) o = gv M e p j o + gv M e p j (o + clusterLen M e j + 2 ^ j * e) +
      var p (o + clusterLen M e j) (2 ^ j * e) := rfl

/-- (V1) -/
lemma gv_V1 (M e : ℕ) (p : ℕ → ℤ) (L : ℕ) (H1 : ∀ x, x < L → |p (x + 1) - p x| ≤ 1) :
    ∀ j o, o + clusterLen M e j ≤ L → 2 * gv M e p j o ≤ j * 2 ^ j * e := by
  intro j
  induction j with
  | zero => intro o _; simp [gv]
  | succ j ih =>
    intro o ho
    rw [gv_succ]; rw [cl_succ] at ho
    have h1 := ih o (by omega)
    have h2 := ih (o + clusterLen M e j + 2 ^ j * e) (by omega)
    have h3 := var_le p L (o + clusterLen M e j) (2 ^ j * e) H1 (by omega)
    rw [pow_succ]
    push_cast
    nlinarith

/-- (V2) -/
lemma gv_V2 (M e : ℕ) (p : ℕ → ℤ) (d : ℕ → ℕ) (L : ℕ)
    (H2 : ∀ x, x < L → p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) :
    ∀ j o, o + clusterLen M e j ≤ L →
      (∀ x, o ≤ x → x ≤ o + clusterLen M e j → d x ≠ 0) → gv M e p j o = 0 := by
  intro j
  induction j with
  | zero => intro o _ _; rfl
  | succ j ih =>
    intro o ho hd
    rw [cl_succ] at ho hd
    rw [gv_succ, ih o (by omega) (fun x h1 h2 => hd x h1 (by omega)),
      ih (o + clusterLen M e j + 2 ^ j * e) (by omega) (fun x h1 h2 => hd x (by omega) (by omega)),
      var_zero p d L _ _ H2 (by omega) (fun x h1 h2 => hd x (by omega) (by omega))]

/-! ### Range (R1), (R2) -/

lemma R1 (M e P : ℕ) (p : ℕ → ℤ) :
    ∀ j o, AtomProgress M e P p j o →
      |p (o + clusterLen M e j) - p o| ≤ (gv M e p j o : ℤ) + 2 ^ j * P := by
  intro j
  induction j with
  | zero =>
    intro o hAP
    simpa [gv, cl_zero, AtomProgress] using hAP
  | succ j ih =>
    intro o hAP
    rw [AP_succ] at hAP
    set o' := o + clusterLen M e j + 2 ^ j * e with ho'
    have a := ih o hAP.1
    have b := ih o' hAP.2
    have g := var_bound p (o + clusterLen M e j) (2 ^ j * e) (o + clusterLen M e j) o'
      le_rfl (by omega) (by omega)
    have hE : o + clusterLen M e (j + 1) = o' + clusterLen M e j := by
      rw [cl_succ, ho']; ring
    rw [hE, gv_succ]
    push_cast
    have t1 := abs_sub_le (p (o' + clusterLen M e j)) (p o') (p o)
    have t2 := abs_sub_le (p o') (p (o + clusterLen M e j)) (p o)
    rw [pow_succ]
    linarith

lemma R2 (M e P : ℕ) (p : ℕ → ℤ) (L : ℕ) (H1 : ∀ x, x < L → |p (x + 1) - p x| ≤ 1) :
    ∀ j o, o + clusterLen M e j ≤ L → AtomProgress M e P p j o →
      ∀ x, o ≤ x → x ≤ o + clusterLen M e j →
        |p x - p o| ≤ (gv M e p j o : ℤ) + 2 ^ j * P + ((M * e : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero =>
    intro o ho _ x hx1 hx2
    rw [cl_zero] at ho hx2
    have h := p_lip p L H1 o x hx1 (by omega)
    have : ((x - o : ℕ) : ℤ) ≤ ((M * e : ℕ) : ℤ) := by exact_mod_cast (by omega : x - o ≤ M * e)
    rw [gv_zero]
    have : (0 : ℤ) ≤ 2 ^ 0 * (P : ℤ) := by positivity
    push_cast at *
    linarith
  | succ j ih =>
    intro o ho hAP x hx1 hx2
    rw [AP_succ] at hAP
    rw [cl_succ] at ho hx2
    set o' := o + clusterLen M e j + 2 ^ j * e with ho'
    have r1 := R1 M e P p j o hAP.1
    have g0 : (0 : ℤ) ≤ (gv M e p j o' : ℤ) := by positivity
    have v0 : (0 : ℤ) ≤ (var p (o + clusterLen M e j) (2 ^ j * e) : ℤ) := by positivity
    have P0 : (0 : ℤ) ≤ 2 ^ j * (P : ℤ) := by positivity
    rw [gv_succ, pow_succ]
    push_cast
    rcases Nat.lt_or_ge (o + clusterLen M e j) x with h1 | h1
    · rcases Nat.lt_or_ge o' x with h2 | h2
      · -- right half
        have a := ih o' (by omega) hAP.2 x (by omega) (by omega)
        have g := var_bound p (o + clusterLen M e j) (2 ^ j * e) (o + clusterLen M e j) o'
          le_rfl (by omega) (by omega)
        have t1 := abs_sub_le (p x) (p o') (p o)
        have t2 := abs_sub_le (p o') (p (o + clusterLen M e j)) (p o)
        push_cast at a
        linarith
      · -- gap
        have g := var_bound p (o + clusterLen M e j) (2 ^ j * e) (o + clusterLen M e j) x
          le_rfl (by omega) (by omega)
        have t1 := abs_sub_le (p x) (p (o + clusterLen M e j)) (p o)
        have : (0 : ℤ) ≤ ((M * e : ℕ) : ℤ) := by positivity
        push_cast at this
        linarith
    · -- left half
      have a := ih o (by omega) hAP.1 x hx1 h1
      push_cast at a
      linarith

/-! ### Sub-clusters at depth `q` -/

def sq (M e : ℕ) (p : ℕ → ℤ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, o => gv M e p j o
  | q + 1, o => sq M e p j q o + sq M e p j q (o + clusterLen M e (j + q) + 2 ^ (j + q) * e)

def IsOpen (M e : ℕ) (d : ℕ → ℕ) (j o : ℕ) : Prop :=
  ∃ x, o ≤ x ∧ x ≤ o + clusterLen M e j ∧ d x = 0

open Classical in
noncomputable def oq (M e : ℕ) (d : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, o => if IsOpen M e d j o then 1 else 0
  | q + 1, o => oq M e d j q o + oq M e d j q (o + clusterLen M e (j + q) + 2 ^ (j + q) * e)

lemma sq_succ (M e : ℕ) (p : ℕ → ℤ) (j q o : ℕ) :
    sq M e p j (q + 1) o =
      sq M e p j q o + sq M e p j q (o + clusterLen M e (j + q) + 2 ^ (j + q) * e) := rfl

lemma oq_succ (M e : ℕ) (d : ℕ → ℕ) (j q o : ℕ) :
    oq M e d j (q + 1) o =
      oq M e d j q o + oq M e d j q (o + clusterLen M e (j + q) + 2 ^ (j + q) * e) := rfl

/-- (D1) -/
lemma D1 (M e : ℕ) (p : ℕ → ℤ) (L : ℕ) (H1 : ∀ x, x < L → |p (x + 1) - p x| ≤ 1) (j : ℕ) :
    ∀ q o, o + clusterLen M e (j + q) ≤ L →
      2 * gv M e p (j + q) o ≤ 2 * sq M e p j q o + q * 2 ^ (j + q) * e := by
  intro q
  induction q with
  | zero => intro o _; simp [sq]
  | succ q ih =>
    intro o ho
    have e1 : j + (q + 1) = (j + q) + 1 := by omega
    rw [e1] at ho ⊢
    rw [cl_succ] at ho
    rw [gv_succ, sq_succ]
    have h1 := ih o (by omega)
    have h2 := ih (o + clusterLen M e (j + q) + 2 ^ (j + q) * e) (by omega)
    have h3 := var_le p L (o + clusterLen M e (j + q)) (2 ^ (j + q) * e) H1 (by omega)
    rw [pow_succ]
    push_cast
    nlinarith

lemma O_le (M e : ℕ) (d : ℕ → ℕ) (j : ℕ) : ∀ q o, oq M e d j q o ≤ 2 ^ q := by
  intro q
  induction q with
  | zero =>
    intro o
    simp only [oq]
    split_ifs <;> simp
  | succ q ih =>
    intro o
    rw [oq_succ, pow_succ]
    have := ih o
    have := ih (o + clusterLen M e (j + q) + 2 ^ (j + q) * e)
    omega

/-- (D2) -/
lemma D2 (M e P : ℕ) (p : ℕ → ℤ) (d : ℕ → ℕ) (L : ℕ)
    (H2 : ∀ x, x < L → p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0) (j B : ℕ)
    (hB : ∀ o, o + clusterLen M e j ≤ L → AtomProgress M e P p j o → gv M e p j o ≤ B) :
    ∀ q o, o + clusterLen M e (j + q) ≤ L → AtomProgress M e P p (j + q) o →
      sq M e p j q o ≤ oq M e d j q o * B := by
  intro q
  induction q with
  | zero =>
    intro o ho hAP
    simp only [sq, oq, Nat.add_zero] at *
    by_cases h : IsOpen M e d j o
    · rw [if_pos h, one_mul]; exact hB o ho hAP
    · rw [if_neg h, zero_mul]
      have : gv M e p j o = 0 := by
        apply gv_V2 M e p d L H2 j o ho
        intro x h1 h2 h3
        exact h ⟨x, h1, h2, h3⟩
      omega
  | succ q ih =>
    intro o ho hAP
    have e1 : j + (q + 1) = (j + q) + 1 := by omega
    rw [e1] at ho hAP
    rw [cl_succ] at ho
    rw [AP_succ] at hAP
    rw [sq_succ, oq_succ, add_mul]
    have h1 := ih o (by omega) hAP.1
    have h2 := ih (o + clusterLen M e (j + q) + 2 ^ (j + q) * e) (by omega) hAP.2
    omega

lemma card_split (f : ℕ → Prop) [DecidablePred f] (a b c d' : ℕ) (hab : a ≤ b) (h1 : b < c) (hbd : b ≤ d') :
    ((Finset.Icc a b).filter f).card + ((Finset.Icc c d').filter f).card ≤
      ((Finset.Icc a d').filter f).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨⟨h2, h3⟩, hf⟩ | ⟨⟨h2, h3⟩, hf⟩
    · exact ⟨⟨h2, le_trans h3 hbd⟩, hf⟩
    · exact ⟨⟨by omega, h3⟩, hf⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hx'
    omega


/-- (D3) -/
lemma D3 (M e : ℕ) (d : ℕ → ℕ) (L : ℕ) (he : 1 ≤ e)
    (H3 : ∀ x, x < L → d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1) (j : ℕ) :
    ∀ q o, o + clusterLen M e (j + q) ≤ L →
      oq M e d j q o * (clusterLen M e j + 1) ≤
        ((Finset.Icc o (o + clusterLen M e (j + q))).filter
          (fun x => d x ≤ clusterLen M e j)).card := by
  intro q
  induction q with
  | zero =>
    intro o ho
    simp only [oq, Nat.add_zero] at *
    by_cases h : IsOpen M e d j o
    · rw [if_pos h, one_mul]
      obtain ⟨y, hy1, hy2, hy3⟩ := h
      have hsub : Finset.Icc o (o + clusterLen M e j) ⊆
          (Finset.Icc o (o + clusterLen M e j)).filter (fun x => d x ≤ clusterLen M e j) := by
        intro x hx
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨hx, ?_⟩
        rcases le_total x y with hxy | hxy
        · have := (d_lip d L H3 x y hxy (by omega)).2; omega
        · have := (d_lip d L H3 y x hxy (by omega)).1; omega
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    · rw [if_neg h, zero_mul]; exact Nat.zero_le _
  | succ q ih =>
    intro o ho
    have e1 : j + (q + 1) = (j + q) + 1 := by omega
    rw [e1] at ho ⊢
    rw [cl_succ] at ho
    have hE : o + clusterLen M e (j + q + 1) =
        (o + clusterLen M e (j + q) + 2 ^ (j + q) * e) + clusterLen M e (j + q) := by
      rw [cl_succ]; ring
    rw [oq_succ, add_mul, hE]
    have h1 := ih o (by omega)
    have h2 := ih (o + clusterLen M e (j + q) + 2 ^ (j + q) * e) (by omega)
    have hpos : 1 * 1 ≤ 2 ^ (j + q) * e := Nat.mul_le_mul Nat.one_le_two_pow he
    have := card_split (fun x => d x ≤ clusterLen M e j) o (o + clusterLen M e (j + q))
      (o + clusterLen M e (j + q) + 2 ^ (j + q) * e)
      (o + clusterLen M e (j + q) + 2 ^ (j + q) * e + clusterLen M e (j + q))
      (by omega) (by omega) (by omega)
    omega

/-- The induction of the blueprint: `G(t,o) ≤ k 2^t e` for every cluster in `[0, L]`. -/
theorem main_ind (M e K k P : ℕ) (p : ℕ → ℤ) (d : ℕ → ℕ) (L : ℕ)
    (he : 1 ≤ e) (hK : 1 ≤ K) (hk : 528 * K ≤ 2 ^ k) (hkK : 24 * k * K ≤ M)
    (hP : 32 * K * P ≤ M * e)
    (H1 : ∀ x, x < L → |p (x + 1) - p x| ≤ 1)
    (H2 : ∀ x, x < L → p (x + 1) ≠ p x → d x = 0 ∧ d (x + 1) = 0)
    (H3 : ∀ x, x < L → d (x + 1) ≤ d x + 1 ∧ d x ≤ d (x + 1) + 1)
    (H4 : ∀ u v lam R : ℕ, u ≤ v → v ≤ L → 1 ≤ lam →
      (∀ x y, u ≤ x → x ≤ v → u ≤ y → y ≤ v → p y - p x ≤ (R : ℤ)) →
      ((Finset.Icc u v).filter (fun x => d x ≤ lam)).card ≤ K * (R + 2 * lam)) :
    ∀ t o, o + clusterLen M e t ≤ L → AtomProgress M e P p t o →
      gv M e p t o ≤ k * 2 ^ t * e := by
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · exact h
  have hM : 1 ≤ M := by nlinarith
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro o ho hAP
  by_cases htk : t < k
  · have h1 := gv_V1 M e p L H1 t o ho
    have h2 : t * 2 ^ t * e ≤ k * 2 ^ t * e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htk.le)
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, t = j + k := ⟨t - k, by omega⟩
    have hB : ∀ o', o' + clusterLen M e j ≤ L → AtomProgress M e P p j o' →
        gv M e p j o' ≤ k * 2 ^ j * e :=
      fun o' h1 h2 => ih j (by omega) o' h1 h2
    have hS := D2 M e P p d L H2 j (k * 2 ^ j * e) hB k o ho hAP
    have hO := O_le M e d j k o
    have hD1 := D1 M e p L H1 j k o ho
    have hD3 := D3 M e d L he H3 j k o ho
    have hR2 := R2 M e P p L H1 (j + k) o ho hAP
    have hcl := cl_ge M e j
    have hU : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_add] at hD1 hR2 ⊢
    set G := gv M e p (j + k) o with hG
    set O := oq M e d j k o with hOdef
    set S := sq M e p j k o with hSdef
    set c := clusterLen M e j with hc
    set U := 2 ^ j with hUdef
    set T := 2 ^ k with hTdef
    have hrange : ∀ x y, o ≤ x → x ≤ o + clusterLen M e (j + k) → o ≤ y →
        y ≤ o + clusterLen M e (j + k) →
        p y - p x ≤ ((2 * (G + U * T * P + M * e) : ℕ) : ℤ) := by
      intro x y hx1 hx2 hy1 hy2
      have a := hR2 x hx1 hx2
      have b := hR2 y hy1 hy2
      rw [abs_le] at a b
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      rw [hUdef, hTdef]
      push_cast at a1 a2 b1 b2 ⊢
      linarith
    have hUMe : 1 * (1 * 1) ≤ U * (M * e) := Nat.mul_le_mul hU (Nat.mul_le_mul hM he)
    have hc1 : 1 ≤ c := by omega
    have hcard := H4 o (o + clusterLen M e (j + k)) c (2 * (G + U * T * P + M * e))
      (by omega) ho hc1 hrange
    have f0 : O * (k * U * e) ≤ T * (k * U * e) := Nat.mul_le_mul_right _ hO
    have hG3 : 2 * G ≤ 3 * k * (U * T) * e := by nlinarith
    have fa : 2 * K * (2 * G) ≤ 2 * K * (3 * k * (U * T) * e) := Nat.mul_le_mul_left _ hG3
    have fb : 24 * k * K * (U * T * e) ≤ M * (U * T * e) := Nat.mul_le_mul_right _ hkK
    have fc : U * (M * e) * T ≤ c * T := Nat.mul_le_mul_right _ hcl
    have fd : 32 * K * P * (U * T) ≤ M * e * (U * T) := Nat.mul_le_mul_right _ hP
    have fe : 528 * K * (M * e) ≤ T * (M * e) := Nat.mul_le_mul_right _ hk
    have ff : T * (M * e) ≤ T * (U * (M * e)) :=
      Nat.mul_le_mul_left _ (le_mul_of_one_le_left (Nat.zero_le _) hU)
    have fg : 528 * K * c ≤ T * c := Nat.mul_le_mul_right _ hk
    have h2O : 2 * O * (c + 1) ≤ T * (c + 1) := by nlinarith
    have h2O' : 2 * O ≤ T := Nat.le_of_mul_le_mul_right h2O (by omega)
    have f1 : 2 * O * (k * U * e) ≤ T * (k * U * e) := Nat.mul_le_mul_right _ h2O'
    nlinarith

end TPLG

open TPLG in
theorem core : CoreClaim := by
  intro M e K k P p d he hK hk hkM hkK hP H1 H2 H3 H4 hAP
  have hG := main_ind M e K k P p d (clusterLen M e M) he hK hk hkK hP H1 H2 H3 H4 M 0
    (by omega) hAP
  have hR := R1 M e P p M 0 hAP
  rw [zero_add] at hR
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · omega
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at hG hR ⊢
  have hG' : (gv (m + 1) e p (m + 1) 0 : ℤ) ≤ ((k * (2 ^ m * 2) * e : ℕ) : ℤ) := by
    exact_mod_cast hG
  have h0 : (0 : ℤ) ≤ (k : ℤ) * 2 ^ m * e := by positivity
  push_cast at hG' ⊢
  linarith
