import conjectures.tripartite_c7.Defs

/-!
Compact encoding of the tables of PROOF.md, section 5, and fast checking functions whose
`true` results imply the facts that `Data.lean` exports.

An entry is the numeral `c = m * 12^7 + ∑ i = 0,…,6, 12^i * wᵢ`, encoding
the word `w` with multiplicity `m`. A colouring `σ` is one numeral `mask` whose bit
`12 g + h` is `σ g h`.
-/

namespace TripartiteC7

/-! ### Decoding -/

/-- The `i`-th base-12 digit of the word part of an entry. -/
def dg (c i : ℕ) : ℕ := c % 35831808 / 12 ^ i % 12

/-- The word encoded by a numeral below `12^7`. -/
def wordOf (c : ℕ) : Word := fun i => ⟨c / 12 ^ i.val % 12, Nat.mod_lt _ (by decide)⟩

/-- The table encoded by a list of entries. -/
def decodeTable (T : List ℕ) : Table := T.map fun c => (wordOf (c % 35831808), c / 35831808)

/-- The colouring encoded by a mask. -/
def sigOf (mask : ℕ) (g h : Grp) : Bool := mask / 2 ^ (12 * g.val + h.val) % 2 == 1

theorem wordOf_val (c : ℕ) (i : Fin 7) : (wordOf (c % 35831808) i).val = dg c i.val := rfl

/-! ### Validity -/

/-- The colour test at one position: the two neighbours `a`, `b` of `x` get different colours. -/
def colOK (mask x a b : ℕ) : Bool :=
  (mask / 2 ^ (12 * x + a) % 2 == 1) != (mask / 2 ^ (12 * x + b) % 2 == 1)

/-- Fast validity test of one entry. -/
def fastValid (mask c : ℕ) : Bool :=
  (dg c 0 != dg c 1) &&
  (dg c 0 != dg c 2) &&
  (dg c 0 != dg c 3) &&
  (dg c 0 != dg c 4) &&
  (dg c 0 != dg c 5) &&
  (dg c 0 != dg c 6) &&
  (dg c 1 != dg c 2) &&
  (dg c 1 != dg c 3) &&
  (dg c 1 != dg c 4) &&
  (dg c 1 != dg c 5) &&
  (dg c 1 != dg c 6) &&
  (dg c 2 != dg c 3) &&
  (dg c 2 != dg c 4) &&
  (dg c 2 != dg c 5) &&
  (dg c 2 != dg c 6) &&
  (dg c 3 != dg c 4) &&
  (dg c 3 != dg c 5) &&
  (dg c 3 != dg c 6) &&
  (dg c 4 != dg c 5) &&
  (dg c 4 != dg c 6) &&
  (dg c 5 != dg c 6) &&
  (dg c 0 / 4 != dg c 1 / 4) &&
  (dg c 1 / 4 != dg c 2 / 4) &&
  (dg c 2 / 4 != dg c 3 / 4) &&
  (dg c 3 / 4 != dg c 4 / 4) &&
  (dg c 4 / 4 != dg c 5 / 4) &&
  (dg c 5 / 4 != dg c 6 / 4) &&
  (dg c 6 / 4 != dg c 0 / 4) &&
  colOK mask (dg c 0) (dg c 6) (dg c 1) &&
  colOK mask (dg c 1) (dg c 0) (dg c 2) &&
  colOK mask (dg c 2) (dg c 1) (dg c 3) &&
  colOK mask (dg c 3) (dg c 2) (dg c 4) &&
  colOK mask (dg c 4) (dg c 3) (dg c 5) &&
  colOK mask (dg c 5) (dg c 4) (dg c 6) &&
  colOK mask (dg c 6) (dg c 5) (dg c 0)

theorem fastValid_spec {mask c : ℕ} (h : fastValid mask c = true) :
    Valid (sigOf mask) (wordOf (c % 35831808)) := by
  simp only [fastValid, colOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h06⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h23⟩, h24⟩, h25⟩, h26⟩, h34⟩, h35⟩, h36⟩, h45⟩, h46⟩, h56⟩, p0⟩, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Fin.ext_iff, wordOf_val, wordOf_val] at hij
    fin_cases i <;> fin_cases j
    exacts [rfl,
      (h01 hij).elim,
      (h02 hij).elim,
      (h03 hij).elim,
      (h04 hij).elim,
      (h05 hij).elim,
      (h06 hij).elim,
      (h01 hij.symm).elim,
      rfl,
      (h12 hij).elim,
      (h13 hij).elim,
      (h14 hij).elim,
      (h15 hij).elim,
      (h16 hij).elim,
      (h02 hij.symm).elim,
      (h12 hij.symm).elim,
      rfl,
      (h23 hij).elim,
      (h24 hij).elim,
      (h25 hij).elim,
      (h26 hij).elim,
      (h03 hij.symm).elim,
      (h13 hij.symm).elim,
      (h23 hij.symm).elim,
      rfl,
      (h34 hij).elim,
      (h35 hij).elim,
      (h36 hij).elim,
      (h04 hij.symm).elim,
      (h14 hij.symm).elim,
      (h24 hij.symm).elim,
      (h34 hij.symm).elim,
      rfl,
      (h45 hij).elim,
      (h46 hij).elim,
      (h05 hij.symm).elim,
      (h15 hij.symm).elim,
      (h25 hij.symm).elim,
      (h35 hij.symm).elim,
      (h45 hij.symm).elim,
      rfl,
      (h56 hij).elim,
      (h06 hij.symm).elim,
      (h16 hij.symm).elim,
      (h26 hij.symm).elim,
      (h36 hij.symm).elim,
      (h46 hij.symm).elim,
      (h56 hij.symm).elim,
      rfl]
  · intro i
    simp only [gpart, ne_eq, Fin.ext_iff, wordOf_val]
    fin_cases i
    exacts [p0, p1, p2, p3, p4, p5, p6]
  · intro i
    simp only [sigOf, wordOf_val]
    fin_cases i
    exacts [c0, c1, c2, c3, c4, c5, c6]

/-! ### Edge counts through one big number -/

/-- The base of the big number: larger than every count that occurs. -/
def BB : ℕ := 2 ^ 16

/-- An index for the unordered pair `{a, b}` of groups. -/
def pairIdx (a b : ℕ) : ℕ := 12 * min a b + max a b

theorem pairIdx_lt {a b : ℕ} (ha : a < 12) (hb : b < 12) : pairIdx a b < 144 := by
  unfold pairIdx; omega

theorem pairIdx_eq_iff {a b g h : ℕ} (ha : a < 12) (hb : b < 12) (hg : g < 12) (hh : h < 12) :
    pairIdx a b = pairIdx g h ↔ (a = g ∧ b = h) ∨ (a = h ∧ b = g) := by
  unfold pairIdx; omega

theorem pairIdx_comm (a b : ℕ) : pairIdx a b = pairIdx b a := by
  unfold pairIdx; omega

/-- The pair index of the `i`-th side of an entry. -/
def side (c : ℕ) (i : Fin 7) : ℕ := pairIdx (dg c i.val) (dg c (i + 1).val)

theorem dg_lt (c i : ℕ) : dg c i < 12 := Nat.mod_lt _ (by decide)

theorem side_lt (c : ℕ) (i : Fin 7) : side c i < 144 := pairIdx_lt (dg_lt _ _) (dg_lt _ _)

/-- Fast twin of `∑ i, BB ^ side c i`. -/
def sideCode (c : ℕ) : ℕ :=
  BB ^ pairIdx (dg c 0) (dg c 1) + BB ^ pairIdx (dg c 1) (dg c 2) +
    BB ^ pairIdx (dg c 2) (dg c 3) + BB ^ pairIdx (dg c 3) (dg c 4) +
    BB ^ pairIdx (dg c 4) (dg c 5) + BB ^ pairIdx (dg c 5) (dg c 6) +
    BB ^ pairIdx (dg c 6) (dg c 0)

theorem sideCode_eq (c : ℕ) : sideCode c = ∑ i : Fin 7, BB ^ side c i := by
  simp [Fin.sum_univ_succ, sideCode, side, add_assoc]

/-- How many sides of entry `c` have pair index `q`. -/
def sideCnt (c q : ℕ) : ℕ := (Finset.univ.filter fun i : Fin 7 => side c i = q).card

theorem sideCode_poly (c : ℕ) :
    sideCode c = ∑ q ∈ Finset.range 144, sideCnt c q * BB ^ q := by
  rw [sideCode_eq]
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.range 144)
    (g := side c) (fun i _ => Finset.mem_range.2 (side_lt c i)) (fun q => BB ^ q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_const, smul_eq_mul, sideCnt]

/-- The big number of a table: digit `pairIdx g h` in base `BB` is the number of sides
joining `g` and `h`. -/
def tableCode : List ℕ → ℕ
  | [] => 0
  | c :: T => c / 35831808 * sideCode c + tableCode T

/-- The coefficients of `tableCode`. -/
def coeff : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: T, q => c / 35831808 * sideCnt c q + coeff T q

/-- The total multiplicity of a table. -/
def totMult : List ℕ → ℕ
  | [] => 0
  | c :: T => c / 35831808 + totMult T

theorem tableCode_poly (T : List ℕ) :
    tableCode T = ∑ q ∈ Finset.range 144, coeff T q * BB ^ q := by
  induction T with
  | nil => simp [tableCode, coeff]
  | cons c T ih =>
    simp only [tableCode, coeff, ih, sideCode_poly, Finset.mul_sum, add_mul,
      Finset.sum_add_distrib, mul_assoc]

theorem sideCnt_le (c q : ℕ) : sideCnt c q ≤ 7 := by
  unfold sideCnt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem coeff_le (T : List ℕ) (q : ℕ) : coeff T q ≤ 7 * totMult T := by
  induction T with
  | nil => simp [coeff, totMult]
  | cons c T ih =>
    simp only [coeff, totMult]
    have := Nat.mul_le_mul_left (c / 35831808) (sideCnt_le c q)
    nlinarith

theorem sum_lt_pow (a : ℕ → ℕ) (B N : ℕ) (ha : ∀ q < N, a q < B) :
    ∑ q ∈ Finset.range N, a q * B ^ q < B ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun q hq => ha q (by omega)
    have h2 : a N + 1 ≤ B := ha N (by omega)
    calc _ < B ^ N + a N * B ^ N := by omega
      _ = (a N + 1) * B ^ N := by ring
      _ ≤ B * B ^ N := Nat.mul_le_mul_right _ h2
      _ = B ^ N * B := by ring

theorem digit_sum (a : ℕ → ℕ) (B N j : ℕ) (hB : 0 < B) (hj : j < N) (ha : ∀ q < N, a q < B) :
    (∑ q ∈ Finset.range N, a q * B ^ q) / B ^ j % B = a j := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · have hpow : a N * B ^ N = B ^ j * (B * (a N * B ^ (N - j - 1))) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ, mul_comm (B ^ (j + 1)), mul_assoc,
          ← pow_add]
        congr 2; omega
      rw [hpow, Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.add_mul_mod_self_left]
      exact ih hj fun q hq => ha q (by omega)
    · subst hj
      have hlt := sum_lt_pow a B j fun q hq => ha q (by omega)
      rw [Nat.add_mul_div_right _ _ (pow_pos hB _), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (ha j (by omega))]

theorem tableCode_digit {T : List ℕ} (hT : 7 * totMult T < BB) {q : ℕ} (hq : q < 144) :
    tableCode T / BB ^ q % BB = coeff T q := by
  rw [tableCode_poly]
  exact digit_sum _ _ _ _ (by decide) hq fun q _ => (coeff_le T q).trans_lt hT

theorem sideCnt_eq_cnt (c : ℕ) (g h : Grp) :
    sideCnt c (pairIdx g.val h.val) = cnt (wordOf (c % 35831808)) g h := by
  unfold sideCnt cnt
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [side, pairIdx_eq_iff (dg_lt _ _) (dg_lt _ _) g.isLt h.isLt, Fin.ext_iff, Fin.ext_iff,
    Fin.ext_iff, Fin.ext_iff, wordOf_val, wordOf_val]

theorem coeff_eq_count (T : List ℕ) (g h : Grp) :
    coeff T (pairIdx g.val h.val) = count (decodeTable T) g h := by
  induction T with
  | nil => simp [coeff, count, decodeTable]
  | cons c T ih =>
    simp only [coeff, ih, sideCnt_eq_cnt]
    simp [count, decodeTable]

theorem tableCode_count {T : List ℕ} (hT : 7 * totMult T < BB) (g h : Grp) :
    tableCode T / BB ^ pairIdx g.val h.val % BB = count (decodeTable T) g h := by
  rw [tableCode_digit hT (pairIdx_lt g.isLt h.isLt), coeff_eq_count]

/-! ### Fast twins of the targets -/

/-- Entry `k` of a triple. -/
def sel3 {α : Type} (a b c : α) (k : ℕ) : α := if k = 0 then a else if k = 1 then b else c

theorem vec3_apply {α : Type} (a b c : α) (I : Fin 3) : ![a, b, c] I = sel3 a b c I.val := by
  fin_cases I <;> rfl

/-- `hv` on a natural-number index. -/
def hvF (e : ℤ) (i : ℕ) : ℤ :=
  if e = -1 then (if i = 0 then -1 else 0)
  else if e = 1 then (if i = 0 then 1 else 0)
  else if e = 2 then (if i ≤ 1 then 1 else 0)
  else 0

theorem hv_eq (e : ℤ) (i : Fin 4) : hv e i = hvF e i.val := rfl

/-- Fast twin of `num`. -/
def numFast (e0 e1 e2 lam d0 d1 d2 q0 q1 q2 : ℤ) (g h : ℕ) : ℤ :=
  32 * (sel3 d0 d1 d2 (g / 4) * hvF (sel3 e0 e1 e2 (h / 4)) (h % 4)
        + sel3 d0 d1 d2 (h / 4) * hvF (sel3 e0 e1 e2 (g / 4)) (g % 4)
        + lam * hvF (sel3 e0 e1 e2 (g / 4)) (g % 4) * hvF (sel3 e0 e1 e2 (h / 4)) (h % 4))
    + (q0 + q1 + q2 + 4 * sel3 q0 q1 q2 ((6 - g / 4 - h / 4) % 3))
    - 2 * (4 * sel3 d0 d1 d2 (g / 4) * sel3 e0 e1 e2 (h / 4)
        + 4 * sel3 d0 d1 d2 (h / 4) * sel3 e0 e1 e2 (g / 4)
        + lam * sel3 e0 e1 e2 (g / 4) * sel3 e0 e1 e2 (h / 4))

theorem num_eq (e0 e1 e2 lam d0 d1 d2 q0 q1 q2 : ℤ) (g h : Grp) :
    num ![e0, e1, e2] lam ![d0, d1, d2] ![q0, q1, q2] g h
      = numFast e0 e1 e2 lam d0 d1 d2 q0 q1 q2 g.val h.val := by
  simp only [num, vec3_apply, hv_eq]
  rfl

/-- Fast twin of `wtZ`. -/
def wtF (r s t g : ℕ) : ℤ :=
  ((aN (sel3 r s t (g / 4)) : ℕ) : ℤ) + hvF (eZ (sel3 r s t (g / 4))) (g % 4)

theorem wtZ_eq (r s t : ℕ) (g : Grp) : wtZ r s t g = wtF r s t g.val := by
  simp only [wtZ, vec3_apply, hv_eq]
  rfl

/-- Fast twins of `uR`, `vR`, `wR`. -/
def uRF (a b c : ℤ) := pR ![a, b, c]
def vRF (a b c : ℤ) := vR ![a, b, c]
def wRF (a b c : ℤ) := wR ![a, b, c]

theorem qR_eq (e0 e1 e2 : ℤ) (i j k : ℕ) :
    qR ![e0, e1, e2] i j k = ![uRF e0 e1 e2 i j k, vRF e0 e1 e2 i j k, wRF e0 e1 e2 i j k] :=
  rfl

/-! ### The checks -/

/-- `f g h` for all groups `g`, `h` in different parts. -/
def checkPairs (f : ℕ → ℕ → Bool) : Bool :=
  (List.range 12).all fun g => (List.range 12).all fun h => g / 4 == h / 4 || f g h

theorem checkPairs_spec {f : ℕ → ℕ → Bool} (hf : checkPairs f = true) (g h : Grp)
    (hgh : gpart g ≠ gpart h) : f g.val h.val = true := by
  simp only [checkPairs, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf g.val g.isLt h.val h.isLt with h1 | h1
  · exact absurd (Fin.ext h1) hgh
  · exact h1

/-- The count test of a named table against `num`. -/
def countsOK (K : ℕ) (e0 e1 e2 lam d0 d1 d2 q0 q1 q2 : ℤ) : Bool :=
  checkPairs fun g h =>
    32 * ((K / BB ^ pairIdx g h % BB : ℕ) : ℤ) == numFast e0 e1 e2 lam d0 d1 d2 q0 q1 q2 g h

/-- The test of a named table. -/
def checkNamed (mask : ℕ) (e0 e1 e2 lam d0 d1 d2 q0 q1 q2 : ℤ) (T : List ℕ) : Bool :=
  T.all (fastValid mask) && decide (7 * totMult T < BB) &&
    countsOK (tableCode T) e0 e1 e2 lam d0 d1 d2 q0 q1 q2

theorem valid_of_all {mask : ℕ} {T : List ℕ} (h : T.all (fastValid mask) = true) :
    ∀ x ∈ decodeTable T, Valid (sigOf mask) x.1 := by
  intro x hx
  simp only [decodeTable, List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact fastValid_spec (List.all_eq_true.1 h c hc)

theorem checkNamed_spec {mask : ℕ} {e0 e1 e2 lam d0 d1 d2 q0 q1 q2 : ℤ} {T : List ℕ}
    (h : checkNamed mask e0 e1 e2 lam d0 d1 d2 q0 q1 q2 T = true) :
    TableFact (sigOf mask) ![e0, e1, e2] (decodeTable T) lam ![d0, d1, d2] ![q0, q1, q2] := by
  simp only [checkNamed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hb⟩, hc⟩ := h
  refine ⟨valid_of_all hv, fun g h hgh => ?_⟩
  have := checkPairs_spec hc g h hgh
  rw [beq_iff_eq, tableCode_count hb] at this
  rw [num_eq, ← this]

/-- The test of a direct table for the triple `(r, s, t)`. -/
def checkDirect (mask r s t : ℕ) (T : List ℕ) : Bool :=
  T.all (fastValid mask) && decide (7 * totMult T < BB) &&
    (fun K => checkPairs fun g h =>
      ((K / BB ^ pairIdx g h % BB : ℕ) : ℤ) == wtF r s t g * wtF r s t h) (tableCode T)

theorem checkDirect_spec {mask r s t : ℕ} {T : List ℕ} (h : checkDirect mask r s t T = true) :
    (∀ x ∈ decodeTable T, Valid (sigOf mask) x.1) ∧
      ∀ g h, gpart g ≠ gpart h →
        (count (decodeTable T) g h : ℤ) = wtZ r s t g * wtZ r s t h := by
  simp only [checkDirect, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hb⟩, hc⟩ := h
  refine ⟨valid_of_all hv, fun g h hgh => ?_⟩
  have := checkPairs_spec hc g h hgh
  rw [beq_iff_eq, tableCode_count hb] at this
  rw [wtZ_eq, wtZ_eq, this]

/-- The test of the 64 residue tables, the `n`-th one being `R_{ijk}` with `n = 16 i + 4 j + k`. -/
def checkRs (mask : ℕ) (e0 e1 e2 : ℤ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, T :: Ts =>
    checkNamed mask e0 e1 e2 1 (((n / 16 : ℕ) : ℤ) - 1)
      (((n / 4 % 4 : ℕ) : ℤ) - 1) (((n / 4 % 4 : ℕ) : ℤ) + (n % 4 : ℕ) - 2)
      (uRF e0 e1 e2 (n / 16) (n / 4 % 4) (n % 4)) (vRF e0 e1 e2 (n / 16) (n / 4 % 4) (n % 4))
      (wRF e0 e1 e2 (n / 16) (n / 4 % 4) (n % 4)) T && checkRs mask e0 e1 e2 (n + 1) Ts

theorem checkRs_get {mask : ℕ} {e0 e1 e2 : ℤ} {Ts : List (List ℕ)} {n : ℕ}
    (h : checkRs mask e0 e1 e2 n Ts = true) {m : ℕ} (hm : m < Ts.length) :
    checkNamed mask e0 e1 e2 1 ((((n + m) / 16 : ℕ) : ℤ) - 1)
      ((((n + m) / 4 % 4 : ℕ) : ℤ) - 1) ((((n + m) / 4 % 4 : ℕ) : ℤ) + ((n + m) % 4 : ℕ) - 2)
      (uRF e0 e1 e2 ((n + m) / 16) ((n + m) / 4 % 4) ((n + m) % 4))
      (vRF e0 e1 e2 ((n + m) / 16) ((n + m) / 4 % 4) ((n + m) % 4))
      (wRF e0 e1 e2 ((n + m) / 16) ((n + m) / 4 % 4) ((n + m) % 4)) (Ts.getD m []) = true := by
  induction Ts generalizing n m with
  | nil => simp at hm
  | cons T Ts ih =>
    simp only [checkRs, Bool.and_eq_true] at h
    cases m with
    | zero => simpa using h.1
    | succ m =>
      have := ih h.2 (m := m) (by simpa using hm)
      rw [show n + (m + 1) = n + 1 + m by omega]
      simpa using this

/-- The test of all 64 residue tables of a pattern. -/
def checkRsAll (mask : ℕ) (e0 e1 e2 : ℤ) (Ts : List (List ℕ)) : Bool :=
  Ts.length == 64 && checkRs mask e0 e1 e2 0 Ts

theorem checkRsAll_spec {mask : ℕ} {e0 e1 e2 : ℤ} {Ts : List (List ℕ)}
    (h : checkRsAll mask e0 e1 e2 Ts = true) {i j k : ℕ} (hi : i < 4) (hj : j < 4) (hk : k < 4) :
    TableFact (sigOf mask) ![e0, e1, e2] (decodeTable (Ts.getD (16 * i + 4 * j + k) [])) 1
      (d0 i j k) (qR ![e0, e1, e2] i j k) := by
  simp only [checkRsAll, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := checkRs_get h.2 (m := 16 * i + 4 * j + k) (by omega)
  have e1' : (0 + (16 * i + 4 * j + k)) / 16 = i := by omega
  have e2' : (0 + (16 * i + 4 * j + k)) / 4 % 4 = j := by omega
  have e3' : (0 + (16 * i + 4 * j + k)) % 4 = k := by omega
  rw [e1', e2', e3'] at h2
  rw [qR_eq]
  exact checkNamed_spec h2

/-- The test of a list of direct tables, each with its key `r * 10^6 + s * 10^3 + t`. -/
def checkDs (mask : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | x :: Ds => checkDirect mask (x.1 / 1000000) (x.1 / 1000 % 1000) (x.1 % 1000) x.2 &&
      checkDs mask Ds

theorem checkDs_spec {mask : ℕ} {Ds : List (ℕ × List ℕ)} (h : checkDs mask Ds = true) :
    ∀ x ∈ Ds, checkDirect mask (x.1 / 1000000) (x.1 / 1000 % 1000) (x.1 % 1000) x.2 = true := by
  induction Ds with
  | nil => simp
  | cons y Ds ih =>
    simp only [checkDs, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

end TripartiteC7
