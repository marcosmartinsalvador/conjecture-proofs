import conjectures.large_sets_kirkman.Num
import conjectures.large_sets_kirkman.Small

/-! Which sizes are reached: sets of sizes as numbers (bit `i` for the size `i`), and a list of steps that the kernel can run. -/
namespace Kirk

def Inv (P : ℕ → Prop) (A : ℕ) : Prop := ∀ i, A.testBit i = true → P i

/-- the bits `a, ..., a + n - 1` are all there -/
def rng (A a n : ℕ) : Bool := Nat.beq ((A >>> a) &&& (1 <<< n - 1)) (1 <<< n - 1)

theorem rng_ok {A a n : ℕ} (h : rng A a n = true) {k : ℕ} (h1 : a ≤ k) (h2 : k < a + n) : A.testBit k = true := by
  rw [rng, Nat.one_shiftLeft] at h
  have e := congrArg (Nat.testBit · (k - a)) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at e
  rw [show a + (k - a) = k by omega, decide_eq_true (by omega : k - a < n), Bool.and_true] at e
  exact e

/-- all sums of a bit of `Z` and a bit of `S` below `n` -/
def ss (Z S : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => bif S.testBit x then ss Z S x ||| (Z <<< x) else ss Z S x

theorem ss_ok {Z S i : ℕ} : ∀ {n}, (ss Z S n).testBit i = true → ∃ x, S.testBit x = true ∧ x ≤ i ∧ Z.testBit (i - x) = true := by
  intro n
  induction n with
  | zero => intro h; simp [ss] at h
  | succ x ih =>
    intro h
    rw [ss] at h
    cases hx : S.testBit x with
    | false => rw [hx] at h; exact ih h
    | true =>
      rw [hx, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨x, hx, h.1, h.2⟩

/-- sums of `t` sizes in `B` (from the second on at most 60) -/
def sums (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => Nat.rec B (fun _ z => ss z B 61) t

theorem sums_ok {B : ℕ} : ∀ {t i}, (sums B t).testBit i = true → ∃ rs : List ℕ, rs.length = t ∧ rs.sum = i ∧ ∀ r ∈ rs, B.testBit r = true := by
  intro t
  rcases t with _ | t
  · intro i h
    refine ⟨[], rfl, ?_, by simp⟩
    rw [sums] at h
    by_contra h0
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact h0 h.symm
  · induction t with
    | zero => intro i h; exact ⟨[i], rfl, by simp, fun r hr => by rw [List.mem_singleton.mp hr]; exact h⟩
    | succ t ih =>
      intro i h
      obtain ⟨x, h1, h2, h3⟩ := ss_ok (Z := sums B (t + 1)) (S := B) (n := 61) h
      obtain ⟨rs, k1, k2, k3⟩ := ih h3
      refine ⟨x :: rs, by simp [k1], by simp [k2]; omega, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      exacts [h1, k3 r hr]

/-! prime powers -/
def PQ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]
def PP : List ℕ := PQ ++ [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729]
theorem pq_ok : ∀ q ∈ PQ, Nat.Prime q := by
  have h : ∀ q ∈ PQ, (Nat.ble 2 q && Nat.blt q 841 && (List.range 27).all fun i => Nat.ble q (i + 2) || !Nat.beq (q % (i + 2)) 0) = true := by decide +kernel
  intro q hq
  have h1 := h q hq
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨⟨a, b⟩, c⟩ := h1
  have a := Nat.le_of_ble_eq_true a
  have b : q < 841 := Nat.le_of_ble_eq_true b
  by_contra hp
  have d : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hp
  have e : 2 ≤ q.minFac := (Nat.minFac_prime (by omega)).two_le
  have f : q.minFac < 29 := by nlinarith
  have g := List.all_eq_true.mp c (q.minFac - 2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel e, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q), Bool.or_eq_true] at g
  rcases g with g | g
  · have k := Nat.le_of_ble_eq_true g
    have k2 := Nat.mul_le_mul_right q.minFac e
    rw [pow_two] at d
    omega
  · cases g
theorem pp_ok : ∀ q ∈ PP, IsPrimePow q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact (pq_ok q h).isPrimePow
  · have f : ∀ q ∈ [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729], ∃ p ∈ PQ, ∃ e, 0 < e ∧ p ^ e = q := by
      intro q hq
      have : ∀ q ∈ [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729], ∃ p ∈ PQ, ∃ e < 10, 0 < e ∧ p ^ e = q := by decide +kernel
      obtain ⟨p, a, e, _, b⟩ := this q hq
      exact ⟨p, a, e, b⟩
    obtain ⟨p, a, e, b, rfl⟩ := f q h
    exact (pq_ok p a).isPrimePow.pow (by omega)

/-- one step: kind (0: large sets, 1: second kind, 2: first kind, 3: first kind with infinity), full layers, partial layers, the prime powers;
`s`: the only partial layer misses at most one point -/
structure Ins where
  kd : ℕ
  u : ℕ
  t : ℕ
  s : Bool
  ps : List ℕ

structure St where
  a1 : ℕ
  a2 : ℕ
  al : ℕ

structure St.Ok (x : St) : Prop where
  h1 : Inv F1 x.a1
  h2 : Inv F2 x.a2
  hl : Inv L x.al

/-- sorted, the largest first -/
def srt : ℕ → List ℕ → Bool
  | _, [] => true
  | m, a :: l => Nat.ble a m && srt a l
theorem srt_ok : ∀ {l : List ℕ} {m}, srt m l = true → (∀ a ∈ l, a ≤ m) ∧ l.Pairwise (· ≥ ·) := by
  intro l
  induction l with
  | nil => intro m _; simp
  | cons a l ih =>
    intro m h
    rw [srt, Bool.and_eq_true] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    obtain ⟨h2, h3⟩ := ih h.2
    refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨h2, h3⟩⟩
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [h1, (h2 b hb).trans h1]

/-- what does not depend on the kind -/
def chk (A : ℕ) (i : Ins) (w : ℕ) : Bool :=
  Nat.ble 1 i.u && Nat.ble 1 w && (!i.s || Nat.beq i.t 1) && srt 2000 i.ps &&
    i.ps.all fun p => PP.contains p && Nat.ble (i.u + i.t) p && (let a := 2 * i.u + (bif i.s then 2 else 1) - p; rng A a (p + 2 - a))

/-- the sizes of the partial layers -/
def ly (A : ℕ) (s : Bool) (w : ℕ) : ℕ := bif s then A &&& (3 <<< (w - 1)) else A &&& (2 ^ (w + 1) - 1)

theorem ly_ok {A : ℕ} {s : Bool} {w r : ℕ} (hw : 1 ≤ w) (h : (ly A s w).testBit r = true) : A.testBit r = true ∧ r ≤ w ∧ (s = true → w ≤ r + 1) := by
  rcases s with _ | _
  · rw [ly, Bool.cond_false, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, by omega, by simp⟩
  · rw [ly, Bool.cond_true, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have : r - (w - 1) < 2 := by
      by_contra h3
      have h4 : Nat.testBit 3 (r - (w - 1)) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h4] at h; exact absurd h.2.2 (by simp)
    exact ⟨h.1, by omega, fun _ => by omega⟩

theorem chk_ok {A : ℕ} (hA : Inv F1 A) {i : Ins} {w : ℕ} (hw : i.ps.prod = w) (h : chk A i w = true) {rs : List ℕ} (hl : rs.length = i.t)
    (hr : ∀ r ∈ rs, r ≤ w ∧ (i.s = true → w ≤ r + 1)) : Ok F1 i.u w rs i.ps ∧ 1 ≤ w := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have w1 := Nat.le_of_ble_eq_true h2
  refine ⟨⟨Nat.le_of_ble_eq_true h1, hw, ?_, ?_, fun r a => (hr r a).1, ?_⟩, w1⟩
  · exact (srt_ok h4).2
  · intro p hp
    obtain ⟨⟨a, b⟩, _⟩ := h5 p hp
    exact ⟨pp_ok p (List.contains_iff_mem.mp a), hl ▸ Nat.le_of_ble_eq_true b⟩
  · intro p hp k hk hs
    obtain ⟨⟨a, b⟩, c⟩ := h5 p hp
    refine hA k (rng_ok c ?_ (by omega))
    cases hs' : i.s with
    | false =>
      have : (rs.map fun r => min 2 (w - r)).sum ≤ 2 * rs.length := by
        calc _ ≤ (rs.map fun _ => 2).sum := List.sum_le_sum fun r _ => min_le_left _ _
          _ = _ := by simp [mul_comm]
      rw [Bool.cond_false]; omega
    | true =>
      rw [hs'] at h3
      have ht : i.t = 1 := by simpa using h3
      rw [ht] at hl
      obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hl
      have := (hr r (by simp)).2 hs'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hs
      rw [Bool.cond_true]; omega

/-- new sizes: `u w` and the sums -/
def new (A : ℕ) (i : Ins) (w M : ℕ) : ℕ := (sums (ly A i.s w) i.t <<< (i.u * w)) &&& M

theorem new_ok {A : ℕ} {i : Ins} {w M n : ℕ} (hw : 1 ≤ w) (h : (new A i w M).testBit n = true) :
    ∃ rs : List ℕ, rs.length = i.t ∧ i.u * w + rs.sum = n ∧ ∀ r ∈ rs, A.testBit r = true ∧ r ≤ w ∧ (i.s = true → w ≤ r + 1) := by
  rw [new, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rs, a, b, c⟩ := sums_ok h.1.2
  exact ⟨rs, a, by have := h.1.1; omega, fun r hr => ly_ok hw (c r hr)⟩

/-- one step; nothing happens if a condition fails -/
def step (M M' : ℕ) (x : St) (i : Ins) : St :=
  let w := i.ps.prod
  bif Nat.beq i.kd 4 then { x with al := x.al ||| x.a2 } else
  bif chk x.a1 i w then
    match i.kd with
    | 0 => bif rng x.a2 i.u (i.t + 1) && x.al.testBit w then { x with al := x.al ||| new x.al i w M' } else x
    | 1 => bif rng x.a2 i.u (i.t + 1) && x.a2.testBit w then { x with a2 := x.a2 ||| new x.a2 i w M } else x
    | 2 => bif rng x.a1 i.u (i.t + 1) && x.a1.testBit w then { x with a1 := x.a1 ||| new x.a1 i w M } else x
    | _ => bif rng x.a1 (i.u + 1) (i.t + 1) && x.a1.testBit (w + 1) then { x with a1 := x.a1 ||| (new (x.a1 >>> 1) i w M <<< 1) } else x
  else x

theorem inv_or {P : ℕ → Prop} {A B : ℕ} (h : Inv P A) (h' : Inv P B) : Inv P (A ||| B) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (h' i)

theorem step_ok {M M' : ℕ} {x : St} (H : x.Ok) (i : Ins) : (step M M' x i).Ok := by
  have key := fun hc rs hl hr => chk_ok H.h1 (i := i) rfl hc (rs := rs) hl hr
  rw [step]
  cases h4 : Nat.beq i.kd 4 with
  | true =>
    exact ⟨H.h1, H.h2, inv_or H.hl fun n hn => by
      rcases Nat.eq_zero_or_pos n with rfl | h
      exacts [L0, F2.L h (H.h2 n hn)]⟩
  | false =>
  simp only [Bool.cond_false]
  cases hc : chk x.a1 i i.ps.prod with
  | false => exact H
  | true =>
    have hw : 1 ≤ i.ps.prod := by
      simp only [chk, Bool.and_eq_true] at hc; exact Nat.le_of_ble_eq_true hc.1.1.1.2
    simp only [Bool.cond_true]
    split
    · cases h : (rng x.a2 i.u (i.t + 1) && x.al.testBit i.ps.prod) with
      | false => exact H
      | true =>
        rw [Bool.and_eq_true] at h
        refine ⟨H.h1, H.h2, inv_or H.hl fun n hn => ?_⟩
        obtain ⟨rs, a, rfl, b⟩ := new_ok hw hn
        exact num_L (key hc rs a fun r hr => (b r hr).2).1 (fun k h1 h2 => H.h2 k (rng_ok h.1 h1 (by omega))) (H.hl _ h.2) (fun r hr => H.hl r (b r hr).1)
    · cases h : (rng x.a2 i.u (i.t + 1) && x.a2.testBit i.ps.prod) with
      | false => exact H
      | true =>
        rw [Bool.and_eq_true] at h
        refine ⟨H.h1, inv_or H.h2 fun n hn => ?_, H.hl⟩
        obtain ⟨rs, a, rfl, b⟩ := new_ok hw hn
        exact num_F2 (key hc rs a fun r hr => (b r hr).2).1 (fun k h1 h2 => H.h2 k (rng_ok h.1 h1 (by omega))) (H.h2 _ h.2) (fun r hr => H.h2 r (b r hr).1)
    · cases h : (rng x.a1 i.u (i.t + 1) && x.a1.testBit i.ps.prod) with
      | false => exact H
      | true =>
        rw [Bool.and_eq_true] at h
        refine ⟨inv_or H.h1 fun n hn => ?_, H.h2, H.hl⟩
        obtain ⟨rs, a, rfl, b⟩ := new_ok hw hn
        exact num_F1 (key hc rs a fun r hr => (b r hr).2).1 (fun k h1 h2 => H.h1 k (rng_ok h.1 h1 (by omega))) (H.h1 _ h.2) (fun r hr => H.h1 r (b r hr).1)
    · cases h : (rng x.a1 (i.u + 1) (i.t + 1) && x.a1.testBit (i.ps.prod + 1)) with
      | false => exact H
      | true =>
        rw [Bool.and_eq_true] at h
        refine ⟨inv_or H.h1 fun n hn => ?_, H.h2, H.hl⟩
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
        obtain ⟨rs, a, e, b⟩ := new_ok hw hn.2
        have := num_F1' (key hc rs a fun r hr => (b r hr).2).1 (fun k h1 h2 => H.h1 (k + 1) (rng_ok h.1 (by omega) (by omega))) (H.h1 _ h.2) (fun r hr => H.h1 (r + 1) (by
          have := (b r hr).1; rwa [Nat.testBit_shiftRight, add_comm] at this))
        rwa [e, Nat.sub_add_cancel hn.1] at this

/-- the three sets are worked out before the next step starts, so that the kernel never has a long chain of open steps -/
def now (x : St) : Bool := Nat.ble 0 x.a1 && (Nat.ble 0 x.a2 && Nat.ble 0 x.al)

theorem now_eq (x : St) : now x = true := by simp [now]

def run (M M' : ℕ) (x : St) (l : List Ins) : St :=
  List.rec (motive := fun _ => St → St) (fun x => x)
    (fun i _ f x => bif now (step M M' x i) then f (step M M' x i) else x) l x

theorem run_nil {M M' : ℕ} (x : St) : run M M' x [] = x := rfl

theorem run_cons {M M' : ℕ} (x : St) (i : Ins) (l : List Ins) : run M M' x (i :: l) = run M M' (step M M' x i) l := by
  change (bif now (step M M' x i) then run M M' (step M M' x i) l else x) = _
  rw [now_eq]; rfl

theorem run_ok {M M' : ℕ} (l : List Ins) : ∀ {x : St}, x.Ok → (run M M' x l).Ok := by
  induction l with
  | nil => exact id
  | cons i l ih => exact fun h => by rw [run_cons]; exact ih (step_ok h i)

end Kirk
