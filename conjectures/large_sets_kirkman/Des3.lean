import conjectures.large_sets_kirkman.S22

/-! A faster check of a 3-design given by a list of numbers: for every two points the blocks through both cover every other point once. -/
namespace Kirk

/-- the blocks `l` meet in `b` only and cover `F` together with `a` -/
def cov (b F : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => Nat.beq a F) (fun m _ f a => bif Nat.beq (Nat.land a m) b then f (Nat.lor a m) else false) l

theorem cov_ok {b F : ℕ} : ∀ {l : List ℕ} {a : ℕ}, cov b F l a = true → ∀ w, F.testBit w = true → b.testBit w = false →
    (a.testBit w = true ∧ l.filter (·.testBit w) = []) ∨ (a.testBit w = false ∧ ∃ m, l.filter (·.testBit w) = [m]) := by
  intro l
  induction l with
  | nil => intro a h w h1 _; exact .inl ⟨(Nat.eq_of_beq_eq_true h) ▸ h1, rfl⟩
  | cons m l ih =>
    intro a h w h1 h2
    change (bif Nat.beq (a &&& m) b then cov b F l (a ||| m) else false) = true at h
    cases h3 : Nat.beq (a &&& m) b with
    | false => rw [h3] at h; cases h
    | true =>
      rw [h3, Bool.cond_true] at h
      have h4 : (a.testBit w && m.testBit w) = false := by rw [← Nat.testBit_and, Nat.eq_of_beq_eq_true h3]; exact h2
      have h5 := ih h w h1 h2
      rw [Nat.testBit_or] at h5
      rw [List.filter_cons]
      cases ha : a.testBit w <;> cases hm : m.testBit w <;> rw [ha, hm] at h4 h5 <;> simp at h4 h5 ⊢ <;> assumption

theorem bit_beq (m u : ℕ) : Nat.beq ((m >>> u) &&& 1) 1 = m.testBit u := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ u) with h | h <;> rw [h] <;> rfl

/-- the members of `l` with the bit `u` -/
def flt (u : ℕ) (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun m _ r => bif Nat.beq (Nat.land (Nat.shiftRight m u) 1) 1 then m :: r else r) l

theorem flt_eq (u : ℕ) (l : List ℕ) : flt u l = l.filter (·.testBit u) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    change (bif Nat.beq ((m >>> u) &&& 1) 1 then m :: flt u l else flt u l) = _
    rw [bit_beq, ih, List.filter_cons]
    cases m.testBit u <;> rfl

/-- all `v < k` for the point `u` -/
def rw3 (F u : ℕ) (A : List ℕ) : ℕ → Bool := Nat.rec true (fun v b => bif cov (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) F (flt v A) (Nat.lor (Nat.shiftLeft 1 u) (Nat.shiftLeft 1 v)) then b else false)
/-- all pairs `v < u < k` -/
def chk3 (F : ℕ) (M : List ℕ) : ℕ → Bool := Nat.rec true (fun u b => bif rw3 F u (flt u M) u then b else false)

theorem rw3_ok {F u : ℕ} {A : List ℕ} : ∀ {k}, rw3 F u A k = true → ∀ v < k, cov (1 <<< u ||| 1 <<< v) F (flt v A) (1 <<< u ||| 1 <<< v) = true := by
  intro k
  induction k with
  | zero => intro _ v h; omega
  | succ k ih =>
    intro h v hv
    change (bif cov (1 <<< u ||| 1 <<< k) F (flt k A) (1 <<< u ||| 1 <<< k) then rw3 F u A k else false) = true at h
    cases h1 : cov (1 <<< u ||| 1 <<< k) F (flt k A) (1 <<< u ||| 1 <<< k) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1, Bool.cond_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h2 | rfl
      exacts [ih h v h2, h1]

theorem chk3_ok {F : ℕ} {M : List ℕ} : ∀ {k}, chk3 F M k = true → ∀ u < k, rw3 F u (flt u M) u = true := by
  intro k
  induction k with
  | zero => intro _ v h; omega
  | succ k ih =>
    intro h v hv
    change (bif rw3 F k (flt k M) k then chk3 F M k else false) = true at h
    cases h1 : rw3 F k (flt k M) k with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1, Bool.cond_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h2 | rfl
      exacts [ih h v h2, h1]

theorem good3_of {n : ℕ} {M : List ℕ} (h : chk3 (2 ^ (n + 1) - 1) M (n + 1) = true) : good3 n M = true := by
  have key : ∀ u v w, u < n + 1 → v < u → w < n + 1 → u ≠ w → v ≠ w → ∃ m, ((M.filter (·.testBit u)).filter (·.testBit v)).filter (·.testBit w) = [m] := by
    intro u v w hu hv hw h1 h2
    have a := rw3_ok (chk3_ok h u hu) v hv
    rw [flt_eq, flt_eq] at a
    have b0 : (1 <<< u ||| 1 <<< v).testBit w = false := by
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne h1, Nat.testBit_two_pow_of_ne h2]; rfl
    rcases cov_ok a w (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hw) b0 with ⟨b, _⟩ | ⟨_, b⟩
    · rw [b0] at b; cases b
    · exact b
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
  rw [Bool.or_eq_true, beq_iff_eq]
  by_cases h1 : u = v
  · exact .inl h1
  refine .inr (List.all_eq_true.mpr fun w hw => ?_)
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  by_cases h2 : u = w
  · exact .inl (.inl h2)
  by_cases h3 : v = w
  · exact .inl (.inr h3)
  refine .inr (List.length_eq_one_iff.mpr ?_)
  rw [List.mem_range] at hu hv hw
  rcases Nat.lt_or_gt_of_ne h1 with h4 | h4
  · obtain ⟨m, hm⟩ := key v u w hv h4 hw h3 h2
    refine ⟨m, ?_⟩
    rw [← hm]; congr 1
    rw [List.filter_filter, List.filter_filter]; congr 1; funext x; exact Bool.and_comm _ _
  · exact key u v w hu h4 hw h2 h3

/-- the number of bits below `k` -/
def pop (m : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i r => bif Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1 then Nat.succ r else r)

theorem pop_eq (m : ℕ) : ∀ k, pop m k = ((List.range k).filter (m.testBit ·)).length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (bif Nat.beq ((m >>> k) &&& 1) 1 then Nat.succ (pop m k) else pop m k) = _
    rw [bit_beq, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : m.testBit k <;> simp [h]

theorem sz_eq (n m : ℕ) : sz n m = pop m n := by
  rw [pop_eq, sz, ← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
  rfl

/-- sizes of the blocks: `a` or `b` without the last point, `c` or `d` (the last point not counted) with it -/
def chkS (n a b c d : ℕ) (M : List ℕ) : Bool :=
  M.all fun m => let s := pop m n; bif m.testBit n then Nat.beq s c || Nat.beq s d else Nat.beq s a || Nat.beq s b

theorem chkS_ok {n a b c d : ℕ} {M : List ℕ} (h : chkS n a b c d M = true) {m : ℕ} (hm : m ∈ M) :
    (m.testBit n = false → sz n m = a ∨ sz n m = b) ∧ (m.testBit n = true → sz n m = c ∨ sz n m = d) := by
  have h1 := List.all_eq_true.mp h m hm
  rw [sz_eq]
  constructor <;> intro h2 <;> rw [h2] at h1 <;> simpa using h1

variable {n a b c d : ℕ} {M : List ℕ}

theorem F1_des (g : good3 n M = true) (s : chkS n a b c d M = true) (ha : F1 a) (hb : F1 b) (hc : F1 (c + 1)) (hd : F1 (d + 1)) : F1 (n + 1) :=
  F1_of g (fun _ hm h => by rcases (chkS_ok s hm).1 h with e | e <;> rw [e] <;> assumption) (fun _ hm h => by rcases (chkS_ok s hm).2 h with e | e <;> rw [e] <;> assumption)
theorem F2_des (g : good3 n M = true) (s : chkS n a b c d M = true) (ha : F1 a) (hb : F1 b) (hc : F2 c) (hd : F2 d) : F2 n :=
  F2_of g (fun _ hm h => by rcases (chkS_ok s hm).1 h with e | e <;> rw [e] <;> assumption) (fun _ hm h => by rcases (chkS_ok s hm).2 h with e | e <;> rw [e] <;> assumption)

end Kirk
