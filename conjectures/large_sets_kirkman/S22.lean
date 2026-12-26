import conjectures.large_sets_kirkman.Main

/-! The Steiner system S(3,6,22), blocks as numbers (bit i for the point i, the last bit for infinity), and the same with one point left out. -/
namespace Kirk

def nu {n : ℕ} : Option (Fin n) → ℕ
  | none => n
  | some a => a.1

theorem nu_lt {n : ℕ} (o : Option (Fin n)) : nu o < n + 1 := by rcases o with _ | a <;> simp [nu]
theorem nu_inj {n : ℕ} {o o' : Option (Fin n)} (h : nu o = nu o') : o = o' := by
  rcases o with _ | a <;> rcases o' with _ | b <;> simp only [nu] at h
  · rfl
  · omega
  · omega
  · rw [Fin.ext h]

/-- the block of a number -/
def blk1 (n m : ℕ) : Set (Option (Fin n)) := {o | m.testBit (nu o) = true}
def blks (n : ℕ) (M : List ℕ) : Set (Set (Option (Fin n))) := {X | ∃ m ∈ M, X = blk1 n m}

/-- every three points in exactly one block -/
def good3 (n : ℕ) (M : List ℕ) : Bool :=
  (List.range (n + 1)).all fun u => let A := M.filter (·.testBit u)
    (List.range (n + 1)).all fun v => u == v || (let B := A.filter (·.testBit v)
      (List.range (n + 1)).all fun w => u == w || v == w || (B.filter (·.testBit w)).length == 1)

theorem good3_iff {n : ℕ} {M : List ℕ} (h : good3 n M = true) {u v w : ℕ} (hu : u < n + 1) (hv : v < n + 1) (hw : w < n + 1) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    ∃ m, ((M.filter (·.testBit u)).filter (·.testBit v)).filter (·.testBit w) = [m] := by
  have a := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  have b := List.all_eq_true.mp a v (List.mem_range.mpr hv)
  rw [Bool.or_eq_true, beq_iff_eq] at b
  have c := List.all_eq_true.mp (b.resolve_left h1) w (List.mem_range.mpr hw)
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at c
  exact List.length_eq_one_iff.mp (c.resolve_left (by rintro (h | h); exacts [h2 h, h3 h]))

theorem des_of {n : ℕ} {M : List ℕ} (h : good3 n M = true) : Des (id : Fin n → Fin n) (blks n M) where
  un := by
    rintro _ _ u v w ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ h1 h2 h3 a b c a' b' c'
    obtain ⟨q, hq⟩ := good3_iff h (nu_lt u) (nu_lt v) (nu_lt w) (fun e => h1 (nu_inj e)) (fun e => h2 (nu_inj e)) (fun e => h3 (nu_inj e))
    have k : ∀ x ∈ M, u ∈ blk1 n x → v ∈ blk1 n x → w ∈ blk1 n x → x = q := by
      intro x hx p1 p2 p3
      have : x ∈ ((M.filter (·.testBit (nu u))).filter (·.testBit (nu v))).filter (·.testBit (nu w)) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx, p1⟩, p2⟩, p3⟩
      rw [hq] at this
      exact List.mem_singleton.mp this
    rw [k m hm a b c, k m' hm' a' b' c']
  ex := by
    intro u v w h1 h2 h3 _
    obtain ⟨q, hq⟩ := good3_iff h (nu_lt u) (nu_lt v) (nu_lt w) (fun e => h1 (nu_inj e)) (fun e => h2 (nu_inj e)) (fun e => h3 (nu_inj e))
    have : q ∈ ((M.filter (·.testBit (nu u))).filter (·.testBit (nu v))).filter (·.testBit (nu w)) := by rw [hq]; exact List.mem_singleton.mpr rfl
    obtain ⟨k1, p3⟩ := List.mem_filter.mp this
    obtain ⟨k2, p2⟩ := List.mem_filter.mp k1
    obtain ⟨k3, p1⟩ := List.mem_filter.mp k2
    exact ⟨_, ⟨q, k3, rfl⟩, p1, p2, p3⟩
  nf := by
    rintro B u v w _ h1 h2 h3 _ _ _ ⟨a, ha⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := two_some h1 h2 h3
    exact hpq ((ha p hp).trans (ha q hq).symm)

/-- number of points of a block other than infinity -/
def sz (n m : ℕ) : ℕ := ((List.finRange n).filter fun a => m.testBit a.1).length

theorem low_blk1 (n m : ℕ) : (low (blk1 n m)).ncard = sz n m := by
  have : low (blk1 n m) = ↑(((List.finRange n).filter fun a => m.testBit a.1).toFinset) := by
    ext a; simp [low, blk1, nu]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]; rfl

theorem none_blk1 {n m : ℕ} : none ∈ blk1 n m ↔ m.testBit n = true := Iff.rfl

theorem F2_of {n : ℕ} {M : List ℕ} (h : good3 n M = true) (h1 : ∀ m ∈ M, m.testBit n = false → F1 (sz n m)) (h2 : ∀ m ∈ M, m.testBit n = true → F2 (sz n m)) : F2 n := by
  obtain ⟨R, hR⟩ := glue_sizes (des_of h) (by
      rintro _ ⟨m, hm, rfl⟩ h0; rw [low_blk1]; exact h1 m hm (by simpa [none_blk1] using h0)) (by
      rintro _ ⟨m, hm, rfl⟩ h0; rw [low_blk1]; exact h2 m hm h0)
  simpa using F2.of hR

theorem F1_of {n : ℕ} {M : List ℕ} (h : good3 n M = true) (h1 : ∀ m ∈ M, m.testBit n = false → F1 (sz n m)) (h2 : ∀ m ∈ M, m.testBit n = true → F1 (sz n m + 1)) : F1 (n + 1) := by
  have := glueO_sizes' (des_of h) (by
    rintro _ ⟨m, hm, rfl⟩
    by_cases h0 : m.testBit n = true
    · rw [ncard_low (none_blk1.mpr h0), low_blk1]; exact h2 m hm h0
    · rw [ncard_low' (fun k => h0 (none_blk1.mp k)), low_blk1]; exact h1 m hm (by simpa using h0))
  simpa using this

def M22 : List ℕ := [874, 917, 3173, 3226, 12377, 12454, 22208, 22832, 25868, 27139, 38147, 39436, 42544, 43456, 49238, 49321, 196668, 196803, 211968, 246528, 329225, 329990, 352400, 364640, 394656, 395856, 413706, 434181, 591184, 592544, 610309, 630794, 656902, 657673, 680032, 692368, 786483, 786636, 799488, 838656, 1118738, 1122593, 1132616, 1148036, 1184068, 1188488, 1197073, 1214498, 1316993, 1320002, 1327652, 1343768, 1578024, 1583124, 1589634, 1606209, 2167176, 2171460, 2180130, 2197521, 2232865, 2236690, 2246788, 2262088, 2364436, 2369576, 2376001, 2392706, 2627650, 2630785, 2638360, 2654500, 3145743, 3145968, 3149568, 3207168, 4128768]
def M21 : List ℕ := [874, 917, 3173, 3226, 12377, 12454, 22208, 22832, 25868, 27139, 38147, 39436, 42544, 43456, 49238, 49321, 196668, 196803, 211968, 246528, 329225, 329990, 352400, 364640, 394656, 395856, 413706, 434181, 591184, 592544, 610309, 630794, 656902, 657673, 680032, 692368, 786483, 786636, 799488, 838656, 70162, 74017, 84040, 99460, 135492, 139912, 148497, 165922, 268417, 271426, 279076, 295192, 529448, 534548, 541058, 557633, 1118600, 1122884, 1131554, 1148945, 1184289, 1188114, 1198212, 1213512, 1315860, 1321000, 1327425, 1344130, 1579074, 1582209, 1589784, 1605924, 1048591, 1048816, 1052416, 1110016, 2031616]

theorem F1_22 (h6 : F1 6) : F1 22 := by
  refine F1_of (n := 21) (M := M22) (by decide +kernel) (fun m hm h => ?_) (fun m hm h => ?_)
  · rw [(by decide +kernel : ∀ m ∈ M22, m.testBit 21 = false → sz 21 m = 6) m hm h]; exact h6
  · rw [(by decide +kernel : ∀ m ∈ M22, m.testBit 21 = true → sz 21 m = 5) m hm h]; exact h6

theorem F2_21 (h6 : F1 6) (h5 : F2 5) : F2 21 := by
  refine F2_of (n := 21) (M := M22) (by decide +kernel) (fun m hm h => ?_) (fun m hm h => ?_)
  · rw [(by decide +kernel : ∀ m ∈ M22, m.testBit 21 = false → sz 21 m = 6) m hm h]; exact h6
  · rw [(by decide +kernel : ∀ m ∈ M22, m.testBit 21 = true → sz 21 m = 5) m hm h]; exact h5

theorem F2_20 (h6 : F1 6) (h5' : F1 5) (h5 : F2 5) (h4 : F2 4) : F2 20 := by
  refine F2_of (n := 20) (M := M21) (by decide +kernel) (fun m hm h => ?_) (fun m hm h => ?_)
  · rcases (by decide +kernel : ∀ m ∈ M21, m.testBit 20 = false → sz 20 m = 6 ∨ sz 20 m = 5) m hm h with e | e <;> rw [e] <;> assumption
  · rcases (by decide +kernel : ∀ m ∈ M21, m.testBit 20 = true → sz 20 m = 5 ∨ sz 20 m = 4) m hm h with e | e <;> rw [e] <;> assumption

end Kirk
