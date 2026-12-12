import conjectures.outerthickness_complete_graphs.Tab

/-!
# The `9 w + 1` parts, on positions

Vertices are `0 .. 36 w + 2`; `v < 36 w` are the old vertices (`Z_{36 w}`), `36 w + X` the
letters `X = 0, 1, 2`. Part `j < 9 w` is `H_j`; part `9 w` is the last graph `S`.
Each part is given by a position map `phi w j` and an edge relation `Ep w j` on positions.
-/

namespace OT

/-- position of the vertex `v` in `H_i` -/
def phiH (w i v : ℕ) : ℕ :=
  if v < 36 * w then 2 * pr (9 * w) (rr (9 * w) i v) else 2 * (Atab (i / w) (v - 36 * w) * w) + 1

def EH (w i : ℕ) : ℕ → ℕ → Prop :=
  HE (9 * w) (dg (i / w)) (Ztab (i / w) (t1 (i / w)) * w) (Atab (i / w) (t1 (i / w)) * w)
    (Ztab (i / w) (t2 (i / w)) * w) (Atab (i / w) (t2 (i / w)) * w)

/-- position of the vertex `v` in `S` -/
def phiS (w v : ℕ) : ℕ :=
  if v < 36 * w then 1 + zn (v / w) * (12 * w + 1) + 12 * (v % w) + ix (v / w)
  else (v - 36 * w) * (12 * w + 1)

def phi (w j v : ℕ) : ℕ := if j < 9 * w then phiH w j v else phiS w v

def Ep (w j a b : ℕ) : Prop := if j < 9 * w then EH w j a b else ES w a b

/-- `x` and `y` are adjacent in part `j` -/
def Rel (w j x y : ℕ) : Prop := Ep w j (phi w j x) (phi w j y) ∨ Ep w j (phi w j y) (phi w j x)

theorem rel_symm {w j x y : ℕ} (h : Rel w j x y) : Rel w j y x := Or.symm h

/-! ## Arithmetic of cells -/

theorem cell_div {w J o : ℕ} (ho : o < w) : (J * w + o) / w = J := by
  have hw : 0 < w := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ho, Nat.zero_add]

theorem cell_mod {w J o : ℕ} (ho : o < w) : (J * w + o) % w = o := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]

theorem cell_lt {w J o : ℕ} (hJ : J < 36) (ho : o < w) : J * w + o < 36 * w := by
  have : J * w ≤ 35 * w := Nat.mul_le_mul_right _ (by omega)
  omega

theorem cell_decomp {w v : ℕ} (hw : 1 ≤ w) (hv : v < 36 * w) :
    ∃ J o, v = J * w + o ∧ J < 36 ∧ o < w := by
  refine ⟨v / w, v % w, ?_, ?_, Nat.mod_lt _ (by omega)⟩
  · have := Nat.div_add_mod v w; rw [Nat.mul_comm] at this; omega
  · exact (Nat.div_lt_iff_lt_mul (by omega)).2 hv

theorem part_decomp {w i : ℕ} (hw : 1 ≤ w) (hi : i < 9 * w) :
    ∃ c o, i = c * w + o ∧ c < 9 ∧ o < w := by
  refine ⟨i / w, i % w, ?_, ?_, Nat.mod_lt _ (by omega)⟩
  · have := Nat.div_add_mod i w; rw [Nat.mul_comm] at this; omega
  · exact (Nat.div_lt_iff_lt_mul (by omega)).2 hi

theorem phiS_cell {w J o : ℕ} (hJ : J < 36) (ho : o < w) :
    phiS w (J * w + o) = 1 + zn J * (12 * w + 1) + 12 * o + ix J := by
  unfold phiS; rw [if_pos (cell_lt hJ ho), cell_div ho, cell_mod ho]

/-- the position of an old vertex in `H_i`, undoubled -/
def P (w i v : ℕ) : ℕ := pr (9 * w) (rr (9 * w) i v)

theorem P_inj {w i x y : ℕ} (hw : 1 ≤ w) (hi : i < 9 * w) (hx : x < 36 * w) (hy : y < 36 * w)
    (h : P w i x = P w i y) : x = y := by
  unfold P at h
  have h1 := pr_inj (by omega) (rr_lt hi (by omega)) (rr_lt hi (by omega)) h
  exact rr_inj hi (by omega) (by omega) h1

theorem P_cell {w c J o : ℕ} (hw : 1 ≤ w) (hc : c < 9) (hJ : J < 36) :
    P w (c * w + o) (J * w + o) = α ((J + 36 - c) % 36) * w + β ((J + 36 - c) % 36) :=
  fwd hw (by omega) hJ

/-! ## Each part is non-crossing, oriented, and its position map is injective -/

theorem scale_corner {w z : ℕ} (h : z = 0 ∨ z = 9 ∨ z = 18 ∨ z = 27) :
    z * w = 0 ∨ z * w = 9 * w ∨ z * w = 2 * (9 * w) ∨ z * w = 3 * (9 * w) := by
  rcases h with h | h | h | h <;> subst h <;> omega

theorem class_facts {w c : ℕ} (hw : 1 ≤ w) (hc : c < 9) :
    let Z1 := Ztab c (t1 c) * w; let P1 := Atab c (t1 c) * w
    let Z2 := Ztab c (t2 c) * w; let P2 := Atab c (t2 c) * w
    (Z1 = 0 ∨ Z1 = 9 * w ∨ Z1 = 2 * (9 * w) ∨ Z1 = 3 * (9 * w)) ∧ Z1 < P1 ∧
    P1 + 1 ≤ Z1 + 9 * w ∧ P1 + 1 < 4 * (9 * w) ∧
    (Z2 = 0 ∨ Z2 = 9 * w ∨ Z2 = 2 * (9 * w) ∨ Z2 = 3 * (9 * w)) ∧ Z2 < P2 ∧
    P2 + 1 ≤ Z2 + 9 * w ∧ P2 + 1 < 4 * (9 * w) ∧ P1 ≠ P2 := by
  obtain ⟨a1, b1, c1, d1, a2, b2, c2, d2, e, -⟩ := tab_tripods c hc
  have hw' : 0 < w := by omega
  refine ⟨scale_corner a1, Nat.mul_lt_mul_of_pos_right b1 hw', ?_, ?_, scale_corner a2,
    Nat.mul_lt_mul_of_pos_right b2 hw', ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right w c1; rw [Nat.add_mul, Nat.add_mul] at this; omega
  · have := Nat.mul_le_mul_right w d1; omega
  · have := Nat.mul_le_mul_right w c2; rw [Nat.add_mul, Nat.add_mul] at this; omega
  · have := Nat.mul_le_mul_right w d2; omega
  · intro h; exact e (Nat.eq_of_mul_eq_mul_right hw' h)

theorem nc_EH {w i : ℕ} (hw : 1 ≤ w) (hi : i < 9 * w) : NC (EH w i) := by
  have hc : i / w < 9 := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
  obtain ⟨a1, b1, c1, d1, a2, b2, c2, d2, e⟩ := class_facts hw hc
  exact nc_H _ _ _ _ _ _ a1 b1 c1 d1 a2 b2 c2 d2 e

theorem EH_lt {w i a b : ℕ} (hw : 1 ≤ w) (hi : i < 9 * w) (h : EH w i a b) : a < b := by
  have hc : i / w < 9 := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
  obtain ⟨-, b1, -, -, -, b2, -⟩ := class_facts hw hc
  exact HE_lt b1 b2 h

theorem phiH_inj {w i x y : ℕ} (hw : 1 ≤ w) (hi : i < 9 * w) (hx : x < 36 * w + 3)
    (hy : y < 36 * w + 3) (h : phiH w i x = phiH w i y) : x = y := by
  have hc : i / w < 9 := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
  unfold phiH at h
  split_ifs at h with h1 h2 h2
  · exact P_inj hw hi h1 h2 (by unfold P; omega)
  · omega
  · omega
  · have e : Atab (i / w) (x - 36 * w) * w = Atab (i / w) (y - 36 * w) * w := by omega
    have := tab_letters_distinct _ hc _ (by omega) _ (by omega)
      (Nat.eq_of_mul_eq_mul_right (by omega) e)
    omega

theorem phiS_letter {w X : ℕ} : phiS w (36 * w + X) = X * (12 * w + 1) := by
  unfold phiS; rw [if_neg (by omega)]; congr 1; omega

theorem phiS_old_ne {w v X : ℕ} (hw : 1 ≤ w) (hv : v < 36 * w) (hX : X < 3) :
    phiS w v ≠ phiS w (36 * w + X) := by
  obtain ⟨J, o, rfl, hJ, ho⟩ := cell_decomp hw hv
  rw [phiS_cell hJ ho, phiS_letter]
  obtain ⟨z1, i1, -⟩ := tab_code J hJ
  interval_cases hz : zn J <;> interval_cases X <;> omega

theorem phiS_inj {w x y : ℕ} (hw : 1 ≤ w) (hx : x < 36 * w + 3)
    (hy : y < 36 * w + 3) (h : phiS w x = phiS w y) : x = y := by
  by_cases h1 : x < 36 * w <;> by_cases h2 : y < 36 * w
  · obtain ⟨J, o, rfl, hJ, ho⟩ := cell_decomp hw h1
    obtain ⟨J', o', rfl, hJ', ho'⟩ := cell_decomp hw h2
    rw [phiS_cell hJ ho, phiS_cell hJ' ho'] at h
    obtain ⟨z1, i1, d1⟩ := tab_code J hJ
    obtain ⟨z2, i2, d2⟩ := tab_code J' hJ'
    have key : zn J = zn J' ∧ o = o' ∧ ix J = ix J' := by
      interval_cases hz : zn J <;> interval_cases hz' : zn J' <;> omega
    obtain ⟨k1, rfl, k3⟩ := key
    have : J = J' := by rw [← d1, ← d2, k1, k3]
    rw [this]
  · exfalso
    have e : y = 36 * w + (y - 36 * w) := by omega
    rw [e] at h
    exact phiS_old_ne hw h1 (by omega) h
  · exfalso
    have e : x = 36 * w + (x - 36 * w) := by omega
    rw [e] at h
    exact phiS_old_ne hw h2 (by omega) h.symm
  · have e1 : x = 36 * w + (x - 36 * w) := by omega
    have e2 : y = 36 * w + (y - 36 * w) := by omega
    rw [e1, e2, phiS_letter, phiS_letter] at h
    have : x - 36 * w < 3 := by omega
    have : y - 36 * w < 3 := by omega
    interval_cases hx' : (x - 36 * w) <;> interval_cases hy' : (y - 36 * w) <;> omega

/-! ## Coverage -/

theorem rel_H {w i x y : ℕ} (hi : i < 9 * w) :
    Rel w i x y ↔ EH w i (phiH w i x) (phiH w i y) ∨ EH w i (phiH w i y) (phiH w i x) := by
  unfold Rel phi Ep; simp only [if_pos hi]

theorem rel_S {w x y : ℕ} :
    Rel w (9 * w) x y ↔ ES w (phiS w x) (phiS w y) ∨ ES w (phiS w y) (phiS w x) := by
  unfold Rel phi Ep; simp

theorem EH_eq {w c o : ℕ} (ho : o < w) :
    EH w (c * w + o) = HE (9 * w) (dg c) (Ztab c (t1 c) * w) (Atab c (t1 c) * w)
      (Ztab c (t2 c) * w) (Atab c (t2 c) * w) := by
  unfold EH; rw [cell_div ho]

theorem phiH_old {w i v : ℕ} (hv : v < 36 * w) : phiH w i v = 2 * P w i v := by
  unfold phiH P; rw [if_pos hv]

theorem phiH_letter {w c o X : ℕ} (ho : o < w) :
    phiH w (c * w + o) (36 * w + X) = 2 * (Atab c X * w) + 1 := by
  unfold phiH; rw [if_neg (by omega), cell_div ho]; congr 4; omega

theorem part_lt {w c o : ℕ} (hc : c < 9) (ho : o < w) : c * w + o < 9 * w := by
  have : c * w ≤ 8 * w := Nat.mul_le_mul_right _ (by omega)
  omega

/-- two letters -/
theorem cov_ll {w X Y : ℕ} (hX : X < 3) (hY : Y < 3) (hXY : X ≠ Y) :
    Rel w (9 * w) (36 * w + X) (36 * w + Y) := by
  rw [rel_S, phiS_letter, phiS_letter]
  unfold ES
  interval_cases X <;> interval_cases Y <;> omega

/-- an old vertex and a letter -/
theorem cov_lo {w v X : ℕ} (hw : 1 ≤ w) (hv : v < 36 * w) (hX : X < 3) :
    ∃ j < 9 * w + 1, Rel w j v (36 * w + X) := by
  obtain ⟨J, o, rfl, hJ, ho⟩ := cell_decomp hw hv
  obtain ⟨z1, i1, -⟩ := tab_code J hJ
  rcases tab_letters J hJ X hX with hz | ⟨hc, hadj⟩
  · refine ⟨9 * w, by omega, ?_⟩
    rw [rel_S, phiS_cell hJ ho, phiS_letter]
    right
    unfold ES
    rw [hz]
    interval_cases X <;> omega
  · set c := cls J X with hcdef
    refine ⟨c * w + o, by have := part_lt hc ho; omega, ?_⟩
    rw [rel_H (part_lt hc ho), phiH_old hv, phiH_letter ho, P_cell hw hc hJ, EH_eq ho]
    set R := (J + 36 - c) % 36
    rcases hadj with ⟨ha, hb⟩ | ⟨hX', ha, hb⟩
    · rw [ha]
      rcases (show β R = 0 ∨ β R = 1 by omega) with hb' | hb'
      · left; rw [hb']; left; omega
      · right; rw [hb']; left; omega
    · rw [ha, hb]
      left
      rcases hX' with hX' | hX'
      · have e1 : Ztab c X = Ztab c (t1 c) := by rw [← hX']
        have e2 : Atab c X = Atab c (t1 c) := by rw [← hX']
        rw [e1, e2]
        unfold HE; right; left; refine ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
      · have e1 : Ztab c X = Ztab c (t2 c) := by rw [← hX']
        have e2 : Atab c X = Atab c (t2 c) := by rw [← hX']
        rw [e1, e2]
        unfold HE; right; right; exact ⟨by omega, by omega⟩

theorem S_cons {w J J' o : ℕ} (hJ : J < 36) (hJ' : J' < 36) (ho : o < w) (h : consS J J') :
    Rel w (9 * w) (J * w + o) (J' * w + o) := by
  rw [rel_S, phiS_cell hJ ho, phiS_cell hJ' ho]
  obtain ⟨h1, h2⟩ := h
  rw [h1]
  generalize zn J' * (12 * w + 1) = Z
  unfold ES
  omega

theorem cov_oo_dir {w i x y : ℕ} (hw : 1 ≤ w) (hi : i < 9 * w) (hx : x < 36 * w)
    (hy : y < 36 * w) (hb : BaseAll (9 * w) (P w i x) (P w i y)) :
    ∃ j < 9 * w + 1, Rel w j x y := by
  obtain ⟨c, o, rfl, hc, ho⟩ := part_decomp hw hi
  obtain ⟨-, -, -, -, -, -, -, -, -, hdg⟩ := tab_tripods c hc
  have hi' := part_lt hc ho
  set p := P w (c * w + o) x with hp
  set q := P w (c * w + o) y with hq
  have feet : ∀ X, X < 3 → (X = t1 c ∨ X = t2 c) → p = Atab c X * w → q = p + 1 →
      Rel w (9 * w) x y := by
    intro X hX hT h1 h2
    rcases tab_feet c hc X hX with hn | ⟨hl, hr, a1, b1, a2, b2, hcons⟩
    · exact absurd hT hn
    have ex : x = JL c X * w + o := by
      apply P_inj hw hi' hx (cell_lt hl ho)
      rw [← hp, P_cell hw hc hl, a1, b1]; omega
    have ey : y = JR c X * w + o := by
      apply P_inj hw hi' hy (cell_lt hr ho)
      rw [← hq, P_cell hw hc hr, a2, b2]; omega
    rw [ex, ey]
    exact S_cons hl hr ho hcons
  have dia : (p = 0 ∧ q = 2 * (9 * w) ∧ dg c = 1) ∨ (p = 9 * w ∧ q = 3 * (9 * w) ∧ dg c = 0) →
      Rel w (9 * w) x y := by
    intro hd
    obtain ⟨hl, a1, b1, a2, b2, hcons⟩ := tab_dia c hc
    have ex : x = DU c * w + o := by
      apply P_inj hw hi' hx (cell_lt (by omega) ho)
      rw [← hp, P_cell hw hc (by omega), a1, b1]
      rcases hd with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> rw [h3] <;> omega
    have ey : y = (DU c + 18) * w + o := by
      apply P_inj hw hi' hy (cell_lt hl ho)
      rw [← hq, P_cell hw hc hl, a2, b2]
      rcases hd with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> rw [h3] <;> omega
    rw [ex, ey]
    exact S_cons (by omega) hl ho hcons
  by_cases d1 : p = Atab c (t1 c) * w ∧ q = p + 1
  · exact ⟨9 * w, by omega, feet (t1 c) (by have := tab_t c hc; omega) (Or.inl rfl) d1.1 d1.2⟩
  by_cases d2 : p = Atab c (t2 c) * w ∧ q = p + 1
  · exact ⟨9 * w, by omega, feet (t2 c) (by have := tab_t c hc; omega) (Or.inr rfl) d2.1 d2.2⟩
  by_cases d3 : (p = 0 ∧ q = 2 * (9 * w) ∧ dg c = 1) ∨ (p = 9 * w ∧ q = 3 * (9 * w) ∧ dg c = 0)
  · exact ⟨9 * w, by omega, dia d3⟩
  refine ⟨c * w + o, by omega, ?_⟩
  rw [rel_H hi', phiH_old hx, phiH_old hy, EH_eq ho, ← hp, ← hq]
  left
  have hB : BaseE (9 * w) (dg c) p q := by
    obtain ⟨b1, b2, b3⟩ := hb
    refine ⟨b1, b2, ?_⟩
    rcases b3 with b3 | b3 | b3
    · exact Or.inl b3
    · right; left; omega
    · right; right; omega
  unfold HE; right; left
  exact ⟨Or.inl ⟨DB_two hB, by omega⟩, by omega⟩

theorem cov_oo {w x y : ℕ} (hw : 1 ≤ w) (hx : x < 36 * w) (hy : y < 36 * w) (hxy : x ≠ y) :
    ∃ j < 9 * w + 1, Rel w j x y := by
  obtain ⟨i, hi, h | h⟩ := lemma1d (m := 9 * w) (by omega) (by omega : x < 4 * (9 * w))
    (by omega : y < 4 * (9 * w)) hxy
  · exact cov_oo_dir hw hi hx hy h
  · obtain ⟨j, hj, h⟩ := cov_oo_dir hw hi hy hx h
    exact ⟨j, hj, rel_symm h⟩

theorem cover {w x y : ℕ} (hw : 1 ≤ w) (hx : x < 36 * w + 3) (hy : y < 36 * w + 3) (hxy : x ≠ y) :
    ∃ j < 9 * w + 1, Rel w j x y := by
  by_cases h1 : x < 36 * w <;> by_cases h2 : y < 36 * w
  · exact cov_oo hw h1 h2 hxy
  · have e : y = 36 * w + (y - 36 * w) := by omega
    rw [e]; exact cov_lo hw h1 (by omega)
  · have e : x = 36 * w + (x - 36 * w) := by omega
    rw [e]
    obtain ⟨j, hj, h⟩ := cov_lo (X := x - 36 * w) hw h2 (by omega)
    exact ⟨j, hj, rel_symm h⟩
  · have e1 : x = 36 * w + (x - 36 * w) := by omega
    have e2 : y = 36 * w + (y - 36 * w) := by omega
    rw [e1, e2]
    exact ⟨9 * w, by omega, cov_ll (by omega) (by omega) (by omega)⟩

end OT