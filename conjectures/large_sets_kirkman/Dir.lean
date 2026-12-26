import conjectures.large_sets_kirkman.Raw
import conjectures.large_sets_kirkman.Chk

/-! Large sets on `q + 2` points from one Kirkman system on `0, ..., q - 1` and two more points `q`, `q + 1`: the systems are its `q` translates.
`ps`: the classes, each a map of order 3 (9 bits for each point); `cl`: the class of a pair; `W`: for a pair `y`, `w` the translate that has the triple `0, y, w`. -/
namespace Kirk
namespace Dir
open Chk
noncomputable section

structure Dat where
  q : ℕ
  nc : ℕ
  ps : T ℕ
  cl : T ℕ
  W : T ℕ
def Dat.v (D : Dat) : ℕ := Nat.succ (Nat.succ D.q)
/-- translation by `i` -/
def tr (q i x : ℕ) : ℕ := nm (Nat.blt x q) (Nat.mod (Nat.add x i) q) x
/-- the third point -/
def Dat.th (D : Dat) (x y : ℕ) : ℕ := (fun p => nm (Nat.beq (E p x) y) (E p y) (E p x)) (D.ps.get (E (D.cl.get x) y))
/-- the third point of `0, y` in the translate `i` -/
def Dat.w (D : Dat) (y i : ℕ) : ℕ := tr D.q i (D.th (tr D.q (Nat.sub D.q i) 0) (tr D.q (Nat.sub D.q i) y))

def Dat.ck1 (D : Dat) : Bool := D.cl.all D.v fun x r => D.ps.all D.nc fun c p =>
  (fun y => an (Nat.blt y D.v) (an (Nat.beq (E r y) c) (br (Nat.beq y x) false
    ((fun z => an (Nat.blt z D.v) (an (Nat.beq (E r z) c) (Nat.beq (E p z) x))) (E p y))))) (E p x)
def Dat.ck2 (D : Dat) : Bool := D.cl.all D.v fun x r => al D.v fun y => br (Nat.beq y x) true
  (an (Nat.blt (E r y) D.nc) ((fun p => br (Nat.beq (E p x) y) true (Nat.beq (E p y) x)) (D.ps.get (E r y))))
def Dat.ck3 (D : Dat) : Bool := D.W.all D.v fun y r => br (Nat.beq y 0) true (al D.q fun i => Nat.beq (E r (D.w y i)) i)
def Dat.ck4 (D : Dat) : Bool := D.W.all D.v fun y r => br (Nat.beq y 0) true (al D.v fun z => br (Nat.beq z 0) true (br (Nat.beq z y) true
  (an (Nat.blt (E r z) D.q) (Nat.beq (D.w y (E r z)) z))))
end

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem br_true {b x : Bool} : br b true x = true ↔ b = true ∨ x = true := by cases b <;> simp [br]
theorem br_false {b x : Bool} : br b false x = true ↔ b = false ∧ x = true := by cases b <;> simp [br]
theorem beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by rw [← Bool.not_eq_true, beq_iff]

section
variable {q : ℕ}
theorem tr_fin {i x : ℕ} (h : x < q) : tr q i x = (x + i) % q := by
  have : Nat.blt x q = true := blt_iff.mpr h
  rw [tr, this]; rfl
theorem tr_inf {i x : ℕ} (h : q ≤ x) : tr q i x = x := by
  have : Nat.blt x q = false := by rw [← Bool.not_eq_true, blt_iff]; omega
  rw [tr, this]; rfl
theorem tr_lt {i x n : ℕ} (hq : 0 < q) (hn : q ≤ n) (h : x < n) : tr q i x < n := by
  by_cases k : x < q
  · rw [tr_fin k]; exact (Nat.mod_lt _ hq).trans_le hn
  · rwa [tr_inf (by omega)]
theorem tr_tr {i j x : ℕ} (hq : 0 < q) : tr q i (tr q j x) = tr q (i + j) x := by
  by_cases k : x < q
  · rw [tr_fin k, tr_fin (Nat.mod_lt _ hq), tr_fin k, Nat.mod_add_mod]; congr 1; omega
  · rw [tr_inf (i := j) (by omega), tr_inf (by omega), tr_inf (by omega)]
theorem tr_mod {i x : ℕ} : tr q (i % q) x = tr q i x := by
  by_cases k : x < q
  · rw [tr_fin k, tr_fin k, Nat.add_mod_mod]
  · rw [tr_inf (by omega), tr_inf (by omega)]
theorem tr_congr {i j x : ℕ} (h : i % q = j % q) : tr q i x = tr q j x := by rw [← tr_mod, h, tr_mod]
theorem tr_zero {x : ℕ} : tr q 0 x = x := by
  by_cases k : x < q
  · rw [tr_fin k, Nat.add_zero, Nat.mod_eq_of_lt k]
  · rw [tr_inf (by omega)]
theorem tr_q {x : ℕ} : tr q q x = x := by rw [← tr_mod, Nat.mod_self, tr_zero]
theorem tr_inv {i x : ℕ} (h : i < q) : tr q i (tr q (q - i) x) = x := by
  rw [tr_tr (by omega), show i + (q - i) = q by omega, tr_q]
theorem tr_inv' {i x : ℕ} (h : i < q) : tr q (q - i) (tr q i x) = x := by
  rw [tr_tr (by omega), show q - i + i = q by omega, tr_q]
end

variable {D : Dat}

/-- the triple `x`, `y`, `z` of the class `c`, in this order -/
def Cy (D : Dat) (c x y z : ℕ) : Prop := E (D.ps.get c) x = y ∧ E (D.ps.get c) y = z ∧ E (D.ps.get c) z = x
theorem Cy.rot {c x y z : ℕ} (h : Cy D c x y z) : Cy D c y z x := ⟨h.2.1, h.2.2, h.1⟩
/-- the triples of the base system -/
def Bs (D : Dat) (x y z c : ℕ) : Prop := c < D.nc ∧ x < D.v ∧ y < D.v ∧ z < D.v ∧ (Cy D c x y z ∨ Cy D c y x z)
theorem Bs.s1 {x y z c : ℕ} (h : Bs D x y z c) : Bs D y x z c := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.symm⟩
theorem Bs.s2 {x y z c : ℕ} (h : Bs D x y z c) : Bs D x z y c :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.elim (fun k => .inr k.rot.rot) (fun k => .inl k.rot)⟩

theorem nx (h : D.ck1 = true) {c x : ℕ} (hc : c < D.nc) (hx : x < D.v) :
    ∃ y z, y < D.v ∧ z < D.v ∧ Cy D c x y z ∧ y ≠ x ∧ E (D.cl.get x) y = c ∧ E (D.cl.get x) z = c := by
  have := T.all_get (T.all_get h hx) hc
  simp only [an_iff, br_false, beq_iff, blt_iff, beq_false] at this
  obtain ⟨a, b, d, e, f, g⟩ := this
  exact ⟨_, _, a, e, ⟨rfl, rfl, g⟩, d, b, f⟩

theorem cy_cl (h : D.ck1 = true) {c x y z : ℕ} (hc : c < D.nc) (hx : x < D.v) (k : Cy D c x y z) :
    y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ E (D.cl.get x) y = c ∧ E (D.cl.get x) z = c := by
  obtain ⟨y', z', a, b, ⟨c1, c2, c3⟩, d, e, f⟩ := nx h hc hx
  obtain ⟨k1, k2, k3⟩ := k
  obtain rfl : y = y' := k1.symm.trans c1
  obtain rfl : z = z' := k2.symm.trans c2
  refine ⟨d, ?_, ?_, e, f⟩
  · rintro rfl; exact d (k1.symm.trans k3)
  · rintro rfl; exact d (k2.symm.trans k3)

theorem Bs.ne (h : D.ck1 = true) {x y z c : ℕ} (k : Bs D x y z c) : x ≠ y := by
  obtain ⟨a, b, d, _, e | e⟩ := k
  exacts [(cy_cl h a b e).1.symm, (cy_cl h a d e).1]

/-- class and third point are determined by a pair -/
theorem Bs.det (h : D.ck1 = true) {x y z c : ℕ} (k : Bs D x y z c) : c = E (D.cl.get x) y ∧ z = D.th x y := by
  obtain ⟨a, b, d, _, e⟩ := k
  have hc : E (D.cl.get x) y = c := by
    rcases e with e | e
    · exact (cy_cl h a b e).2.2.2.1
    · exact (cy_cl h a b e.rot).2.2.2.2
  refine ⟨hc.symm, ?_⟩
  unfold Dat.th
  rw [hc]
  rcases e with e | e
  · have : Nat.beq (E (D.ps.get c) x) y = true := beq_iff.mpr e.1
    simp only [this]; exact e.2.1.symm
  · have : Nat.beq (E (D.ps.get c) x) y = false := by
      rw [beq_false, e.2.1]; exact (cy_cl h a d e).2.1
    simp only [this]; exact e.2.1.symm

theorem bs_ex (h1 : D.ck1 = true) (h2 : D.ck2 = true) {x y : ℕ} (hx : x < D.v) (hy : y < D.v) (hn : x ≠ y) :
    Bs D x y (D.th x y) (E (D.cl.get x) y) := by
  have := al_iff.mp (T.all_get h2 hx) y hy
  simp only [an_iff, br_true, beq_iff, blt_iff] at this
  obtain ⟨hc, k⟩ := this.resolve_left (Ne.symm hn)
  have key : ∃ z, Bs D x y z (E (D.cl.get x) y) := by
    rcases k with k | k
    · obtain ⟨y', z, a, b, c, _⟩ := nx h1 hc hx
      obtain rfl : y = y' := k.symm.trans c.1
      exact ⟨z, hc, hx, hy, b, .inl c⟩
    · obtain ⟨x', z, a, b, c, _⟩ := nx h1 hc hy
      obtain rfl : x = x' := k.symm.trans c.1
      exact ⟨z, hc, hx, hy, b, .inr c⟩
  obtain ⟨z, k⟩ := key
  rwa [← (k.det h1).2]

/-- the triples of the translate `i` -/
def Tn (D : Dat) (x y z i c : ℕ) : Prop := Bs D (tr D.q (D.q - i) x) (tr D.q (D.q - i) y) (tr D.q (D.q - i) z) c

theorem v_eq : D.v = D.q + 2 := rfl

/-- translate a triple so that `x` becomes 0 -/
theorem to0 {x i t : ℕ} (hx : x < D.q) (hi : i < D.q) : tr D.q (D.q - (i + D.q - x) % D.q) (tr D.q (D.q - x) t) = tr D.q (D.q - i) t := by
  rw [tr_tr (by omega)]
  apply tr_congr
  have hq : 0 < D.q := by omega
  by_cases h : x ≤ i
  · rw [show (i + D.q - x) % D.q = i - x by
      rw [show i + D.q - x = i - x + D.q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    rw [show D.q - (i - x) + (D.q - x) = D.q - i + D.q by omega, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (by omega : i + D.q - x < D.q)]
    congr 1; omega

theorem un0 (h1 : D.ck1 = true) (h3 : D.ck3 = true) {x y z i c : ℕ} (hx : x < D.q) (hy : y < D.v) (hxy : x ≠ y) (hi : i < D.q)
    (k : Tn D x y z i c) : E (D.W.get (tr D.q (D.q - x) y)) (tr D.q (D.q - x) z) = (i + D.q - x) % D.q := by
  have hq : 0 < D.q := by omega
  set i0 := (i + D.q - x) % D.q with e0
  have hi0 : i0 < D.q := Nat.mod_lt _ hq
  have x0 : tr D.q (D.q - x) x = 0 := by rw [tr_fin hx, show x + (D.q - x) = D.q by omega, Nat.mod_self]
  have hy0 : tr D.q (D.q - x) y ≠ 0 := by
    intro h
    apply hxy
    rw [← tr_inv (x := x) hx, ← tr_inv (x := y) hx, h, x0]
  have := T.all_get h3 (tr_lt (i := D.q - x) hq (by rw [v_eq]; omega) hy)
  simp only [br_true, beq_iff, al_iff] at this
  have h := this.resolve_left hy0 i0 hi0
  have w : D.w (tr D.q (D.q - x) y) i0 = tr D.q (D.q - x) z := by
    have k' := k
    unfold Tn at k'
    rw [← to0 hx hi, ← to0 (t := y) hx hi, ← to0 (t := z) hx hi, x0, ← e0] at k'
    unfold Dat.w
    change tr D.q i0 (D.th (tr D.q (D.q - i0) 0) (tr D.q (D.q - i0) (tr D.q (D.q - x) y))) = _
    rw [← (k'.det h1).2, tr_inv hi0]
  rwa [w] at h

theorem back {x i j : ℕ} (hx : x < D.q) (hi : i < D.q) (hj : j < D.q) (h : (i + D.q - x) % D.q = (j + D.q - x) % D.q) : i = j := by
  have f : ∀ i < D.q, (i + D.q - x) % D.q = if x ≤ i then i - x else i + D.q - x := by
    intro i hi
    split_ifs with h
    · rw [show i + D.q - x = i - x + D.q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [f i hi, f j hj] at h
  split_ifs at h <;> omega

theorem ex0 (h1 : D.ck1 = true) (h2 : D.ck2 = true) (h4 : D.ck4 = true) {x y z : ℕ} (hx : x < D.q) (hy : y < D.v) (hz : z < D.v)
    (a : x ≠ y) (b : x ≠ z) (d : y ≠ z) : ∃ i c, i < D.q ∧ c < D.nc ∧ Tn D x y z i c := by
  have hq : 0 < D.q := by omega
  have hv : D.q ≤ D.v := by rw [v_eq]; omega
  have x0 : tr D.q (D.q - x) x = 0 := by rw [tr_fin hx, show x + (D.q - x) = D.q by omega, Nat.mod_self]
  have inj : ∀ {s t}, tr D.q (D.q - x) s = tr D.q (D.q - x) t → s = t := fun {s t} h => by
    rw [← tr_inv (x := s) hx, ← tr_inv (x := t) hx, h]
  have := T.all_get h4 (tr_lt (i := D.q - x) hq hv hy)
  simp only [br_true, beq_iff, al_iff, an_iff, blt_iff] at this
  have h := this.resolve_left (fun h => a (inj (x0.trans h.symm))) _ (tr_lt (i := D.q - x) hq hv hz)
  obtain ⟨hi0, w⟩ := (h.resolve_left (fun h => b (inj (x0.trans h.symm)))).resolve_left (fun h => d (inj h.symm))
  generalize hi : E (D.W.get (tr D.q (D.q - x) y)) (tr D.q (D.q - x) z) = i0 at hi0 w
  have w : tr D.q i0 (D.th (tr D.q (D.q - i0) 0) (tr D.q (D.q - i0) (tr D.q (D.q - x) y))) = tr D.q (D.q - x) z := w
  have hx' : (0 : ℕ) < D.v := by omega
  have inj0 : tr D.q (D.q - i0) 0 ≠ tr D.q (D.q - i0) (tr D.q (D.q - x) y) := fun h => a (inj (by
    rw [x0, ← tr_inv (x := 0) hi0, h, tr_inv hi0]))
  have k := bs_ex h1 h2 (tr_lt (i := D.q - i0) hq hv hx') (tr_lt (i := D.q - i0) hq hv (tr_lt (i := D.q - x) hq hv hy)) inj0
  have e : (i0 + x) % D.q + D.q - x = i0 + D.q ∨ (i0 + x) % D.q + D.q - x = i0 := by
    by_cases h : i0 + x < D.q
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have e2 : ((i0 + x) % D.q + D.q - x) % D.q = i0 := by
    rcases e with e | e <;> rw [e]
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
    · rw [Nat.mod_eq_of_lt hi0]
  have hi' : (i0 + x) % D.q < D.q := Nat.mod_lt _ hq
  refine ⟨(i0 + x) % D.q, _, hi', k.1, ?_⟩
  have w' : D.th (tr D.q (D.q - i0) 0) (tr D.q (D.q - i0) (tr D.q (D.q - x) y)) = tr D.q (D.q - i0) (tr D.q (D.q - x) z) := by
    rw [← w, tr_inv' hi0]
  rw [w'] at k
  unfold Tn
  rw [← to0 hx hi', ← to0 (t := y) hx hi', ← to0 (t := z) hx hi', x0, e2]
  exact k

theorem L_of {n : ℕ} (hn : 1 ≤ n) (hq : D.q = 6 * n + 1) (hc : D.nc = 3 * n + 1) (h1 : D.ck1 = true) (h2 : D.ck2 = true)
    (h3 : D.ck3 = true) (h4 : D.ck4 = true) : L n := by
  have q0 : 0 < D.q := by omega
  have hv : D.q ≤ D.v := by rw [v_eq]; omega
  have inj : ∀ {i s t : ℕ}, i < D.q → tr D.q (D.q - i) s = tr D.q (D.q - i) t → s = t := fun {i s t} hi h => by
    rw [← tr_inv (x := s) hi, ← tr_inv (x := t) hi, h]
  have s1 : ∀ {x y z i c}, Tn D x y z i c → Tn D y x z i c := fun h => Bs.s1 h
  have s2 : ∀ {x y z i c}, Tn D x y z i c → Tn D x z y i c := fun h => Bs.s2 h
  have ne : ∀ {x y z i c}, Tn D x y z i c → x ≠ y := fun h e => h.ne h1 (by rw [e])
  have fin3 : ∀ {x y z : ℕ}, x < D.v → y < D.v → z < D.v → x ≠ y → x ≠ z → y ≠ z → x < D.q ∨ y < D.q ∨ z < D.q := by
    intro x y z; rw [v_eq]; omega
  have un : ∀ {x y z i c i' c'}, x < D.v → y < D.v → z < D.v → i < D.q → i' < D.q → Tn D x y z i c → Tn D x y z i' c' → i = i' := by
    intro x y z i c i' c' hx hy hz hi hi' k k'
    have go : ∀ {x y z}, x < D.q → y < D.v → Tn D x y z i c → Tn D x y z i' c' → i = i' := fun {x y z} hx hy k k' =>
      back hx hi hi' ((un0 h1 h3 hx hy (ne k) hi k).symm.trans (un0 h1 h3 hx hy (ne k) hi' k'))
    rcases fin3 hx hy hz (ne k) (ne (s2 k)) (ne (s2 (s1 k))) with h | h | h
    · exact go h hy k k'
    · exact go h hx (s1 k) (s1 k')
    · exact go h hx (s1 (s2 k)) (s1 (s2 k'))
  have R : Raw (Fin D.v) (Fin D.q) (Fin D.nc) (fun x y z i c => Tn D x y z i c) := {
    sw1 := s1
    sw2 := s2
    ne := fun h e => ne h (congrArg Fin.val e)
    ex := fun {x y z} a b c => by
      have a' := Fin.val_ne_of_ne a
      have b' := Fin.val_ne_of_ne b
      have c' := Fin.val_ne_of_ne c
      rcases fin3 x.2 y.2 z.2 a' b' c' with h | h | h
      · obtain ⟨i, c, hi, hc, k⟩ := ex0 h1 h2 h4 h y.2 z.2 a' b' c'
        exact ⟨⟨i, hi⟩, ⟨c, hc⟩, k⟩
      · obtain ⟨i, c, hi, hc, k⟩ := ex0 h1 h2 h4 h x.2 z.2 a'.symm c' b'
        exact ⟨⟨i, hi⟩, ⟨c, hc⟩, s1 k⟩
      · obtain ⟨i, c, hi, hc, k⟩ := ex0 h1 h2 h4 h x.2 y.2 b'.symm c'.symm a'
        exact ⟨⟨i, hi⟩, ⟨c, hc⟩, s2 (s1 k)⟩
    un := fun {x y z i c i' c'} k k' => by
      have e := un x.2 y.2 z.2 i.2 i'.2 k k'
      obtain rfl := Fin.ext e
      exact ⟨rfl, Fin.ext ((Bs.det h1 k).1.trans (Bs.det h1 k').1.symm)⟩
    pex := fun {x y} i a => by
      have k := bs_ex (D := D) (x := tr D.q (D.q - i) x) (y := tr D.q (D.q - i) y) h1 h2 (tr_lt (i := D.q - i) q0 hv x.2) (tr_lt (i := D.q - i) q0 hv y.2) (fun h => a (Fin.ext (inj i.2 h)))
      refine ⟨⟨tr D.q i (D.th (tr D.q (D.q - i) x) (tr D.q (D.q - i) y)), tr_lt q0 hv k.2.2.2.1⟩, ⟨_, k.1⟩, ?_⟩
      change Bs D _ _ (tr D.q (D.q - i) (tr D.q i _)) _
      rw [tr_inv' i.2]; exact k
    pun := fun {x y z z' i c c'} k k' => Fin.ext (inj i.2 ((Bs.det h1 k).2.trans (Bs.det h1 k').2.symm))
    cex := fun x i c => by
      obtain ⟨y, z, a, b, k, _⟩ := nx h1 c.2 (tr_lt (i := D.q - i) q0 hv x.2)
      refine ⟨⟨tr D.q i y, tr_lt q0 hv a⟩, ⟨tr D.q i z, tr_lt q0 hv b⟩, ?_⟩
      change Bs D _ (tr D.q (D.q - i) (tr D.q i _)) (tr D.q (D.q - i) (tr D.q i _)) _
      rw [tr_inv' i.2, tr_inv' i.2]
      exact ⟨c.2, tr_lt q0 hv x.2, a, b, .inl k⟩
    cun := fun {x y z y' z' i c} k k' => by
      have key : ∀ {x y z y' z' c}, Bs D x y z c → Bs D x y' z' c → y' = y ∨ y' = z := by
        intro x y z y' z' c ⟨_, _, _, _, k⟩ ⟨_, _, _, _, k'⟩
        rcases k with ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> rcases k' with ⟨a', b', d'⟩ | ⟨a', b', d'⟩
        · exact .inl (a'.symm.trans a)
        · exact .inr (by rw [← d', ← b', a, b])
        · exact .inr (a'.symm.trans b)
        · exact .inl (by rw [← d', ← b', b, d])
      exact (key k k').imp (fun h => Fin.ext (inj i.2 h)) (fun h => Fin.ext (inj i.2 h)) }
  exact R.L hn (by rw [Nat.card_eq_fintype_card, Fintype.card_fin, v_eq]; omega) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin, hq])
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin, hc])
end Dir
end Kirk
