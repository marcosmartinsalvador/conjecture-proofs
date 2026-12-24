import conjectures.meir_moser_squares.SoundGrid2

/-!
**The checker is right, part 9**: the strips of a grid.
-/

namespace MeirMoser.Check

open Finset

variable {C : ℕ → ℝ} {r : ℕ}

theorem ssum_anti {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) (q : ℕ) : ssum n q r ≤ ssum m q r :=
  sum_le_sum fun t _ => one_div_le_one_div_of_le (by have : 0 < m + t * r := by omega
                                                     exact_mod_cast this) (by exact_mod_cast (by omega : m + t * r ≤ n + t * r))

theorem rowS_cons (n q : ℕ) (z : ℝ) (l : Bl) (i : ℕ) : rowS r ((n, q, z) :: l) i = rowS r l i + ssum (n + i) q r := rfl

theorem rowS_nil (i : ℕ) : rowS r [] i = 0 := rfl

theorem rowS_nonneg (i : ℕ) : ∀ l : Bl, 0 ≤ rowS r l i
  | [] => le_rfl
  | (n, q, z) :: l => by rw [rowS_cons]; exact add_nonneg (rowS_nonneg i l) (ssum_nonneg _ _ _)

theorem rowS_anti {i j : ℕ} (h : i ≤ j) {l : Bl} : BlOk r l → rowS r l j ≤ rowS r l i := by
  induction l with
  | nil => intro _; rw [rowS_nil, rowS_nil]
  | cons x l ih =>
    obtain ⟨n, q, z⟩ := x
    intro ok
    rw [rowS_cons, rowS_cons]
    have h1 : 1 ≤ n + i := by have := ok.2.1; omega
    exact add_le_add (ih ok.1) (ssum_anti h1 (Nat.add_le_add_left h n) q)

theorem rsum_near {H : ℝ} (hr : 1 ≤ r) (i : ℕ) : ∀ {l : Bl}, BlOk r l → Fits r H l → Near (l.length * E0) (rsum r (up l) i) (rowS r l i)
  | [], _, _ => by
    have : Near 0 0 0 := Near.zero
    rw [List.length_nil, Nat.zero_mul]; exact this
  | (n, q, z) :: l, ok, ft => by
    have h1 := rsum_near hr i ok.1 fun n q z h => ft n q z (List.mem_cons_of_mem _ h)
    have h2 : Near E0 (sum (n + i) q r) (ssum (n + i) q r) := by
      rw [sum_eq]; exact sumV_near (by have := ok.2.1; omega) hr (ft n q z List.mem_cons_self).2.2
    have h3 := h1.add h2
    rw [rowS_cons, List.length_cons, Nat.succ_mul]
    exact h3

theorem col_mono {l : Bl} (ok : BlOk r l) {i j : ℕ} (h : i ≤ j) : col r l i ≤ col r l j :=
  monotone_nat_of_le_succ (fun j => (Nat.le_add_right _ r).trans (col_grow ok j)) h

theorem col_le_fin {l : Bl} (ok : BlOk r l) {j : ℕ} (h : j < ncol l) : col r l j + r ≤ fin' r l := by
  rw [← col_fin ok (by omega)]; exact Nat.add_le_add_right (col_mono ok (by omega)) r

/-- Neighbouring rows differ by at least `c / pe^2`. -/
theorem rowS_step {l : Bl} (ok : BlOk r l) {i : ℕ} (hi : i + 1 < r) :
    (ncol l : ℝ) / ((fin' r l : ℝ) * fin' r l) ≤ rowS r l i - rowS r l (i + 1) := by
  rw [rowS_eq, rowS_eq]
  unfold rsF
  rw [← sum_sub_distrib, ← range_eq_Ico]
  have : ∀ v ∈ range (ncol l), 1 / ((fin' r l : ℝ) * fin' r l) ≤ 1 / ((col r l v + i : ℕ) : ℝ) - 1 / ((col r l v + (i + 1) : ℕ) : ℝ) := fun v hv => by
    have h0 := col_pos ok
    have h1 := col_mono ok (Nat.zero_le v)
    have h2 := col_le_fin ok (mem_range.1 hv)
    generalize col r l v = a at *
    have h3 : (0 : ℝ) < ((a + i : ℕ) : ℝ) := by have : 0 < a + i := by omega
                                                exact_mod_cast this
    have h4 : (0 : ℝ) < ((a + (i + 1) : ℕ) : ℝ) := by positivity
    have h5 : ((a + i : ℕ) : ℝ) ≤ fin' r l := by exact_mod_cast (by omega)
    have h6 : ((a + (i + 1) : ℕ) : ℝ) ≤ fin' r l := by exact_mod_cast (by omega)
    have e : 1 / ((a + i : ℕ) : ℝ) - 1 / ((a + (i + 1) : ℕ) : ℝ) = 1 / (((a + i : ℕ) : ℝ) * ((a + (i + 1) : ℕ) : ℝ)) := by
      rw [div_sub_div _ _ h3.ne' h4.ne']; congr 1; push_cast; ring
    rw [e]
    exact one_div_le_one_div_of_le (mul_pos h3 h4) (mul_le_mul h5 h6 h4.le (h3.le.trans h5))
  calc (ncol l : ℝ) / ((fin' r l : ℝ) * fin' r l) = ∑ _v ∈ range (ncol l), 1 / ((fin' r l : ℝ) * fin' r l) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := sum_le_sum this

/-- The heights of the strips. -/
noncomputable def sH (r : ℕ) (Y : ℝ) (l : Bl) (i : ℕ) : ℝ := if i + 1 = r then Y - hsum (col r l 0) (r - 1) else 1 / ((col r l 0 + i : ℕ) : ℝ)

theorem first_fits {H : ℝ} : ∀ {l : Bl}, l ≠ [] → BlOk r l → Fits r H l → hsum (col r l 0) r ≤ H
  | [], h, _, _ => absurd rfl h
  | (n, q, z) :: l, _, ok, ft => by
    by_cases hl : l = []
    · subst hl
      have e : col r [(n, q, z)] 0 = n + 0 * r := col_ge n q z [] 0
      rw [e, Nat.zero_mul, Nat.add_zero]
      have := ft n q z List.mem_cons_self
      exact this.1.trans this.2.1
    · rw [col_lt (ncol_pos ok.1 hl)]
      exact first_fits hl ok.1 fun n q z h => ft n q z (List.mem_cons_of_mem _ h)

theorem sH_pos {H : ℝ} {l : Bl} (hr : 1 ≤ r) (hl : l ≠ []) (ok : BlOk r l) (ft : Fits r H l) (i : ℕ) : 0 < sH r H l i := by
  have h0 := col_pos ok
  unfold sH
  split_ifs
  · have := first_fits hl ok ft
    obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
    rw [hsum_succ] at this
    rw [Nat.add_sub_cancel]
    have h1 : (0 : ℝ) < ((col (R + 1) l 0 + R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < col (R + 1) l 0 + R)
    have := one_div_pos.2 h1
    linarith
  · have h1 : (0 : ℝ) < ((col r l 0 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < col r l 0 + i)
    exact one_div_pos.2 h1

theorem mv_fams_swap : ∀ (k : ℕ) (W H : ℕ → ℝ), Mv (fams k W H) ∅ (fams k H W) := by
  intro k
  induction k with
  | zero => intro W H; exact Mv.refl _
  | succ k ih => intro W H; rw [fams_succ, fams_succ]; simpa using (mv_swap (W 0) (H 0)).par (ih _ _) (by simp)

/-- Strips as boxes of their own. -/
theorem sbx_sound {X lh e a₀ : ℕ} {Xr H : ℝ} {l : Bl} (hr : 1 ≤ r) (hl : l ≠ []) (ok : BlOk r l) (ft : Fits r H l) (ha : a₀ = col r l 0)
    (hX : ∀ i, Near e (X - rsum r (up l) i) (Xr - rowS r l i)) (hX0 : rowS r l 0 ≤ Xr) (hlh : Near e lh (H - hsum a₀ (r - 1))) (he : 1 ≤ e) :
    ∀ (k i : ℕ) (s : Stk) (S : Multiset (ℝ × ℝ)), i + k = r → StkR s S →
      StkR (sbx X lh e r a₀ (up l) k i s) (fams k (fun t => Xr - rowS r l (i + t)) (fun t => sH r H l (i + t)) + S) := by
  intro k
  induction k with
  | zero => intro i s S _ hs; rw [fams_zero, zero_add]; exact hs
  | succ k ih =>
    intro i s S hik hs
    have hs1 : StkR (Stk.box (X - rsum r (up l) i) (bn (Nat.beq k 0) lh (inv (a₀ + i))) e s) ((Xr - rowS r l i, sH r H l i) ::ₘ S) := by
      refine ⟨_, _, S, hX i, ?_, by linarith [rowS_anti (Nat.zero_le i) ok], (sH_pos hr hl ok ft i).le, hs, rfl⟩
      rw [bn_eq]
      unfold sH
      split_ifs with h1 h2 h2
      · rw [← ha]; exact hlh
      · rw [beq_iff] at h1; omega
      · rw [beq_iff] at h1; omega
      · rw [ha]; exact (inv_near (by have := col_pos ok; omega)).mono he
    have c2 := ih (i + 1) _ _ (by omega) hs1
    show StkR (sbx X lh e r a₀ (up l) k (i + 1) (Stk.box (X - rsum r (up l) i) (bn (Nat.beq k 0) lh (inv (a₀ + i))) e s)) _
    convert c2 using 1
    rw [fams_succ]
    have e1 : ∀ t, i + 1 + t = i + (t + 1) := fun t => by ring
    simp only [e1, Nat.add_zero]
    rw [← Multiset.singleton_add]; abel

theorem strp_D {V K M W w P c : ℝ} (hK : 0 < K) (hM : 0 < M) (hP : 0 ≤ P) (hc : 0 < c) (hV : V = K * M) (h1 : W ≤ w * K) :
    W / V * P / c ≤ 16 * (w * P / (c * (16 * M))) := by
  rw [hV]
  calc W / (K * M) * P / c ≤ (w * K) / (K * M) * P / c := by gcongr
    _ = 16 * (w * P / (c * (16 * M))) := by field_simp

/-- The strips become rows. -/
theorem strp_sound {c : ℕ → ℕ → List ℕ → ℕ → Tr → Bool} {md X e₀ e W A cur V B : ℕ} {tp : List ℕ} {tr : Tr} {L : Ld} {Xr H : ℝ} {Rw E : Multiset (ℝ × ℝ)}
    {l : Bl} (hX : Near e₀ X Xr) (he : e = e₀ + (B + 1) * E0) (hB1 : l.length = B) (hB : B ≤ 512) (hr : 1 ≤ r) (hl : l ≠ []) (ok : BlOk r l) (ft : Fits r H l)
    (hW : ∀ i < r, U * sH r H l i ≤ W) (hL : TrOk tr L) (hBk : Bk C Rw E A V L)
    (hc : strp c md r X e (fin' r l) (ncol l) (up l) W (X + e - rsum r (up l) (r - 1)) A cur tp V tr = true) :
    ∃ A' cur' tp' V' tr' L', c A' cur' tp' V' tr' = true ∧ TrOk tr' L' ∧ Bk C (Rw + fams r (sH r H l) (fun i => Xr - rowS r l i)) E A' V' L' := by
  have hc0 := ncol_pos ok hl
  have hpe : 0 < fin' r l := by have := col_le_fin ok hc0; omega
  have hc' : lds md (rsum r (up l)) 1 (X - e) (2 * e) (W / P52 + 1) r 0 (fin' r l * fin' r l) (ncol l)
      ((W / 2 ^ 40 + 1) * (fin' r l * fin' r l) / ncol l / 2 ^ 60 + 1) (X - (e + rsum r (up l) 0)) (X + e - rsum r (up l) (r - 1)) V tr
      (c (A + r * (X + e - rsum r (up l) (r - 1)))) cur tp = true := hc
  have near : ∀ t < r, LO ≤ X - (e + rsum r (up l) 0) → ((X - (e + rsum r (up l) 0) : ℕ) : ℝ) ≤ U * (Xr - rowS r l t) ∧
      U * (Xr - rowS r l t) ≤ ((X + e - rsum r (up l) (r - 1) : ℕ) : ℝ) ∧ 1 ≤ X - e - rsum r (up l) (0 + t * 1) ∧
      ((X - e - rsum r (up l) (0 + t * 1) : ℕ) : ℝ) ≤ U * (Xr - rowS r l t) ∧
      U * (Xr - rowS r l t) ≤ ((X - e - rsum r (up l) (0 + t * 1) + 2 * e : ℕ) : ℝ) := fun t ht h1 => by
    rw [Nat.zero_add, Nat.mul_one]
    have b0 := rsum_near hr 0 ok ft
    have b1 := rsum_near hr t ok ft
    have b2 := rsum_near hr (r - 1) ok ft
    rw [hB1] at b0 b1 b2
    have m1 := mul_le_mul_of_nonneg_left (rowS_anti (Nat.zero_le t) ok) U_pos.le
    have m2 := mul_le_mul_of_nonneg_left (rowS_anti (show t ≤ r - 1 by omega) ok) U_pos.le
    have z1 := hX.lo; have z2 := hX.hi
    have c0 := b0.lo; have c0' := b0.hi; have c1 := b1.lo; have c1' := b1.hi; have c2 := b2.lo; have c2' := b2.hi
    have hBE : 2 * (B * E0) + 1 ≤ LO := by
      have := Nat.mul_le_mul_right E0 hB
      have : 2 * (512 * E0) + 1 ≤ LO := by norm_num [E0, LO]
      omega
    have he' : e₀ + B * E0 ≤ e := by rw [he, Nat.succ_mul]; omega
    generalize B * E0 = f at *
    have he'' : (e₀ : ℝ) + f ≤ e := by exact_mod_cast he'
    have hcs : rsum r (up l) t ≤ rsum r (up l) 0 + 2 * f := by
      have : (rsum r (up l) t : ℝ) ≤ rsum r (up l) 0 + 2 * f := by linarith
      exact_mod_cast this
    generalize rsum r (up l) 0 = s0 at *
    generalize rsum r (up l) t = st at *
    generalize rsum r (up l) (r - 1) = sr at *
    have k1 : e + s0 ≤ X := by omega
    have k2 : st ≤ X - e := by omega
    refine ⟨?_, ?_, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub k1, mul_sub]; push_cast; linarith
    · have : ((X + e : ℕ) : ℝ) ≤ ((X + e - sr : ℕ) : ℝ) + sr := by exact_mod_cast (by omega)
      rw [mul_sub]; push_cast at this; linarith
    · rw [Nat.cast_sub k2, Nat.cast_sub (by omega), mul_sub]; linarith
    · rw [Nat.cast_add, Nat.cast_sub k2, Nat.cast_sub (by omega), mul_sub]; push_cast; linarith
  have hLO : LO ≤ X - (e + rsum r (up l) 0) := by
    unfold lds at hc'; rw [br_and, ble_iff] at hc'; exact hc'.1
  have hc0' : (0 : ℝ) < ncol l := by exact_mod_cast hc0
  have hpe' : (0 : ℝ) < fin' r l := by exact_mod_cast hpe
  obtain ⟨c1, c2, cur', tp', v, tr', L', hc, hL2, hL3⟩ := lds_sound (W := sH r H l) (H := fun t => Xr - rowS r l t) (w := W / U)
    hL hr (Nat.mul_pos hpe hpe) hc0 (fun t _ => (sH_pos hr hl ok ft t).le) (fun t ht => by rw [le_div_iff₀ U_pos, mul_comm]; exact hW t ht)
    (by have := U_pos; positivity) (by
      rw [div_le_div_iff₀ U_pos P44_pos, P52_eq, mul_comm (P44 : ℝ), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ P44_pos.le
      have := (lt_div_succ W P52 (by norm_num [P52])).le
      rwa [div_le_iff₀ P52_pos] at this)
    (fun t ht => ⟨(near t ht hLO).1, (near t ht hLO).2.1⟩) (fun t ht => by
      have := rowS_step ok ht
      rw [Nat.cast_mul]; linarith) (by
      have h1 := (lt_div_succ W (2 ^ 40) (by norm_num)).le
      generalize W / 2 ^ 40 + 1 = w1 at h1 ⊢
      have h2 := (lt_div_succ (w1 * (fin' r l * fin' r l)) (ncol l * 2 ^ 60) (by positivity)).le
      rw [← Nat.div_div_eq_div_mul] at h2
      generalize w1 * (fin' r l * fin' r l) / ncol l / 2 ^ 60 + 1 = D at h2 ⊢
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
      rw [Nat.cast_mul (fin' r l)]
      refine strp_D (w := (w1 : ℝ)) (K := 2 ^ 40) (M := 2 ^ 56) (by positivity) (by positivity) (by positivity) hc0' (by rw [U_eq]; norm_num) ?_ |>.trans (le_of_eq ?_)
      · rwa [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at h1
      · rw [Nat.cast_mul w1, Nat.cast_mul (fin' r l), Nat.cast_mul (ncol l), Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) * 2 ^ 56 = 2 ^ 60 by norm_num])
    (fun _ _ t ht => (near t ht hLO).2.2) hc'
  refine ⟨_, cur', tp', _, tr', _, hc, hL2, hBk.rows (fun r' hr' => ?_) ?_ hL3⟩
  · unfold fams at hr'
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hr'
    obtain ⟨g1, g2, _⟩ := near t (Multiset.mem_range.1 ht) hLO
    exact ⟨sH_pos hr hl ok ft t, LO_le g1 c1, TT_le g2 c2⟩
  · generalize X + e - rsum r (up l) (r - 1) = hi at *
    have := fams_sum_le (k := r) (W := sH r H l) (H := fun t => Xr - rowS r l t) (x := hi / U) fun t ht => by
      rw [le_div_iff₀ U_pos, mul_comm]; exact (near t ht hLO).2.1
    have := mul_le_mul_of_nonneg_left this U_pos.le
    refine this.trans (le_of_eq ?_)
    have := U_pos.ne'
    rw [Nat.cast_mul r hi]; field_simp

end MeirMoser.Check
