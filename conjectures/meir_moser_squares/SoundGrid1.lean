import conjectures.meir_moser_squares.GridForm
import conjectures.meir_moser_squares.SoundSquares

/-!
**The checker is right, part 7**: the blocks of a grid and their tops.
-/

namespace MeirMoser.Check

open Finset

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ} {r : ℕ}

theorem csum_near {n : ℕ} (hn : 1 ≤ n) (hr : r ≤ 2 ^ 28) : Near E0 (csum r n) (hsum n r) := by
  unfold csum; rw [sum_eq, ← ssum_one]; exact sumV_near hn le_rfl hr

theorem hsum_anti {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) (k : ℕ) : hsum n k ≤ hsum m k :=
  sum_le_sum fun i _ => one_div_le_one_div_of_le (by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                                     positivity) (by exact_mod_cast (by omega : m + i ≤ n + i))

/-- Two neighbouring columns differ by at least `r^2 / m^2`. -/
theorem hsum_step {n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 * r ≤ m) : (r : ℝ) * r / (m * m) ≤ hsum n r - hsum (n + r) r := by
  unfold hsum
  rw [← sum_sub_distrib]
  have : ∀ u ∈ range r, (r : ℝ) / (m * m) ≤ 1 / ((n + u : ℕ) : ℝ) - 1 / ((n + r + u : ℕ) : ℝ) := fun u hu => by
    have hu := mem_range.1 hu
    have h1 : (0 : ℝ) < ((n + u : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + r + u : ℕ) : ℝ) := by positivity
    have h3 : ((n + u : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega)
    have h4 : ((n + r + u : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega)
    have e : 1 / ((n + u : ℕ) : ℝ) - 1 / ((n + r + u : ℕ) : ℝ) = r / (((n + u : ℕ) : ℝ) * ((n + r + u : ℕ) : ℝ)) := by
      rw [div_sub_div _ _ h1.ne' h2.ne']; congr 1; push_cast; ring
    rw [e]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) (mul_pos h1 h2) (mul_le_mul h3 h4 h2.le (h1.le.trans h3))
  calc (r : ℝ) * r / (m * m) = ∑ _u ∈ range r, (r : ℝ) / (m * m) := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc]
    _ ≤ _ := sum_le_sum this

theorem fams_sum_le {k : ℕ} {W H : ℕ → ℝ} {x : ℝ} (h : ∀ t < k, H t ≤ x) : ((fams k W H).map Prod.snd).sum ≤ k * x := by
  unfold fams
  rw [Multiset.map_map]
  calc _ = ∑ t ∈ range k, H t := rfl
    _ ≤ ∑ _t ∈ range k, x := sum_le_sum fun t ht => h t (mem_range.1 ht)
    _ = k * x := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The tops of a block become rows. -/
theorem top_sound {c : ℕ → ℕ → List ℕ → ℕ → Tr → Bool} {md n q ce e A cur V : ℕ} {tp : List ℕ} {tr : Tr} {L : Ld} {Z : ℝ} {Rw E : Multiset (ℝ × ℝ)}
    (hZ : Near e ce Z) (hn : 1 ≤ n) (hq : 1 ≤ q) (hr : 1 ≤ r) (hr2 : r ≤ 2 ^ 28) (hL : TrOk tr L) (hB : Bk C Rw E A V L)
    (hc : top c md n (n + q * r) r q ce (e + E0) (topH r (n + q * r) ce (e + E0)) A cur tp V tr = true) :
    ∃ A' cur' tp' V' tr' L', c A' cur' tp' V' tr' = true ∧ TrOk tr' L' ∧ Bk C (Rw + topF r n q Z) E A' V' L' := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hc' : lds md (csum r) r (ce - (e + E0)) (2 * (e + E0)) (P44 / n + 1) q n ((n + q * r) * (n + q * r)) (r * r)
      ((n + q * r) * (n + q * r) / (16 * (n * (r * r))) + 1) (ce - (e + E0 + csum r n)) (topH r (n + q * r) ce (e + E0)) V tr
      (c (A + q * topH r (n + q * r) ce (e + E0))) cur tp = true := hc
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hhi : topH r (n + (q' + 1) * r) ce (e + E0) = ce + (e + E0) - csum r (n + q' * r) := by
    show ce + (e + E0) - csum r (n + (q' + 1) * r - r) = _
    rw [show n + (q' + 1) * r - r = n + q' * r by rw [Nat.succ_mul]; omega]
  generalize topH r (n + (q' + 1) * r) ce (e + E0) = hi at *
  have hE0 : 2 * E0 + 1 ≤ LO := by norm_num [E0, LO]
  have near : ∀ t < q' + 1, LO ≤ ce - (e + E0 + csum r n) → ((ce - (e + E0 + csum r n) : ℕ) : ℝ) ≤ U * (Z - hsum (n + t * r) r) ∧
      U * (Z - hsum (n + t * r) r) ≤ (hi : ℝ) ∧ 1 ≤ ce - (e + E0) - csum r (n + t * r) ∧
      ((ce - (e + E0) - csum r (n + t * r) : ℕ) : ℝ) ≤ U * (Z - hsum (n + t * r) r) ∧
      U * (Z - hsum (n + t * r) r) ≤ ((ce - (e + E0) - csum r (n + t * r) + 2 * (e + E0) : ℕ) : ℝ) := fun t ht h1 => by
    have b0 := csum_near (r := r) hn hr2
    have b1 := csum_near (r := r) (n := n + t * r) (by omega) hr2
    have b2 := csum_near (r := r) (n := n + q' * r) (by omega) hr2
    have hle : n + t * r ≤ n + q' * r := by have := Nat.mul_le_mul_right r (show t ≤ q' by omega); omega
    have m1 := mul_le_mul_of_nonneg_left (hsum_anti hn (show n ≤ n + t * r by omega) r) U_pos.le
    have m2 := mul_le_mul_of_nonneg_left (hsum_anti (show 1 ≤ n + t * r by omega) hle r) U_pos.le
    have z1 := hZ.lo; have z2 := hZ.hi
    have c0 := b0.lo; have c0' := b0.hi; have c1 := b1.lo; have c1' := b1.hi; have c2 := b2.lo; have c2' := b2.hi
    -- the sum of a later column is not much larger
    have hcs : csum r (n + t * r) ≤ csum r n + 2 * E0 := by
      have : (csum r (n + t * r) : ℝ) ≤ csum r n + 2 * E0 := by linarith
      exact_mod_cast this
    have k1 : e + E0 + csum r n ≤ ce := by omega
    have k2 : csum r (n + t * r) ≤ ce - (e + E0) := by omega
    refine ⟨?_, ?_, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub k1, mul_sub]; push_cast; linarith
    · rw [hhi]
      have : ((ce + (e + E0) : ℕ) : ℝ) ≤ ((ce + (e + E0) - csum r (n + q' * r) : ℕ) : ℝ) + csum r (n + q' * r) := by exact_mod_cast (by omega)
      rw [mul_sub]; push_cast at this; linarith
    · rw [Nat.cast_sub k2, Nat.cast_sub (by omega), mul_sub]; push_cast; linarith
    · rw [Nat.cast_add, Nat.cast_sub k2, Nat.cast_sub (by omega), mul_sub]; push_cast; linarith
  have hLO : LO ≤ ce - (e + E0 + csum r n) := by
    unfold lds at hc'; rw [br_and, ble_iff] at hc'; exact hc'.1
  have hrr : 0 < r * r := Nat.mul_pos hr hr
  obtain ⟨c1, c2, cur', tp', v, tr', L', hc, hL2, hL3⟩ := lds_sound (W := fun t => 1 / ((n + t * r + (r - 1) : ℕ) : ℝ)) (H := fun t => Z - hsum (n + t * r) r) (w := 1 / n)
    hL hq (Nat.mul_pos (by omega) (by omega)) hrr (fun t _ => by positivity) (fun t _ => one_div_le_one_div_of_le hn0 (by exact_mod_cast (by omega : n ≤ n + t * r + (r - 1))))
    (by positivity) (wt_ok hn le_rfl) (fun t ht => ⟨(near t ht hLO).1, (near t ht hLO).2.1⟩) (fun t ht => by
      have h2 : n + t * r + 2 * r ≤ n + (q' + 1) * r := by
        have := Nat.mul_le_mul_right r (show t + 2 ≤ q' + 1 by omega)
        rw [Nat.add_mul] at this; omega
      have := hsum_step (r := r) (n := n + t * r) (by omega) h2
      rw [show n + t * r + r = n + (t + 1) * r by ring] at this
      rw [Nat.cast_mul r r, Nat.cast_mul (n + (q' + 1) * r)]
      linarith) (by
      have h16 := (lt_div_succ ((n + (q' + 1) * r) * (n + (q' + 1) * r)) (16 * (n * (r * r))) (by positivity)).le
      have e : 1 / (n : ℝ) * (((n + (q' + 1) * r) * (n + (q' + 1) * r) : ℕ) : ℝ) / ((r * r : ℕ) : ℝ) =
          16 * ((((n + (q' + 1) * r) * (n + (q' + 1) * r) : ℕ) : ℝ) / ((16 * (n * (r * r)) : ℕ) : ℝ)) := by
        generalize (((n + (q' + 1) * r) * (n + (q' + 1) * r) : ℕ) : ℝ) = M
        push_cast; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left h16 (by norm_num))
    (fun _ _ t ht => (near t ht hLO).2.2) hc'
  refine ⟨_, cur', tp', _, tr', _, hc, hL2, hB.rows (fun r' hr' => ?_) ?_ hL3⟩
  · unfold topF fams at hr'
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hr'
    obtain ⟨g1, g2, _⟩ := near t (Multiset.mem_range.1 ht) hLO
    exact ⟨by have : 0 < n + t * r + (r - 1) := by omega
              positivity, LO_le g1 c1, TT_le g2 c2⟩
  · have := fams_sum_le (k := q' + 1) (W := fun t => 1 / ((n + t * r + (r - 1) : ℕ) : ℝ)) (H := fun t => Z - hsum (n + t * r) r) (x := hi / U) fun t ht => by
      rw [le_div_iff₀ U_pos, mul_comm]; exact (near t ht hLO).2.1
    have := mul_le_mul_of_nonneg_left this U_pos.le
    refine this.trans (le_of_eq ?_)
    have := U_pos.ne'
    rw [Nat.cast_mul (q' + 1) hi]; field_simp

/-- Tops as boxes of their own. -/
theorem tbx_sound {Y e : ℕ} {H : ℝ} (hY : Near e Y H) (hr : 1 ≤ r) (hr2 : r ≤ 2 ^ 28) : ∀ (q n : ℕ) (s : Stk) (S : Multiset (ℝ × ℝ)), 1 ≤ n → hsum n r ≤ H →
    StkR s S → StkR (tbx Y (e + E0) r q n s) (topF r n q H + S) := by
  intro q
  induction q with
  | zero => intro n s S _ _ hs; rw [topF, fams_zero, zero_add]; exact hs
  | succ q ih =>
    intro n s S hn hnH hs
    have hs1 : StkR (Stk.box (inv (n + r - 1)) (Y - csum r n) (e + E0) s) ((1 / ((n + 0 * r + (r - 1) : ℕ) : ℝ), H - hsum (n + 0 * r) r) ::ₘ S) := by
      have e1 : n + r - 1 = n + 0 * r + (r - 1) := by omega
      have e2 : n + 0 * r = n := by omega
      rw [e1, e2]
      exact ⟨_, _, S, (inv_near (by omega)).mono (by have : 1 ≤ E0 := by norm_num [E0]
                                                     omega), hY.sub' (csum_near hn hr2) hnH, by positivity, by linarith, hs, rfl⟩
    have c2 := ih (n + r) _ _ (by omega) ((hsum_anti hn (by omega) r).trans hnH) hs1
    show StkR (tbx Y (e + E0) r q (n + r) (Stk.box (inv (n + r - 1)) (Y - csum r n) (e + E0) s)) _
    convert c2 using 1
    unfold topF
    rw [fams_succ]
    have e1 : ∀ t, n + r + t * r = n + (t + 1) * r := fun t => by ring
    simp only [e1]
    rw [← Multiset.singleton_add]; abel

end MeirMoser.Check
