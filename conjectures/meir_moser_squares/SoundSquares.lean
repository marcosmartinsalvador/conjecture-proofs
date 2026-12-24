import conjectures.meir_moser_squares.SoundState

/-!
**The checker is right, part 6**: a run of squares in the box in hand.
-/

namespace MeirMoser.Check

open Finset

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ}

theorem gaps_eq (H : ℝ) (n k : ℕ) : gaps H n k = fams k (fun t => 1 / ((n + t : ℕ) : ℝ)) (fun t => H - 1 / ((n + t : ℕ) : ℝ)) := rfl

theorem gaps_sum (H : ℝ) (n k : ℕ) : ((gaps H n k).map Prod.snd).sum = k * H - hsum n k := by
  induction k with
  | zero => simp
  | succ k ih => rw [gaps_succ, Multiset.map_cons, Multiset.sum_cons, ih, hsum_succ]; push_cast; ring

/-- Width of a row, as it is counted. -/
theorem wt_ok {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : x ≤ 1 / n) : x ≤ ((P44 / n + 1 : ℕ) : ℝ) / P44 := by
  refine hx.trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn0 P44_pos, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := P44) hn).le.trans (le_of_eq (by ring))

/-- The gap over the square `m`, between `lo` and `hi`. -/
theorem gap_near {H : ℝ} {ce ee m : ℕ} (hH : Near ee ce H) (hm : 1 ≤ m) (h : ee + (inv m + 1) ≤ ce) :
    ((ce - (ee + (inv m + 1)) : ℕ) : ℝ) ≤ U * (H - 1 / m) ∧ U * (H - 1 / m) ≤ ((ce + ee - inv m : ℕ) : ℝ) := by
  have h1 := hH.lo; have h2 := hH.hi; have h3 := inv_le m; have h4 := (lt_inv hm).le
  have h5 : inv m ≤ ce + ee := by omega
  constructor
  · rw [Nat.cast_sub h]; push_cast; rw [mul_sub]; linarith
  · rw [Nat.cast_sub h5]; push_cast; rw [mul_sub]; linarith

theorem run_sound {c : ℕ → ℕ → List ℕ → ℕ → Tr → Bool} {md n k S ce ee t A V cur : ℕ} {tp : List ℕ} {tr : Tr} {L : Ld} {H : ℝ} {B : Multiset (ℝ × ℝ)}
    (hH : Near ee ce H) (hn : 1 ≤ n) (hk : 1 ≤ k) (hS : Near E0 S (hsum n k)) (hL : TrOk tr L) (hi : Inv T S₀ C (B + gaps H n k) t A V L)
    (hc : run c md n k S ce ee A cur tp V tr = true) : LO ≤ ce - (ee + (inv n + 1)) ∧
      ∃ A' cur' tp' V' tr' L', c A' cur' tp' V' tr' = true ∧ TrOk tr' L' ∧ Inv T S₀ C B t A' V' L' := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n + k : ℕ) := by positivity
  have hc' : lds md inv 1 (ce - (ee + 1)) (2 * ee + 1) (P44 / n + 1) k n ((n + k) * (n + k)) 1 ((n + k) * (n + k) / (16 * n) + 1)
      (ce - (ee + (inv n + 1))) (ce + ee - inv (n + k - 1)) V tr (c (A + (k * (ce + ee) + E0 - S))) cur tp = true := hc
  -- the gaps stand between the two bounds, as long as the first is not cut off at 0
  have near : ∀ t < k, 1 ≤ ce - (ee + (inv n + 1)) → ((ce - (ee + (inv n + 1)) : ℕ) : ℝ) ≤ U * (H - 1 / ((n + t : ℕ) : ℝ)) ∧
      U * (H - 1 / ((n + t : ℕ) : ℝ)) ≤ ((ce + ee - inv (n + k - 1) : ℕ) : ℝ) ∧ 1 ≤ ce - (ee + 1) - inv (n + t) ∧
      ((ce - (ee + 1) - inv (n + t) : ℕ) : ℝ) ≤ U * (H - 1 / ((n + t : ℕ) : ℝ)) ∧
      U * (H - 1 / ((n + t : ℕ) : ℝ)) ≤ ((ce - (ee + 1) - inv (n + t) + (2 * ee + 1) : ℕ) : ℝ) := fun t ht h1 => by
    have a1 := inv_anti hn (show n ≤ n + t by omega)
    have a2 : inv (n + k - 1) ≤ inv (n + t) := inv_anti (by omega) (by omega)
    obtain ⟨g1, g2⟩ := gap_near (m := n + t) hH (by omega) (by omega)
    have e : ce - (ee + 1) - inv (n + t) = ce - (ee + (inv (n + t) + 1)) := by omega
    rw [e]
    exact ⟨le_trans (by exact_mod_cast (by omega : ce - (ee + (inv n + 1)) ≤ ce - (ee + (inv (n + t) + 1)))) g1,
      g2.trans (by exact_mod_cast (by omega : ce + ee - inv (n + t) ≤ ce + ee - inv (n + k - 1))), by omega, g1,
      g2.trans (by exact_mod_cast (by omega : ce + ee - inv (n + t) ≤ ce - (ee + (inv (n + t) + 1)) + (2 * ee + 1)))⟩
  have hLO : LO ≤ ce - (ee + (inv n + 1)) := by
    unfold lds at hc'; rw [br_and, ble_iff] at hc'; exact hc'.1
  have hL1 : 1 ≤ ce - (ee + (inv n + 1)) := le_trans (by norm_num [LO]) hLO
  obtain ⟨c1, c2, cur', tp', v, tr', L', hc, hL2, hL3⟩ := lds_sound (W := fun t => 1 / ((n + t : ℕ) : ℝ)) (H := fun t => H - 1 / ((n + t : ℕ) : ℝ)) (w := 1 / n) hL hk
    (by positivity) one_pos (fun t _ => by positivity) (fun t _ => one_div_le_one_div_of_le hn0 (by push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]))
    (by positivity) (wt_ok hn le_rfl) (fun t ht => ⟨(near t ht hL1).1, (near t ht hL1).2.1⟩) (fun t ht => by
      -- the heights are at least `1/(n+k)^2` apart
      have a1 : (0 : ℝ) < ((n + t : ℕ) : ℝ) := by positivity
      have a2 : (0 : ℝ) < ((n + (t + 1) : ℕ) : ℝ) := by positivity
      have a3 : ((n + (t + 1) : ℕ) : ℝ) = ((n + t : ℕ) : ℝ) + 1 := by push_cast; ring
      have a4 : ((n + (t + 1) : ℕ) : ℝ) ≤ (n + k : ℕ) := by exact_mod_cast (by omega : n + (t + 1) ≤ n + k)
      have a5 : 1 / ((n + t : ℕ) : ℝ) - 1 / ((n + (t + 1) : ℕ) : ℝ) = 1 / (((n + t : ℕ) : ℝ) * ((n + (t + 1) : ℕ) : ℝ)) := by
        rw [a3] at a2 ⊢; field_simp; ring
      have a6 : ((1 : ℕ) : ℝ) / (((n + k) * (n + k) : ℕ) : ℝ) ≤ 1 / (((n + t : ℕ) : ℝ) * ((n + (t + 1) : ℕ) : ℝ)) := by
        rw [Nat.cast_one]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [Nat.cast_mul]; exact mul_le_mul (by linarith) a4 a2.le hm0.le
      linarith) (by
      have h16 := (lt_div_succ ((n + k) * (n + k)) (16 * n) (by omega)).le
      have e : 1 / (n : ℝ) * (((n + k) * (n + k) : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 16 * ((((n + k) * (n + k) : ℕ) : ℝ) / ((16 * n : ℕ) : ℝ)) := by
        push_cast; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left h16 (by norm_num))
    (fun _ _ t ht => by rw [Nat.mul_one]; exact (near t ht hL1).2.2) hc'
  have hrow : RowsOk (gaps H n k) := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hr
    obtain ⟨g1, g2, _⟩ := near t (Multiset.mem_range.1 ht) hL1
    exact ⟨by positivity, LO_le g1 c1, TT_le g2 c2⟩
  have hsum : U * ((gaps H n k).map Prod.snd).sum ≤ ((k * (ce + ee) + E0 - S : ℕ) : ℝ) := by
    rw [gaps_sum, mul_sub]
    have h1 := mul_le_mul_of_nonneg_left hH.hi (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have h2 := hS.lo
    have h3 : ((k * (ce + ee) + E0 : ℕ) : ℝ) ≤ ((k * (ce + ee) + E0 - S : ℕ) : ℝ) + S := by exact_mod_cast (by omega : _ ≤ k * (ce + ee) + E0 - S + S)
    push_cast at h3
    nlinarith
  exact ⟨hLO, _, cur', tp', _, tr', _, hc, hL2, hi.rows hrow hsum hL3⟩

/-- A row under the ceiling `h₁`; the box above it stays free. -/
theorem mv_ceil {W H h₁ : ℝ} {n k : ℕ} (hn : 1 ≤ n) (hW : hsum n k ≤ W) (h1 : 1 / (n : ℝ) ≤ h₁) (h2 : h₁ ≤ H) :
    Mv {(W, H)} (Ico n (n + k)) ({(W - hsum n k, H)} + {(hsum n k, H - h₁)} + gaps h₁ n k) := fun R => by
  have h0 : 0 ≤ h₁ := le_trans (by positivity) h1
  have a := Move.cutW (H := H) (hsum_nonneg n k) hW R
  have b := Move.cutH (W := hsum n k) h0 h2 ((W - hsum n k, H) ::ₘ R)
  have c := Move.run n k hn (W := hsum n k) (H := h₁) le_rfl h1 ((hsum n k, H - h₁) ::ₘ (W - hsum n k, H) ::ₘ R)
  rw [sub_self] at c
  have d := Move.drop (zero_mul h₁) (gaps h₁ n k + (hsum n k, H - h₁) ::ₘ (W - hsum n k, H) ::ₘ R)
  have e := (((a.trans b (by simp)).trans c (by simp)).trans d (by simp))
  convert e using 1
  · simp
  · simp
  · rw [← Multiset.singleton_add (hsum n k, H - h₁), ← Multiset.singleton_add (W - hsum n k, H)]; abel

theorem gps_sound {h e : ℕ} {H : ℝ} (hH : Near e h H) : ∀ (k n : ℕ) (s : Stk) (S : Multiset (ℝ × ℝ)), 1 ≤ n → 1 / (n : ℝ) ≤ H → StkR s S →
    StkR (gps h (e + 1) k n s) (gaps H n k + S) := by
  intro k
  induction k with
  | zero => intro n s S _ _ hs; rw [gaps_zero, zero_add]; exact hs
  | succ k ih =>
    intro n s S hn hnH hs
    have hs1 : StkR (Stk.box (inv n) (h - inv n) (e + 1) s) ((1 / (n : ℝ), H - 1 / n) ::ₘ S) :=
      ⟨_, _, S, (inv_near hn).mono (by omega), hH.sub' (inv_near hn) hnH, by positivity, by linarith, hs, rfl⟩
    have h2 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hn) (by push_cast; linarith)
    have c2 := ih (n + 1) _ _ (by omega) (h2.trans hnH) hs1
    show StkR (gps h (e + 1) k (n + 1) (Stk.box (inv n) (h - inv n) (e + 1) s)) _
    convert c2 using 1
    rw [gaps_eq, gaps_eq, fams_succ]
    have e1 : ∀ t, n + 1 + t = n + (t + 1) := fun t => by ring
    simp only [e1, Nat.add_zero]
    rw [← Multiset.singleton_add]; abel

theorem squ_sound {K : Mc} {op tl i cur tp w h e s t A V tr} (hT : TabOk T N) (g : Good T S₀ C w h e s t A V tr)
    (hc : T.look i (squ K op tl w h e s t A cur tp V tr) = true) : Reach T S₀ C K := by
  obtain ⟨W, H, S, L, hL, h1, h2, h3, h4, h5, h6⟩ := g
  rw [look_eq] at hc
  unfold squ squ1 at hc
  rw [br_and, beq_iff, sum_eq, br_and, ble_iff] at hc
  simp only [n_add, n_sub, n_mul, n_succ] at hc
  obtain ⟨hp, hw, hc⟩ := hc
  have ht : 1 ≤ t := h6.1
  have hiN := hT.ok i (by omega)
  have hn := hT.lo i hiN
  have hk := hT.pos i hiN
  have hk2 := hT.short i hiN
  have hm : ∀ {S S'}, Mv S (Ico (T.ent i).1 ((T.ent i).1 + (T.ent i).2.1)) S' → Inv T S₀ C S t A V L → Inv T S₀ C S' (t + 1) A V L :=
    fun h k => k.lab hT hp h
  generalize (T.ent i).1 = n at *
  generalize (T.ent i).2.1 = k at *
  have hS : Near E0 (sumV n k 1) (hsum n k) := by rw [← ssum_one]; exact sumV_near (by omega) le_rfl hk2
  generalize sumV n k 1 = s1 at *
  have hsW : hsum n k ≤ W := by
    have a1 := hS.hi; have a2 := h1.lo
    have a3 : ((s1 + (E0 + e) : ℕ) : ℝ) ≤ w := by exact_mod_cast hw
    push_cast at a3
    exact le_of_mul_le_mul_left (by linarith) U_pos
  have hw' : Near (e + E0) (w - s1) (W - hsum n k) := h1.sub hS (by omega)
  rw [br_eq] at hc
  split_ifs at hc with o1
  · -- rows up to the top of the box
    have hnH : 1 / (n : ℝ) ≤ H := by
      have hrun : LO ≤ h - (e + (inv n + 1)) := by
        have hrun := hc
        unfold run lds at hrun
        rw [br_and, ble_iff] at hrun; exact hrun.1
      have hL1 : 1 ≤ h - (e + (inv n + 1)) := le_trans (by norm_num [LO]) hrun
      have := (gap_near (m := n) h2 (by omega) (by omega)).1
      have h0 : (0 : ℝ) ≤ ((h - (e + (inv n + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
      have := nonneg_of_mul_nonneg_right (h0.trans this) U_pos
      linarith
    have h7 : Inv T S₀ C (((W - hsum n k, H) ::ₘ S) + gaps H n k) (t + 1) A V L := hm (S := (W, H) ::ₘ S) (fun R => by
      have := Move.run n k (by omega) hsW hnH (S + R)
      convert this using 1
      · simp
      · simp only [← Multiset.singleton_add]; abel) h6
    obtain ⟨_, A', cur', tp', V', tr', L', hc, h8, h9⟩ := run_sound h2 (by omega) hk hS hL h7 hc
    exact tail_sound ⟨_, _, _, L', h8, hw', h2.mono (by omega), by linarith, h4, h5, h9⟩ hc
  · rw [br_eq] at hc
    split_ifs at hc with o2
    · -- rows under a ceiling
      obtain ⟨m, cur', tp', hc⟩ := rd_sound hc
      unfold wide at hc
      simp only [n_add, n_sub, n_succ] at hc
      rw [br_and, ble_iff] at hc
      obtain ⟨c1, hc⟩ := hc
      generalize hce : inv n + 1 + m * P36 = ce at *
      have c2 : ((ce + e : ℕ) : ℝ) ≤ h := by exact_mod_cast c1
      push_cast at c2
      have c3 : ((inv n + 1 : ℕ) : ℝ) ≤ ce := by exact_mod_cast (by omega : inv n + 1 ≤ ce)
      push_cast at c3
      have h1n : 1 / (n : ℝ) ≤ (ce : ℝ) / U := by
        rw [le_div_iff₀ U_pos, mul_comm]; exact (lt_inv (show 1 ≤ n by omega)).le.trans c3
      have hle : (ce : ℝ) / U ≤ H := by rw [div_le_iff₀ U_pos, mul_comm]; have := h2.lo; linarith
      have h7 : Inv T S₀ C (((W - hsum n k, H) ::ₘ (hsum n k, H - ce / U) ::ₘ S) + gaps (ce / U) n k) (t + 1) A V L := hm (S := (W, H) ::ₘ S) (fun R => by
        have := mv_ceil (n := n) (k := k) (by omega) hsW h1n hle (S + R)
        convert this using 1
        · simp
        · simp only [← Multiset.singleton_add]; abel) h6
      obtain ⟨_, A', cur'', tp'', V', tr'', L', hc, h8, h9⟩ := run_sound (Near.exact ce) (by omega) hk hS hL h7 hc
      have hbox : Near (e + E0) (h - ce) (H - ce / U) := (by simpa using h2.sub (Near.exact ce) (by omega) : Near e (h - ce) (H - ce / U)).mono (by omega)
      have hstk : StkR (Stk.box s1 (h - ce) (e + E0) s) ((hsum n k, H - ce / U) ::ₘ S) :=
        ⟨_, _, S, hS.mono (by omega), hbox, hsum_nonneg n k, by linarith, h5, rfl⟩
      exact tail_sound ⟨_, _, _, L', h8, hw', h2.mono (by omega), by linarith, h4, hstk, h9⟩ hc
    · rw [br_and, ble_iff] at hc
      obtain ⟨c1, hc⟩ := hc
      have hnH : 1 / (n : ℝ) ≤ H := by
        have a1 := h2.lo; have a2 := (lt_inv (show 1 ≤ n by omega)).le
        have a3 : ((inv n + e + 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast c1
        push_cast at a3
        exact le_of_mul_le_mul_left (by linarith) U_pos
      refine tail_sound ⟨_, _, _, L, hL, hw', h2.mono (by omega), by linarith, h4, gps_sound h2 k n s S (by omega) hnH h5, hm (S := (W, H) ::ₘ S) (fun R => ?_) h6⟩ hc
      have := Move.run n k (by omega) hsW hnH (S + R)
      convert this using 1
      · simp
      · simp only [← Multiset.singleton_add]; abel

end MeirMoser.Check
