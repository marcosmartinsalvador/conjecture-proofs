import conjectures.meir_moser_squares.Total
import conjectures.meir_moser_squares.Start

/-!
**The extension theorem.** After a good start all the other squares fit too.
-/

namespace MeirMoser

open Finset

/-- What all the stages add, apart from the windows. -/
theorem stg_sum {K n : ℕ} (hK : q n ≤ K) :
    ∑ i ∈ range n, stg (q i) (q (i + 1)) K ≤ ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * win (q i) (q (i + 1)) K + 0.10645 := by
  -- the part that telescopes
  have h1 : ∀ i ∈ range n, stg (q i) (q (i + 1)) K ≤ ((K : ℝ) - 4) / 48 * win (q i) (q (i + 1)) K +
      (if K < q (i + 1) + 15 then 1030000 / (q (i + 1) : ℝ) ^ 2 else 0) +
      (444001 * 12.26 * (1 / (q i : ℝ) ^ 2 - 1 / (q (i + 1) : ℝ) ^ 2) + 5.3 * 620.7 * (1 / (q i : ℝ) - 1 / q (i + 1))) := fun i hi => by
    obtain ⟨r1, r2, r3⟩ := q_real i
    have r0 : (0 : ℝ) < q i := by linarith
    have r4 : (0 : ℝ) < q (i + 1) := by linarith
    have r5 : (q (i + 1) : ℝ) ≤ K := by exact_mod_cast (q_mono (Nat.succ_le_of_lt (mem_range.1 hi))).trans hK
    have a1 : cutErr (q (i + 1)) K ≤ 444000 / (q (i + 1) : ℝ) ^ 2 := by
      have : (280000 : ℝ) / (q (i + 1) * K) ≤ 280000 / (q (i + 1) : ℝ) ^ 2 := by rw [pow_two]; gcongr
      have e : (444000 : ℝ) / (q (i + 1) : ℝ) ^ 2 = 280000 / (q (i + 1) : ℝ) ^ 2 + 164000 / (q (i + 1) : ℝ) ^ 2 := by ring
      rw [cutErr, e]; linarith
    have a2 : 1 / (q (i + 1) : ℝ) ^ 2 ≤ 12.26 * (1 / (q i : ℝ) ^ 2 - 1 / (q (i + 1) : ℝ) ^ 2) := by
      have : 13.26 / (q (i + 1) : ℝ) ^ 2 ≤ 12.26 / (q i : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1.04 * (q i : ℝ)) ^ 2 ≤ (q (i + 1) : ℝ) ^ 2 := by gcongr; linarith
        nlinarith [pow_pos r0 2]
      have e1 : 13.26 / (q (i + 1) : ℝ) ^ 2 = 12.26 * (1 / (q (i + 1) : ℝ) ^ 2) + 1 / (q (i + 1) : ℝ) ^ 2 := by ring
      have e2 : 12.26 / (q i : ℝ) ^ 2 = 12.26 * (1 / (q i : ℝ) ^ 2) := by ring
      linarith
    have a3 : 1 / (q i : ℝ) ≤ 26 * (1 / (q i : ℝ) - 1 / q (i + 1)) := by
      have : 26 / (q (i + 1) : ℝ) ≤ 25 / (q i : ℝ) := by
        rw [div_le_div_iff₀ r4 r0]; linarith
      have e1 : 26 / (q (i + 1) : ℝ) = 26 * (1 / (q (i + 1) : ℝ)) := by ring
      have e2 : 25 / (q i : ℝ) = 25 * (1 / (q i : ℝ)) := by ring
      linarith
    have a4 : (444000 : ℝ) / (q (i + 1) : ℝ) ^ 2 = 444000 * (1 / (q (i + 1) : ℝ) ^ 2) := by ring
    have a5 : (9.95 : ℝ) / q i = 9.95 * (1 / (q i : ℝ)) := by ring
    rw [a4] at a1
    rw [stg, a5]
    linarith
  -- the short term is there at most once
  have h2 : ∑ i ∈ range n, (if K < q (i + 1) + 15 then 1030000 / (q (i + 1) : ℝ) ^ 2 else 0) ≤ 1030000 / 32768 ^ 2 := by
    cases n with
    | zero => rw [range_zero, sum_empty]; positivity
    | succ n =>
      rw [sum_range_succ, sum_eq_zero fun i hi => ?_, zero_add]
      · obtain ⟨r1, r2, r3⟩ := q_real (n + 1)
        split_ifs
        · gcongr
        · positivity
      · have b1 := q_lt n
        have b2 : q (i + 1) ≤ q n := q_mono (Nat.succ_le_of_lt (mem_range.1 hi))
        exact ite_eq_right (by omega)
  have h3 : ∑ i ∈ range n, (444001 * 12.26 * (1 / (q i : ℝ) ^ 2 - 1 / (q (i + 1) : ℝ) ^ 2) + 5.3 * 620.7 * (1 / (q i : ℝ) - 1 / q (i + 1))) ≤
      444001 * 12.26 * (1 / 32768 ^ 2) + 5.3 * 620.7 * (1 / 32768) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub' (fun i => 1 / (q i : ℝ) ^ 2), sum_range_sub' (fun i => 1 / (q i : ℝ))]
    have e0 : (q 0 : ℝ) = 32768 := by norm_num [q]
    rw [e0]
    have c1 : 0 ≤ 1 / (q n : ℝ) ^ 2 := by positivity
    have c2 : 0 ≤ 1 / (q n : ℝ) := by positivity
    gcongr <;> linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have h4 : (1030000 : ℝ) / 32768 ^ 2 + (444001 * 12.26 * (1 / 32768 ^ 2) + 5.3 * 620.7 * (1 / 32768)) ≤ 0.10645 := by norm_num
  linarith

/-- The load of the start, bin by bin. -/
noncomputable def startLoad (K : ℕ) : ℝ := (if K ≤ 267000 then 0.85 else 0) + 0.03445 + 0.00042

theorem budget {K n : ℕ} (hK : q n ≤ K) : startLoad K + ∑ i ∈ range n, stg (q i) (q (i + 1)) K ≤ 0.992 := by
  have h := stg_sum hK
  have h0 := (q_ge n).trans hK
  unfold startLoad
  split_ifs with hc
  · have : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * win (q i) (q (i + 1)) K = 0 := sum_eq_zero fun i _ => by
      rw [win_zero (q_ge i) (by have := q_lt i; omega) (by omega) hc, mul_zero]
    linarith
  · have := win_sum (K := K) (by omega) n
    linarith

theorem sum_filter_map {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ) (R : Multiset α) :
    ((R.filter p).map f).sum = (R.map fun r => if p r then f r else 0).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih => by_cases h : p a <;> simp [h, ih]

/-- The state after the start. -/
theorem first_state {x y P Q : ℝ} {R E : Multiset (ℝ × ℝ)} (G : GoodStart x y P Q R E) :
    ∃ (v : ℝ) (Y : Multiset ℝ) (R' : Multiset Row), St (q 0) v Y R' ∧ Move {(x, y)} (Ico 2 (L (q 0))) (state v Y R') ∧
      ∀ K, q 0 ≤ K → Om (q 0) K R' ≤ startLoad K := by
  have hq0 : q 0 = 32768 := by norm_num [q]
  have hLq : L (q 0) = 2 ^ 33 := L_start
  have hbJ : b 32768 = 1 / 2 ^ 33 := by norm_num [b]
  -- columns of width `v = P / N`
  obtain ⟨N, v, hN, hv1, hv2⟩ : ∃ (N : ℕ) (v : ℝ), P = (N + 1 : ℕ) * v ∧ 75 / (q 0 : ℝ) ^ 2 < v ∧ v ≤ 150 / (q 0 : ℝ) ^ 2 := by
    have hP := G.P_ge
    set u : ℝ := 150 / (q 0 : ℝ) ^ 2 with hu
    have hu1 : u = 150 / 32768 ^ 2 := by rw [hu, hq0]; norm_num
    have hu0 : 0 < u := by rw [hu1]; norm_num
    have h1 : 3 * u ≤ P := by rw [hu1]; refine le_trans ?_ hP; norm_num
    refine ⟨⌊P / u⌋₊, P / (⌊P / u⌋₊ + 1 : ℕ), by field_simp, ?_, ?_⟩
    · have h2 : (⌊P / u⌋₊ : ℝ) ≤ P / u := Nat.floor_le (by positivity)
      have h3 : (⌊P / u⌋₊ : ℝ) * u ≤ P := by rwa [le_div_iff₀ hu0] at h2
      have h4 : 75 / (q 0 : ℝ) ^ 2 = u / 2 := by rw [hu]; ring
      rw [h4, lt_div_iff₀ (by positivity)]; push_cast
      linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast
      have h2 := Nat.lt_floor_add_one (P / u)
      rw [div_lt_iff₀ hu0] at h2
      linarith
  have hv0 : 0 < v := lt_trans (by rw [hq0]; positivity) hv1
  have hN0 : (0 : ℝ) < q 0 := by rw [hq0]; norm_num
  obtain ⟨Rc, u1, u2, u3⟩ := cut_ends (q := q 0) (by omega) E (fun e he => ⟨G.end_nonneg e he, G.end_le e he, by
    have h1 := G.end_small e he
    have h2 := G.end_nonneg e he
    have h3 : b 32768 ≤ b (q 0 - 4) := b_anti (by omega) (by omega)
    rw [hbJ] at h3
    linarith⟩) (ε := 0.000001) (by norm_num)
  set Rw : Multiset Row := R.map fun r => whole r.1 r.2 with hRw
  have hbRw : boxes Rw = R := by
    rw [boxes, hRw, Multiset.map_map]
    exact (Multiset.map_congr rfl fun r _ => rfl).trans (Multiset.map_id R)
  have hH0 : ∀ r ∈ R, 0 < r.2 := fun r hr => lt_of_lt_of_le (by norm_num) (G.row_ge r hr)
  have hbin : ∀ r ∈ R, 32768 ≤ bin r.2 := fun r hr => (le_bin (hH0 r hr) (by norm_num)).2 (by rw [hbJ]; exact G.row_le r hr)
  set Y : Multiset ℝ := Multiset.replicate (N + 1) Q with hY
  have m1 : FMove {(P, Q)} ∅ (Y.map fun y => (v, y)) := by
    rw [hY, Multiset.map_replicate, hN]; exact FMove.split_fst N hv0.le
  have m2 : Move {(x, y)} (Ico 2 (L (q 0))) (state v Y (Rw + Rc)) := by
    have h1 := (m1.add u1 (disjoint_empty_left _)).frame R 0
    rw [empty_union, add_zero, add_zero] at h1
    rw [hLq]
    have h2 := G.move.trans (V := state v Y (Rw + Rc)) (A' := ∅) (by
      convert h1 using 1
      · rw [← Multiset.singleton_add]; ac_rfl
      · rw [state, boxes_add, hbRw]; ac_rfl) (disjoint_empty_right _)
    simpa using h2
  refine ⟨v, Y, Rw + Rc, ⟨hv1, hv2, ?_, ?_, ?_, ?_, ?_⟩, m2, ?_⟩
  · intro h; have := congrArg Multiset.card h; simp [hY] at this
  · intro y hy; rw [Multiset.eq_of_mem_replicate hy]; exact G.Q_nonneg
  · rw [hY, Multiset.card_replicate, mul_comm, ← hN]; exact G.P_le
  · intro r hr
    rcases Multiset.mem_add.1 hr with h | h
    · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 h
      exact ⟨hH0 s hs, by have := hbin s hs; show q 0 ≤ bin s.2 + 19; omega, whole_ok (G.row_pos s hs).le (hH0 s hs)⟩
    · exact u2 r h
  · have h1 := m2.1
    rw [state, area_add, area_map] at h1
    have h2 : area {(x, y)} = x * y := by simp [area]
    rw [h2, G.area_eq] at h1
    rw [rest]; linarith
  · intro K hK
    have hK1 : 32768 ≤ K := by omega
    have hK2 : (32768 : ℝ) ≤ K := by exact_mod_cast hK1
    have c1 : Om (q 0) K Rw ≤ (R.map fun r => (if b (K - 3) < r.2 ∧ r.2 ≤ b (K - 19) then r.1 * ((K : ℝ) - 4) / 48 else 0) + 5.3 * r.2).sum := by
      rw [Om, hRw, Multiset.map_map]
      refine Multiset.sum_map_le_sum_map _ _ fun r hr => ?_
      have h1 := om_whole (q := q 0) (k := K) (by omega) (G.row_pos r hr).le (hH0 r hr) (by have := hbin r hr; omega) (by have := hbin r hr; omega)
      have h2 := pot_le (k := K) (s := r.2) (by omega) (hH0 r hr).le
      show om (q 0) K (whole r.1 r.2) ≤ _
      linarith
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left] at c1
    have c2 : (E.map fun e => pot K e.1 e.2).sum ≤ 5.3 * (E.map Prod.fst).sum := by
      rw [← Multiset.sum_map_mul_left]
      exact Multiset.sum_map_le_sum_map _ _ fun e he => pot_le (by omega) ((G.end_nonneg e he).trans (G.end_le e he))
    have c3 := u3 K hK
    have c4 : cutErr (q 0) K ≤ 0.000414 := by
      rw [cutErr, hq0]
      have : (280000 : ℝ) / ((32768 : ℕ) * K) ≤ 280000 / ((32768 : ℕ) * 32768) := by gcongr
      refine (add_le_add this le_rfl).trans ?_
      norm_num
    have c5 := G.ends
    have c6 : (R.map fun r => (if b (K - 3) < r.2 ∧ r.2 ≤ b (K - 19) then r.1 * ((K : ℝ) - 4) / 48 else 0)).sum ≤ if K ≤ 267000 then 0.85 else 0 := by
      split_ifs with hc
      · -- the bound of the start for the bin `l`
        obtain ⟨l, l1, l2, l3⟩ : ∃ l : ℕ, 32768 ≤ l ∧ K ≤ l + 19 ∧ (l = K - 19 ∨ l = 32768) := by
          rcases le_total 32768 (K - 19) with h | h
          · exact ⟨K - 19, h, by omega, Or.inl rfl⟩
          · exact ⟨32768, le_rfl, by omega, Or.inr rfl⟩
        have l4 : (K : ℝ) ≤ l + 19 := by exact_mod_cast l2
        refine le_trans ?_ (G.load l l1)
        rw [widthIn, sum_filter_map, ← Multiset.sum_map_mul_left]
        refine Multiset.sum_map_le_sum_map _ _ fun r hr => ?_
        have h0 := (G.row_pos r hr).le
        have h1 : 0 ≤ ((l : ℝ) + 15) / 48 := by positivity
        split_ifs with d1 d2 d2
        · rw [mul_div_assoc, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) h0
        · exfalso; apply d2
          refine ⟨lt_of_le_of_lt (b_anti (by omega) (by omega)) d1.1, ?_⟩
          rcases l3 with rfl | rfl
          · exact d1.2
          · rw [hbJ]; exact G.row_le r hr
        · positivity
        · rw [mul_zero]
      · refine le_of_eq (Multiset.sum_eq_zero fun z hz => ?_)
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
        refine ite_eq_right fun h => ?_
        have h1 := G.row_ge r hr
        have h2 : b (K - 19) ≤ b 266982 := b_anti (by norm_num) (by omega)
        have h3 : b 266982 < 61 / 2 ^ 48 := by norm_num [b]
        linarith [h.2]
    rw [Om_add, startLoad]
    have c7 : (R.map fun r => r.2).sum = (R.map Prod.snd).sum := rfl
    rw [c7] at c1
    linarith

/-- **The extension theorem.** -/
theorem extend {x y P Q : ℝ} {R E : Multiset (ℝ × ℝ)} (G : GoodStart x y P Q R E) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = Real.pi ^ 2 / 6 - 1 ∧ ∃ x y : ℕ → ℝ,
    (∀ n, 2 ≤ n → 0 ≤ x n ∧ x n + 1 / n ≤ a ∧ 0 ≤ y n ∧ y n + 1 / n ≤ b) ∧
    ∀ m n, 2 ≤ m → 2 ≤ n → m ≠ n →
      x m + 1 / m ≤ x n ∨ x n + 1 / n ≤ x m ∨ y m + 1 / m ≤ y n ∨ y n + 1 / n ≤ y m := by
  refine ⟨x, y, G.x_pos, G.y_pos, G.area_eq, ?_⟩
  let T (i : ℕ) : Type := {p : ℝ × Multiset ℝ × Multiset Row // St (q i) p.1 p.2.1 p.2.2 ∧
    ∀ K, q i ≤ K → Om (q i) K p.2.2 ≤ startLoad K + ∑ j ∈ range i, stg (q j) (q (j + 1)) K}
  have step : ∀ i (t : T i), ∃ t' : T (i + 1), FMove (state t.1.1 t.1.2.1 t.1.2.2) (Ico (L (q i)) (L (q (i + 1)))) (state t'.1.1 t'.1.2.1 t'.1.2.2) := by
    rintro i ⟨⟨v, Y, R⟩, h1, h2⟩
    dsimp only at h1 h2
    have hlt := q_lt i
    obtain ⟨v', Y', R', a1, a2, a3⟩ := stage (q_ge i) (by omega) (q_succ i).2 h1 (fun K k1 _ => (h2 K k1).trans (budget k1)) (fun K k1 => by
      have b1 := h2 K (by omega)
      have b2 := budget k1
      rw [sum_range_succ] at b2
      linarith)
    refine ⟨⟨(v', Y', R'), a1, fun K k1 => ?_⟩, a2⟩
    have b1 := h2 K (by omega)
    have b3 := a3 K k1
    rw [sum_range_succ]
    dsimp only
    linarith
  obtain ⟨v, Y, R', s1, s2, s3⟩ := first_state G
  let t0 : T 0 := ⟨(v, Y, R'), s1, fun K hK => by simpa using s3 K hK⟩
  choose f hf using step
  let t : ∀ i, T i := fun i => Nat.rec t0 (fun i t => f i t) i
  have ht : ∀ i, t (i + 1) = f i (t i) := fun i => rfl
  refine packing_of_chain x y (fun i => match i with | 0 => {(x, y)} | i + 1 => state (t i).1.1 (t i).1.2.1 (t i).1.2.2)
    (fun i => match i with | 0 => Ico 2 (L (q 0)) | i + 1 => Ico (L (q i)) (L (q (i + 1)))) rfl ?_ ?_ ?_
  · intro i
    cases i with
    | zero => exact s2
    | succ i => exact (hf i (t i)).move
  · have hL : ∀ i, L (q i) ≤ L (q (i + 1)) := fun i => L_mono (q_mono (Nat.le_succ i))
    have hL' : ∀ i j, i ≤ j → L (q i) ≤ L (q j) := fun i j h => L_mono (q_mono h)
    refine (pairwise_disjoint_on _).2 fun i j hij => ?_
    refine disjoint_left.2 fun n hn hm => ?_
    cases j with
    | zero => omega
    | succ j =>
      have hm' := (mem_Ico.1 hm).1
      cases i with
      | zero =>
        have := (mem_Ico.1 hn).2
        have := hL' 0 j (Nat.zero_le _)
        omega
      | succ i =>
        have := (mem_Ico.1 hn).2
        have := hL' (i + 1) j (by omega)
        omega
  · intro n hn
    by_cases h : n < L (q 0)
    · exact ⟨0, mem_Ico.2 ⟨hn, h⟩⟩
    · push Not at h
      have hex : ∃ i, n < L (q i) := by
        have hg : ∀ i, i ≤ q i := fun i => by
          induction i with
          | zero => omega
          | succ i ih => have := q_lt i; omega
        refine ⟨n + 5000, ?_⟩
        have h1 := hg (n + 5000)
        have h2 : n < L (n + 5000) := by
          unfold L
          have h3 : (n + 5000) ^ 3 = n ^ 3 + 15000 * n ^ 2 + 75000000 * n + 125000000000 := by ring
          omega
        exact lt_of_lt_of_le h2 (L_mono h1)
      classical
      have hp := Nat.find_spec hex
      have hm := fun m => Nat.find_min hex (m := m)
      obtain ⟨m, hm'⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by rw [h0] at hp; omega
      rw [hm'] at hp
      refine ⟨m + 1, mem_Ico.2 ⟨?_, hp⟩⟩
      have := hm m (by omega)
      omega

theorem claim_of_start {x y P Q : ℝ} {R E : Multiset (ℝ × ℝ)} (G : GoodStart x y P Q R E) : Claim := extend G

end MeirMoser
