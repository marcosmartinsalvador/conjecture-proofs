import conjectures.hibbard_deletion_coin.Osc

/-! A hop of one walker hardly changes the mean later place of another one that is far away. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- Change the slots one after the other. -/
lemma hyb (N : (Fin n → Finset (Fin M)) → ℝ) (A A2 : Fin n → Finset (Fin M)) (w : Fin n → ℝ) (E : ℝ)
    (h : ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
      |N (update (S.piecewise A2 A) i (A2 i)) - N (S.piecewise A2 A)| ≤ w i * E) :
    |N A2 - N A| ≤ (∑ i, w i) * E := by
  have key : ∀ S : Finset (Fin n), |N (S.piecewise A2 A) - N A| ≤ (∑ i ∈ S, w i) * E := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [piecewise_insert, sum_insert hi, add_mul]
      have h1 := h S i hi
      have h2 := abs_add_le (N (update (S.piecewise A2 A) i (A2 i)) - N (S.piecewise A2 A))
        (N (S.piecewise A2 A) - N A)
      rw [sub_add_sub_cancel] at h2
      linarith
  have := key univ
  rwa [piecewise_univ] at this

/-- Two places are far apart on the circle. -/
def Sep (n M : ℕ) (L : ℝ) (x y : ℤ) : Prop :=
  ∀ t : ℤ, L * M ≤ |(((x + n * M * t : ℤ) : ℝ)) - y|

lemma Sep.symm {L : ℝ} {x y : ℤ} (h : Sep n M L x y) : Sep n M L y x := by
  intro t
  have := h (-t)
  rw [abs_sub_comm]
  convert this using 2
  push_cast; ring

/-- The places near `x` are far from `y`. -/
lemma Sep.near {L : ℝ} {x y : ℤ} (h : Sep n M (2 * L) x y) {b : Bool} {w : ℕ}
    (hw : (w : ℝ) ≤ L * M) {q : ℤ} (h1 : slot n q = slot n (x + sg b * w))
    (h2 : lev n M q = lev n M (x + sg b * w)) : L * M ≤ |(q : ℝ) - y| := by
  obtain ⟨t, ht⟩ := dvd_of_slot_lev h1 h2
  have h3 := h t
  have h4 : ((x + n * M * t : ℤ) : ℝ) - y = (q - y) + -(sg b * w) := by
    have : q = x + n * M * t + sg b * w := by linarith
    rw [this]; push_cast; ring
  rw [h4] at h3
  have h5 := abs_add_le ((q : ℝ) - y) (-(sg b * w))
  rw [abs_neg, abs_mul, abs_sg, one_mul, abs_of_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w)] at h5
  linarith

end

set_option maxHeartbeats 1000000 in
/-- **A hop far away changes the mean later place only a little.** -/
theorem hop_sep (ι : Type*) [Fintype ι] {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → 2 * (Fintype.card ι + 1) ≤ n →
      n ≤ M → ∀ (L : ℝ), 1 ≤ L → 8 * L ≤ n →
      ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → ∀ (a i : ι) (b : Bool)
        (A1 : Fin n → Finset (Fin M)) (z : ℕ), Leaf' (s a).loc b A A1 z →
        Sep n M (2 * L) (s a).loc (s i).loc → (z : ℝ) ≤ L * M →
        (∀ j ∉ slots n s, cj A j ≤ 1 / 4) → ∀ (r : ℕ) (o : Way),
        |Nx o r (update A1 (slot n (s a).loc) univ) (s i).loc - Nx o r A (s i).loc| ≤
          C * (1 / L + L / n) * Real.exp (2 * θ *
            D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A1) := by
  classical
  obtain ⟨C, hC, H⟩ := osc h0 h1
  set e0 := Real.exp (θ * (Fintype.card ι + 2)) with he0
  have he00 : 0 < e0 := Real.exp_pos _
  refine ⟨C * e0 * (4 * (1 + 1 / θ)), by positivity, ?_⟩
  intro n M _ _ hn hι hnM L hL hLn A s h a i b A1 z hl hsep hz hc r o
  have hM := M_pos' (M := M)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hL0 : 0 < L := by linarith
  set p := (s a).loc with hp
  set x := (s i).loc with hx
  set j0 := slot n p with hj0
  set jl := slot n (p + sg b * z) with hjl
  set A2 := update A1 j0 univ with hA2
  set d := D (insert jl (slots n s)) A1 with hd
  have hd0 : 0 ≤ d := D_nonneg _ _
  have hAx : A (slot n x) = {lev n M x} := h.occ i
  have hLM : 0 < L * M := by positivity
  -- no place that was passed is near `x`
  have hpass : ∀ y : ℕ, y ≤ z → ∀ q : ℤ, slot n q = slot n (p + sg b * y) →
      lev n M q = lev n M (p + sg b * y) → L * M ≤ |(q : ℝ) - x| := by
    intro y hy q q1 q2
    refine hsep.near ?_ q1 q2
    have : (y : ℝ) ≤ z := by exact_mod_cast hy
    linarith
  have hx0 : slot n x ≠ j0 := by
    intro hh
    have h2 : lev n M x = lev n M p := by
      have h3 := h.occ a
      rw [← hp, ← hj0, ← hh, hAx] at h3
      exact singleton_injective h3
    have := hpass 0 (Nat.zero_le _) x (by rw [hh, hj0]; simp) (by rw [h2]; simp)
    rw [sub_self, abs_zero] at this
    linarith
  have hxl : slot n x ≠ jl := by
    intro hh
    have h2 := hl.mem
    rw [← hjl, ← hh, hAx, mem_singleton] at h2
    have := hpass z le_rfl x hh h2.symm
    rw [sub_self, abs_zero] at this
    linarith
  have h0l : j0 ≠ jl := hl.own.symm
  have hsub : ∀ k ∈ slots n s, k ≠ j0 → A1 k = A k := by
    intro k hk _
    obtain ⟨a', ha'⟩ := mem_slots.1 hk
    have h3 := h.occ a'
    rw [ha'] at h3
    rw [h3]
    exact sub_singleton (hl.sub k) h3 (hl.ne k)
  have hA2ne : ∀ k, (A2 k).Nonempty := by
    intro k
    by_cases hk : k = j0
    · subst hk; simp [hA2]
    · rw [hA2, update_of_ne hk]; exact hl.ne k
  have hA2x : A2 (slot n x) = {lev n M x} := by
    rw [hA2, update_of_ne hx0, hsub _ (mem_slots.2 ⟨i, rfl⟩) hx0, hAx]
  -- the constant for one slot
  set E := C * (1 / L + L / n) * (e0 * Real.exp (θ * d)) with hE
  have hE0 : 0 ≤ E := by positivity
  set w : Fin n → ℝ := fun k => (if k = j0 then 1 else 0) + (if k = jl then 1 else 0) +
    (if k ∈ univ.erase jl then 2 * ((A k \ A1 k).card : ℝ) / M else 0) with hw
  have hw0 : ∀ k, 0 ≤ (if k ∈ univ.erase jl then 2 * ((A k \ A1 k).card : ℝ) / M else 0) := by
    intro k; split_ifs <;> positivity
  have hw1 : ∀ k, 0 ≤ (if k = j0 then (1 : ℝ) else 0) := by intro k; split_ifs <;> norm_num
  have hw2 : ∀ k, 0 ≤ (if k = jl then (1 : ℝ) else 0) := by intro k; split_ifs <;> norm_num
  have hwn : ∀ k, 0 ≤ w k := fun k => add_nonneg (add_nonneg (hw1 k) (hw2 k)) (hw0 k)
  have hyb1 := hyb (fun A => Nx o r A x) A A2 w E (by
    intro S k hk
    set H1 := S.piecewise A2 A with hH1
    have hk1 : H1 k = A k := piecewise_eq_of_notMem _ _ _ hk
    have hHne : ∀ k', (H1 k').Nonempty := by
      intro k'
      by_cases hk' : k' ∈ S
      · rw [hH1, piecewise_eq_of_mem _ _ _ hk']; exact hA2ne k'
      · rw [hH1, piecewise_eq_of_notMem _ _ _ hk']; exact h.ne k'
    have hHx : H1 (slot n x) = {lev n M x} := by
      by_cases hk' : slot n x ∈ S
      · rw [hH1, piecewise_eq_of_mem _ _ _ hk']; exact hA2x
      · rw [hH1, piecewise_eq_of_notMem _ _ _ hk']; exact hAx
    have hsame : A2 k = A k → |Nx o r (update H1 k (A2 k)) x - Nx o r H1 x| ≤ w k * E := by
      intro hh
      rw [hh, ← hk1, update_eq_self, sub_self, abs_zero]
      exact mul_nonneg (hwn k) hE0
    have hDH : D {slot n x, k} H1 ≤ d + (Fintype.card ι + 2) := by
      have c1 : D {slot n x, k} H1 ≤ D {slot n x} A1 + 1 := by
        unfold D
        calc ∑ k' ∈ ({slot n x, k} : Finset (Fin n))ᶜ, cj H1 k' ≤
            ∑ k' ∈ ({slot n x} : Finset (Fin n))ᶜ, cj H1 k' := by
              refine sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 (by simp))
                fun k' _ _ => cj_nonneg _ _
          _ ≤ ∑ k' ∈ ({slot n x} : Finset (Fin n))ᶜ, (cj A1 k' + if k' = j0 then 1 else 0) := by
              refine sum_le_sum fun k' _ => ?_
              by_cases hk' : k' = j0
              · rw [if_pos hk']; linarith [cj_le_one H1 k', cj_nonneg A1 k']
              · rw [if_neg hk', add_zero]
                refine cj_mono ?_
                by_cases hS : k' ∈ S
                · rw [hH1, piecewise_eq_of_mem _ _ _ hS, hA2, update_of_ne hk']
                · rw [hH1, piecewise_eq_of_notMem _ _ _ hS]; exact hl.sub k'
          _ ≤ _ := by
              rw [sum_add_distrib]
              have : ∑ k' ∈ ({slot n x} : Finset (Fin n))ᶜ, (if k' = j0 then (1 : ℝ) else 0) ≤ 1 := by
                rw [sum_ite_eq']; split_ifs <;> norm_num
              linarith
      have c2 := D_le_add (insert jl (slots n s)) {slot n x} A1
      have c3 : ((insert jl (slots n s)).card : ℝ) ≤ Fintype.card ι + 1 := by
        have c4 := card_insert_le jl (slots n s)
        have c5 := card_slots_le (n := n) s
        exact_mod_cast c4.trans (by omega)
      linarith
    have hosc : ∀ R Y : Finset (Fin M), R.Nonempty → FarS L x k R → (M : ℝ) ≤ 2 * Y.card →
        k ≠ slot n x → |Nx o r (update H1 k R) x - Nx o r (update H1 k Y) x| ≤ E := by
      intro R Y hR hf hY hkx
      refine (H n M hn hnM L hL k R Y x hR hf hY r o H1 (fun k' _ => hHne k') hHx
        hkx.symm).trans ?_
      rw [hE, he0, ← Real.exp_add]
      have := mul_le_mul_of_nonneg_left hDH h0.le
      have h3 : θ * (Fintype.card ι + 2) + θ * d = θ * (d + (Fintype.card ι + 2)) := by ring
      rw [h3]
      gcongr
    by_cases hkx : k = slot n x
    · exact hsame (by rw [hkx, hA2x, hAx])
    by_cases hk0 : k = j0
    · have h2 : H1 k = {lev n M p} := by rw [hk1, hk0]; exact h.occ a
      have h3 : A2 k = univ := by rw [hk0, hA2]; simp
      have h4 := hosc {lev n M p} univ (by simp) (by
        intro q q1 q2
        rw [mem_singleton] at q2
        exact hpass 0 (Nat.zero_le _) q (by rw [q1, hk0, hj0]; simp) (by rw [q2]; simp)) (by
        rw [card_univ, Fintype.card_fin]; linarith) hkx
      rw [← h2, update_eq_self, ← h3, abs_sub_comm] at h4
      refine h4.trans ?_
      have : 1 ≤ w k := by
        rw [hw]; simp only [if_pos hk0]; have := hw2 k; have := hw0 k; linarith
      nlinarith
    have hA2k : A2 k = A1 k := by rw [hA2, update_of_ne hk0]
    by_cases hks : k ∈ slots n s
    · exact hsame (by rw [hA2k]; exact hsub k hks hk0)
    have hcard : 3 / 4 * (M : ℝ) ≤ (A k).card := by
      have := hc k hks
      unfold cj at this
      have h3 : 3 / 4 ≤ ((A k).card : ℝ) / M := by linarith
      rwa [le_div_iff₀ hM] at h3
    by_cases hkl : k = jl
    · have h3 : A2 k = {lev n M (p + sg b * z)} := by rw [hA2k, hkl]; exact hl.land
      have h4 := hosc {lev n M (p + sg b * z)} (A k) (by simp) (by
        intro q q1 q2
        rw [mem_singleton] at q2
        exact hpass z le_rfl q (by rw [q1, hkl]) q2) (by linarith) hkx
      rw [← h3, ← hk1, update_eq_self] at h4
      refine h4.trans ?_
      have : 1 ≤ w k := by
        rw [hw]; simp only [if_pos hkl]; have := hw1 k; have := hw0 k; linarith
      nlinarith
    by_cases hR : (A k \ A1 k).Nonempty
    · have hR1 := hl.card_le hkl
      have hR2 : ((A k \ A1 k).card : ℝ) ≤ M / 4 := by
        have h3 : ((z / n + 1 : ℕ) : ℝ) ≤ z / n + 1 := by
          push_cast
          have : ((z / n : ℕ) : ℝ) ≤ z / n := Nat.cast_div_le
          linarith
        have h4 : (z : ℝ) / n ≤ M / 8 := by
          rw [div_le_iff₀ hn0]
          have : 8 * L * M ≤ n * M := by gcongr
          linarith
        have h5 : (16 : ℝ) ≤ M := by exact_mod_cast hn.trans hnM
        have h6 : ((A k \ A1 k).card : ℝ) ≤ ((z / n + 1 : ℕ) : ℝ) := by exact_mod_cast hR1
        linarith
      have hc1 : ((A1 k).card : ℝ) = (A k).card - (A k \ A1 k).card := by
        rw [card_sdiff_of_subset (hl.sub k), Nat.cast_sub (card_le_card (hl.sub k))]; ring
      have h4 := hosc (A k \ A1 k) (A1 k) hR (by
        intro q q1 q2
        rw [mem_sdiff] at q2
        obtain ⟨y, y1, y2, y3, y4⟩ := hl.keep k hkl _ q2.1 q2.2
        exact hpass y y2.le q (by rw [q1, y3]) y4.symm) (by linarith) hkx
      have h5 := cav_split (A := H1) (i := k) (hHne k) (B := A1 k) (by rw [hk1]; exact hl.sub k)
        fun c => (itr Q o r fun (_ : Fin n → Fin M) (s : Unit → Walker) =>
          ((s ()).loc : ℝ) / M) c (wk x)
      simp only [← Nx_cav, hk1] at h5
      rw [hA2k]
      set N1 := Nx o r (update H1 k (A1 k)) x
      set NR := Nx o r (update H1 k (A k \ A1 k)) x
      have h6 : ((A k).card : ℝ) * |N1 - Nx o r H1 x| ≤ (A k \ A1 k).card * E := by
        have : ((A k).card : ℝ) * |N1 - Nx o r H1 x| = |((A k).card : ℝ) * (N1 - Nx o r H1 x)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (A k).card)]
        rw [this, mul_sub, h5]
        have h7 : ((A k).card : ℝ) * N1 - ((A1 k).card * N1 + (A k \ A1 k).card * NR) =
            (A k \ A1 k).card * (N1 - NR) := by rw [hc1]; ring
        rw [h7, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (A k \ A1 k).card), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have h8 : |N1 - Nx o r H1 x| ≤ 2 * ((A k \ A1 k).card : ℝ) / M * E := by
        have h9 : (M : ℝ) / 2 * |N1 - Nx o r H1 x| ≤ (A k \ A1 k).card * E := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h6
          linarith
        have h10 : 2 * ((A k \ A1 k).card : ℝ) / M * E = ((A k \ A1 k).card * E) / (M / 2) := by
          field_simp
        rw [h10, le_div_iff₀ (by positivity)]
        linarith
      refine h8.trans (mul_le_mul_of_nonneg_right ?_ hE0)
      rw [hw]
      simp only [if_pos (mem_erase.2 ⟨hkl, mem_univ k⟩)]
      have := hw1 k; have := hw2 k
      linarith
    · refine hsame ?_
      rw [hA2k]
      refine subset_antisymm (hl.sub k) ?_
      rwa [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hR)
  refine hyb1.trans ?_
  have hsum : ∑ k, w k ≤ 4 * (1 + d) := by
    rw [hw, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
      if_pos (mem_univ _), sum_ite_mem, univ_inter, ← sum_div, ← mul_sum]
    have h2 : ∑ k ∈ univ.erase jl, ((A k \ A1 k).card : ℝ) ≤ z := by exact_mod_cast hl.sum_card
    have h3 := hop_len hnM hι hl.toLeaf
    change (z : ℝ) / M ≤ 1 + 2 * d at h3
    have h4 : (2 * ∑ k ∈ univ.erase jl, ((A k \ A1 k).card : ℝ)) / M ≤ 2 * (z / M) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hM.le
    linarith
  have h3 := one_add_le_fx h0 hd0
  have h4 : Real.exp (2 * θ * d) = Real.exp (θ * d) * Real.exp (θ * d) := by
    rw [← Real.exp_add]; ring_nf
  calc (∑ k, w k) * E ≤ 4 * ((1 + 1 / θ) * Real.exp (θ * d)) * E := by
        refine mul_le_mul_of_nonneg_right (hsum.trans ?_) hE0
        linarith
    _ = _ := by rw [hE, h4]; ring

end Coin
