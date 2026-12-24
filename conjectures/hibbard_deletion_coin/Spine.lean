import conjectures.hibbard_deletion_coin.FarL

/-! The pairs of the left spine with an age in a window. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- `count_ages` for keys that are not the last ones with an age. -/
lemma count_ages2 (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M))
    {N f : Fin n → ℝ} (h0 : ∀ v, (¬ ∃ a b z, tok c l a v ∧ tok c l b z ∧ ky (crun c l) v < ky (crun c l) z) →
      N v ≤ 0) (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a v, tok c l a v → (∀ x, uu n (after c l a x) = 1) → N v ≤ f a) :
    ∑ v, N v ≤ ∑ a, f a := by
  classical
  have hm : ∀ v, ∃ a, (∃ a, tok c l a v) → tok c l a v ∧ ∀ b, tok c l b v → ky c b ≤ ky c a := by
    intro v
    by_cases hv : ∃ a, tok c l a v
    · obtain ⟨a, ha1, ha2⟩ := exists_max_image (univ.filter fun a => tok c l a v) (ky c)
        (by obtain ⟨a, ha⟩ := hv; exact ⟨a, by simpa using ha⟩)
      rw [mem_filter] at ha1
      exact ⟨a, fun _ => ⟨ha1.2, fun b hb => ha2 b (by simpa using hb)⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose m hm using hm
  set S := univ.filter fun v => ∃ a b z, tok c l a v ∧ tok c l b z ∧ ky (crun c l) v < ky (crun c l) z with hS
  have h2 : ∑ v, N v ≤ ∑ v ∈ S, f (m v) := by
    rw [← sum_filter_add_sum_filter_not univ (fun v => ∃ a b z, tok c l a v ∧ tok c l b z ∧
      ky (crun c l) v < ky (crun c l) z)]
    have h3 : ∑ v ∈ univ.filter (fun v => ¬ ∃ a b z, tok c l a v ∧ tok c l b z ∧
        ky (crun c l) v < ky (crun c l) z), N v ≤ 0 :=
      sum_nonpos fun v hv => h0 v (mem_filter.1 hv).2
    have h4 : ∑ v ∈ S, N v ≤ ∑ v ∈ S, f (m v) := by
      refine sum_le_sum fun v hv => ?_
      rw [hS, mem_filter] at hv
      obtain ⟨-, a, b, z, ha, hb, hvz⟩ := hv
      obtain ⟨m1, m2⟩ := hm v ⟨a, ha⟩
      refine h _ _ m1 fun x => after_uu hn m1 m2 hb ?_ x
      rcases lt_trichotomy (ky c (m v)) (ky c b) with h5 | h5 | h5
      · exact h5
      · rw [ky_inj c h5] at m1
        rw [tok_unique m1 hb] at hvz; omega
      · have := tok_mono hb m1 h5; omega
    linarith
  refine h2.trans ?_
  have h3 : ∑ v ∈ S, f (m v) = ∑ a ∈ S.image m, f a := by
    rw [sum_image]
    intro v hv v' hv' hvv
    rw [hS, coe_filter] at hv hv'
    obtain ⟨-, a, _, _, ha, -⟩ := hv
    obtain ⟨-, a', _, _, ha', -⟩ := hv'
    have m1 := (hm v ⟨a, ha⟩).1
    have m2 := (hm v' ⟨a', ha'⟩).1
    change m v = m v' at hvv
    rw [hvv] at m1
    exact tok_unique m1 m2
  rw [h3]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ (S.image m)) fun a _ _ => hf a

/-- A walker that has ended never comes back. -/
lemma dead_rest (l : List (Fin n × Bool × Fin M)) : ∀ (c : Fin n → Fin M) (out : ℤ → Bool)
    (s : Unit → Walker), (s ()).live = false → (wrun out c s l ()).live = false ∧
      (wrun out c s l ()).rest = (s ()).rest := by
  induction l with
  | nil => intro c out s h; exact ⟨h, rfl⟩
  | cons p l ih =>
    intro c out s h
    have h1 : (mv out p.1 (sg p.2.1 * next c p.1 p.2.1) s ()).live = false ∧
        (mv out p.1 (sg p.2.1 * next c p.1 p.2.1) s ()).rest = (s ()).rest := by
      unfold mv
      by_cases h6 : slot n (s ()).loc = p.1
      · rw [ite_eq_left h6]; unfold Walker.go; simp [h]
      · rw [ite_eq_right h6]; exact ⟨h, rfl⟩
    obtain ⟨g1, g2⟩ := ih (update c p.1 p.2.2) out _ h1.1
    exact ⟨g1, g2.trans h1.2⟩

/-- Without old ages up to `v`, the walker of the first key after `z` has left at the left or is
after `v`. -/
lemma first_away0 (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) {z : ℤ}
    (hz : 0 ≤ z) {v : Fin n} (h : ∀ x, ky (crun c l) x ≤ ky (crun c l) v → ¬ ∃ a, tok c l a x) :
    (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c z)) l ()).rest < 0 ∨
      (ky (crun c l) v : ℤ) < (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c z)) l ()).rest := by
  obtain ⟨i, -, hi⟩ := exists_min_image (univ : Finset (Fin n)) (ky (crun c l)) ⟨v, mem_univ _⟩
  have h1 := first_away hn c l hz (i := i) (v := v) fun x _ hx => h x hx
  set s : Unit → Walker := fun _ => mk (outR n M) (first c z) with hs
  have hg := Gone.run l c s (gone_mk _)
  by_cases hl : (wrun (outR n M) c s l ()).live = true
  · rcases h1 with h1 | h1
    · exfalso
      obtain ⟨-, -, h3, -⟩ := dist_first hn c (z - 1) true
      have hq : first c z = z - 1 + sg true * dist c (z - 1) (sg true) (n * M) 1 := by
        unfold first; simp [sg]
      rw [← hq] at h3
      have h4 := lrun_on hn l (show On c (first c z) from h3)
      have h5 : (wrun (outR n M) c s l ()).loc = lrun c l (first c z) := by rw [wrun_loc]; rfl
      rw [hg.1 hl] at h1
      rw [← h5] at h4
      -- a live walker is in the range
      have hlive : ∀ (l : List (Fin n × Bool × Fin M)) (c : Fin n → Fin M) (s : Unit → Walker),
          ((s ()).live = true → outR n M (s ()).loc = false) →
          (wrun (outR n M) c s l ()).live = true → outR n M (wrun (outR n M) c s l ()).loc = false := by
        intro l
        induction l with
        | nil => intro c s h; exact h
        | cons p l ih =>
          intro c s h
          refine ih _ _ ?_
          unfold mv
          by_cases h6 : slot n (s ()).loc = p.1
          · rw [ite_eq_left h6]; unfold Walker.go
            intro h7
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h7
            exact h7.2
          · rw [ite_eq_right h6]; exact h
      have h6 := hlive l c s (by rw [hs]; unfold mk; simp) hl
      rw [outR_iff] at h6
      have h7 := eq_ky h6.1 h6.2 h4
      have h8 := hi (slot n (wrun (outR n M) c s l ()).loc) (mem_univ _)
      omega
    · exact Or.inr h1
  · have h5 := hg.2 (by simpa using hl)
    have h6 := ky_lt (crun c l) v
    by_contra h7
    push Not at h7
    have h8 : outR n M (wrun (outR n M) c s l ()).rest = false := (outR_iff _).2 (by omega)
    rw [h8] at h5; exact absurd h5 (by simp)

open Classical in
/-- The pairs of the left spine with an age from the end of the window and no older one. -/
noncomputable def swset (c : Fin n → Fin M) (l1 l2 : List (Fin n × Bool × Fin M)) : Finset (Fin n × Fin n) :=
  univ.filter fun q => ky (crun (crun c l1) l2) q.1 ≤ ky (crun (crun c l1) l2) q.2 ∧
    (∃ a, tok (crun c l1) l2 a q.2) ∧
    (∀ z, ky (crun (crun c l1) l2) z ≤ ky (crun (crun c l1) l2) q.2 → ¬ ∃ a, tok c (l1 ++ l2) a z) ∧
    ∃ z, ky (crun (crun c l1) l2) q.2 < ky (crun (crun c l1) l2) z ∧ ∃ a, tok (crun c l1) l2 a z

/-- A walker that has ended far at the left. -/
def dw (r : ℤ) (c : Fin n → Fin M) : Walker := ⟨pos (0 : Fin n) (c 0), r, false⟩

lemma farF_nonneg {l : ℝ} (hl : 1 ≤ l) (z : ℤ) (c : Fin n → Fin M) (s : Fin 3 → Walker) :
    0 ≤ farF l z c s := by
  have hM := M_pos' (M := M)
  unfold farF
  refine mul_nonneg (uu_nonneg s) ?_
  split_ifs with h
  · have := num_nonneg c (s 1).rest (4 * ((s 1).rest - z : ℝ))
    have h1 : (0 : ℝ) ≤ (s 1).rest - z := le_trans (by positivity) h.1
    positivity
  · exact le_rfl

/-- The bound for the left spine by walkers. -/
theorem swset_le (hn : 2 ≤ n) {t β : ℝ} (ht : 1 ≤ t) (hβ : 0 < β) (hl : 1 ≤ β * n / 4) (c : Fin n → Fin M)
    (l1 l2 : List (Fin n × Bool × Fin M)) :
    ((swset c l1 l2).card : ℝ) ≤ ∑ a, (2 * t * farF t (-(⌈t⌉₊ * M : ℕ)) (crun (crun c l1) l2)
        (after (crun c l1) l2 a (dw (-(3 * ⌈t⌉₊ * M : ℕ)) (crun c l1))) +
      (∑ k ∈ range (⌊β * n⌋₊ + 1), farF t ((k * M : ℕ) : ℤ) (crun (crun c l1) l2) (after (crun c l1) l2 a
        (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1 ())) +
      ∑ k ∈ range n, farF (β * n / 4) ((k * M : ℕ) : ℤ) (crun (crun c l1) l2) (after (crun c l1) l2 a
        (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1 ())))) := by
  classical
  have hM := M_pos' (M := M)
  have t0 : 0 < t := by linarith
  set c1 := crun c l1 with hc1
  set cT := crun c1 l2 with hcT
  have hsum : ((swset c l1 l2).card : ℝ) =
      ∑ v, (((swset c l1 l2).filter fun q => q.2 = v).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    push_cast; rfl
  have p1 : ∀ s : Fin 3 → Walker, 0 ≤ 2 * t * farF t (-(⌈t⌉₊ * M : ℕ)) cT s := fun s =>
    mul_nonneg (by positivity) (farF_nonneg ht _ _ _)
  have p2 : ∀ a, 0 ≤ ∑ k ∈ range (⌊β * n⌋₊ + 1), farF t ((k * M : ℕ) : ℤ) cT (after c1 l2 a
        (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1 ())) :=
    fun a => sum_nonneg fun _ _ => farF_nonneg ht _ _ _
  have p3 : ∀ a, 0 ≤ ∑ k ∈ range n, farF (β * n / 4) ((k * M : ℕ) : ℤ) cT (after c1 l2 a
        (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1 ())) :=
    fun a => sum_nonneg fun _ _ => farF_nonneg hl _ _ _
  rw [hsum]
  refine count_ages2 hn c1 l2 ?_ (fun a => add_nonneg (p1 _) (add_nonneg (p2 a) (p3 a))) ?_
  · intro v hv
    rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, v'⟩ hq rfl
    rw [swset, mem_filter] at hq
    obtain ⟨-, -, ⟨a, ha⟩, -, z, hz, b, hb⟩ := hq
    exact hv ⟨a, b, z, ha, hb, hz⟩
  · intro a v hav huu
    set F := (swset c l1 l2).filter fun q => q.2 = v with hF
    rcases F.eq_empty_or_nonempty with h0 | ⟨⟨i, v'⟩, hq⟩
    · rw [h0, card_empty, Nat.cast_zero]
      exact add_nonneg (p1 _) (add_nonneg (p2 a) (p3 a))
    rw [hF, mem_filter, swset, mem_filter] at hq
    obtain ⟨⟨-, -, -, q3, -⟩, rfl⟩ := hq
    simp only at q3
    have hv0 : (0 : ℝ) ≤ ky cT v' := Nat.cast_nonneg _
    have hNv : ∀ h : ℝ, (ky cT v' : ℝ) ≤ h → (F.card : ℝ) ≤ num cT (ky cT v') h := by
      intro h hh
      unfold num
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        rw [mem_coe, hF, mem_filter, swset, mem_filter] at hq
        have h2 : ky cT q.1 ≤ ky cT v' := by
          have h2 := hq.1.2.1
          rw [hq.2] at h2
          exact h2
        rw [coe_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← ky_cast]
        constructor
        · omega
        · have h3 : (ky cT v' : ℤ) - ky cT q.1 ≤ (ky cT v' : ℤ) := by omega
          have h4 : (((ky cT v' : ℤ) - ky cT q.1 : ℤ) : ℝ) ≤ ((ky cT v' : ℤ) : ℝ) := by exact_mod_cast h3
          push_cast at h4 ⊢
          linarith
      · rintro ⟨i, v''⟩ hq ⟨i', v'''⟩ hq' (rfl : i = i')
        rw [hF, coe_filter] at hq hq'
        have h1 : v'' = v' := hq.2
        have h2 : v''' = v' := hq'.2
        rw [h1, h2]
    have hav' := after_one hn hav
    have e0 : ∀ k : ℕ, after c1 l2 a (wrun (outR n M) c (fun _ : Unit => mk (outR n M)
        (first c ((k * M : ℕ) : ℤ))) l1 ()) 0 = wrun (outR n M) c (fun _ : Unit =>
        mk (outR n M) (first c ((k * M : ℕ) : ℤ))) (l1 ++ l2) () := by
      intro k
      unfold after
      rw [wrun_apply, wrun_append]
      rfl
    have hρ : ∀ k < n, (fun k : ℕ => (wrun (outR n M) c (fun _ : Unit => mk (outR n M)
        (first c ((k * M : ℕ) : ℤ))) (l1 ++ l2) ()).rest) k < 0 ∨ (ky cT v' : ℤ) <
        (fun k : ℕ => (wrun (outR n M) c (fun _ : Unit => mk (outR n M)
        (first c ((k * M : ℕ) : ℤ))) (l1 ++ l2) ()).rest) k := by
      intro k _
      have := first_away0 hn c (l1 ++ l2) (z := ((k * M : ℕ) : ℤ)) (by positivity) (v := v')
      rw [crun_append] at this
      exact this q3
    rcases le_or_gt (ky cT v' : ℝ) (4 * (t * M)) with hd | hd
    · -- near the edge
      refine le_trans ?_ (le_add_of_nonneg_right (add_nonneg (p2 a) (p3 a)))
      unfold farF
      rw [huu, one_mul, (hav' _).2]
      have e1 : (after c1 l2 a (dw (-(3 * ⌈t⌉₊ * M : ℕ)) c1) 0).rest = (-(3 * ⌈t⌉₊ * M : ℕ) : ℤ) := by
        unfold after
        rw [wrun_apply]
        exact (dead_rest l2 c1 (outR n M) (fun _ => dw (-(3 * ⌈t⌉₊ * M : ℕ)) c1) rfl).2
      rw [e1]
      have c1' : t ≤ ⌈t⌉₊ := Nat.le_ceil t
      have c2' : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one t0.le
      set k : ℝ := (⌈t⌉₊ : ℝ) with hk
      have k0 : 0 < k := by linarith
      have g0 : (((-(⌈t⌉₊ * M : ℕ) : ℤ)) : ℝ) = -(k * M) := by push_cast; rw [hk]
      have g1 : (((-(3 * ⌈t⌉₊ * M : ℕ) : ℤ)) : ℝ) = -(3 * k * M) := by push_cast; rw [hk]
      rw [g0, g1]
      have g2 : (((ky cT v' : ℕ) : ℤ) : ℝ) = (ky cT v' : ℝ) := by push_cast; rfl
      rw [g2]
      set V : ℝ := (ky cT v' : ℝ) with hV
      have g3 : t * M ≤ k * M := by gcongr
      have g4 : k * M ≤ 2 * (t * M) := by nlinarith
      rw [ite_eq_left]
      · have g5 : 0 < V - -(k * M) := by have : 0 < k * M := by positivity
                                         linarith
        have g6 := hNv (4 * (V - -(k * M))) (by nlinarith)
        have g7 := num_nonneg cT (ky cT v') (4 * (V - -(k * M)))
        have g8 : 1 ≤ 2 * t * (3 * M / (V - -(k * M))) := by
          rw [mul_div_assoc', le_div_iff₀ g5]; linarith
        calc (F.card : ℝ) ≤ 1 * num cT (ky cT v') (4 * (V - -(k * M))) := by rw [one_mul]; exact g6
          _ ≤ 2 * t * (3 * M / (V - -(k * M))) * num cT (ky cT v') (4 * (V - -(k * M))) := by gcongr
          _ = _ := by ring
      · refine ⟨by linarith, ?_⟩
        have g5 : -(3 * k * M) - -(k * M) = -(2 * (k * M)) := by ring
        have : 0 < k * M := by positivity
        rw [g5, abs_neg, abs_of_pos (by positivity)]
        linarith
    · refine le_trans ?_ (le_add_of_nonneg_left (p1 _))
      have hN0 := hNv (((ky cT v' : ℤ) - 0 : ℤ) : ℝ) (by push_cast; linarith)
      rcases le_or_gt (ky cT v' : ℝ) (β * n * M) with hd2 | hd2
      · refine le_trans ?_ (le_add_of_nonneg_right (p3 a))
        have h1 := far_sum cT ht (i0 := 0) (v := ky cT v') le_rfl (ky_lt _ _) (by push_cast; linarith) _ hρ
        refine hN0.trans (h1.trans ?_)
        have h2 : ∀ k ∈ range n, k ∉ range (⌊β * n⌋₊ + 1) → (if t * M ≤ (((ky cT v' : ℕ) : ℤ) - (k * M : ℕ) : ℝ) ∧
            (((ky cT v' : ℕ) : ℤ) - (k * M : ℕ) : ℝ) / 3 ≤ |(((wrun (outR n M) c (fun _ : Unit => mk (outR n M)
              (first c ((k * M : ℕ) : ℤ))) (l1 ++ l2) ()).rest) - (k * M : ℕ) : ℝ)| then
            3 * M / (((ky cT v' : ℕ) : ℤ) - (k * M : ℕ) : ℝ) *
              num cT (ky cT v') (4 * (((ky cT v' : ℕ) : ℤ) - (k * M : ℕ) : ℝ)) else 0) = 0 := by
          intro k _ hk
          rw [mem_range, not_lt] at hk
          rw [ite_eq_right]
          rintro ⟨h3, -⟩
          have h4 : β * n < k := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk)
          have h5 : β * n * M < k * M := by gcongr
          push_cast at h3
          have : 0 < t * M := by positivity
          linarith
        rw [← sum_filter_add_sum_filter_not (range n) (fun k => k ∈ range (⌊β * n⌋₊ + 1))]
        rw [sum_eq_zero (s := (range n).filter fun k => k ∉ range (⌊β * n⌋₊ + 1)) fun k hk =>
          h2 k (mem_filter.1 hk).1 (mem_filter.1 hk).2, add_zero]
        refine le_trans (sum_le_sum fun k _ => ?_) (sum_le_sum_of_subset_of_nonneg
          (fun k hk => (mem_filter.1 hk).2) fun k _ _ => farF_nonneg ht _ _ _)
        unfold farF
        rw [huu, one_mul, (hav' _).2, e0]
        simp only [Int.cast_natCast]
        exact le_rfl
      · refine le_trans ?_ (le_add_of_nonneg_left (p2 a))
        have h1 := far_sum cT hl (i0 := 0) (v := ky cT v') le_rfl (ky_lt _ _) (by push_cast; linarith) _ hρ
        refine hN0.trans (h1.trans (sum_le_sum fun k _ => ?_))
        unfold farF
        rw [huu, one_mul, (hav' _).2, e0]
        simp only [Int.cast_natCast]
        exact le_rfl

end Coin
