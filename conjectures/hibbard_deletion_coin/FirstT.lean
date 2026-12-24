import conjectures.hibbard_deletion_coin.AgesT

/-! The very old ages and the ages of the first keys, for the textbook rule. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

omit [NeZero n] in
lemma card_snd (F : Finset (Fin n × Fin n)) (v : Fin n) :
    ((F.filter fun q => q.2 = v).card : ℝ) ≤ n := by
  have : (F.filter fun q => q.2 = v).card ≤ (univ : Finset (Fin n)).card := by
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    rintro ⟨i, v'⟩ hq ⟨i', v''⟩ hq' (rfl : i = i')
    rw [coe_filter] at hq hq'
    have h1 : v' = v := hq.2
    have h2 : v'' = v := hq'.2
    rw [h1, h2]
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

lemma gone_oldT (hn : 2 ≤ n) (c : Fin n → Fin M) (l l' : List (Fin n × Bool × Fin M)) :
    gone true (fun x => x < n + l.length) c (l ++ l') ≤ n + n * ∑ a, uu n (after (crun c l) l' a
      (mk (outR n M) (pos a (crun c l a)))) := by
  classical
  obtain ⟨F, hF, hmem⟩ := gone_set (fun x => x < n + l.length) c (l ++ l')
  have hsum : (F.card : ℝ) = ∑ v, ((F.filter fun q => q.2 = v).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    push_cast; rfl
  rw [hF, hsum, mul_sum]
  refine count_ages hn (crun c l) l' ?_ (card_snd F)
    (fun a => mul_nonneg (Nat.cast_nonneg n) (uu_nonneg _)) ?_
  · intro v hv
    rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, v'⟩ hq rfl
    obtain ⟨a, ha, -⟩ := stampT_tok c l l' (hmem _ hq).2.1
    exact hv ⟨a, ha⟩
  · intro a v _ huu
    rw [huu, mul_one]
    exact card_snd F v

/-- The pairs with a very old age. -/
theorem oldT_av (hn : N0 ≤ n) (hnM : n ≤ M) (o : Way) (t w : ℕ) (hw : n ^ 3 ≤ w) :
    av (n := n) (M := M) o (t + w) (gone true fun x => x < n + t) ≤ Cold * n := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  refine le_trans (av_mono (G := fun c l => (fun c l => n + n * ∑ a, uu n (after c l a
    (mk (outR n M) (pos a (c a))))) (crun c (l.take t)) (l.drop t)) fun c l hl => ?_) ?_
  · have h1 : (l.take t).length = t := by rw [List.length_take]; omega
    have h3 := gone_oldT hn2 c (l.take t) (l.drop t)
    rw [List.take_append_drop, h1] at h3
    exact h3
  · rw [av_drop o t w (fun c l => n + n * ∑ a, uu n (after c l a
      (mk (outR n M) (pos a (c a))))), av_add, av_const, av_mul]
    have h1 := phase2_meet hn hnM ((o.at t).wi (outR n M)) w
    have h2 : av (o.at t) w (fun (c : Fin n → Fin M) l => ∑ a, uu n (after c l a
        (mk (outR n M) (pos a (c a))))) = cav (fun _ => univ) (fun c : Fin n → Fin M =>
        ∑ a, (itr Q ((o.at t).wi (outR n M)) w (fun _ s => uu n s)) c
          (trip (outR n M) c a (mk (outR n M) (pos a (c a))))) := by
      unfold av
      refine cav_congr fun c _ => ?_
      rw [lav_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Q_iter_eq_lav]; rfl
    rw [h2]
    have h3 : (n : ℝ) ≤ tt n w := by
      unfold tt
      refine Real.le_sqrt_of_sq_le ?_
      have : (n : ℝ) ^ 3 ≤ w := by exact_mod_cast hw
      have h4 : (n : ℝ) ^ 2 ≤ w / n := by rw [le_div_iff₀ hnp]; linarith [pow_succ (n : ℝ) 2]
      linarith
    have hC := Cm_pos
    have h5 : (n : ℝ) * (16 * Cm / tt n w * 66) ≤ 16 * Cm * 66 := by
      have ht := tt_pos n w
      calc _ = 16 * Cm * 66 * (n / tt n w) := by ring
        _ ≤ 16 * Cm * 66 * 1 := by gcongr; exact (div_le_one ht).2 h3
        _ = _ := by ring
    calc _ ≤ (n : ℝ) + n * (16 * Cm * 66) := by gcongr; exact h1.trans h5
      _ = _ := by unfold Cold; ring

/-! ### The first keys -/

/-- The slots `q, ..., q' - 1`. -/
def slotsIn (n q q' : ℕ) : Finset (Fin n) := univ.filter fun k => q ≤ (k : ℕ) ∧ (k : ℕ) < q'

omit [NeZero n] in
lemma card_slotsIn {q q' : ℕ} (h : q' ≤ n) : (slotsIn n q q').card = q' - q := by
  rw [← Nat.card_Ico q q']
  refine card_bij (fun k _ => (k : ℕ)) (fun k hk => ?_) (fun a _ b _ h => Fin.ext h) fun k hk => ?_
  · simpa [slotsIn] using hk
  · rw [mem_Ico] at hk
    exact ⟨⟨k, by omega⟩, by simpa [slotsIn] using hk, rfl⟩

/-- The pairs with an age of the keys `q, ..., q' - 1`, by walkers. -/
lemma gone_firstT (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) {q q' : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (hq' : q' ≤ n)
    (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    gone true (fun x => q ≤ x ∧ x < q') c l ≤ n + ∑ a ∈ slotsIn n q q',
      (nearF t (crun c l) (wrun (outR n M) c (tripB (slotsIn n q q') (outR n M) c a
        (mk (outR n M) (pos a (c a)))) l) +
      ∑ k ∈ range n, ∑ e : Bool, farF4 t ((k * M : ℕ) : ℤ) (crun c l)
        (srun (outR n M) (0 : Fin 4) 1 e c (quadB (slotsIn n q q') (outR n M) c a
          (pairB (slotsIn n 0 q) (outR n M) e c ((k * M : ℕ) : ℤ))) l)) := by
  classical
  obtain ⟨W, hW, hmem⟩ := gone_set (fun x => q ≤ x ∧ x < q') c l
  rw [hW]
  have hn0 : 0 < n := by omega
  have henv : ∀ k : ℕ, Env q (crun c l) (stampT c l)
      fun e => srun (outR n M) 0 1 e c (pairB (slotsIn n 0 q) (outR n M) e c ((k * M : ℕ) : ℤ)) l := by
    intro k
    have h1 := Env.start (O := slotsIn n 0 q) ⟨⟨0, hn0⟩, by simp [slotsIn]; omega⟩ c
      (b := fun k => (k : ℕ)) (r := q) (fun x => by simp [slotsIn]) (z := ((k * M : ℕ) : ℤ))
      (by positivity)
    exact h1.run hn l (θ := n) hqn
  have key := pairs_le hn ht (slotsIn n q q') c l W (fun p hp => (hmem p hp).1)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := (hmem p hp).2.1
      obtain ⟨a, ha, ha'⟩ := stampT_tok c [] l (u := p.2) (by
        rw [List.nil_append, List.length_nil]; omega)
      have ha'' : stampT c l p.2 = a := ha'
      refine ⟨a, ?_, ha⟩
      rw [ha''] at h1 h2
      simpa [slotsIn] using ⟨h1, h2⟩)
    (fun e k => srun (outR n M) 0 1 e c (pairB (slotsIn n 0 q) (outR n M) e c
      ((k * M : ℕ) : ℤ)) l 1)
    (fun p hp k _ => (henv k).away fun x h1 h2 =>
      (hmem p hp).2.1.1.trans ((hmem p hp).2.2 x h1 h2))
    (fun a => mk (outR n M) (pos a (c a)))
  refine key.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => ?_
  rw [far4_eq]

/-- The pairs with an age of the keys `q, ..., q' - 1`. -/
theorem firstT_av : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 1 ≤ C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n + 1 ≤ M → ∀ (o : Way) (T q q' : ℕ), 1 ≤ q → 2 * q ≤ q' →
      q' ≤ 2 * q + 1 → q' ≤ n →
      av (n := n) (M := M) o T (gone true fun x => q ≤ x ∧ x < q') ≤ C * n := by
  obtain ⟨N, C, hN, hC, h⟩ := sparse_far
  have hCv := Cv16_pos
  have hK : 0 < Kr 3 := lt_of_lt_of_le one_pos (Kr_ge 3)
  refine ⟨N, 1 + (2 * (256 * (129 * Cv16 + 1 + Kr 3) * 4) + 2 * C), hN, ?_, ?_⟩
  · have : 0 ≤ 2 * (256 * (129 * Cv16 + 1 + Kr 3) * 4) := by positivity
    linarith
  intro n M _ _ hn hnM o T q q' hq h1 h2 h3
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  set O := slotsIn n 0 q with hO
  set S := slotsIn n q q' with hS
  have cO : O.card = q := by rw [hO, card_slotsIn (by omega)]; omega
  have cS : S.card = q' - q := card_slotsIn h3
  have hOn : O.Nonempty := by rw [← card_pos, cO]; omega
  have hSn : S.Nonempty := by rw [← card_pos, cS]; omega
  have hd : Disjoint O S := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [hO, hS, slotsIn, mem_filter] at hx hx'
    omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : (1 : ℝ) ≤ n / O.card := by
    rw [cO, le_div_iff₀ hq0, one_mul]; exact_mod_cast (by omega : q ≤ n)
  have hlS : (n : ℝ) / S.card ≤ n / O.card := by
    have : (O.card : ℝ) ≤ S.card := by exact_mod_cast (by omega : O.card ≤ S.card)
    have h0 : (0 : ℝ) < O.card := by rw [cO]; exact hq0
    gcongr
  have ht : 1 ≤ tt n T + n / O.card := by have := one_le_tt n T; linarith
  have h4 := sparse_near (hN.trans hn) hnM (o.wi (outR n M)) T hSn hl hlS
  have h5 : ∀ e : Bool, ∀ k : ℕ, _ := fun e k =>
    h n M hn hnM (o.wi (outR n M)) e T ((k * M : ℕ) : ℤ) O S hOn hd (by omega) (by omega)
  refine (av_mono fun c l _ => gone_firstT hn2 ht hq (by omega) h3 c l).trans ?_
  rw [av_add, av_const]
  have e1 : av o T (fun (c : Fin n → Fin M) l => ∑ a ∈ S,
      (nearF (tt n T + n / O.card) (crun c l) (wrun (outR n M) c (tripB S (outR n M) c a
        (mk (outR n M) (pos a (c a)))) l) +
      ∑ k ∈ range n, ∑ e : Bool, farF4 (tt n T + n / O.card) ((k * M : ℕ) : ℤ) (crun c l)
        (srun (outR n M) (0 : Fin 4) 1 e c (quadB S (outR n M) c a
          (pairB O (outR n M) e c ((k * M : ℕ) : ℤ))) l))) =
      cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a ∈ S,
        (itr Q (o.wi (outR n M)) T (nearF (tt n T + n / O.card))) c
          (tripB S (outR n M) c a (mk (outR n M) (pos a (c a))))) +
      ∑ k ∈ range n, ∑ e : Bool, cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a ∈ S,
        (itr (fun o => QQ 1 1 true o 0 1 e) (o.wi (outR n M)) T (farF4 (tt n T + n / O.card) ((k * M : ℕ) : ℤ))) c
          (quadB S (outR n M) c a (pairB O (outR n M) e c ((k * M : ℕ) : ℤ)))) := by
    unfold av
    simp only [← cav_sum]
    rw [← cav_add]
    refine cav_congr fun c _ => ?_
    simp only [lav_sum, lav_add, Q_iter_eq_lav, QQ_iter_eq_lav]
    rw [sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
  rw [e1]
  have h6 : ∑ k ∈ range n, ∑ e : Bool, cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a ∈ S,
        (itr (fun o => QQ 1 1 true o 0 1 e) (o.wi (outR n M)) T (farF4 (tt n T + n / O.card) ((k * M : ℕ) : ℤ))) c
          (quadB S (outR n M) c a (pairB O (outR n M) e c ((k * M : ℕ) : ℤ)))) ≤ n * (2 * C) := by
    calc _ ≤ ∑ _k ∈ range n, 2 * C := by
          refine sum_le_sum fun k _ => ?_
          rw [Fintype.sum_bool]
          have a1 := h5 true k
          have a2 := h5 false k
          linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h7 : (S.card : ℝ) * (n / O.card) ≤ 2 * n := by
    have : (S.card : ℝ) ≤ 2 * q := by rw [cS]; exact_mod_cast (by omega : q' - q ≤ 2 * q)
    rw [cO, ← mul_div_assoc, div_le_iff₀ hq0]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h8 : (S.card : ℝ) * (256 * (129 * Cv16 + 1 + Kr 3) * (4 * (n / O.card))) ≤
      n * (2 * (256 * (129 * Cv16 + 1 + Kr 3) * 4)) := by
    calc _ = 256 * (129 * Cv16 + 1 + Kr 3) * 4 * (S.card * (n / O.card)) := by ring
      _ ≤ 256 * (129 * Cv16 + 1 + Kr 3) * 4 * (2 * n) := by gcongr
      _ = _ := by ring
  calc _ ≤ (n : ℝ) + (n * (2 * (256 * (129 * Cv16 + 1 + Kr 3) * 4)) + n * (2 * C)) := by
        gcongr
        exact h4.trans h8
    _ = _ := by ring

/-- The oldest stamp is at one key. -/
lemma gone_zeroT (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    gone true (fun x => x < 1) c l ≤ n := by
  classical
  obtain ⟨W, hW, hmem⟩ := gone_set (fun x => x < 1) c l
  rw [hW]
  have hn0 := Nat.pos_of_neZero n
  have htok : ∀ p ∈ W, tok c l ⟨0, hn0⟩ p.2 := by
    intro p hp
    obtain ⟨a, ha, ha'⟩ := stampT_tok c [] l (u := p.2) (by
      rw [List.nil_append, List.length_nil]; have := (hmem p hp).2.1; omega)
    have ha'' : stampT c l p.2 = a := ha'
    have h1 := (hmem p hp).2.1
    have : a = ⟨0, hn0⟩ := Fin.ext (by simp only; omega)
    rw [← this]; exact ha
  have h1 : W.card ≤ (univ : Finset (Fin n)).card := by
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    rintro ⟨i, v'⟩ hq ⟨i', v''⟩ hq' (rfl : i = i')
    exact Prod.ext rfl (tok_unique (htok _ hq) (htok _ hq'))
  rw [card_univ, Fintype.card_fin] at h1
  exact_mod_cast h1

end Coin
