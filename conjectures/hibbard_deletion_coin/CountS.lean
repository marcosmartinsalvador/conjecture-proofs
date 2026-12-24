import conjectures.hibbard_deletion_coin.Envelope
import conjectures.hibbard_deletion_coin.Window

/-! Pairs of keys counted by the walkers of some of the slots. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The walkers of a triple after the updates; the third one starts at the next key of `S`. -/
def afterS (S : Finset (Fin n)) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (a : Fin n)
    (x : Walker) : Fin 3 → Walker := wrun (outR n M) c (tripB S (outR n M) c a x) l

lemma afterS_one (hn : 2 ≤ n) {S : Finset (Fin n)} {c : Fin n → Fin M}
    {l : List (Fin n × Bool × Fin M)} {a v : Fin n} (h : tok c l a v) (x : Walker) :
    (afterS S c l a x 1).loc = ky (crun c l) v ∧ (afterS S c l a x 1).rest = ky (crun c l) v := by
  have h1 : afterS S c l a x 1 = wrun (outR n M) c (fam c) l a := by
    unfold afterS; rw [wrun_apply, wrun_apply (s := fam c)]; rfl
  have h2 := ((tok_track hn c l).here a v).1 h
  have h3 := Gone.run l c (fun _ => fam c a) (gone_mk _)
  rw [h1]
  refine ⟨h2.2, ?_⟩
  rw [wrun_apply] at h2 ⊢
  rw [h3.1 h2.1]; exact h2.2

/-- If a later age of `S` is still there, the next age of `S` is at another key. -/
lemma afterS_uu (hn : 2 ≤ n) {S : Finset (Fin n)} {c : Fin n → Fin M}
    {l : List (Fin n × Bool × Fin M)}
    {a v a' v' : Fin n} (h : tok c l a v) (hmax : ∀ b ∈ S, tok c l b v → ky c b ≤ ky c a)
    (ha' : a' ∈ S) (h' : tok c l a' v') (haa : ky c a < ky c a') (x : Walker) :
    uu n (afterS S c l a x) = 1 := by
  classical
  obtain ⟨y, hy1, hy2⟩ := exists_min_image (S.filter fun z => ky c a < ky c z) (ky c)
    ⟨a', by simpa using ⟨ha', haa⟩⟩
  rw [mem_filter] at hy1
  obtain ⟨g1, g2, g3, g4⟩ := distB_first ⟨a', ha'⟩ c (pos a (c a)) true
  set d := distB S c (pos a (c a)) (sg true) (n * M) 1 with hd
  have e1 : ∀ y : ℕ, pos a (c a) + sg true * y = ky c a + y := by
    intro y; rw [ky_cast]; simp [sg]
  have g5 : d ≤ ky c y - ky c a := by
    by_contra g5
    have e2 : pos a (c a) + sg true * ((ky c y - ky c a : ℕ) : ℤ) = ky c y := by
      rw [e1]; have := hy1.2; omega
    refine g4 (ky c y - ky c a) (by have := hy1.2; omega) (by omega) ?_ ?_
    · rw [e2, slot_ky]; exact hy1.1
    · rw [e2, slot_ky, lev_ky]
  have hyM := ky_lt c y
  have g6 := eq_ky (by rw [e1]; positivity) (by rw [e1]; have := hy1.2; omega) g3
  have g7 := hy2 _ (mem_filter.2 ⟨g2, by rw [e1] at g6 ⊢; omega⟩)
  have g8 : pos a (c a) + sg true * d = ky c y := by
    have := hy1.2
    rw [e1] at g6 g7 ⊢; omega
  have h2 : afterS S c l a x 2 = wrun (outR n M) c (fam c) l y := by
    unfold afterS; rw [wrun_apply, wrun_apply (s := fam c)]
    have : tripB S (outR n M) c a x 2 = fam c y := by
      unfold fam
      rw [← ky_cast, ← g8]
      rfl
    rw [this]
  obtain ⟨u, hu⟩ : ∃ u, tok c l y u := by
    have h3 := hy2 a' (by simpa using ⟨ha', haa⟩)
    rcases h3.eq_or_lt with h4 | h4
    · rw [ky_inj c h4]; exact ⟨v', h'⟩
    · exact tok_between h h' hy1.2 h4
  have h4 := ((tok_track hn c l).here y u).1 hu
  have h5 := afterS_one (S := S) hn h x
  unfold uu
  rw [h5.1, h2, h4.2, slot_ky, slot_ky, ite_eq_right]
  rintro rfl
  have := hmax y hy1.1 hu
  have := hy1.2
  omega

/-- Counting by the ages of `S`. -/
lemma count_agesS (hn : 2 ≤ n) (S : Finset (Fin n)) (c : Fin n → Fin M)
    (l : List (Fin n × Bool × Fin M))
    {N f : Fin n → ℝ} (h0 : ∀ v, (¬ ∃ a ∈ S, tok c l a v) → N v ≤ 0) (h1 : ∀ v, N v ≤ n)
    (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a ∈ S, ∀ v, tok c l a v → (∀ x, uu n (afterS S c l a x) = 1) → N v ≤ f a) :
    ∑ v, N v ≤ n + ∑ a ∈ S, f a := by
  classical
  have hf0 : 0 ≤ ∑ a ∈ S, f a := sum_nonneg fun a _ => hf a
  by_cases hex : ∃ a ∈ S, ∃ v, tok c l a v
  swap
  · have : ∑ v, N v ≤ ∑ _v : Fin n, (0 : ℝ) :=
      sum_le_sum fun v _ => h0 v fun ⟨a, ha, hav⟩ => hex ⟨a, ha, v, hav⟩
    rw [sum_const_zero] at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨a0, ha0, v0, h00⟩ := hex
  obtain ⟨g, hg1, hg2⟩ := exists_max_image (S.filter fun a => ∃ v, tok c l a v) (ky c)
    ⟨a0, by simpa using ⟨ha0, v0, h00⟩⟩
  rw [mem_filter] at hg1
  obtain ⟨hgS, vg, hvg⟩ := hg1
  have hm : ∀ v, ∃ a, (∃ a ∈ S, tok c l a v) → a ∈ S ∧ tok c l a v ∧
      ∀ b ∈ S, tok c l b v → ky c b ≤ ky c a := by
    intro v
    by_cases hv : ∃ a ∈ S, tok c l a v
    · obtain ⟨a, ha1, ha2⟩ := exists_max_image (S.filter fun a => tok c l a v) (ky c)
        (by obtain ⟨a, ha, hav⟩ := hv; exact ⟨a, by simpa using ⟨ha, hav⟩⟩)
      rw [mem_filter] at ha1
      exact ⟨a, fun _ => ⟨ha1.1, ha1.2, fun b hb hbv => ha2 b (by simpa using ⟨hb, hbv⟩)⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose m hm using hm
  set R := univ.filter fun v => v ≠ vg ∧ ∃ a ∈ S, tok c l a v with hR
  have h2 : ∑ v, N v ≤ n + ∑ v ∈ R, f (m v) := by
    rw [← add_sum_erase _ _ (mem_univ vg)]
    refine add_le_add (h1 vg) ?_
    have hsub : R ⊆ univ.erase vg := by
      intro v hv
      rw [hR, mem_filter] at hv
      rw [mem_erase]; exact ⟨hv.2.1, mem_univ _⟩
    rw [← sum_sdiff hsub]
    have h3 : ∑ v ∈ univ.erase vg \ R, N v ≤ 0 := by
      refine sum_nonpos fun v hv => h0 v fun hv' => ?_
      rw [mem_sdiff, mem_erase, hR, mem_filter] at hv
      exact hv.2 ⟨mem_univ _, hv.1.1, hv'⟩
    have h4 : ∑ v ∈ R, N v ≤ ∑ v ∈ R, f (m v) := by
      refine sum_le_sum fun v hv => ?_
      rw [hR, mem_filter] at hv
      obtain ⟨m0, m1, m2⟩ := hm v hv.2.2
      refine h _ m0 _ m1 fun x => afterS_uu hn m1 m2 hgS hvg ?_ x
      have m3 := hg2 (m v) (by simpa using ⟨m0, v, m1⟩)
      refine lt_of_le_of_ne m3 fun h5 => hv.2.1 ?_
      have h6 := ky_inj c h5
      rw [h6] at m1
      exact tok_unique m1 hvg
    linarith
  refine h2.trans ?_
  have h3 : ∑ v ∈ R, f (m v) = ∑ a ∈ R.image m, f a := by
    rw [sum_image]
    intro v hv v' hv' hvv
    rw [hR, coe_filter] at hv hv'
    have m1 := (hm v hv.2.2).2.1
    have m2 := (hm v' hv'.2.2).2.1
    change m v = m v' at hvv
    rw [hvv] at m1
    exact tok_unique m1 m2
  rw [h3]
  have h5 : R.image m ⊆ S := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
    rw [hR, mem_filter] at hv
    exact (hm v hv.2.2).1
  have := sum_le_sum_of_subset_of_nonneg (f := f) h5 fun a _ _ => hf a
  linarith

/-- The bound for a set of pairs by walkers. For each cell there are two places, and no pair is
between them. -/
theorem pairs_le (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) (S : Finset (Fin n)) (c : Fin n → Fin M)
    (l : List (Fin n × Bool × Fin M)) (W : Finset (Fin n × Fin n))
    (h1 : ∀ q ∈ W, ky (crun c l) q.1 ≤ ky (crun c l) q.2)
    (h2 : ∀ q ∈ W, ∃ a ∈ S, tok c l a q.2) (X : Bool → ℕ → Walker)
    (h3 : ∀ q ∈ W, ∀ k < n, (X false k).rest < ky (crun c l) q.1 ∨
      (ky (crun c l) q.2 : ℤ) < (X true k).rest) (x0 : Fin n → Walker) :
    (W.card : ℝ) ≤ n + ∑ a ∈ S, (nearF t (crun c l) (afterS S c l a (x0 a)) +
      ∑ k ∈ range n, ∑ e : Bool, farF t ((k * M : ℕ) : ℤ) (crun c l)
        ![X e k, afterS S c l a (x0 a) 1, afterS S c l a (x0 a) 2]) := by
  classical
  have hM := M_pos' (M := M)
  set cT := crun c l with hcT
  have hsum : (W.card : ℝ) = ∑ v, ((W.filter fun q => q.2 = v).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    push_cast; rfl
  have hnear : ∀ s : Fin 3 → Walker, 0 ≤ nearF t cT s := fun s =>
    mul_nonneg (uu_nonneg s) (num_nonneg _ _ _)
  have hfar : ∀ z (s : Fin 3 → Walker), 0 ≤ farF t z cT s := by
    intro z s
    unfold farF
    refine mul_nonneg (uu_nonneg s) ?_
    split_ifs with h
    · have := num_nonneg cT (s 1).rest (4 * ((s 1).rest - z : ℝ))
      have h1 : (0 : ℝ) ≤ (s 1).rest - z := le_trans (by positivity) h.1
      positivity
    · exact le_rfl
  have hfar' : ∀ a, 0 ≤ ∑ k ∈ range n, ∑ e : Bool, farF t ((k * M : ℕ) : ℤ) cT
        ![X e k, afterS S c l a (x0 a) 1, afterS S c l a (x0 a) 2] :=
    fun a => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hfar _ _
  rw [hsum]
  refine count_agesS hn S c l ?_ ?_ (fun a => add_nonneg (hnear _) (hfar' a)) ?_
  · intro v hv
    rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, v'⟩ hq rfl
    exact hv (h2 _ hq)
  · intro v
    have : (W.filter fun q => q.2 = v).card ≤ (univ : Finset (Fin n)).card := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
      rintro ⟨i, v'⟩ hq ⟨i', v''⟩ hq' (rfl : i = i')
      rw [coe_filter] at hq hq'
      have h1 : v' = v := hq.2
      have h2 : v'' = v := hq'.2
      rw [h1, h2]
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  · intro a haS v hav huu
    set F := W.filter fun q => q.2 = v with hF
    rcases F.eq_empty_or_nonempty with h0 | h0
    · rw [h0, card_empty, Nat.cast_zero]
      exact add_nonneg (hnear _) (hfar' a)
    obtain ⟨⟨i, v'⟩, hq, hmin⟩ := exists_min_image F (fun q => ky cT q.1) h0
    rw [hF, mem_filter] at hq
    obtain ⟨hqW, rfl⟩ := hq
    simp only at hav hF hmin
    have q3 := h3 _ hqW
    simp only at q3
    have hNv : (F.card : ℝ) ≤ num cT (ky cT v') (((ky cT v' : ℤ) - ky cT i : ℤ) : ℝ) := by
      unfold num
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        have g1 := hmin q hq
        rw [mem_coe, hF, mem_filter] at hq
        have g2 : ky cT q.1 ≤ ky cT v' := by
          have g2 := h1 _ hq.1
          rw [hq.2] at g2
          exact g2
        rw [coe_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← ky_cast]
        constructor
        · omega
        · have g3 : (ky cT v' : ℤ) - ky cT q.1 ≤ (ky cT v' : ℤ) - ky cT i := by omega
          exact_mod_cast g3
      · rintro ⟨i, v''⟩ hq ⟨i', v'''⟩ hq' (rfl : i = i')
        rw [hF, coe_filter] at hq hq'
        have h1 : v'' = v' := hq.2
        have h2 : v''' = v' := hq'.2
        rw [h1, h2]
    refine hNv.trans ?_
    by_cases hd : ((ky cT v' : ℤ) - ky cT i : ℤ) ≤ 4 * (t * M)
    · refine le_trans ?_ (le_add_of_nonneg_right (hfar' a))
      unfold nearF
      rw [huu, one_mul, (afterS_one hn hav _).2]
      exact num_mono _ _ hd
    · push Not at hd
      refine le_trans ?_ (le_add_of_nonneg_left (hnear _))
      have g1 := far_sum cT ht (i0 := ky cT i) (v := ky cT v') (by positivity) (ky_lt _ _) hd
        (fun k => if (X false k).rest < ky cT i then (X false k).rest else (X true k).rest)
        (fun k hk => by
          split_ifs with h
          · exact Or.inl h
          · exact Or.inr ((q3 k hk).resolve_left h))
      refine g1.trans (sum_le_sum fun k _ => ?_)
      have huu' : ∀ e, uu n ![X e k, afterS S c l a (x0 a) 1, afterS S c l a (x0 a) 2] = 1 :=
        fun e => by rw [← huu (x0 a)]; rfl
      have e2 : ∀ e, farF t ((k * M : ℕ) : ℤ) cT
          ![X e k, afterS S c l a (x0 a) 1, afterS S c l a (x0 a) 2] =
          if t * M ≤ ((ky cT v' : ℤ) - (k * M : ℕ) : ℝ) ∧ ((ky cT v' : ℤ) - (k * M : ℕ) : ℝ) / 3 ≤
            |((X e k).rest - (k * M : ℕ) : ℝ)| then
          3 * M / ((ky cT v' : ℤ) - (k * M : ℕ) : ℝ) *
            num cT (ky cT v') (4 * ((ky cT v' : ℤ) - (k * M : ℕ) : ℝ)) else 0 := by
        intro e
        unfold farF
        rw [huu' e, one_mul]
        have : (![X e k, afterS S c l a (x0 a) 1, afterS S c l a (x0 a) 2] 1).rest = ky cT v' :=
          (afterS_one hn hav _).2
        rw [this]
        rfl
      rw [Fintype.sum_bool]
      by_cases h : (X false k).rest < ky cT i
      · simp only [h, ite_true]
        rw [← e2 false]
        exact le_add_of_nonneg_left (hfar _ _)
      · simp only [h, ite_false]
        rw [← e2 true]
        exact le_add_of_nonneg_right (hfar _ _)

end Coin
