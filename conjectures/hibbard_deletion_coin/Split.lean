import conjectures.hibbard_deletion_coin.Total

/-! The pairs of keys in the tree: at most the keys in the arcs, the pairs of the left spine, and `n`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The stamps when the new key of update `i` has just come. -/
lemma stamp_new {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {i : ℕ} (hi : i < l.length) :
    stamp c (l.take (i + 1)) (sl l i) = n + i ∧ ∀ a, a ≠ sl l i → stamp c (l.take (i + 1)) a < n + i := by
  obtain ⟨p, hp1, hp2, -⟩ := split_at hi
  have hlen : (l.take i).length = i := by rw [List.length_take]; omega
  have h1 : ∀ a, stamp c (l.take i) a < n + i := by
    intro a
    have := brun_lt (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) ((l.take i).map gk) a
    rwa [List.length_map, hlen] at this
  have h2 : stamp c (l.take (i + 1)) = bstep (n + i) (krun (ky c) ((l.take i).map gk)) (stamp c (l.take i))
      p.1 p.2.1 := by
    rw [hp2]
    unfold stamp
    rw [List.map_append, brun_append, List.length_map, hlen]
    rfl
  rw [h2, ← hp1]
  refine ⟨by unfold bstep; simp, fun a ha => ?_⟩
  unfold bstep
  rw [ite_eq_right ha]
  split_ifs
  · exact (min_le_left _ _).trans_lt (h1 a)
  · exact h1 a

/-- A key with the stamp of update `i` holds the walker of its new key, and the older keys hold the
others. -/
lemma stamp_birth {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {i : ℕ} (hi : i < l.length)
    (v : Fin n) (hv : stamp c l v = n + i) :
    tok (crun c (l.take (i + 1))) (l.drop (i + 1)) (sl l i) v ∧
      (∀ z, stamp c l z < stamp c l v → ∃ a, a ≠ sl l i ∧ tok (crun c (l.take (i + 1))) (l.drop (i + 1)) a z) ∧
      ∀ a z, a ≠ sl l i → tok (crun c (l.take (i + 1))) (l.drop (i + 1)) a z → stamp c l z < stamp c l v := by
  have hlen : (l.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  obtain ⟨g1, g2⟩ := stamp_new (c := c) hi
  have h1 : ∀ a, stamp c (l.take (i + 1)) a < n + (i + 1) := by
    intro a
    by_cases ha : a = sl l i
    · rw [ha, g1]; omega
    · have := g2 a ha; omega
  have h2 : stamp c l = brun (n + (i + 1)) (ky (crun c (l.take (i + 1)))) (stamp c (l.take (i + 1)))
      ((l.drop (i + 1)).map gk) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) l]
    unfold stamp
    rw [List.map_append, brun_append, List.length_map, ky_crun, hlen]
  obtain ⟨h3, h4⟩ := trun_brun h1 ((l.drop (i + 1)).map gk) (n + (i + 1)) (ky (crun c (l.take (i + 1))))
    (stamp c (l.take (i + 1))) (fun a u => a = u) le_rfl (by rintro a _ rfl; exact le_rfl)
    (fun u _ => ⟨u, rfl, rfl⟩)
  rw [← h2] at h3 h4
  refine ⟨?_, fun z hz => ?_, fun a z ha hz => ?_⟩
  · obtain ⟨a, ha, hb⟩ := h4 v (by omega)
    by_cases h : a = sl l i
    · rw [← h]; exact ha
    · have := g2 a h; omega
  · obtain ⟨a, ha, hb⟩ := h4 z (by omega)
    refine ⟨a, ?_, ha⟩
    rintro rfl
    omega
  · have := h3 a z hz
    have := g2 a ha
    omega

/-- The place of a walker that is still there. -/
lemma tok_loc (hn : 2 ≤ n) {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a u : Fin n}
    (h : tok c l a u) : lrun c l (pos a (c a)) = ky (crun c l) u := by
  have h1 := ((tok_track hn c l).here a u).1 h
  rw [← h1.2, wrun_loc]; rfl

lemma tok_mono {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a a' u u' : Fin n}
    (h : tok c l a u) (h' : tok c l a' u') (hlt : ky c a < ky c a') : ky (crun c l) u ≤ ky (crun c l) u' := by
  have := (trun_mono (ky c) (l.map gk) (ky c) _ (good_grid c l) (by rintro a a' _ _ rfl rfl h; exact h.le)
    (by rintro a _ _ rfl rfl; rfl)).1 a a' u u' h h' hlt
  rwa [← ky_crun] at this

/-- The neighbour on the left is still there if an older key is at the left. -/
lemma left_alive (hn : 2 ≤ n) {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a a1 v z : Fin n}
    (hv : tok c l a v) (hz : tok c l a1 z) (hne : a1 ≠ a) (hlt : ky (crun c l) z < ky (crun c l) v) :
    ∃ b u, b ≠ a ∧ tok c l b u ∧ lrun c l (lo3 c a 0) = ky (crun c l) u := by
  have h1 : ky c a1 < ky c a := by
    rcases lt_trichotomy (ky c a1) (ky c a) with h | h | h
    · exact h
    · exact absurd (ky_inj c h) hne
    · have := tok_mono hv hz h; omega
  obtain ⟨g1, g2, g3, g4, g5⟩ := lo3_on hn c a
  have h2 : (ky c a1 : ℤ) < pos a (c a) := by rw [← ky_cast]; exact_mod_cast h1
  have h3 : (ky c a1 : ℤ) ≤ lo3 c a 0 := by
    rcases g5 (ky c a1) (by rw [ky_cast]; exact on_key c a1) (by rw [slot_ky]; exact hne) with h | h
    · exact h
    · have : lo3 c a 1 = pos a (c a) := rfl
      omega
  have h4 : lo3 c a 0 < pos a (c a) := g2
  have h5 := eq_ky (by omega : 0 ≤ lo3 c a 0) (by have := pos_lt a (c a); omega) (g1 0)
  set b := slot n (lo3 c a 0) with hb
  have h6 : ky c b < ky c a := by
    have := ky_cast c a
    omega
  have h7 : ∃ u, tok c l b u := by
    by_cases h : a1 = b
    · rw [← h]; exact ⟨z, hz⟩
    · refine tok_between hz hv ?_ h6
      refine lt_of_le_of_ne (by omega) fun h' => h (ky_inj c h')
  obtain ⟨u, hu⟩ := h7
  refine ⟨b, u, ?_, hu, ?_⟩
  · rintro h; rw [h] at h6; omega
  · rw [h5, ky_cast]; exact tok_loc hn hu

lemma right_alive (hn : 2 ≤ n) {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a a1 v z : Fin n}
    (hv : tok c l a v) (hz : tok c l a1 z) (hne : a1 ≠ a) (hlt : ky (crun c l) v < ky (crun c l) z) :
    ∃ b u, b ≠ a ∧ tok c l b u ∧ lrun c l (lo3 c a 2) = ky (crun c l) u := by
  have h1 : ky c a < ky c a1 := by
    rcases lt_trichotomy (ky c a1) (ky c a) with h | h | h
    · have := tok_mono hz hv h; omega
    · exact absurd (ky_inj c h) hne
    · exact h
  obtain ⟨g1, g2, g3, g4, g5⟩ := lo3_on hn c a
  have h2 : (pos a (c a) : ℤ) < ky c a1 := by rw [← ky_cast]; exact_mod_cast h1
  have h3 : lo3 c a 2 ≤ (ky c a1 : ℤ) := by
    rcases g5 (ky c a1) (by rw [ky_cast]; exact on_key c a1) (by rw [slot_ky]; exact hne) with h | h
    · have : lo3 c a 1 = pos a (c a) := rfl
      omega
    · exact h
  have h4 : pos a (c a) < lo3 c a 2 := g3
  have h5 := eq_ky (by have := pos_nonneg a (c a); omega : 0 ≤ lo3 c a 2) (by have := ky_lt c a1; omega) (g1 2)
  set b := slot n (lo3 c a 2) with hb
  have h6 : ky c a < ky c b := by
    have := ky_cast c a
    omega
  have h7 : ∃ u, tok c l b u := by
    by_cases h : a1 = b
    · rw [← h]; exact ⟨z, hz⟩
    · refine tok_between hv hz h6 ?_
      refine lt_of_le_of_ne (by omega) fun h' => h (ky_inj c h').symm
  obtain ⟨u, hu⟩ := h7
  refine ⟨b, u, ?_, hu, ?_⟩
  · rintro h; rw [h] at h6; omega
  · rw [h5, ky_cast]; exact tok_loc hn hu

open Classical in
/-- The pairs of a new key and of a key before it, when some key after the new key is older and none
before it. -/
noncomputable def spine (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) : Finset (Fin n × Fin n) :=
  univ.filter fun q => ky (crun c l) q.1 ≤ ky (crun c l) q.2 ∧ n ≤ stamp c l q.2 ∧
    (∀ z, ky (crun c l) z ≤ ky (crun c l) q.2 → stamp c l q.2 ≤ stamp c l z) ∧
    ∃ z, ky (crun c l) q.2 < ky (crun c l) z ∧ stamp c l z < stamp c l q.2

/-- All the pairs. -/
theorem gone_split (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    gone false (fun x => n ≤ x) c l ≤ n + (spine c l).card +
      ∑ i ∈ range l.length, alL n (bs c l i) * kn (crun c l) (bs c l i) := by
  classical
  set C := ky (crun c l) with hC
  set st := stamp c l with hst
  have hCi : Injective C := ky_inj _
  have hlt : ∀ v, st v < n + l.length := by
    intro v
    have := brun_lt (θ := n) (c := ky c) (b := fun k => (k : ℕ)) (fun k => k.2) (l.map gk) v
    rwa [List.length_map] at this
  have huniq : ∀ v v', n ≤ st v → st v = st v' → v = v' := by
    intro v v' h h'
    have hi : st v - n < l.length := by have := hlt v; omega
    have h1 := (stamp_birth hi v (by change st v = _; omega)).1
    have h2 := (stamp_birth hi v' (by change st v' = _; omega)).1
    exact tok_unique h1 h2
  set S3 : Finset (Fin n × Fin n) := univ.filter fun q => n ≤ st q.2 ∧ C q.1 ≤ C q.2 ∧
    ∀ z, C q.1 ≤ C z → st q.2 ≤ st z with hS3
  set P : ℕ → Finset (Fin n × Fin n) := fun i => univ.filter fun q => st q.2 = n + i ∧ C q.1 ≤ C q.2 ∧
    (∀ z, C q.1 ≤ C z → C z ≤ C q.2 → st q.2 ≤ st z) ∧ (∃ z, C z < C q.2 ∧ st z < st q.2) ∧
      ∃ z, C q.2 < C z ∧ st z < st q.2 with hP
  have h3 : S3.card ≤ n := by
    have : S3.card ≤ (univ : Finset (Fin n)).card := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
      rintro ⟨x, v⟩ hq ⟨x', v'⟩ hq' (rfl : x = x')
      rw [hS3, coe_filter] at hq hq'
      obtain ⟨-, a1, a2, a3⟩ := hq
      obtain ⟨-, b1, b2, b3⟩ := hq'
      simp only at a1 a2 a3 b1 b2 b3
      rw [huniq v v' a1 (le_antisymm (a3 v' b2) (b3 v a2))]
    rwa [card_univ, Fintype.card_fin] at this
  have hPi : ∀ i ∈ range l.length, ((P i).card : ℝ) ≤ alL n (bs c l i) * kn (crun c l) (bs c l i) := by
    intro i hi
    have hi := mem_range.1 hi
    rcases (P i).eq_empty_or_nonempty with h0 | ⟨⟨x0, v⟩, h0⟩
    · rw [h0, card_empty, Nat.cast_zero]
      exact mul_nonneg (alL_nonneg _) (kn_nonneg _ _)
    rw [hP, mem_filter] at h0
    obtain ⟨-, a1, a2, a3, ⟨z, a4, a5⟩, z', a6, a7⟩ := h0
    simp only at a1 a2 a3 a4 a5 a6 a7
    obtain ⟨b1, b2, b3⟩ := stamp_birth hi v a1
    have hrun : crun (crun c (l.take (i + 1))) (l.drop (i + 1)) = crun c l := by
      rw [← crun_append, List.take_append_drop]
    obtain ⟨w, hw, hwz⟩ := b2 z a5
    obtain ⟨w', hw', hwz'⟩ := b2 z' a7
    obtain ⟨d, u, d1, d2, d3⟩ := left_alive hn b1 hwz hw (by rw [hrun]; exact a4)
    obtain ⟨d', u', d1', d2', d3'⟩ := right_alive hn b1 hwz' hw' (by rw [hrun]; exact a6)
    have e1 := tok_loc hn b1
    rw [hrun] at d3 d3' e1
    have f0 : bs c l i 0 = C u := d3
    have f1 : bs c l i 1 = C v := e1
    have f2 : bs c l i 2 = C u' := d3'
    have s1 : st u < st v := b3 d u d1 d2
    have s2 : st u' < st v := b3 d' u' d1' d2'
    obtain ⟨-, o1, o2, -⟩ := bs_order hn c l i
    rw [f0, f1] at o1
    rw [f1, f2] at o2
    have hu : u ≠ v := by rintro rfl; omega
    have hu' : v ≠ u' := by rintro rfl; omega
    have o1' : C u < C v := lt_of_le_of_ne (by exact_mod_cast o1) fun h => hu (hCi h)
    have o2' : C v < C u' := lt_of_le_of_ne (by exact_mod_cast o2) fun h => hu' (hCi h)
    have hal : alL n (bs c l i) = 1 := by
      unfold alL
      rw [f0, f1, f2, ite_eq_left]
      simp only [hC, slot_ky]
      refine ⟨hu, hu', ?_⟩
      rintro rfl; omega
    rw [hal, one_mul]
    unfold kn
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · rintro ⟨x, v'⟩ hq
      rw [hP, coe_filter] at hq
      obtain ⟨-, g1, g2, g3, -⟩ := hq
      simp only at g1 g2 g3
      obtain rfl := huniq v v' (by omega) (by omega)
      rw [coe_filter]
      refine ⟨mem_univ _, ?_⟩
      dsimp only
      rw [f0, f1, ← ky_cast]
      refine ⟨?_, by exact_mod_cast g2⟩
      by_contra h
      push Not at h
      have h' : C x ≤ C u := by exact_mod_cast h
      have := g3 u h' o1'.le
      omega
    · rintro ⟨x, v'⟩ hq ⟨x', v''⟩ hq' (rfl : x = x')
      rw [hP, coe_filter] at hq hq'
      have g1 : st v' = n + i := hq.2.1
      have g2 : st v'' = n + i := hq'.2.1
      rw [huniq v' v'' (by omega) (by omega)]
  have hsub : (univ.filter fun q : Fin n × Fin n => C q.1 ≤ C q.2 ∧ n ≤ st q.2 ∧
      ∀ x, C q.1 ≤ C x → C x ≤ C q.2 → st q.2 ≤ st x) ⊆ (S3 ∪ spine c l) ∪ (range l.length).biUnion P := by
    rintro ⟨x, v⟩ hq
    rw [mem_filter] at hq
    obtain ⟨-, a1, a2, a3⟩ := hq
    simp only at a1 a2 a3
    rw [mem_union, mem_union]
    by_cases hB : ∃ z, C v < C z ∧ st z < st v
    · by_cases hA : ∃ z, C z < C v ∧ st z < st v
      · right
        rw [mem_biUnion]
        refine ⟨st v - n, mem_range.2 (by have := hlt v; omega), ?_⟩
        rw [hP, mem_filter]
        exact ⟨mem_univ _, by change st v = _; omega, a1, a3, hA, hB⟩
      · left; right
        push Not at hA
        unfold spine
        rw [mem_filter]
        refine ⟨mem_univ _, a1, a2, fun z hz => ?_, hB⟩
        rcases hz.eq_or_lt with h | h
        · rw [hCi h]
        · exact hA z h
    · left; left
      push Not at hB
      rw [hS3, mem_filter]
      refine ⟨mem_univ _, a2, a1, fun z hz => ?_⟩
      rcases le_or_gt (C z) (C v) with h | h
      · exact a3 z hz h
      · exact hB z h
  have h4 : gone false (fun x => n ≤ x) c l ≤ ((S3 ∪ spine c l) ∪ (range l.length).biUnion P).card := by
    unfold gone cnt
    rw [Nat.cast_le]
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    congr
  refine h4.trans ?_
  have h5 : (((S3 ∪ spine c l) ∪ (range l.length).biUnion P).card : ℝ) ≤
      (S3.card : ℝ) + (spine c l).card + ∑ i ∈ range l.length, ((P i).card : ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (add_le_add (card_union_le _ _) card_biUnion_le)
  have h6 : (S3.card : ℝ) ≤ n := by exact_mod_cast h3
  have h7 := sum_le_sum hPi
  linarith

end Coin
