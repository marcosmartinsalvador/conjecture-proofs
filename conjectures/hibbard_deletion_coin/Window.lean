import conjectures.hibbard_deletion_coin.Next

/-! The keys of a window of ages, counted by walkers. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The age of the key `a` is now at `u`. -/
def tok (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (a u : Fin n) : Prop :=
  trun (ky c) (fun a u => a = u) (l.map gk) a u

lemma tok_track (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) :
    Track (crun c l) (tok c l) (wrun (outR n M) c (fam c) l) := (track_start c).run hn l

omit [NeZero n] [NeZero M] in
lemma tok_unique {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a u u' : Fin n}
    (h : tok c l a u) (h' : tok c l a u') : u = u' :=
  (trun_mono (ky c) _ _ _ (good_grid c l) (by rintro a a' _ _ rfl rfl h; exact h.le)
    (by rintro a _ _ rfl rfl; rfl)).2 a u u' h h'

lemma tok_between {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a x a' u u' : Fin n}
    (h : tok c l a u) (h' : tok c l a' u') (h1 : ky c a < ky c x) (h2 : ky c x < ky c a') :
    ∃ y, tok c l x y :=
  trun_between (ky c) _ _ _ (good_grid c l) (by rintro a a' _ _ rfl rfl h; exact h.le)
    (by rintro a _ _ rfl rfl; rfl) (fun _ x _ _ _ _ _ _ _ => ⟨x, rfl⟩) a x a' u u' h h' h1 h2

/-- The walkers of a triple after the updates. -/
def after (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (a : Fin n) (x : Walker) :
    Fin 3 → Walker := wrun (outR n M) c (trip (outR n M) c a x) l

lemma after_one (hn : 2 ≤ n) {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)} {a v : Fin n}
    (h : tok c l a v) (x : Walker) :
    (after c l a x 1).loc = ky (crun c l) v ∧ (after c l a x 1).rest = ky (crun c l) v := by
  have h1 : after c l a x 1 = wrun (outR n M) c (fam c) l a := by
    unfold after; rw [wrun_apply, wrun_apply (s := fam c)]; rfl
  have h2 := ((tok_track hn c l).here a v).1 h
  have h3 := Gone.run l c (fun _ => fam c a) (gone_mk _)
  rw [h1]
  refine ⟨h2.2, ?_⟩
  rw [wrun_apply] at h2 ⊢
  rw [h3.1 h2.1]; exact h2.2

/-- If a later age is still there, the next age is at another key. -/
lemma after_uu (hn : 2 ≤ n) {c : Fin n → Fin M} {l : List (Fin n × Bool × Fin M)}
    {a v a' v' : Fin n} (h : tok c l a v) (hmax : ∀ b, tok c l b v → ky c b ≤ ky c a)
    (h' : tok c l a' v') (haa : ky c a < ky c a') (x : Walker) : uu n (after c l a x) = 1 := by
  classical
  obtain ⟨y, hy1, hy2⟩ := exists_min_image (univ.filter fun z => ky c a < ky c z) (ky c)
    ⟨a', by simpa using haa⟩
  rw [mem_filter] at hy1
  have hnb : IsNb true (ky c) a y := by
    unfold IsNb; simp only [ite_true]
    exact ⟨hy1.2, fun w hw => hy2 w (by simpa using hw)⟩
  obtain ⟨g0, g1, g2⟩ := (nb_iff hn c a y true).1 hnb
  have g3 := eq_ky g0 g1 (hopTo_spec hn c a true).1
  rw [g2, ky_cast] at g3
  have h2 : after c l a x 2 = wrun (outR n M) c (fam c) l y := by
    unfold after; rw [wrun_apply, wrun_apply (s := fam c)]
    have : trip (outR n M) c a x 2 = fam c y := by
      unfold fam
      rw [← g3]
      change mk (outR n M) (pos a (c a) + next c a true) = _
      unfold hopTo; simp [sg]
    rw [this]
  obtain ⟨u, hu⟩ : ∃ u, tok c l y u := by
    have h3 := hy2 a' (by simpa using haa)
    rcases h3.eq_or_lt with h4 | h4
    · rw [ky_inj c h4]; exact ⟨v', h'⟩
    · exact tok_between h h' hy1.2 h4
  have h4 := ((tok_track hn c l).here y u).1 hu
  have h5 := after_one hn h x
  unfold uu
  rw [h5.1, h2, h4.2, slot_ky, slot_ky, ite_eq_right]
  rintro rfl
  have := hmax y hu
  have := hy1.2
  omega

/-- Counting by the ages: all but one of the keys with an age are counted by walkers that have not
met. -/
lemma count_ages (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M))
    {N f : Fin n → ℝ} (h0 : ∀ v, (¬ ∃ a, tok c l a v) → N v ≤ 0) (h1 : ∀ v, N v ≤ n)
    (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a v, tok c l a v → (∀ x, uu n (after c l a x) = 1) → N v ≤ f a) :
    ∑ v, N v ≤ n + ∑ a, f a := by
  classical
  have hf0 : 0 ≤ ∑ a, f a := sum_nonneg fun a _ => hf a
  by_cases hex : ∃ a v, tok c l a v
  swap
  · have : ∑ v, N v ≤ ∑ _v : Fin n, (0 : ℝ) :=
      sum_le_sum fun v _ => h0 v fun ⟨a, ha⟩ => hex ⟨a, v, ha⟩
    rw [sum_const_zero] at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨a0, v0, h00⟩ := hex
  obtain ⟨g, hg1, hg2⟩ := exists_max_image (univ.filter fun a => ∃ v, tok c l a v) (ky c)
    ⟨a0, by simpa using ⟨v0, h00⟩⟩
  rw [mem_filter] at hg1
  obtain ⟨-, vg, hvg⟩ := hg1
  have hm : ∀ v, ∃ a, (∃ a, tok c l a v) → tok c l a v ∧ ∀ b, tok c l b v → ky c b ≤ ky c a := by
    intro v
    by_cases hv : ∃ a, tok c l a v
    · obtain ⟨a, ha1, ha2⟩ := exists_max_image (univ.filter fun a => tok c l a v) (ky c)
        (by obtain ⟨a, ha⟩ := hv; exact ⟨a, by simpa using ha⟩)
      rw [mem_filter] at ha1
      exact ⟨a, fun _ => ⟨ha1.2, fun b hb => ha2 b (by simpa using hb)⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose m hm using hm
  set S := univ.filter fun v => v ≠ vg ∧ ∃ a, tok c l a v with hS
  have h2 : ∑ v, N v ≤ n + ∑ v ∈ S, f (m v) := by
    rw [← add_sum_erase _ _ (mem_univ vg)]
    refine add_le_add (h1 vg) ?_
    have hsub : S ⊆ univ.erase vg := by
      intro v hv
      rw [hS, mem_filter] at hv
      rw [mem_erase]; exact ⟨hv.2.1, mem_univ _⟩
    rw [← sum_sdiff hsub]
    have h3 : ∑ v ∈ univ.erase vg \ S, N v ≤ 0 := by
      refine sum_nonpos fun v hv => h0 v fun hv' => ?_
      rw [mem_sdiff, mem_erase, hS, mem_filter] at hv
      exact hv.2 ⟨mem_univ _, hv.1.1, hv'⟩
    have h4 : ∑ v ∈ S, N v ≤ ∑ v ∈ S, f (m v) := by
      refine sum_le_sum fun v hv => ?_
      rw [hS, mem_filter] at hv
      obtain ⟨m1, m2⟩ := hm v hv.2.2
      refine h _ _ m1 fun x => after_uu hn m1 m2 hvg ?_ x
      have m3 := hg2 (m v) (by simpa using ⟨v, m1⟩)
      refine lt_of_le_of_ne m3 fun h5 => hv.2.1 ?_
      have h6 := ky_inj c h5
      rw [h6] at m1
      exact tok_unique m1 hvg
    linarith
  refine h2.trans ?_
  have h3 : ∑ v ∈ S, f (m v) = ∑ a ∈ S.image m, f a := by
    rw [sum_image]
    intro v hv v' hv' hvv
    rw [hS, coe_filter] at hv hv'
    have m1 := (hm v hv.2.2).1
    have m2 := (hm v' hv'.2.2).1
    change m v = m v' at hvv
    rw [hvv] at m1
    exact tok_unique m1 m2
  rw [h3]
  have := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (S.image m)) fun a _ _ => hf a
  linarith

omit [NeZero n] [NeZero M] in
lemma num_mono (c : Fin n → Fin M) (v : ℤ) {h h' : ℝ} (hh : h ≤ h') : num c v h ≤ num c v h' := by
  unfold num
  refine sum_le_sum fun i _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans hh⟩ h2
  · norm_num
  · exact le_rfl

/-- There are many cells in the middle of a long stretch without old ages. -/
lemma far_sum (c : Fin n → Fin M) {t : ℝ} (ht : 1 ≤ t) {i0 v : ℤ} (hi0 : 0 ≤ i0) (hv : v < n * M)
    (hd : 4 * (t * M) < ((v - i0 : ℤ) : ℝ)) (ρ : ℕ → ℤ) (hρ : ∀ k < n, ρ k < i0 ∨ v < ρ k) :
    num c v ((v - i0 : ℤ) : ℝ) ≤ ∑ k ∈ range n,
      if t * M ≤ (v - (k * M : ℕ) : ℝ) ∧ (v - (k * M : ℕ) : ℝ) / 3 ≤ |(ρ k - (k * M : ℕ) : ℝ)| then
        3 * M / (v - (k * M : ℕ) : ℝ) * num c v (4 * (v - (k * M : ℕ) : ℝ)) else 0 := by
  have hM := M_pos' (M := M)
  set d : ℝ := ((v - i0 : ℤ) : ℝ) with hdd
  have hd' : d = v - i0 := by rw [hdd]; push_cast; ring
  have hd4 : 4 * M < d := by nlinarith
  have hd0 : 0 < d := by linarith
  have hN := num_nonneg c v d
  have hi0' : (0 : ℝ) ≤ i0 := by exact_mod_cast hi0
  have hv' : (v : ℝ) < n * M := by exact_mod_cast hv
  set α := ⌈((i0 : ℝ) + d / 4) / M⌉₊ with hα
  set β := ⌊((v : ℝ) - d / 4) / M⌋₊ with hβ
  have a0 : (0 : ℝ) ≤ ((v : ℝ) - d / 4) / M := by apply div_nonneg _ hM.le; linarith
  have a1 : (α : ℝ) < ((i0 : ℝ) + d / 4) / M + 1 := Nat.ceil_lt_add_one (by positivity)
  have a2 : ((v : ℝ) - d / 4) / M < β + 1 := Nat.lt_floor_add_one _
  have hmem : ∀ k ∈ Icc α β, (i0 : ℝ) + d / 4 ≤ k * M ∧ (k : ℝ) * M ≤ v - d / 4 := by
    intro k hk
    rw [mem_Icc] at hk
    constructor
    · have h1 : ((i0 : ℝ) + d / 4) / M ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk.1)
      rwa [div_le_iff₀ hM] at h1
    · have h1 : (k : ℝ) ≤ ((v : ℝ) - d / 4) / M :=
        le_trans (by exact_mod_cast hk.2) (Nat.floor_le a0)
      rwa [le_div_iff₀ hM] at h1
  have hsub : Icc α β ⊆ range n := by
    intro k hk
    have h1 := (hmem k hk).2
    rw [mem_range]
    have : (k : ℝ) * M < n * M := by linarith
    have := lt_of_mul_lt_mul_right this hM.le
    exact_mod_cast this
  have hcard : d / (4 * M) ≤ (Icc α β).card := by
    rw [Nat.card_Icc]
    have h1 : (β : ℝ) + 1 - α ≤ ((β + 1 - α : ℕ) : ℝ) := by
      rcases le_total α (β + 1) with h | h
      · rw [Nat.cast_sub h]; push_cast; exact le_rfl
      · rw [Nat.sub_eq_zero_of_le h]
        have : (β : ℝ) + 1 ≤ α := by exact_mod_cast h
        simp; linarith
    have h2 : ((v : ℝ) - d / 4) / M - ((i0 : ℝ) + d / 4) / M = d / (2 * M) := by
      rw [← sub_div, hd']; field_simp; ring
    have h3 : d / (2 * M) = 2 * (d / (4 * M)) := by field_simp; norm_num
    have h4 : 1 < d / (4 * M) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  calc num c v d = d / (4 * M) * (4 * M / d * num c v d) := by field_simp
    _ ≤ (Icc α β).card * (4 * M / d * num c v d) := by gcongr
    _ = ∑ _k ∈ Icc α β, 4 * M / d * num c v d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Icc α β,
      (if t * M ≤ (v - (k * M : ℕ) : ℝ) ∧ (v - (k * M : ℕ) : ℝ) / 3 ≤ |(ρ k - (k * M : ℕ) : ℝ)| then
        3 * M / (v - (k * M : ℕ) : ℝ) * num c v (4 * (v - (k * M : ℕ) : ℝ)) else 0) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨b1, b2⟩ := hmem k hk
        have hk' := mem_range.1 (hsub hk)
        push_cast
        rw [ite_eq_left]
        · have c1 : 0 < (v : ℝ) - k * M := by linarith
          have c2 : (v : ℝ) - k * M ≤ 3 * d / 4 := by linarith
          have c3 : 4 * M / d ≤ 3 * M / ((v : ℝ) - k * M) := by
            rw [div_le_div_iff₀ hd0 c1]
            nlinarith
          have c4 : num c v d ≤ num c v (4 * ((v : ℝ) - k * M)) := num_mono c v (by linarith)
          gcongr
        · refine ⟨by linarith, ?_⟩
          rcases hρ k hk' with h | h
          · have h' : (ρ k : ℝ) < i0 := by exact_mod_cast h
            rw [abs_of_neg (by linarith)]
            linarith
          · have h' : (v : ℝ) < ρ k := by exact_mod_cast h
            rw [abs_of_pos (by linarith)]
            linarith
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
        split_ifs with h
        · have := num_nonneg c v (4 * (v - (k * M : ℕ) : ℝ))
          have h1 : (0 : ℝ) ≤ v - (k * M : ℕ) := le_trans (by positivity) h.1
          positivity
        · exact le_rfl

/-- The walker of the first key after `z` is at none of the keys without old ages. -/
lemma first_away (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) {z : ℤ}
    (hz : 0 ≤ z) {i v : Fin n} (h : ∀ x, ky (crun c l) i ≤ ky (crun c l) x →
      ky (crun c l) x ≤ ky (crun c l) v → ¬ ∃ a, tok c l a x) :
    (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c z)) l ()).rest <
      ky (crun c l) i ∨ (ky (crun c l) v : ℤ) <
      (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c z)) l ()).rest := by
  obtain ⟨h1, h2, h3, h4⟩ := dist_first hn c (z - 1) true
  have hq : first c z = z - 1 + sg true * dist c (z - 1) (sg true) (n * M) 1 := by
    unfold first; simp [sg]
  rw [← hq] at h3
  have hq0 : 0 ≤ first c z := by unfold first; omega
  set s : Unit → Walker := fun _ => mk (outR n M) (first c z) with hs
  have hg := Gone.run l c s (gone_mk _)
  by_cases hl : (wrun (outR n M) c s l ()).live = true
  · have hr : first c z < n * M := by
      by_contra hr
      have hdead : ∀ (l : List (Fin n × Bool × Fin M)) (c : Fin n → Fin M) (s : Unit → Walker),
          (s ()).live = false → (wrun (outR n M) c s l ()).live = false := by
        intro l
        induction l with
        | nil => intro c s h; exact h
        | cons p l ih =>
          intro c s h
          refine ih _ _ ?_
          unfold mv Walker.go
          split_ifs <;> simp [h]
      have h5 := hdead l c s (by
        rw [hs]; unfold mk outR; simp; omega)
      rw [h5] at hl; exact absurd hl (by simp)
    have h5 := eq_ky hq0 hr h3
    rw [ky_cast] at h5
    have h6 : s = fun _ => fam c (slot n (first c z)) := by
      rw [hs]; unfold fam; rw [← h5]
    obtain ⟨u, hu⟩ := (tok_track hn c l).some (slot n (first c z)) (by
      rw [wrun_apply, ← h6]; exact hl)
    have h7 : tok c l (slot n (first c z)) u := ((tok_track hn c l).here _ u).2
      ⟨by rw [wrun_apply, ← h6]; exact hl, hu⟩
    rw [wrun_apply, ← h6] at hu
    rw [hg.1 hl, hu]
    by_contra h8
    push Not at h8
    exact h u (by exact_mod_cast h8.1) (by exact_mod_cast h8.2) ⟨_, h7⟩
  · have h5 := hg.2 (by simpa using hl)
    have h6 := ky_lt (crun c l) v
    have h7 : ¬ (0 ≤ (wrun (outR n M) c s l ()).rest ∧
        (wrun (outR n M) c s l ()).rest < n * M) := fun h => by
      rw [← outR_iff (n := n) (M := M), h5] at h
      exact absurd h (by simp)
    omega

open Classical in
/-- The pairs `i, v` such that `v` has an age from the end of the window and there is no older age
from `i` to `v`. -/
noncomputable def wset (c : Fin n → Fin M) (l1 l2 : List (Fin n × Bool × Fin M)) :
    Finset (Fin n × Fin n) :=
  univ.filter fun q => ky (crun (crun c l1) l2) q.1 ≤ ky (crun (crun c l1) l2) q.2 ∧
    (∃ a, tok (crun c l1) l2 a q.2) ∧ ∀ x, ky (crun (crun c l1) l2) q.1 ≤ ky (crun (crun c l1) l2) x →
      ky (crun (crun c l1) l2) x ≤ ky (crun (crun c l1) l2) q.2 → ¬ ∃ a, tok c (l1 ++ l2) a x

/-- The bound for the pairs of a window by walkers. -/
theorem wset_le (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) (c : Fin n → Fin M)
    (l1 l2 : List (Fin n × Bool × Fin M)) :
    ((wset c l1 l2).card : ℝ) ≤ n + ∑ a, (nearF t (crun (crun c l1) l2)
        (after (crun c l1) l2 a (mk (outR n M) (pos a (crun c l1 a)))) +
      ∑ k ∈ range n, farF t ((k * M : ℕ) : ℤ) (crun (crun c l1) l2) (after (crun c l1) l2 a
        (wrun (outR n M) c (fun _ : Unit => mk (outR n M) (first c ((k * M : ℕ) : ℤ))) l1 ()))) := by
  classical
  have hM := M_pos' (M := M)
  set c1 := crun c l1 with hc1
  set cT := crun c1 l2 with hcT
  have hsum : ((wset c l1 l2).card : ℝ) =
      ∑ v, (((wset c l1 l2).filter fun q => q.2 = v).card : ℝ) := by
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
  rw [hsum]
  refine count_ages hn c1 l2 ?_ ?_ (fun a => add_nonneg (hnear _) (sum_nonneg fun _ _ => hfar _ _)) ?_
  · intro v hv
    rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, v'⟩ hq rfl
    rw [wset, mem_filter] at hq
    exact hv hq.2.2.1
  · intro v
    have : ((wset c l1 l2).filter fun q => q.2 = v).card ≤ (univ : Finset (Fin n)).card := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
      rintro ⟨i, v'⟩ hq ⟨i', v''⟩ hq' (rfl : i = i')
      rw [coe_filter] at hq hq'
      have h1 : v' = v := hq.2
      have h2 : v'' = v := hq'.2
      rw [h1, h2]
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  · intro a v hav huu
    set F := (wset c l1 l2).filter fun q => q.2 = v with hF
    rcases F.eq_empty_or_nonempty with h0 | h0
    · rw [h0, card_empty, Nat.cast_zero]
      exact add_nonneg (hnear _) (sum_nonneg fun _ _ => hfar _ _)
    obtain ⟨⟨i, v'⟩, hq, hmin⟩ := exists_min_image F (fun q => ky cT q.1) h0
    rw [hF, mem_filter, wset, mem_filter] at hq
    obtain ⟨⟨-, q1, -, q3⟩, rfl⟩ := hq
    simp only at q1 q3
    have hNv : (F.card : ℝ) ≤ num cT (ky cT v') (((ky cT v' : ℤ) - ky cT i : ℤ) : ℝ) := by
      unfold num
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        have h1 := hmin q hq
        rw [mem_coe, hF, mem_filter, wset, mem_filter] at hq
        have h2 : ky cT q.1 ≤ ky cT v' := by
          have h2 := hq.1.2.1
          rw [hq.2] at h2
          exact h2
        rw [coe_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← ky_cast]
        simp only at h1
        constructor
        · omega
        · have h3 : (ky cT v' : ℤ) - ky cT q.1 ≤ (ky cT v' : ℤ) - ky cT i := by omega
          exact_mod_cast h3
      · rintro ⟨i, v''⟩ hq ⟨i', v'''⟩ hq' (rfl : i = i')
        rw [hF, coe_filter] at hq hq'
        have h1 : v'' = v' := hq.2
        have h2 : v''' = v' := hq'.2
        rw [h1, h2]
    refine hNv.trans ?_
    by_cases hd : ((ky cT v' : ℤ) - ky cT i : ℤ) ≤ 4 * (t * M)
    · refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => hfar _ _))
      unfold nearF
      rw [huu, one_mul, (after_one hn hav _).2]
      exact num_mono _ _ hd
    · push Not at hd
      refine le_trans ?_ (le_add_of_nonneg_left (hnear _))
      have h1 := far_sum cT ht (i0 := ky cT i) (v := ky cT v') (by positivity) (ky_lt _ _) hd
        (fun k => (wrun (outR n M) c (fun _ : Unit => mk (outR n M)
          (first c ((k * M : ℕ) : ℤ))) (l1 ++ l2) ()).rest) (fun k _ => by
            have := first_away hn c (l1 ++ l2) (z := ((k * M : ℕ) : ℤ)) (by positivity)
              (i := i) (v := v')
            rw [crun_append] at this
            exact this q3)
      refine h1.trans (sum_le_sum fun k _ => ?_)
      unfold farF
      rw [huu, one_mul, (after_one hn hav _).2]
      have e1 : after c1 l2 a (wrun (outR n M) c (fun _ : Unit => mk (outR n M)
          (first c ((k * M : ℕ) : ℤ))) l1 ()) 0 = wrun (outR n M) c (fun _ : Unit =>
          mk (outR n M) (first c ((k * M : ℕ) : ℤ))) (l1 ++ l2) () := by
        unfold after
        rw [wrun_apply, wrun_append]
        rfl
      rw [e1]
      simp only [Int.cast_natCast]
      exact le_rfl

end Coin
