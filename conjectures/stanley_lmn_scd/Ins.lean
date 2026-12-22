import conjectures.stanley_lmn_scd.Cfg

/-!
# Lowering one token to its place while the others rest
-/

namespace StanleyLmn

open Finset

variable {f : ℕ} {ι : Type*} [Fintype ι]

/-- harmless passage between two configurations -/
def OK (M : ℕ) (c d : ι → Fin (f + 2) → ℕ) : Prop :=
  Function.Injective d ∧ (∀ o, Monotone (d o)) ∧ Mv c d ∧ CL f M (univ.image c) (univ.image d)

theorem ok_refl {M : ℕ} {c : ι → Fin (f + 2) → ℕ} (h : Function.Injective c) (hm : ∀ o, Monotone (c o)) :
    OK M c c := ⟨h, hm, fun _ => ⟨le_rfl, Nat.le_succ _⟩, Or.inl rfl⟩

omit [Fintype ι] in
theorem set_one (S : Set (Equiv.Perm ι)) :
    {τ | ∃ σ ∈ S, ∃ γ ∈ ({1} : Set (Equiv.Perm ι)), τ = σ * γ⁻¹} = S := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, γ, hγ, rfl⟩
    rw [Set.mem_singleton_iff.1 hγ]; simpa using hσ
  · intro h; exact ⟨τ, h, 1, rfl, by simp⟩

theorem ok_move {M : ℕ} {c : ι → Fin (f + 2) → ℕ} [DecidableEq ι] (hc : Function.Injective c)
    (hm : ∀ o, Monotone (c o)) (o : ι) (y : Fin (f + 2) → ℕ) (hy : Monotone y) (h1 : y ≤ c o)
    (h2 : ∑ a, c o a = (∑ a, y a) + 1) (h3 : ∀ o', o' ≠ o → c o' ≠ y)
    (h4 : ∀ t, 1 ≤ t → t ≤ M + 1 → ∀ o', o' ≠ o → (∀ a, a ≠ sL f → c o' a = c o a) →
      c o' (sL f) ≠ c o (sL f) + t)
    (h5 : ∀ b < s2 f, y b + (M + 2) ≤ y (s2 f)) (h6 : M + 2 ≤ y (s2 f))
    (h7 : ∀ t, 1 ≤ t → t ≤ M + 1 → ∀ o', o' ≠ o → (∀ a, a ≠ s2 f → c o' a = y a) →
      c o' (s2 f) ≠ y (s2 f) - t) :
    OK M c (Function.update c o y) := by
  have e : ∀ o', o' ≠ o → Function.update c o y o' = c o' := fun o' h => Function.update_of_ne h _ _
  have e0 : Function.update c o y o = y := Function.update_self _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = o <;> by_cases hb : b = o
    · rw [ha, hb]
    · rw [ha, e0, e b hb] at hab; exact absurd hab.symm (h3 b hb)
    · rw [hb, e0, e a ha] at hab; exact absurd hab (h3 a ha)
    · rw [e a ha, e b hb] at hab; exact hc hab
  · intro a
    by_cases ha : a = o
    · rw [ha, e0]; exact hy
    · rw [e a ha]; exact hm a
  · intro a
    by_cases ha : a = o
    · rw [ha, e0]; exact ⟨h1, h2.le⟩
    · rw [e a ha]; exact ⟨le_rfl, Nat.le_succ _⟩
  · right
    refine ⟨c o, mem_image_of_mem _ (mem_univ _), y, mem_image.2 ⟨o, mem_univ _, e0⟩, ?_, ?_, ?_, h5, h6, ?_⟩
    · intro x hx hne
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      have ha : a ≠ o := fun h => hne (by rw [h])
      exact mem_image.2 ⟨a, mem_univ _, e a ha⟩
    · intro x hx hne
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      have ha : a ≠ o := fun h => hne (by rw [h, e0])
      rw [e a ha]; exact mem_image_of_mem _ (mem_univ _)
    · intro t ht1 ht2 x hx hh
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      by_cases ha : a = o
      · rw [ha]; omega
      · exact h4 t ht1 ht2 a ha hh
    · intro t ht1 ht2 x hx hh
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      by_cases ha : a = o
      · rw [ha, e0]; omega
      · rw [e a ha] at hh ⊢; exact h7 t ht1 ht2 a ha hh

/-- position in the slab where the two highest short rows are fixed -/
def Pl (f M H2 H1 : ℕ) (y : Fin (f + 2) → ℕ) : Prop :=
  Monotone y ∧ (∀ b < s2 f, y b + (M + 2) ≤ H2) ∧ y (s2 f) = H2 ∧ y (sL f) = H1

/-- on the way down to `t`: the rows are lowered one after another, from the smallest -/
def Way (R : ℕ) (t y : Fin (f + 2) → ℕ) : Prop :=
  (∀ j, t j ≤ y j) ∧ ∀ j k, j < k → t j < y j → y j + R ≤ y k ∧ t k < y k

theorem way_mono {R : ℕ} {t y : Fin (f + 2) → ℕ} (ht : Monotone t) (h : Way R t y) : Monotone y := by
  intro j k hjk
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases (h.1 j).eq_or_lt with h0 | h0
    · rw [← h0]; exact (ht hjk).trans (h.1 k)
    · have := (h.2 j k hlt h0).1; omega

theorem s2_lt : s2 f < sL f := by
  show f < f + 1; omega

/-- one step on the way down -/
theorem way_step {M R H2 H1 : ℕ} [DecidableEq ι] {c : ι → Fin (f + 2) → ℕ} (hc : Function.Injective c)
    (hp : ∀ o, Pl f M H2 H1 (c o)) (hf : 0 < f) (o : ι) {y : Fin (f + 2) → ℕ} (hR : M + 2 ≤ R)
    (h : Way R (c o) y) (hne : y ≠ c o) :
    ∃ y', Way R (c o) y' ∧ y' ≤ y ∧ ∑ a, y a = (∑ a, y' a) + 1 ∧
      OK M (Function.update c o y) (Function.update c o y') := by
  have hex : ∃ j, c o j < y j := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun j => le_antisymm (hcon j) (h.1 j))
  obtain ⟨j, hj, hmin⟩ : ∃ j, c o j < y j ∧ ∀ k < j, y k = c o k := by
    have hne' : (univ.filter fun j => c o j < y j).Nonempty := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j, by simpa using hj⟩
    refine ⟨(univ.filter fun j => c o j < y j).min' hne', ?_, ?_⟩
    · have := min'_mem _ hne'; simpa using this
    · intro k hk
      by_contra hcon
      have : k ∈ univ.filter fun j => c o j < y j := by
        simp only [mem_filter, mem_univ, true_and]
        exact lt_of_le_of_ne (h.1 k) (Ne.symm hcon)
      exact absurd (min'_le _ _ this) (not_le.2 hk)
  set y' := dn y j with hy'
  have es : y' j = y j - 1 := dn_self _ _
  have en : ∀ k, k ≠ j → y' k = y k := fun k hk => dn_ne _ hk
  have hw : Way R (c o) y' := by
    constructor
    · intro k
      by_cases hk : k = j
      · rw [hk, es]; omega
      · rw [en k hk]; exact h.1 k
    · intro a b hab hlt
      have haj : ¬ a < j := by
        intro hh
        rw [en a hh.ne, hmin a hh] at hlt; exact lt_irrefl _ hlt
      have hbj : b ≠ j := fun hh => haj (hh ▸ hab)
      rw [en b hbj]
      by_cases ha : a = j
      · subst ha
        have := h.2 a b hab hj
        rw [es]; omega
      · rw [en a ha] at hlt ⊢
        exact h.2 a b hab hlt
  have hle : y' ≤ y := by
    intro k
    by_cases hk : k = j
    · rw [hk, es]; exact Nat.sub_le _ _
    · rw [en k hk]
  have hsum : ∑ a, y a = (∑ a, y' a) + 1 := by
    have e1 : y j + ∑ k ∈ univ.erase j, y k = ∑ k, y k := add_sum_erase _ _ (mem_univ j)
    have e2 : y' j + ∑ k ∈ univ.erase j, y' k = ∑ k, y' k := add_sum_erase _ _ (mem_univ j)
    have e3 : ∑ k ∈ univ.erase j, y' k = ∑ k ∈ univ.erase j, y k :=
      sum_congr rfl fun k hk => en k (ne_of_mem_erase hk)
    omega
  refine ⟨y', hw, hle, hsum, ?_⟩
  obtain ⟨hm0, hb0, h20, h10⟩ := hp o
  have eo : ∀ o', o' ≠ o → Function.update c o y o' = c o' := fun o' h => Function.update_of_ne h _ _
  have e0 : Function.update c o y o = y := Function.update_self _ _ _
  -- if the highest row is at its place, all are
  have top : ∀ z, Way R (c o) z → z (sL f) = H1 → z = c o := by
    intro z hz hzt
    funext k
    by_contra hk
    have hk' := lt_of_le_of_ne (hz.1 k) (Ne.symm hk)
    rcases (Fin.le_last k).eq_or_lt with hl | hl
    · rw [hl] at hk'
      have : z (Fin.last (f + 1)) = H1 := hzt
      have h' : c o (Fin.last (f + 1)) = H1 := h10
      omega
    · have := (hz.2 k _ hl hk').2
      have h2 : z (Fin.last (f + 1)) = H1 := hzt
      have h' : c o (Fin.last (f + 1)) = H1 := h10
      omega
  have hfree : ∀ o', o' ≠ o → c o' ≠ y' := by
    intro o' ho' he
    have := top y' hw (by rw [← he]; exact (hp o').2.2.2)
    exact ho' (hc (he.trans this))
  have hinj : Function.Injective (Function.update c o y) := by
    intro a b hab
    by_cases ha : a = o <;> by_cases hb : b = o
    · rw [ha, hb]
    · rw [ha, e0, eo b hb] at hab
      have := top y h (by rw [hab]; exact (hp b).2.2.2)
      exact absurd this hne
    · rw [hb, e0, eo a ha] at hab
      have := top y h (by rw [← hab]; exact (hp a).2.2.2)
      exact absurd this hne
    · rw [eo a ha, eo b hb] at hab; exact hc hab
  have hmon : ∀ a, Monotone (Function.update c o y a) := by
    intro a
    by_cases ha : a = o
    · rw [ha, e0]; exact way_mono hm0 h
    · rw [eo a ha]; exact (hp a).1
  have key := ok_move (M := M) hinj hmon o y' (way_mono hm0 hw) (by rw [e0]; exact hle)
    (by rw [e0]; exact hsum) (fun o' ho' => by rw [eo o' ho']; exact hfree o' ho')
    ?_ ?_ ?_ ?_
  · rwa [Function.update_idem] at key
  · intro t ht1 _ o' ho' _
    rw [eo o' ho', e0, (hp o').2.2.2]
    have := h.1 (sL f); omega
  · intro b hb
    rcases (hw.1 b).eq_or_lt with h0 | h0
    · have h3 := hb0 b hb
      have h4 := hw.1 (s2 f)
      omega
    · have := (hw.2 b _ hb h0).1; omega
  · have h3 := hb0 ⟨0, by omega⟩ (show 0 < f from hf)
    have h4 := hw.1 (s2 f)
    omega
  · intro t ht1 ht2 o' ho' hh
    have h3 := hh (sL f) s2_lt.ne'
    rw [eo o' ho', (hp o').2.2.2] at h3
    have h4 := top y' hw h3.symm
    rw [eo o' ho', (hp o').2.2.1, h4, h20]
    have h5 := hb0 ⟨0, by omega⟩ (show 0 < f from hf)
    omega

theorem fc_ok {M k0 : ℕ} (H : FS f ι M k0) {i n : ℕ} (hi : k0 ≤ i) (hn : i + 1 ≤ n)
    {c c' d d' : ι → Fin (f + 2) → ℕ} {S : Set (Equiv.Perm ι)} (hS : S.Nonempty)
    (h : Fc n (i + 1) c c' S) (r1 : ∀ o, Room M (i + 1) (c o)) (r2 : ∀ o, Room M (i + 1) (c' o))
    (r3 : ∀ o, Room M i (d o)) (r4 : ∀ o, Room M i (d' o)) (h1 : OK M c d) (h2 : OK M c' d') :
    Fc n i d d' S := by
  have := H i hi n hn c c' d d' S {1} hS h h1.1 h2.1 r1 r2 r3 r4
    (fun γ hγ => by rw [Set.mem_singleton_iff.1 hγ]; exact h1.2.2.1) h2.2.2.1 h1.2.2.2 h2.2.2.2
  rwa [set_one] at this

theorem gd_ok {M k0 : ℕ} (H : FS f ι M k0) {c c' d d' : ι → Fin (f + 2) → ℕ} {S : Set (Equiv.Perm ι)}
    (hS : S.Nonempty) (h : Gd c c' S) (r1 : ∀ o, Monotone (c o)) (r2 : ∀ o, Monotone (c' o))
    (h1 : OK M c d) (h2 : OK M c' d') : Gd d d' S := by
  have := gd_step H c c' d d' S {1} hS h h1.1 h2.1 r1 r2 h1.2.1 h2.2.1
    (fun γ hγ => by rw [Set.mem_singleton_iff.1 hγ]; exact h1.2.2.1) h2.2.2.1 h1.2.2.2 h2.2.2.2
  rwa [set_one] at this

/-- a step on the way down, or rest at the end of it -/
theorem way_next {M R H2 H1 i : ℕ} [DecidableEq ι] {c : ι → Fin (f + 2) → ℕ} (hc : Function.Injective c)
    (hp : ∀ o, Pl f M H2 H1 (c o)) (hf : 0 < f) (o : ι) {y : Fin (f + 2) → ℕ} (hR : M + 2 ≤ R)
    (h : Way R (c o) y) (hr : Room M (i + 1) y) (hr0 : ∀ o, Room M i (c o)) {T : ℕ}
    (hT : ∑ a, y a ≤ (∑ a, c o a) + (T + 1)) :
    ∃ y', Way R (c o) y' ∧ Room M i y' ∧ ∑ a, y' a ≤ (∑ a, c o a) + T ∧
      OK M (Function.update c o y) (Function.update c o y') := by
  by_cases hne : y = c o
  · refine ⟨c o, ?_, hr0 o, by omega, ?_⟩
    · rw [hne] at h; exact h
    · rw [hne, Function.update_eq_self]; exact ok_refl hc fun o => (hp o).1
  · obtain ⟨y', h1, h2, h3, h4⟩ := way_step hc hp hf o hR h hne
    refine ⟨y', h1, ⟨way_mono (hp o).1 h1, ?_⟩, by omega, h4⟩
    have := hr.2
    have h5 : y' (sL f) ≤ y (sL f) := h2 (sL f)
    omega

/-- **All the way down.** -/
theorem descend {M k0 R H2 H1 : ℕ} [DecidableEq ι] (H : FS f ι M k0) (hf : 0 < f) (hR : M + 2 ≤ R)
    {c c' : ι → Fin (f + 2) → ℕ} (hc : Function.Injective c) (hc' : Function.Injective c')
    (hp : ∀ o, Pl f M H2 H1 (c o)) (hp' : ∀ o, Pl f M H2 H1 (c' o)) (o : ι) {S : Set (Equiv.Perm ι)}
    (hS : S.Nonempty) {n i : ℕ} (hi : k0 ≤ i) (r : ∀ o, Room M i (c o)) (r' : ∀ o, Room M i (c' o))
    (T : ℕ) (hn : i + T ≤ n) (y y' : Fin (f + 2) → ℕ) (w : Way R (c o) y) (w' : Way R (c' o) y')
    (hr : Room M (i + T) y) (hr' : Room M (i + T) y') (hT : ∑ a, y a ≤ (∑ a, c o a) + T)
    (hT' : ∑ a, y' a ≤ (∑ a, c' o a) + T)
    (h : Fc n (i + T) (Function.update c o y) (Function.update c' o y') S) : Fc n i c c' S := by
  have mon : ∀ {j j' : ℕ} {z : Fin (f + 2) → ℕ}, Room M j z → j ≤ j' → Room M j' z :=
    fun h hj => ⟨h.1, h.2.trans hj⟩
  have upd : ∀ {j : ℕ} {e : ι → Fin (f + 2) → ℕ} {z : Fin (f + 2) → ℕ}, (∀ o, Room M j (e o)) →
      Room M j z → ∀ a, Room M j (Function.update e o z a) := by
    intro j e z h1 h2 a
    by_cases ha : a = o
    · rw [ha, Function.update_self]; exact h2
    · rw [Function.update_of_ne ha]; exact h1 a
  induction T generalizing y y' with
  | zero =>
    have e : ∀ (t z : Fin (f + 2) → ℕ), Way R t z → ∑ a, z a ≤ (∑ a, t a) + 0 → z = t := by
      intro t z h1 h2
      have := (sum_eq_sum_iff_of_le fun a _ => h1.1 a).1
        (le_antisymm (sum_le_sum fun a _ => h1.1 a) h2)
      exact funext fun a => (this a (mem_univ a)).symm
    rw [e _ _ w hT, e _ _ w' hT', Function.update_eq_self, Function.update_eq_self] at h
    exact h
  | succ T ih =>
    have r0 : ∀ o, Room M (i + T) (c o) := fun o => mon (r o) (by omega)
    have r0' : ∀ o, Room M (i + T) (c' o) := fun o => mon (r' o) (by omega)
    obtain ⟨z, a1, a2, a3, a4⟩ := way_next hc hp hf o hR w hr r0 hT
    obtain ⟨z', b1, b2, b3, b4⟩ := way_next hc' hp' hf o hR w' hr' r0' hT'
    refine ih (by omega) z z' a1 b1 a2 b2 a3 b3 ?_
    exact fc_ok H (by omega) (by omega) hS h (upd (fun o => mon (r0 o) (by omega)) hr)
      (upd (fun o => mon (r0' o) (by omega)) hr') (upd r0 a2) (upd r0' b2) a4 b4

end StanleyLmn
