import conjectures.posa_square_cycle.Small

/-!
Five points left out.
-/

namespace Posa

open Finset Classical

variable {V : Type*} {G : SimpleGraph V} {c m q k : ℕ} {f : ℕ → V} {x : V} {H : Finset V}

theorem mu_one {S : Finset V} {u v w : V} (h : mu G S u ≤ 1) (hv : v ∈ S) (hvu : v ≠ u)
    (hn : ¬ G.Adj u v) (hw : w ∈ S) (hwu : w ≠ u) (hwv : w ≠ v) : G.Adj u w := by
  by_contra hcon
  have : ({v, w} : Finset V) ⊆ ({y ∈ S | y ≠ u ∧ ¬ G.Adj u y} : Finset V) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [*]
  have h2 := card_le_card this
  rw [card_pair hwv.symm] at h2
  unfold mu at h
  omega

variable [Fintype V]

/-- **Five points left out.** -/
theorem Ctx.five (h : Ctx G k c f H) (h5 : #H = 5) : False := by
  have hcard := h.card
  have hsm := h.small
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hc : c = 3 * m + 1 := by omega
  have hm : 4 ≤ m := by omega
  -- facts for every set of five left-over points
  have mu1 : ∀ (f' : ℕ → V) (H' : Finset V), Ctx G (m + 2) c f' H' → #H' = 5 →
      ∀ u ∈ H', mu G H' u ≤ 1 := by
    intro f' H' h' e u hu
    have := h'.mu_le hu
    omega
  have tight : ∀ (f' : ℕ → V) (H' : Finset V), Ctx G (m + 2) c f' H' → #H' = 5 →
      ∀ u ∈ H', ∀ v ∈ H', v ≠ u → ¬ G.Adj u v → deg G c f' u = 2 * m + 1 := by
    intro f' H' h' e u hu v hv hvu hn
    have h3 := h'.deg_ge hu
    have h4 := h'.opt.bound (h'.out hu)
    have : mu G H' u ≠ 0 := fun h0 => hn (adj_of_mu h0 hv hvu)
    omega
  obtain ⟨a, ha, a', ha', hne, hn⟩ : ∃ a ∈ H, ∃ a' ∈ H, a ≠ a' ∧ ¬ G.Adj a a' := by
    by_contra hcon
    push Not at hcon
    exact h.full (by omega) hcon
  have ma := mu1 f H h h5 a ha
  have ma' := mu1 f H h h5 a' ha'
  -- the other three
  have hR : ∀ b ∈ H, b ≠ a → b ≠ a' → G.Adj a b ∧ G.Adj a' b := fun b hb h1 h2 =>
    ⟨mu_one ma ha' hne.symm hn hb h1 h2, mu_one ma' ha hne (fun h' => hn h'.symm) hb h2 h1⟩
  have hRR : ∀ b ∈ H, b ≠ a → b ≠ a' → ∀ d ∈ H, d ≠ a → d ≠ a' → b ≠ d → G.Adj b d := by
    intro b hb b1 b2 d hd d1 d2 hbd
    by_contra hcon
    obtain ⟨e, he, e1⟩ := exists_other (H := H) (F := {a, a', b, d}) (by
      have := card_le_four (a := a) (b := a') (c := b) (d := d); omega)
    simp only [mem_insert, mem_singleton, not_or] at e1
    have mb := mu1 f H h h5 b hb
    have hbe := mu_one mb hd (Ne.symm hbd) hcon he e1.2.2.1 e1.2.2.2
    have := h.tri (by omega) ha hb he (hR b hb b1 b2).1 (hR e he e1.1 e1.2.1).1 hbe
    have n1 : mu G H a ≠ 0 := fun h0 => hn (adj_of_mu h0 ha' hne.symm)
    have n2 : mu G H b ≠ 0 := fun h0 => hcon (adj_of_mu h0 hd hbd.symm)
    omega
  -- all pairs without `a` are joined
  have hrest : ∀ u ∈ H.erase a, ∀ v ∈ H.erase a, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    rw [mem_erase] at hu hv
    by_cases u1 : u = a'
    · subst u1; exact (hR v hv.2 hv.1 huv.symm).2
    by_cases v1 : v = a'
    · subst v1; exact (hR u hu.2 hu.1 huv).2.symm
    exact hRR u hu.2 hu.1 u1 v hv.2 hv.1 v1 huv
  -- the shape of `a`
  obtain ⟨q, hq⟩ := h.opt.tight_shape (h.out ha) hc (tight f H h h5 a ha a' ha' hne.symm hn)
  set z : ℕ → V := fun i => f (q + 4 + 3 * i) with hzdef
  have hz : ∀ i < m, deg G c (Posa.swap c f (q + 4 + 3 * i) a) (z i) = 2 * m + 1 ∧
      ∃ y ∈ H.erase a, ¬ G.Adj (z i) y ∧ ∀ y' ∈ H.erase a, y' ≠ y → G.Adj (z i) y' := by
    intro i hi
    have hs := h.swap ha (hq.swap_opt h.opt (h.out ha) hc (by omega) hi)
    have hzH : z i ∉ H := fun h' => h.out h' _ rfl
    have hzne : ∀ y ∈ H.erase a, y ≠ z i := fun y hy h' => hzH (h' ▸ mem_of_mem_erase hy)
    have h5' : #(insert (z i) (H.erase a)) = 5 := by
      rw [card_insert_of_notMem (fun h' => hzH (mem_of_mem_erase h')), card_erase_of_mem ha]; omega
    obtain ⟨y, hy, hny⟩ : ∃ y ∈ H.erase a, ¬ G.Adj (z i) y := by
      by_contra hcon
      push Not at hcon
      refine hs.full (by rw [h5']; omega) ?_
      intro u hu v hv huv
      rw [mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · exact hcon v hv
      · exact (hcon u hu).symm
      · exact hrest u hu v hv huv
    refine ⟨tight _ _ hs h5' _ (mem_insert_self _ _) y (mem_insert_of_mem hy) (hzne y hy) hny,
      y, hy, hny, fun y' hy' hyy => ?_⟩
    exact mu_one (mu1 _ _ hs h5' _ (mem_insert_self _ _)) (mem_insert_of_mem hy) (hzne y hy) hny
      (mem_insert_of_mem hy') (hzne y' hy') hyy
  have hw := hq.web h.opt (h.out ha) hc (by omega) (fun i hi => (hz i hi).1)
  have hzU : ∀ i < m, z i ∈ zeros f m q a := fun i hi => by
    simp only [zeros, mem_insert, mem_image, mem_range]; exact Or.inr ⟨i, hi, rfl⟩
  have hyU : ∀ y ∈ H.erase a, y ∉ zeros f m q a := fun y hy => by
    simp only [zeros, mem_insert, mem_image, not_or, not_exists, not_and]
    exact ⟨(mem_erase.1 hy).1, fun i _ => h.out (mem_of_mem_erase hy) _⟩
  -- the counts
  have hs := fun y => deg_split h.opt.toCycF hc q y
  have hX : ∀ y, ∀ i < m, ¬ G.Adj y (z i) → ∑ i ∈ range m, row G f y (q + 4 + 3 * i) + 1 ≤ m := by
    intro y i hi hyi
    have r0 : row G f y (q + 4 + 3 * i) = 0 := row_zero.2 hyi
    rw [← add_sum_erase _ _ (mem_range.2 hi), r0, zero_add]
    have := sum_le_sum (s := (range m).erase i) fun i _ => row_le (G := G) (f := f) y (q + 4 + 3 * i)
    rw [sum_const, card_erase_of_mem (mem_range.2 hi), card_range] at this
    simp only [smul_eq_mul, mul_one] at this
    omega
  have hX' : ∀ y, ∑ i ∈ range m, row G f y (q + 4 + 3 * i) ≤ m := fun y => by
    simpa using sum_le_sum (s := range m) fun i _ => row_le (G := G) (f := f) y (q + 4 + 3 * i)
  -- the filling
  have fill : ∀ y ∈ H.erase a, m + 1 ≤ ∑ s ∈ range (2 * m + 1), row G (rest f m q) y s →
      ∀ u₁ ∈ zeros f m q a, ∀ u₂ ∈ zeros f m q a, u₁ ≠ u₂ → G.Adj u₁ y → G.Adj u₂ y → False := by
    intro y hy hcount u₁ m1 u₂ m2 h12 a1 a2
    obtain ⟨j, j1, j2⟩ := consecutive (row_rest_per (G := G) (f := f) (m := m) (q := q) y)
      (row_le y) (by omega)
    exact h.opt.no_long (n := 3 * (m + 1)) (by omega) (hw.fill (by omega)
      (fun t => h.out (mem_of_mem_erase hy) _) (hyU y hy) (row_one.1 j1) (row_one.1 j2) m1 m2 h12
      a1 a2)
  have zinj : ∀ i j, i < m → j < m → i ≠ j → z i ≠ z j := by
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact h.opt.inj _ _ (by omega) (by omega)
    · exact (h.opt.inj _ _ (by omega) (by omega)).symm
  have a'e : a' ∈ H.erase a := mem_erase.2 ⟨hne.symm, ha'⟩
  have da' := tight f H h h5 a' ha' a ha hne (fun h' => hn h'.symm)
  have dy : ∀ y ∈ H, 2 * m ≤ deg G c f y := fun y hy => by have := h.deg_ge hy; omega
  by_cases c1 : ∃ i j, i < m ∧ j < m ∧ i ≠ j ∧ G.Adj (z i) a' ∧ G.Adj (z j) a'
  · obtain ⟨i, j, hi, hj, hij, i1, j1⟩ := c1
    have := hs a'
    have := hX' a'
    exact fill a' a'e (by omega) _ (hzU i hi) _ (hzU j hj) (zinj i j hi hj hij) i1 j1
  by_cases c2 : ∃ b ∈ H.erase a, b ≠ a' ∧ ∃ i < m, ¬ G.Adj (z i) b
  · obtain ⟨b, hb, hba, i, hi, hib⟩ := c2
    -- some other zero misses `a'`, so it sees `b`
    obtain ⟨j, hj, hja⟩ : ∃ j < m, ¬ G.Adj (z j) a' := by
      by_contra hcon
      push Not at hcon
      exact c1 ⟨0, 1, by omega, by omega, by omega, hcon 0 (by omega), hcon 1 (by omega)⟩
    obtain ⟨y, hy, hny, hall⟩ := (hz j hj).2
    have hya : a' = y := by
      by_contra h'
      exact hja (hall a' a'e h')
    have hjb := hall b hb (fun h' => hba (h'.trans hya.symm))
    have hb' := mem_erase.1 hb
    have h1 := hs b
    have h2 := hX b i hi (fun h' => hib h'.symm)
    have h3 := dy b hb'.2
    exact fill b hb (by omega) a (by simp [zeros]) _ (hzU j hj) (h.out ha _).symm
      (hR b hb'.2 hb'.1 hba).1 hjb
  · push Not at c2
    obtain ⟨b, hb, b1⟩ := exists_other (H := H) (F := {a, a'}) (by
      have := card_le_two (a := a) (b := a'); omega)
    obtain ⟨d, hd, d1⟩ := exists_other (H := H) (F := {a, a', b}) (by
      have := card_le_three (a := a) (b := a') (c := b); omega)
    simp only [mem_insert, mem_singleton, not_or] at b1 d1
    have hbd := hRR b hb b1.1 b1.2 d hd d1.1 d1.2.1 (Ne.symm d1.2.2)
    have hbe : b ∈ H.erase a := mem_erase.2 ⟨b1.1, hb⟩
    have hde : d ∈ H.erase a := mem_erase.2 ⟨d1.1, hd⟩
    have seeU : ∀ y ∈ H.erase a, y ≠ a' → ∀ u ∈ zeros f m q a, G.Adj u y := by
      intro y hy hya u hu
      simp only [zeros, mem_insert, mem_image, mem_range] at hu
      rcases hu with rfl | ⟨i, hi, rfl⟩
      · exact (hR y (mem_erase.1 hy).2 (mem_erase.1 hy).1 hya).1
      · exact c2 y hy hya i hi
    have hcons : ∀ y ∈ H.erase a, y ≠ a' → ∀ j,
        row G (rest f m q) y j + row G (rest f m q) y (j + 1) ≤ 1 := by
      intro y hy hya j
      by_contra hcon
      have r1 := row_le (G := G) (f := rest f m q) y j
      have r2 := row_le (G := G) (f := rest f m q) y (j + 1)
      have s1 : row G (rest f m q) y j = 1 := by omega
      have s2 : row G (rest f m q) y (j + 1) = 1 := by omega
      exact h.opt.no_long (n := 3 * (m + 1)) (by omega) (hw.fill (by omega)
        (fun t => h.out (mem_of_mem_erase hy) _) (hyU y hy) (row_one.1 s1)
        (row_one.1 s2) (hzU 0 (by omega)) (hzU 1 (by omega))
        (zinj 0 1 (by omega) (by omega) (by omega)) (seeU y hy hya _ (hzU 0 (by omega)))
        (seeU y hy hya _ (hzU 1 (by omega))))
    have cnt : ∀ y ∈ H.erase a, m ≤ ∑ s ∈ range (2 * m + 1), row G (rest f m q) y s := by
      intro y hy
      have := hs y
      have := hX' y
      have := dy y (mem_of_mem_erase hy)
      omega
    obtain ⟨j, hj | hj⟩ := two_apart (by omega) (row_rest_per (G := G) (f := f) (m := m) (q := q) b)
      (row_rest_per (G := G) (f := f) (m := m) (q := q) d) (hcons b hbe b1.2) (hcons d hde d1.2.1)
      (cnt b hbe) (cnt d hde)
    · exact h.opt.no_long (n := 3 * (m + 1)) (by omega) (hw.fill2 (by omega)
        (fun t => h.out hb _) (fun t => h.out hd _) (seeU b hbe b1.2) (seeU d hde d1.2.1) hbd
        (row_one.1 hj.1) (row_one.1 hj.2))
    · exact h.opt.no_long (n := 3 * (m + 1)) (by omega) (hw.fill2 (by omega)
        (fun t => h.out hd _) (fun t => h.out hb _) (seeU d hde d1.2.1) (seeU b hbe b1.2) hbd.symm
        (row_one.1 hj.1) (row_one.1 hj.2))

end Posa
