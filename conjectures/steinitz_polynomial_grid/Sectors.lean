import conjectures.steinitz_polynomial_grid.Three

/-! Section 4 of `PROOF.md`: sectors. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V} {ρ : Fin 3 → V → ℝ}

theorem Cone.trans {i : Fin 3} {x y z : V} (h : Cone ρ i x y) (h' : Cone ρ i y z) : Cone ρ i x z :=
  ⟨h.1.trans h'.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

theorem Cone.uniq {i j : Fin 3} {x y : V} (h : Cone ρ i x y) (h' : Cone ρ j x y) : i = j := by
  by_contra hij; exact lt_asymm h.1 (h'.2 i hij)

theorem Cone.not_rev {i j : Fin 3} {x y : V} (h : Cone ρ i x y) (h' : Cone ρ j y x) : False := by
  obtain ⟨k, hk, hk'⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j
  exact lt_asymm (h.2 k hk) (h'.2 k hk')

theorem third (i j : Fin 3) (h : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  revert i j; decide

/-- an inner corner -/
def Inner (a : Fin 3 → V) (x : V) : Prop := ∀ k, x ≠ a k

namespace Wood

variable (W : Wood S a ρ)
include W

theorem a_inj : Function.Injective a := by
  have h1 := S.irr W.outer; have h2 := irr₂ W.outer; have h3 := irr₃ W.outer
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact h1 h | exact h2 h | exact h3 h | exact h1 h.symm | exact h2 h.symm | exact h3 h.symm

theorem cone_cases {x y : V} (h : x ≠ y) : (∃ i, Cone ρ i x y) ∨ ∃ i, Cone ρ i y x := by
  obtain ⟨i, hi⟩ := W.nodom x y h
  obtain ⟨j, hj⟩ := W.nodom y x h.symm
  have hij : i ≠ j := by rintro rfl; exact lt_asymm hi hj
  obtain ⟨k, hki, hkj, hk⟩ := third i j hij
  rcases lt_or_gt_of_ne ((W.inj k).ne h) with h' | h'
  · refine Or.inr ⟨i, hi, fun l hl => ?_⟩
    rcases hk l with rfl | rfl | rfl
    · exact absurd rfl hl
    · exact hj
    · exact h'
  · refine Or.inl ⟨j, hj, fun l hl => ?_⟩
    rcases hk l with rfl | rfl | rfl
    · exact hi
    · exact absurd rfl hl
    · exact h'

theorem cone_top {x : V} (hx : Inner a x) (i : Fin 3) : Cone ρ i x (a i) :=
  ⟨W.top i x (hx i), fun j hj => W.low i j x hj.symm hx⟩

theorem exists_par {x : V} (hx : Inner a x) (i : Fin 3) : ∃ y, Par ρ i x y := by
  obtain ⟨y, hy, hmin⟩ := exists_min_image ({y | Cone ρ i x y} : Finset V) (ρ i)
    ⟨a i, by simpa using W.cone_top hx i⟩
  exact ⟨y, by simpa using hy, fun z hz => hmin z (by simpa using hz)⟩

/-- the parent of colour `i`; outer corners stay where they are -/
noncomputable def par (_ : Wood S a ρ) (i : Fin 3) (x : V) : V :=
  if h : Inner a x ∧ ∃ y, Par ρ i x y then h.2.choose else x

theorem par_spec {x : V} (hx : Inner a x) (i : Fin 3) : Par ρ i x (W.par i x) := by
  have h : Inner a x ∧ ∃ y, Par ρ i x y := ⟨hx, W.exists_par hx i⟩
  unfold par; rw [dif_pos h]; exact h.2.choose_spec

theorem par_outer {x : V} (hx : ¬Inner a x) (i : Fin 3) : W.par i x = x := by
  unfold par; rw [dif_neg (fun h => hx h.1)]

theorem par_eq {x y : V} {i : Fin 3} (hx : Inner a x) (h : Par ρ i x y) : W.par i x = y :=
  W.inj i (le_antisymm ((W.par_spec hx i).2 y h.1) (h.2 _ (W.par_spec hx i).1))

/-- a parent cone starts at an inner corner -/
theorem inner_of_edge {x y : V} {i : Fin 3} (h : Cone ρ i x y) (h' : Inner a x ∨ Inner a y) : Inner a x := by
  rcases h' with hx | hy
  · exact hx
  · rintro k rfl
    by_cases hik : i = k
    · subst hik; exact lt_asymm h.1 (W.top i y (hy i))
    · obtain ⟨l, hl1, hl2, _⟩ := third i k hik
      exact lt_asymm (h.2 l hl1) (W.low k l y hl2.symm hy)

/-- every edge with an inner end goes to a parent -/
theorem edge_par {x y : V} (h : S.Adj x y) (hi : Inner a x ∨ Inner a y) :
    ∃ i, (Inner a x ∧ y = W.par i x) ∨ (Inner a y ∧ x = W.par i y) := by
  obtain ⟨i, hp | hp⟩ := W.edge x y h (by rintro i j ⟨rfl, rfl⟩; rcases hi with h | h; exacts [h i rfl, h j rfl])
  · have := W.inner_of_edge hp.1 hi
    exact ⟨i, Or.inl ⟨this, (W.par_eq this hp).symm⟩⟩
  · have := W.inner_of_edge hp.1 hi.symm
    exact ⟨i, Or.inr ⟨this, (W.par_eq this hp).symm⟩⟩

/-- the path of colour `i` from `v` -/
noncomputable def pt (i : Fin 3) (v : V) (t : ℕ) : V := (W.par i)^[t] v

omit W in
theorem pt_zero (W : Wood S a ρ) (i : Fin 3) (v : V) : W.pt i v 0 = v := rfl

theorem pt_succ (i : Fin 3) (v : V) (t : ℕ) : W.pt i v (t + 1) = W.par i (W.pt i v t) :=
  Function.iterate_succ_apply' _ _ _

/-- `x` lies on the path of colour `i` from `v` -/
def On (i : Fin 3) (v x : V) : Prop := ∃ t, x = W.pt i v t

omit W in
theorem On.refl (W : Wood S a ρ) (i : Fin 3) (v : V) : W.On i v v := ⟨0, rfl⟩

omit W in
theorem On.par {W : Wood S a ρ} {i : Fin 3} {v x : V} (h : W.On i v x) : W.On i v (W.par i x) := by
  obtain ⟨t, rfl⟩ := h; exact ⟨t + 1, (W.pt_succ i v t).symm⟩

theorem pt_mono (i : Fin 3) (v : V) {s t : ℕ} (h : s ≤ t) :
    W.pt i v s = W.pt i v t ∨ Cone ρ i (W.pt i v s) (W.pt i v t) := by
  induction t, h using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ t _ ih =>
    rw [pt_succ]
    by_cases hx : Inner a (W.pt i v t)
    · have := (W.par_spec hx i).1
      rcases ih with ih | ih
      · exact Or.inr (ih ▸ this)
      · exact Or.inr (ih.trans this)
    · rw [W.par_outer hx]; exact ih

omit W in
theorem cone_le {i : Fin 3} {x y : V} (h : x = y ∨ Cone ρ i x y) : ρ i x ≤ ρ i y ∧ ∀ j, j ≠ i → ρ j y ≤ ρ j x := by
  rcases h with rfl | h
  · exact ⟨le_rfl, fun _ _ => le_rfl⟩
  · exact ⟨h.1.le, fun j hj => (h.2 j hj).le⟩

omit W in
theorem On.le {W : Wood S a ρ} {i : Fin 3} {v x : V} (h : W.On i v x) :
    ρ i v ≤ ρ i x ∧ ∀ j, j ≠ i → ρ j x ≤ ρ j v := by
  obtain ⟨t, rfl⟩ := h; exact cone_le (W.pt_mono i v (Nat.zero_le t))

omit W in
theorem On.cmp {W : Wood S a ρ} {i : Fin 3} {v x y : V} (h : W.On i v x) (h' : W.On i v y) :
    (x = y ∨ Cone ρ i x y) ∨ (y = x ∨ Cone ρ i y x) := by
  obtain ⟨s, rfl⟩ := h; obtain ⟨t, rfl⟩ := h'
  rcases le_total s t with h | h
  · exact Or.inl (W.pt_mono i v h)
  · exact Or.inr (W.pt_mono i v h)

omit W in
theorem On.inner_or {W : Wood S a ρ} {i : Fin 3} {v x : V} (hv : Inner a v) (h : W.On i v x) :
    Inner a x ∨ x = a i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have : ∃ k, x = a k := by by_contra h'; push Not at h'; exact h1 h'
  obtain ⟨k, rfl⟩ := this
  have hki : k ≠ i := by rintro rfl; exact h2 rfl
  have := h.le.2 k hki
  exact absurd (W.top k v (hv k)) (not_lt.2 this)

/-- every path reaches its outer corner -/
theorem on_top {v : V} (hv : Inner a v) (i : Fin 3) : W.On i v (a i) := by
  by_contra hcon
  have hin : ∀ t, Inner a (W.pt i v t) := fun t =>
    (On.inner_or hv ⟨t, rfl⟩).resolve_right (fun h => hcon ⟨t, h.symm⟩)
  have hstep : ∀ t, ρ i (W.pt i v t) < ρ i (W.pt i v (t + 1)) := fun t => by
    rw [pt_succ]; exact (W.par_spec (hin t) i).1.1
  have hmono := strictMono_nat_of_lt_succ hstep
  have : Function.Injective (W.pt i v) := fun s t h => hmono.injective (by simp [h])
  exact not_injective_infinite_finite _ this

/-- the sector of colour `i` at `v` -/
def Sec (i : Fin 3) (v x : V) : Prop := ∃ j w, j ≠ i ∧ W.On j v w ∧ Cone ρ i x w

variable {W} {v : V}

theorem sec_not_on {i j : Fin 3} {x : V} (h : W.Sec i v x) : ¬W.On j v x := by
  obtain ⟨k, w, hki, hw, hc⟩ := h
  intro hx
  have h1 := hw.le; have h2 := hx.le
  by_cases hij : j = i
  · subst hij; linarith [hc.1, h1.2 _ hki.symm, h2.1]
  · by_cases hjk : j = k
    · subst hjk
      rcases hw.cmp hx with h | h
      · obtain ⟨l, h1, h2, -⟩ := third i j (Ne.symm hij)
        have h := cone_le h
        linarith [hc.2 l h1, h.2 l h2]
      · have := cone_le h; linarith [hc.2 _ hki, this.1]
    · linarith [hc.2 k hki, h1.1, h2.2 k (Ne.symm hjk)]

theorem sec_uniq {i k : Fin 3} {x : V} (h : W.Sec i v x) (h' : W.Sec k v x) : i = k := by
  by_contra hik
  obtain ⟨l, w, hli, hw, hc⟩ := h
  obtain ⟨l', w', hlk, hw', hc'⟩ := h'
  have h1 := hw.le; have h2 := hw'.le
  by_cases hl : l = k
  · subst hl
    linarith [hc.2 l hli, hc'.1, h1.1, h2.2 l hlk.symm]
  · by_cases hl' : l' = i
    · subst hl'
      linarith [hc.1, hc'.2 l' hik, h2.1, h1.2 l' hli.symm]
    · have : l = l' := by
        obtain ⟨j, -, -, hj⟩ := third i k hik
        rcases hj l with h | h | h
        · exact absurd h hli
        · exact absurd h hl
        · rcases hj l' with h' | h' | h'
          · exact absurd h' hl'
          · exact absurd h' hlk
          · rw [h, h']
      subst this
      rcases hw.cmp hw' with h | h
      · have := cone_le h; linarith [hc.2 k (Ne.symm hik), hc'.1, this.2 k hlk.symm]
      · have := cone_le h; linarith [hc.1, hc'.2 i hik, this.2 i hli.symm]

theorem sec_cover (hv : Inner a v) {x : V} (h : ∀ j, ¬W.On j v x) : ∃ i, W.Sec i v x := by
  have hxv : x ≠ v := by rintro rfl; exact h 0 (On.refl W 0 x)
  rcases W.cone_cases hxv with ⟨i, hi⟩ | ⟨j, hj⟩
  · obtain ⟨j, hj, -⟩ := third i (i + 1) ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)
    exact ⟨i, j, v, hj, On.refl W j v, hi⟩
  · -- the last corner `w` of the path with `x` in its cone
    have hex : ∃ t, ¬Cone ρ j (W.pt j v t) x := by
      obtain ⟨t, ht⟩ := W.on_top hv j
      refine ⟨t, fun hc => ?_⟩
      rw [← ht] at hc
      exact absurd hc.1 (not_lt.2 (by
        by_cases h' : x = a j
        · rw [h']
        · exact (W.top j x h').le))
    have h1 := Nat.find_spec hex
    have h2 := fun m => Nat.find_min hex (m := m)
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h0 => h1 (by rw [h0]; exact hj))
    have hc : Cone ρ j (W.pt j v t) x := not_not.1 (h2 t (by omega))
    rw [ht, pt_succ] at h1
    have hin : Inner a (W.pt j v t) := by
      rcases On.inner_or (W := W) hv ⟨t, rfl⟩ with h' | h'
      · exact h'
      · rw [h'] at hc
        exact absurd hc.1 (not_lt.2 (W.top j x (by rintro rfl; exact h j ⟨t, h'.symm⟩)).le)
    have hp := W.par_spec hin j
    have hon : W.On j v (W.par j (W.pt j v t)) := ⟨t + 1, (W.pt_succ j v t).symm⟩
    have hne : x ≠ W.par j (W.pt j v t) := by rintro rfl; exact h j hon
    have hle := hp.2 x hc
    rcases W.cone_cases hne with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨i, j, _, ?_, hon, hi⟩
      rintro rfl; linarith [hi.1]
    · by_cases hij : i = j
      · subst hij; exact absurd hi h1
      · linarith [hi.2 j (Ne.symm hij)]

theorem sec_inner (hv : Inner a v) {i : Fin 3} {x : V} (h : W.Sec i v x) : Inner a x := by
  rintro k rfl; exact sec_not_on h (W.on_top hv k)

/-- (4.2) -/
theorem sec_par_ne (hv : Inner a v) {i j : Fin 3} {u : V} (h : W.Sec i v u) (hij : j ≠ i) :
    W.Sec i v (W.par j u) ∨ W.On j v (W.par j u) := by
  have hu := sec_inner hv h
  have hp := W.par_spec hu j
  obtain ⟨k, hki, hkj, hall⟩ := third i j hij.symm
  obtain ⟨l, w, hli, hw, hc⟩ := h
  have hw1 := hw.le
  have p1 := hp.1.1; have p2 := hp.1.2 i hij.symm; have p3 := hp.1.2 k hkj
  have c1 := hc.1; have c2 := hc.2 j hij; have c3 := hc.2 k hki
  set u' := W.par j u with hu'
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := hcon
  -- `w` is not on the path of colour `i`; `u'` is in one of the other places
  have hon : ∀ m, ¬W.On m v u' := by
    intro m hm
    have hm1 := hm.le
    rcases hall m with rfl | rfl | rfl
    · linarith [hw1.2 _ hli.symm, hm1.1]
    · exact n2 hm
    · -- on the path of colour `k = m`
      have e1 := hm1.2 j hkj.symm
      rcases hall l with h | h | h
      · exact hli h
      · subst h; linarith [hw1.1]
      · subst h
        rcases hw.cmp hm with h | h
        · have := (cone_le h).2 j hkj.symm; linarith
        · have := (cone_le h).2 i hki.symm; linarith
  obtain ⟨m, hm⟩ := sec_cover hv hon
  have hmi : m ≠ i := by rintro rfl; exact n1 hm
  obtain ⟨l', w', hl', hw', hc'⟩ := hm
  have hw1' := hw'.le
  rcases hall m with h | h | h
  · exact hmi h
  · -- `u'` in the sector of colour `j`
    subst h
    have d1 := hc'.1; have d2 := hc'.2 i hij.symm; have d3 := hc'.2 k hkj
    have hl2 : l' = k := by
      rcases hall l' with h | h | h
      · subst h; exfalso; linarith [hw1'.1, hw1.2 l' hli.symm]
      · exact absurd h hl'
      · exact h
    subst hl2
    have hl3 : l = l' := by
      rcases hall l with h | h | h
      · exact absurd h hli
      · subst h; exfalso; linarith [hw1.1, hw1'.2 l hl'.symm]
      · exact h
    subst hl3
    rcases hw.cmp hw' with h | h
    · have := (cone_le h).2 m hl'.symm; linarith
    · have := (cone_le h).2 i hki.symm; linarith
  · -- `u'` in the sector of colour `k`
    subst h
    have d1 := hc'.1; have d2 := hc'.2 i hki.symm; have d3 := hc'.2 j hkj.symm
    have hl2 : l' = j := by
      rcases hall l' with h | h | h
      · subst h; exfalso; linarith [hw1'.1, hw1.2 l' hli.symm]
      · exact h
      · exact absurd h hl'
    subst hl2
    have e : ρ m w' < ρ m u := by
      rcases hall l with h | h | h
      · exact absurd h hli
      · subst h
        rcases hw.cmp hw' with h | h
        · have := (cone_le h).2 m hkj; linarith
        · have := (cone_le h).2 i hij.symm; linarith
      · subst h; linarith [hw1.1, hw1'.2 l hkj]
    have hne : w' ≠ u := by rintro rfl; exact lt_irrefl _ e
    have hcone : Cone ρ l' u w' := by
      obtain ⟨q, hq⟩ := W.nodom u w' hne.symm
      obtain ⟨q', hq'⟩ := W.nodom w' u hne
      have hq2 : q' = l' := by
        rcases hall q' with h | h | h
        · subst h; linarith
        · exact h
        · subst h; linarith
      subst hq2
      refine ⟨hq', fun n hn => ?_⟩
      rcases hall n with h | h | h
      · subst h; linarith
      · exact absurd h hn
      · subst h; exact e
    have := hp.2 w' hcone
    linarith

/-- (4.3) -/
theorem sec_par_eq (hv : Inner a v) {i k : Fin 3} {u : V} (h : W.Sec i v u) (hik : k ≠ i) :
    ¬W.Sec k v (W.par i u) := by
  have hu := sec_inner hv h
  have hp := W.par_spec hu i
  obtain ⟨j, hji, hjk, hall⟩ := third i k hik.symm
  obtain ⟨l, w, hli, hw, hc⟩ := h
  rintro ⟨l', w', hl', hw', hc'⟩
  have hw1 := hw.le; have hw1' := hw'.le
  have p1 := hp.1.1; have p2 := hp.1.2 j hji; have p3 := hp.1.2 k hik
  have hmin := hp.2 w hc
  have c1 := hc.1; have c2 := hc.2 j hji; have c3 := hc.2 k hik
  have d1 := hc'.1; have d2 := hc'.2 i hik.symm; have d3 := hc'.2 j hjk
  set u' := W.par i u with hu'
  have hl2 : l' = j := by
    rcases hall l' with h | h | h
    · subst h; exfalso; linarith [hw1'.1, hw1.2 l' hli.symm]
    · exact absurd h hl'
    · exact h
  subst hl2
  have e : ρ k w' < ρ k u := by
    rcases hall l with h | h | h
    · exact absurd h hli
    · subst h; linarith [hw1.1, hw1'.2 l hl'.symm]
    · subst h
      rcases hw.cmp hw' with h | h
      · have := (cone_le h).2 k hl'.symm; linarith
      · have := (cone_le h).2 i hji.symm; linarith
  have hne : w' ≠ u := by rintro rfl; exact lt_irrefl _ e
  have hcone : Cone ρ i u w' := by
    obtain ⟨q', hq'⟩ := W.nodom w' u hne
    have hq2 : q' = i := by
      rcases hall q' with h | h | h
      · exact h
      · subst h; linarith
      · subst h; linarith
    subst hq2
    refine ⟨hq', fun n hn => ?_⟩
    rcases hall n with h | h | h
    · exact absurd h hn
    · subst h; exact e
    · subst h; linarith
  have := hp.2 w' hcone
  linarith

/-- (4.4) -/
theorem sec_adj (hv : Inner a v) {i k : Fin 3} {x y : V} (hx : W.Sec i v x) (hy : W.Sec k v y)
    (h : S.Adj x y) : i = k := by
  have key : ∀ i k x l, W.Sec i v x → W.Sec k v (W.par l x) → i = k := by
    intro i k x l hx hy
    by_cases hl : l = i
    · subst hl; by_contra hik; exact sec_par_eq hv hx (Ne.symm hik) hy
    · rcases sec_par_ne hv hx hl with h | h
      · exact sec_uniq h hy
      · exact absurd h (sec_not_on hy)
  obtain ⟨l, ⟨_, h⟩ | ⟨_, h⟩⟩ := W.edge_par h (Or.inl (sec_inner hv hx))
  · exact key i k x l hx (h ▸ hy)
  · exact (key k i y l hy (h ▸ hx)).symm

theorem on_of_on (hv : Inner a v) {i j : Fin 3} {u w : V} (h : W.Sec i v u) (hij : j ≠ i) (hw : W.On j u w) :
    W.Sec i v w ∨ W.On j v w := by
  obtain ⟨t, rfl⟩ := hw
  induction t with
  | zero => exact Or.inl h
  | succ t ih =>
    rw [pt_succ]
    rcases ih with ih | ih
    · exact sec_par_ne hv ih hij
    · exact Or.inr ih.par

/-- (4.5) -/
theorem sec_nest (hv : Inner a v) {i : Fin 3} {u x : V} (h : W.Sec i v u) (hx : W.Sec i u x) : W.Sec i v x := by
  obtain ⟨j, w, hj, hw, hc⟩ := hx
  rcases on_of_on hv h hj hw with ⟨j', w', hj', hw', hc'⟩ | h'
  · exact ⟨j', w', hj', hw', hc.trans hc'⟩
  · exact ⟨j, w, hj, h', hc⟩

theorem not_sec_self (i : Fin 3) (v : V) : ¬W.Sec i v v := fun h => sec_not_on h (On.refl W 0 v)

/-- (4.6): a path that has left a sector does not come back. -/
theorem sec_exit (hv : Inner a v) {i j : Fin 3} {u : V} (h : W.Sec i v u) {s t : ℕ} (hst : s ≤ t)
    (hs : ¬W.Sec i v (W.pt j u s)) : ¬W.Sec i v (W.pt j u t) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ t _ ih =>
    intro hcon
    rw [pt_succ] at hcon
    by_cases hij : j = i
    · subst hij
      by_cases hin : Inner a (W.pt j u t)
      · obtain ⟨k, w, hk, hw, hc⟩ := hcon
        exact ih ⟨k, w, hk, hw, (W.par_spec hin j).1.trans hc⟩
      · rw [W.par_outer hin] at hcon; exact ih hcon
    · rcases on_of_on hv h hij ⟨t, rfl⟩ with h' | h'
      · exact ih h'
      · exact sec_not_on hcon h'.par

/-- (4.7) -/
theorem not_both_on {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {z x y : V}
    (hx : Cone ρ j v x) (hy : Cone ρ k v y) : ¬(W.On i z x ∧ W.On i z y) := by
  rintro ⟨h1, h2⟩
  rcases h1.cmp h2 with h | h
  · have := (cone_le h).2 k hik.symm; linarith [hx.2 k hjk.symm, hy.1]
  · have := (cone_le h).2 j hij.symm; linarith [hy.2 j hjk, hx.1]

/-- an edge between two corners of a path is a step of the path -/
theorem on_adj {i : Fin 3} {z x y : V} (hz : Inner a z) (hx : W.On i z x) (hc : Cone ρ i x y)
    (h : S.Adj x y) : y = W.par i x := by
  have hin : Inner a x := (hx.inner_or hz).resolve_right (by
    rintro rfl
    by_cases h' : y = a i
    · rw [h'] at hc; exact lt_irrefl _ hc.1
    · exact lt_asymm hc.1 (W.top i y h'))
  obtain ⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := W.edge_par h (Or.inl hin)
  · have := (W.par_spec h1 l).1
    rw [← h2] at this
    rw [this.uniq hc] at h2; exact h2
  · have := (W.par_spec h1 l).1
    rw [← h2] at this
    exact (hc.not_rev this).elim

/-- (4.8) -/
theorem face_not_on {i : Fin 3} {z x y w : V} (hz : Inner a z) (hx : W.On i z x) (hy : W.On i z y)
    (hw : W.On i z w) (h1 : S.Adj x y) (h2 : S.Adj y w) (h3 : S.Adj x w) : False := by
  have key : ∀ x y w, W.On i z x → W.On i z y → W.On i z w → S.Adj x y → S.Adj y w → S.Adj x w →
      Cone ρ i x y → Cone ρ i y w → False := by
    intro x y w hx hy hw h1 h2 h3 c1 c2
    have e1 := on_adj hz hx c1 h1
    have e2 := on_adj hz hx (c1.trans c2) h3
    exact h2.ne (e1.trans e2.symm)
  have c1 := hx.cmp hy; have c2 := hy.cmp hw; have c3 := hx.cmp hw
  simp only [h1.ne, h1.ne.symm, h2.ne, h2.ne.symm, h3.ne, h3.ne.symm, false_or] at c1 c2 c3
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact key x y w hx hy hw h1 h2 h3 c1 c2
  · rcases c3 with c3 | c3
    · exact key x w y hx hw hy h3 h2.symm h1 c3 c2
    · exact key w x y hw hx hy h3.symm h1 h2.symm c3 c1
  · rcases c3 with c3 | c3
    · exact key y x w hy hx hw h1.symm h3 h2 c1 c3
    · exact key y w x hy hw hx h2 h3.symm h1.symm c2 c3
  · exact key w y x hw hy hx h2.symm h1.symm h3.symm c2 c1

end Wood

end Sphere

end PolyhedraGrid
