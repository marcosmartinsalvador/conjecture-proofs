import conjectures.white_genus.Diag

/-!
# One more row that uses up a face with `2 (δ + 2)` sides

`Sys.rowOp`: let `S` be a row system in which every row is one cycle and the rows around
every symbol are one cycle. Let `y 0, r 0, y 1, r 1, …, y (δ+1), r (δ+1)` be a face (row `r j`
has the step `y j → y (j+1)`, and around `y (j+1)` the row `r j` is followed by `r (j+1)`;
indices modulo `δ + 2`), with `1 ≤ δ`. Put `X = r 0`, `f = S.a X` and let `D` be the set of the
`δ` symbols `y 2, …, y (δ+1)`. Suppose that the symbols not in `D` can be coloured `E`
("even") and `O` ("odd") such that along the row `X` an `E` is followed by an `O`, an `O` by an
`E` or a `D`, a `D` by an `E`, that `y 0` is `E`, and that the number of symbols is
`δ + 2` modulo `4`. Then there is a row system `S'` with one more row (`none`) in which this
face is gone: all old quadrangles are replaced by quadrangles, and the other exceptional
corners (the set `P`, which must not touch the row `X`) stay as they are. Every old step
survives, except possibly `y 0 → y 1` in the row `X`.

It is a uniform version of `Sys.addRow` (`SysAdd.lean`), which is the case without a `D`: the
new row and the row `X` share out the steps of `X`, and the symbols of `D`, which are left out
of the row `X` at first, are put back by `δ` chords of the face: the row `X` now runs
`y 0 → y (δ+1) → y δ → … → y 2 → y 1`.
(Tested by machine on the systems of the tables in `TablesA.lean`, …, `δ = 1` and `δ = 3`.)
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

/-- One cycle from another one: `F` moves the images `φ a` like `G` moves the points `a`, and
every point is linked to such images both ways. -/
theorem rop_glue {α β : Type} {F : β → β} {G : α → α} (φ : α → β)
    (hG : ∀ a a', ∃ i : ℕ, G^[i] a = a') (hstep : ∀ a, ∃ i : ℕ, F^[i] (φ a) = φ (G a))
    (h1 : ∀ b, ∃ a, ∃ i : ℕ, F^[i] b = φ a) (h2 : ∀ b, ∃ a, ∃ i : ℕ, F^[i] (φ a) = b) :
    ∀ b b', ∃ i : ℕ, F^[i] b = b' := by
  have hk : ∀ k a, ∃ i : ℕ, F^[i] (φ a) = φ (G^[k] a) := by
    intro k
    induction k with
    | zero => intro a; exact ⟨0, rfl⟩
    | succ k ih =>
      intro a
      obtain ⟨i, hi⟩ := hstep a
      obtain ⟨j, hj⟩ := ih (G a)
      exact ⟨j + i, by rw [iterate_add_apply, hi, hj, iterate_succ_apply]⟩
  intro b b'
  obtain ⟨a, i1, e1⟩ := h1 b
  obtain ⟨a', i3, e3⟩ := h2 b'
  obtain ⟨k, hk'⟩ := hG a a'
  obtain ⟨i2, e2⟩ := hk k a
  exact ⟨i3 + (i2 + i1), by rw [iterate_add_apply, iterate_add_apply, e1, e2, hk', e3]⟩

/-- A map that is one cycle on a finite type comes back after `card` steps. -/
theorem rop_period {α : Type} [Fintype α] (f : α → α) (h : ∀ u v : α, ∃ i : ℕ, f^[i] u = v)
    (u : α) : f^[Fintype.card α] u = u := by
  obtain ⟨j, hj⟩ := h (f u) u
  have hper : IsPeriodicPt f (j + 1) u := by
    show f^[j+1] u = u
    rw [iterate_succ_apply]; exact hj
  have hpos := hper.minimalPeriod_pos (Nat.succ_pos j)
  set p := minimalPeriod f u with hp
  let φ : Fin p → α := fun i => f^[i.val] u
  have hinj : Injective φ := by
    intro a b hab
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := u) a.isLt b.isLt hab)
  have hsurj : Surjective φ := by
    intro v
    obtain ⟨i, hi⟩ := h u v
    refine ⟨⟨i % p, Nat.mod_lt _ hpos⟩, ?_⟩
    simp only [φ, hp]
    rw [iterate_mod_minimalPeriod_eq]; exact hi
  have hc : Fintype.card α = p := by
    have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simpa using this.symm
  rw [hc, hp, iterate_minimalPeriod]

/-- Two steps at a time: still one cycle if the number of points is odd. -/
theorem rop_two {α : Type} [Fintype α] (T : α → α) (h : ∀ u v : α, ∃ i : ℕ, T^[i] u = v)
    (hodd : Fintype.card α % 2 = 1) : ∀ u v : α, ∃ i : ℕ, (fun x => T (T x))^[i] u = v := by
  have key : ∀ q u, (fun x => T (T x))^[q] u = T^[2 * q] u := by
    intro q
    induction q with
    | zero => intro u; rfl
    | succ q ih =>
      intro u
      rw [iterate_succ_apply, ih, show 2 * (q + 1) = 2 * q + 2 by ring, iterate_add_apply]
      rfl
  intro u v
  obtain ⟨k, hk⟩ := h u v
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' k
  · exact ⟨q, by rw [key, ← hq, hk]⟩
  · refine ⟨q + (Fintype.card α + 1) / 2, ?_⟩
    rw [key, show 2 * (q + (Fintype.card α + 1) / 2) = k + Fintype.card α by omega,
      iterate_add_apply, rop_period T h, hk]

section rop

variable {ρ σ : Type}

open Classical in
/-- The new system. `f`, `g`: the row `X` and its inverse; `y`, `r`: the face. -/
noncomputable def rop_S (S : Sys ρ σ) (g : σ → σ) (δ : ℕ) (r : ℕ → ρ) (y : ℕ → σ)
    (E D : σ → Prop) (ix : σ → ℕ) : Sys (Option ρ) σ where
  a := fun o u => match o with
    | some t =>
      if t = r 0 then
        (if u = y 0 then y (δ + 1) else if E u then S.a (r 0) u
          else if D u then y (ix u - 1)
          else g (if D (g (g u)) then g (g (g u)) else g (g u)))
      else S.a t u
    | none =>
      if E u then
        S.a (r 0) (if D (S.a (r 0) (S.a (r 0) u)) then S.a (r 0) (S.a (r 0) (S.a (r 0) u))
          else S.a (r 0) (S.a (r 0) u))
      else S.a (r 0) u
  mate := fun o v => match o with
    | some t =>
      if E v then (if t = r 0 then none else some (S.mate t v))
      else if D v then
        (if t = r 0 then some (r (ix v)) else if t = r (ix v - 1) then some (r 0)
          else if S.mate t v = r 0 then none else some (S.mate t v))
      else (if S.mate t v = r 0 then none else some (S.mate t v))
    | none => if E v ∨ D v then some (S.mate (r 0) v) else some (r 0)

set_option maxHeartbeats 1000000 in
/-- **One more row that uses up a face with `2 (δ + 2)` sides.** -/
theorem Sys.rowOp [Finite ρ] [Fintype σ] (S : Sys ρ σ)
    (hac : ∀ (t : ρ) (u v : σ), ∃ i : ℕ, (S.a t)^[i] u = v)
    (hmc : ∀ (v : σ) (t t' : ρ), ∃ i : ℕ, (fun x => S.mate x v)^[i] t = t')
    (δ : ℕ) (hδ : 1 ≤ δ) (hs : Fintype.card σ % 4 = (δ + 2) % 4)
    (r : ℕ → ρ) (y : ℕ → σ) (hrp : r (δ + 2) = r 0) (hyp : y (δ + 2) = y 0)
    (hstep : ∀ j, j < δ + 2 → S.a (r j) (y j) = y (j + 1))
    (hmate : ∀ j, j < δ + 2 → S.mate (r j) (y (j + 1)) = r (j + 1))
    (hyi : ∀ i j, i < δ + 2 → j < δ + 2 → y i = y j → i = j)
    (hrX : ∀ j, 0 < j → j < δ + 2 → r j ≠ r 0)
    (P : ρ → σ → Prop) (hP : ∀ t v, P t v → t ≠ r 0 ∧ S.mate t v ≠ r 0)
    (hP2 : ∀ j, j < δ + 2 → ¬ P (r j) (y (j + 1)))
    (hq : ∀ t v, ¬ P t v → (∀ j, j < δ + 2 → ¬ (t = r j ∧ v = y (j + 1))) →
      S.mate (S.mate t v) (S.a (S.mate t v) v) = t ∧ S.a t (S.a (S.mate t v) v) = v)
    (E : σ → Prop) (hE0 : E (y 0)) (hED : ∀ j, 2 ≤ j → j ≤ δ + 1 → ¬ E (y j))
    (hEO : ∀ u, E u → ¬ E (S.a (r 0) u) ∧ ∀ j, 2 ≤ j → j ≤ δ + 1 → S.a (r 0) u ≠ y j)
    (hOE : ∀ u, ¬ E u → (∀ j, 2 ≤ j → j ≤ δ + 1 → u ≠ y j) →
      E (S.a (r 0) u) ∨ ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ S.a (r 0) u = y j)
    (hDE : ∀ j, 2 ≤ j → j ≤ δ + 1 → E (S.a (r 0) (y j))) :
    ∃ S' : Sys (Option ρ) σ,
      (∀ (t : Option ρ) (u v : σ), ∃ i : ℕ, (S'.a t)^[i] u = v) ∧
      (∀ (v : σ) (t t' : Option ρ), ∃ i : ℕ, (fun x => S'.mate x v)^[i] t = t') ∧
      (∀ t u, t ≠ r 0 → S'.a (some t) u = S.a t u) ∧
      (∀ t v, P t v → S'.mate (some t) v = some (S.mate t v)) ∧
      (∀ o v, (∀ t, o = some t → ¬ P t v) →
        S'.mate (S'.mate o v) (S'.a (S'.mate o v) v) = o ∧ S'.a o (S'.a (S'.mate o v) v) = v) ∧
      (∀ t u, ¬ (t = r 0 ∧ u = y 0) → ∃ o, S'.a o u = S.a t u) ∧
      S'.a (some (r 0)) (y 0) = y (δ + 1) ∧
      (∀ j, 2 ≤ j → j ≤ δ + 1 → S'.a (some (r 0)) (y j) = y (j - 1)) := by
  classical
  -- the row `X = r 0`
  have hb : Bijective (S.a (r 0)) :=
    ⟨Finite.injective_iff_surjective.mpr (diag_surj _ (hac _)), diag_surj _ (hac _)⟩
  have hainj : ∀ t, Injective (S.a t) := fun t =>
    Finite.injective_iff_surjective.mpr (diag_surj _ (hac t))
  have hminj : ∀ v, Injective (fun x => S.mate x v) := fun v =>
    Finite.injective_iff_surjective.mpr (diag_surj _ (hmc v))
  let g : σ → σ := (Equiv.ofBijective _ hb).symm
  have hfg : ∀ u, S.a (r 0) (g u) = u := fun u => (Equiv.ofBijective _ hb).apply_symm_apply u
  have hgf : ∀ u, g (S.a (r 0) u) = u := fun u => (Equiv.ofBijective _ hb).symm_apply_apply u
  let D : σ → Prop := fun u => ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ u = y j
  have hDy : ∀ j, 2 ≤ j → j ≤ δ + 1 → D (y j) := fun j h1 h2 => ⟨j, h1, h2, rfl⟩
  have hDnE : ∀ {u}, D u → ¬ E u := by rintro u ⟨j, h1, h2, rfl⟩; exact hED j h1 h2
  have hE1 : ∀ {u}, E u → ¬ E (S.a (r 0) u) := fun h => (hEO _ h).1
  have hE2 : ∀ {u}, E u → ¬ D (S.a (r 0) u) := by
    rintro u h ⟨j, h1, h2, h3⟩; exact (hEO _ h).2 j h1 h2 h3
  have hO : ∀ {u}, ¬ E u → ¬ D u → E (S.a (r 0) u) ∨ D (S.a (r 0) u) := by
    intro u h1 h2
    exact hOE u h1 (fun j hj1 hj2 h => h2 ⟨j, hj1, hj2, h⟩)
  have hD1 : ∀ {u}, D u → E (S.a (r 0) u) := by rintro u ⟨j, h1, h2, rfl⟩; exact hDE j h1 h2
  -- the same backwards
  have gE : ∀ {u}, E u → ¬ E (g u) := by
    intro u h h'; exact hE1 h' (by rw [hfg]; exact h)
  have gD : ∀ {u}, D u → ¬ E (g u) ∧ ¬ D (g u) := by
    intro u h
    exact ⟨fun h' => hE2 h' (by rw [hfg]; exact h), fun h' => hDnE h (by
      have := hD1 h'; rwa [hfg] at this)⟩
  have gO : ∀ {u}, ¬ E u → ¬ D u → E (g u) := by
    intro u h1 h2
    by_contra h
    by_cases h' : D (g u)
    · have := hD1 h'; rw [hfg] at this; exact h1 this
    · have := hO h h'; rw [hfg] at this; exact this.elim h1 h2
  -- the index in the face
  have hix : ∃ ix : σ → ℕ, ∀ j, 2 ≤ j → j ≤ δ + 1 → ix (y j) = j := by
    refine ⟨fun u => if h : D u then h.choose else 0, fun j h1 h2 => ?_⟩
    have hd := hDy j h1 h2
    simp only [dite_eq_left hd]
    have := hd.choose_spec
    exact hyi _ _ (by omega) (by omega) this.2.2.symm
  obtain ⟨ix, hix⟩ := hix
  -- the two skipping maps
  let hh : σ → σ := fun o => if D (S.a (r 0) o) then S.a (r 0) (S.a (r 0) o) else S.a (r 0) o
  let bk : σ → σ := fun e => if D (g e) then g (g e) else g e
  have hhE : ∀ {o}, ¬ E o → ¬ D o → E (hh o) := by
    intro o h1 h2
    show E (if D (S.a (r 0) o) then S.a (r 0) (S.a (r 0) o) else S.a (r 0) o)
    split_ifs with h
    · exact hD1 h
    · exact (hO h1 h2).resolve_right h
  have bkO : ∀ {e}, E e → ¬ E (bk e) ∧ ¬ D (bk e) := by
    intro e h
    show ¬ E (if D (g e) then g (g e) else g e) ∧ ¬ D (if D (g e) then g (g e) else g e)
    split_ifs with h'
    · exact gD h'
    · exact ⟨gE h, h'⟩
  have hbh : ∀ {o}, ¬ D o → bk (hh o) = o := by
    intro o h2
    by_cases h : D (S.a (r 0) o)
    · have e1 : hh o = S.a (r 0) (S.a (r 0) o) := ite_eq_left h
      rw [e1]
      show (if D (g (S.a (r 0) (S.a (r 0) o))) then _ else _) = _
      rw [hgf, ite_eq_left h, hgf]
    · have e1 : hh o = S.a (r 0) o := ite_eq_right h
      rw [e1]
      show (if D (g (S.a (r 0) o)) then _ else _) = _
      rw [hgf, ite_eq_right h2]
  have hhb : ∀ {e}, E e → hh (bk e) = e := by
    intro e h
    by_cases h' : D (g e)
    · have e1 : bk e = g (g e) := ite_eq_left h'
      rw [e1]
      show (if D (S.a (r 0) (g (g e))) then _ else _) = _
      rw [hfg, ite_eq_left h', hfg]
    · have e1 : bk e = g e := ite_eq_right h'
      rw [e1]
      show (if D (S.a (r 0) (g e)) then _ else _) = _
      rw [hfg, ite_eq_right (fun hd => hDnE hd h)]
  -- the cycle of the even symbols
  let α := {u : σ // E u}
  let T : α → α := fun u => ⟨hh (S.a (r 0) u.1), hhE (hE1 u.2) (hE2 u.2)⟩
  let T' : α → α := fun u => ⟨g (bk u.1), gO (bkO u.2).1 (bkO u.2).2⟩
  have hTT : ∀ u, T' (T u) = u := by
    intro u; apply Subtype.ext
    show g (bk (hh (S.a (r 0) u.1))) = u.1
    rw [hbh (hE2 u.2), hgf]
  have hTcyc : ∀ u v : α, ∃ i : ℕ, T^[i] u = v := by
    have key : ∀ i : ℕ, ∀ u v : α, (S.a (r 0))^[i] u.1 = v.1 → ∃ k : ℕ, T^[k] u = v := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro u v h
        rcases i with _ | _ | i
        · exact ⟨0, Subtype.ext h⟩
        · exfalso; apply hE1 u.2; have : S.a (r 0) u.1 = v.1 := h; rw [this]; exact v.2
        · by_cases hd : D (S.a (r 0) (S.a (r 0) u.1))
          · rcases i with _ | i
            · exfalso
              have : S.a (r 0) (S.a (r 0) u.1) = v.1 := h
              rw [this] at hd; exact hDnE hd v.2
            · have e1 : (T u).1 = S.a (r 0) (S.a (r 0) (S.a (r 0) u.1)) := ite_eq_left hd
              obtain ⟨k, hk⟩ := ih i (by omega) (T u) v (by rw [e1]; exact h)
              exact ⟨k + 1, hk⟩
          · have e1 : (T u).1 = S.a (r 0) (S.a (r 0) u.1) := ite_eq_right hd
            obtain ⟨k, hk⟩ := ih i (by omega) (T u) v (by rw [e1]; exact h)
            exact ⟨k + 1, hk⟩
    intro u v
    obtain ⟨i, hi⟩ := hac (r 0) u.1 v.1
    exact key i u v hi
  have hT'cyc : ∀ u v : α, ∃ i : ℕ, T'^[i] u = v := by
    intro u v
    obtain ⟨i, hi⟩ := hTcyc v u
    exact ⟨i, by rw [← hi]; exact LeftInverse.iterate hTT i v⟩
  -- the number of even symbols is odd
  have hodd : Fintype.card α % 2 = 1 := by
    have h1 : Fintype.card {u : σ // ¬ E u ∧ ¬ D u} = Fintype.card α := by
      symm
      refine Fintype.card_of_bijective
        (f := fun u : α => (⟨S.a (r 0) u.1, hE1 u.2, hE2 u.2⟩ : {u : σ // ¬ E u ∧ ¬ D u})) ⟨?_, ?_⟩
      · intro u v h
        exact Subtype.ext (hb.1 (congrArg Subtype.val h))
      · rintro ⟨u, h1, h2⟩
        exact ⟨⟨g u, gO h1 h2⟩, Subtype.ext (hfg u)⟩
    have h2 : Fintype.card {u : σ // D u} = δ := by
      have : Fintype.card (Fin δ) = Fintype.card {u : σ // D u} := by
        refine Fintype.card_of_bijective
          (f := fun j : Fin δ => (⟨y (j.val + 2), hDy _ (by omega) (by omega)⟩ : {u : σ // D u}))
          ⟨?_, ?_⟩
        · intro i j h
          have := hyi _ _ (by omega) (by omega) (congrArg Subtype.val h)
          exact Fin.ext (by omega)
        · rintro ⟨u, j, h1, h2, rfl⟩
          exact ⟨⟨j - 2, by omega⟩, Subtype.ext (by
            show y (j - 2 + 2) = y j
            rw [Nat.sub_add_cancel h1])⟩
      rw [← this, Fintype.card_fin]
    have h3 : Fintype.card {u : σ // ¬ E u} =
        Fintype.card {u : σ // D u} + Fintype.card {u : σ // ¬ E u ∧ ¬ D u} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
        ← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have := @hDnE u
        by_cases h1 : D u
        · exact ⟨fun _ => Or.inl h1, fun _ => this h1⟩
        · exact ⟨fun h => Or.inr ⟨h, h1⟩, fun h => (h.resolve_left h1).1⟩
      · rw [Finset.disjoint_left]
        intro u hu hu'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
        exact hu'.2 hu
    have h4 := Fintype.card_subtype_compl (fun u => E u)
    have h5 := Fintype.card_subtype_le (fun u => E u)
    have h6 : Fintype.card α = Fintype.card {u : σ // E u} := rfl
    omega
  -- the new system
  set S' := rop_S S g δ r y E D ix with hS'
  have hnX : ∀ v, S.mate (r 0) v ≠ r 0 := by
    intro v h
    have hfix : ∀ i : ℕ, (fun x => S.mate x v)^[i] (r 0) = r 0 := fun i => iterate_fixed h i
    obtain ⟨i, hi⟩ := hmc v (r 0) (r 1)
    rw [hfix] at hi
    exact hrX 1 (by omega) (by omega) hi.symm
  have hy0 : ∀ j, 2 ≤ j → j ≤ δ + 1 → y j ≠ y 0 := by
    intro j h1 h2 h
    have := hyi _ _ (by omega) (by omega) h
    omega
  have hf0 : S.a (r 0) (y 0) = y 1 := hstep 0 (by omega)
  have hO1 : ¬ E (y 1) ∧ ¬ D (y 1) := by rw [← hf0]; exact ⟨hE1 hE0, hE2 hE0⟩
  have AX0 : S'.a (some (r 0)) (y 0) = y (δ + 1) := by simp [hS', rop_S]
  have AXE : ∀ {u}, E u → u ≠ y 0 → S'.a (some (r 0)) u = S.a (r 0) u := by
    intro u h h'; simp [hS', rop_S, h, h']
  have AXD : ∀ j, 2 ≤ j → j ≤ δ + 1 → S'.a (some (r 0)) (y j) = y (j - 1) := by
    intro j h1 h2
    simp [hS', rop_S, hED j h1 h2, hy0 j h1 h2, hDy j h1 h2, hix j h1 h2]
  have AXO : ∀ {u}, ¬ E u → ¬ D u → S'.a (some (r 0)) u = g (bk (g u)) := by
    intro u h1 h2
    have h3 : u ≠ y 0 := by rintro rfl; exact h1 hE0
    simp [hS', rop_S, h1, h2, h3, bk]
  have Ar : ∀ {t} u, t ≠ r 0 → S'.a (some t) u = S.a t u := by
    intro t u h; simp [hS', rop_S, h]
  have ANE : ∀ {u}, E u → S'.a none u = S.a (r 0) (hh (S.a (r 0) u)) := by
    intro u h; simp [hS', rop_S, h, hh]
  have ANn : ∀ {u}, ¬ E u → S'.a none u = S.a (r 0) u := by
    intro u h; simp [hS', rop_S, h]
  have MNE : ∀ {v}, E v ∨ D v → S'.mate none v = some (S.mate (r 0) v) := by
    intro v h; simp only [hS', rop_S, ite_eq_left h]
  have MNO : ∀ {v}, ¬ E v → ¬ D v → S'.mate none v = some (r 0) := by
    intro v h1 h2; simp only [hS', rop_S, h1, h2, or_self, ite_false]
  have MEX : ∀ {v}, E v → S'.mate (some (r 0)) v = none := by
    intro v h; simp [hS', rop_S, h]
  have MEr : ∀ {v t}, E v → t ≠ r 0 → S'.mate (some t) v = some (S.mate t v) := by
    intro v t h h'; simp [hS', rop_S, h, h']
  have MDX : ∀ j, 2 ≤ j → j ≤ δ + 1 → S'.mate (some (r 0)) (y j) = some (r j) := by
    intro j h1 h2; simp [hS', rop_S, hED j h1 h2, hDy j h1 h2, hix j h1 h2]
  have MDp : ∀ j, 2 ≤ j → j ≤ δ + 1 → S'.mate (some (r (j - 1))) (y j) = some (r 0) := by
    intro j h1 h2
    have h3 : r (j - 1) ≠ r 0 := hrX _ (by omega) (by omega)
    simp [hS', rop_S, hED j h1 h2, hDy j h1 h2, hix j h1 h2, h3]
  have MDn : ∀ j t, 2 ≤ j → j ≤ δ + 1 → t ≠ r 0 → t ≠ r (j - 1) → S.mate t (y j) = r 0 →
      S'.mate (some t) (y j) = none := by
    intro j t h1 h2 h3 h4 h5
    simp [hS', rop_S, hED j h1 h2, hDy j h1 h2, hix j h1 h2, h3, h4, h5]
  have MDo : ∀ j t, 2 ≤ j → j ≤ δ + 1 → t ≠ r 0 → t ≠ r (j - 1) → S.mate t (y j) ≠ r 0 →
      S'.mate (some t) (y j) = some (S.mate t (y j)) := by
    intro j t h1 h2 h3 h4 h5
    simp [hS', rop_S, hED j h1 h2, hDy j h1 h2, hix j h1 h2, h3, h4, h5]
  have MOn : ∀ {v t}, ¬ E v → ¬ D v → S.mate t v = r 0 → S'.mate (some t) v = none := by
    intro v t h1 h2 h3; simp [hS', rop_S, h1, h2, h3]
  have MOo : ∀ {v t}, ¬ E v → ¬ D v → S.mate t v ≠ r 0 →
      S'.mate (some t) v = some (S.mate t v) := by
    intro v t h1 h2 h3; simp [hS', rop_S, h1, h2, h3]
  have hrj : ∀ j, 2 ≤ j → j ≤ δ + 1 → S.mate (r (j - 1)) (y j) = r j := by
    intro j h1 h2
    have := hmate (j - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  have hhD : ∀ {o}, D (S.a (r 0) o) → hh o = S.a (r 0) (S.a (r 0) o) := fun h => ite_eq_left h
  have hhn : ∀ {o}, ¬ D (S.a (r 0) o) → hh o = S.a (r 0) o := fun h => ite_eq_right h
  have hTv : ∀ u : α, (T u).1 = hh (S.a (r 0) u.1) := fun u => rfl
  have hT'v : ∀ u : α, (T' u).1 = g (bk u.1) := fun u => rfl
  clear_value S' hh bk T T'
  -- an odd symbol reaches the next even one in the new row
  have hNstep : ∀ o, ¬ E o → ¬ D o → ∃ i : ℕ, (S'.a none)^[i] o = hh o := by
    intro o h1 h2
    by_cases hd : D (S.a (r 0) o)
    · refine ⟨2, ?_⟩
      show S'.a none (S'.a none _) = _
      rw [ANn h1, ANn (hDnE hd), hhD hd]
    · refine ⟨1, ?_⟩
      show S'.a none _ = _
      rw [ANn h1, hhn hd]
  refine ⟨S', ?_, ?_, fun t u h => Ar u h, ?_, ?_, ?_, AX0, AXD⟩
  · -- the rows
    intro o
    rcases o with _ | t
    · -- the new row
      refine rop_glue (α := α) (G := fun x => T (T x)) (fun u => S.a (r 0) u.1)
        (rop_two T hTcyc hodd) ?_ ?_ ?_
      · intro u
        obtain ⟨i, hi⟩ := hNstep _ (hE1 u.2) (hE2 u.2)
        refine ⟨1 + i, ?_⟩
        rw [iterate_add_apply, hi, ← hTv]
        show S'.a none (T u).1 = S.a (r 0) (T (T u)).1
        rw [ANE (T u).2, hTv (T u)]
      · intro b
        by_cases hbE : E b
        · refine ⟨T ⟨b, hbE⟩, 1, ?_⟩
          show S'.a none b = _
          rw [ANE hbE, hTv]
        · by_cases hbD : D b
          · refine ⟨T ⟨_, hD1 hbD⟩, 2, ?_⟩
            show S'.a none (S'.a none b) = _
            rw [ANn hbE, ANE (hD1 hbD), hTv]
          · exact ⟨⟨g b, gO hbE hbD⟩, 0, (hfg b).symm⟩
      · intro b
        by_cases hbE : E b
        · obtain ⟨h1, h2⟩ := bkO hbE
          obtain ⟨i, hi⟩ := hNstep _ h1 h2
          refine ⟨⟨g (bk b), gO h1 h2⟩, i, ?_⟩
          show (S'.a none)^[i] (S.a (r 0) (g (bk b))) = b
          rw [hfg, hi, hhb hbE]
        · by_cases hbD : D b
          · obtain ⟨h1, h2⟩ := gD hbD
            refine ⟨⟨g (g b), gO h1 h2⟩, 1, ?_⟩
            show S'.a none (S.a (r 0) (g (g b))) = b
            rw [hfg, ANn h1, hfg]
          · exact ⟨⟨g b, gO hbE hbD⟩, 0, hfg b⟩
    · by_cases ht : t = r 0
      · subst ht
        -- the chain of chords
        have hch : ∀ i, i ≤ δ → (S'.a (some (r 0)))^[i] (y (δ + 1)) = y (δ + 1 - i) := by
          intro i
          induction i with
          | zero => intro _; rfl
          | succ i ih =>
            intro hi
            rw [iterate_succ_apply', ih (by omega), AXD _ (by omega) (by omega)]
            congr 1
        have hch1 : (S'.a (some (r 0)))^[δ + 1] (y 0) = y 1 := by
          rw [iterate_succ_apply, AX0, hch δ le_rfl]; congr 1; omega
        refine rop_glue (α := α) (G := T') (fun u => u.1) hT'cyc ?_ ?_ ?_
        · intro u
          have hlast : S'.a (some (r 0)) (S.a (r 0) u.1) = (T' u).1 := by
            rw [AXO (hE1 u.2) (hE2 u.2), hgf, hT'v]
          by_cases hu : u.1 = y 0
          · refine ⟨1 + (δ + 1), ?_⟩
            rw [iterate_add_apply, hu, hch1, ← hf0, ← hu]
            exact hlast
          · refine ⟨2, ?_⟩
            show S'.a (some (r 0)) (S'.a (some (r 0)) u.1) = _
            rw [AXE u.2 hu]; exact hlast
        · intro b
          have hOb : ∀ c, ¬ E c → ¬ D c → ∃ a : α, S'.a (some (r 0)) c = a.1 := by
            intro c h1 h2
            obtain ⟨h3, h4⟩ := bkO (gO h1 h2)
            exact ⟨⟨_, gO h3 h4⟩, AXO h1 h2⟩
          by_cases hbE : E b
          · exact ⟨⟨b, hbE⟩, 0, rfl⟩
          · by_cases hbD : D b
            · obtain ⟨j, h1, h2, rfl⟩ := hbD
              obtain ⟨a, ha⟩ := hOb _ hO1.1 hO1.2
              refine ⟨a, 1 + (j - 1), ?_⟩
              have h3 := hch (δ + 1 - j) (by omega)
              rw [show δ + 1 - (δ + 1 - j) = j by omega] at h3
              have h4 := hch δ le_rfl
              rw [show δ + 1 - δ = 1 by omega,
                show δ = (j - 1) + (δ + 1 - j) by omega, iterate_add_apply,
                show j - 1 + (δ + 1 - j) + 1 = δ + 1 by omega, h3] at h4
              rw [iterate_add_apply, h4]; exact ha
            · obtain ⟨a, ha⟩ := hOb _ hbE hbD
              exact ⟨a, 1, ha⟩
        · intro b
          by_cases hbE : E b
          · exact ⟨⟨b, hbE⟩, 0, rfl⟩
          · by_cases hbD : D b
            · obtain ⟨j, h1, h2, rfl⟩ := hbD
              refine ⟨⟨y 0, hE0⟩, (δ + 1 - j) + 1, ?_⟩
              show (S'.a (some (r 0)))^[(δ + 1 - j) + 1] (y 0) = _
              rw [iterate_succ_apply, AX0, hch _ (by omega)]; congr 1; omega
            · by_cases h0 : g b = y 0
              · refine ⟨⟨y 0, hE0⟩, δ + 1, ?_⟩
                show (S'.a (some (r 0)))^[δ + 1] (y 0) = _
                rw [hch1, ← hf0, ← h0, hfg]
              · refine ⟨⟨g b, gO hbE hbD⟩, 1, ?_⟩
                show S'.a (some (r 0)) (g b) = b
                rw [AXE (gO hbE hbD) h0, hfg]
      · have : S'.a (some t) = S.a t := funext (fun u => Ar u ht)
        rw [this]; exact hac t
  · -- the rows around a symbol
    intro v
    by_cases hvE : E v
    · refine rop_glue (G := fun x => S.mate x v) (fun t => some t) (hmc v) ?_ ?_ ?_
      · intro t
        by_cases ht : t = r 0
        · subst ht
          refine ⟨2, ?_⟩
          show S'.mate (S'.mate (some (r 0)) v) v = _
          rw [MEX hvE, MNE (Or.inl hvE)]
        · exact ⟨1, MEr hvE ht⟩
      · intro o
        rcases o with _ | t
        · exact ⟨_, 1, MNE (Or.inl hvE)⟩
        · exact ⟨t, 0, rfl⟩
      · intro o
        rcases o with _ | t
        · exact ⟨r 0, 1, MEX hvE⟩
        · exact ⟨t, 0, rfl⟩
    · by_cases hvD : D v
      · obtain ⟨j, h1, h2, rfl⟩ := hvD
        have hp0 : r (j - 1) ≠ r 0 := hrX _ (by omega) (by omega)
        have hj0 : r j ≠ r 0 := hrX _ (by omega) (by omega)
        have hstepj : ∀ t, t ≠ r 0 → t ≠ r (j - 1) → S'.mate (some t) (y j) =
            if S.mate t (y j) = r 0 then none else some (S.mate t (y j)) := by
          intro t h3 h4
          split_ifs with h5
          · exact MDn j t h1 h2 h3 h4 h5
          · exact MDo j t h1 h2 h3 h4 h5
        refine rop_glue (G := fun x => S.mate x (y j))
          (fun t => if t = r 0 then none else some t) (hmc _) ?_ ?_ ?_
        · intro t
          by_cases ht : t = r 0
          · refine ⟨1, ?_⟩
            show S'.mate (if t = r 0 then none else some t) (y j) = _
            rw [ite_eq_left ht, MNE (Or.inr (hDy j h1 h2)), ht, ite_eq_right (hnX _)]
          · by_cases ht' : t = r (j - 1)
            · refine ⟨2, ?_⟩
              show S'.mate (S'.mate (if t = r 0 then none else some t) (y j)) (y j) = _
              rw [ite_eq_right ht, ht', MDp j h1 h2, MDX j h1 h2, hrj j h1 h2, ite_eq_right hj0]
            · refine ⟨1, ?_⟩
              show S'.mate (if t = r 0 then none else some t) (y j) = _
              rw [ite_eq_right ht, hstepj t ht ht']
        · intro o
          rcases o with _ | t
          · exact ⟨r 0, 0, (ite_eq_left rfl).symm⟩
          · by_cases ht : t = r 0
            · refine ⟨r j, 1, ?_⟩
              show S'.mate (some t) (y j) = _
              rw [ht, MDX j h1 h2, ite_eq_right hj0]
            · exact ⟨t, 0, (ite_eq_right ht).symm⟩
        · intro o
          rcases o with _ | t
          · exact ⟨r 0, 0, ite_eq_left rfl⟩
          · by_cases ht : t = r 0
            · refine ⟨r (j - 1), 1, ?_⟩
              show S'.mate (if r (j - 1) = r 0 then none else some (r (j - 1))) (y j) = _
              rw [ite_eq_right hp0, MDp j h1 h2, ht]
            · exact ⟨t, 0, ite_eq_right ht⟩
      · refine rop_glue (G := fun x => S.mate x v) (fun t => some t) (hmc v) ?_ ?_ ?_
        · intro t
          by_cases ht : S.mate t v = r 0
          · refine ⟨2, ?_⟩
            show S'.mate (S'.mate (some t) v) v = some (S.mate t v)
            rw [MOn hvE hvD ht, MNO hvE hvD, ht]
          · exact ⟨1, MOo hvE hvD ht⟩
        · intro o
          rcases o with _ | t
          · exact ⟨_, 1, MNO hvE hvD⟩
          · exact ⟨t, 0, rfl⟩
        · intro o
          rcases o with _ | t
          · obtain ⟨t, ht⟩ := diag_surj _ (hmc v) (r 0)
            exact ⟨t, 1, MOn hvE hvD ht⟩
          · exact ⟨t, 0, rfl⟩
  · -- the corners in `P`
    intro t v h
    obtain ⟨h1, h2⟩ := hP t v h
    by_cases hvE : E v
    · exact MEr hvE h1
    · by_cases hvD : D v
      · obtain ⟨j, h3, h4, rfl⟩ := hvD
        refine MDo j t h3 h4 h1 ?_ h2
        rintro rfl
        have := hP2 (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
        exact this h
      · exact MOo hvE hvD h2
  · -- the quadrangles
    have hy1D : ∀ {v}, D v → v ≠ y 1 := by rintro v h rfl; exact hO1.2 h
    have hcol0 : ∀ t v, S.mate t v = r 0 → (∀ j, j < δ + 2 → ¬ (t = r j ∧ v = y (j + 1))) ∨
        (t = r (δ + 1) ∧ v = y 0) := by
      intro t v h
      by_cases h' : t = r (δ + 1) ∧ v = y 0
      · exact Or.inr h'
      · left
        rintro j hj ⟨rfl, rfl⟩
        rw [hmate j hj] at h
        rcases Nat.lt_or_ge (j + 1) (δ + 2) with h3 | h3
        · exact hrX _ (by omega) h3 h
        · have : j = δ + 1 := by omega
          subst this
          exact h' ⟨rfl, hyp⟩
    have hrow0 : ∀ v, v ≠ y 1 → ∀ j, j < δ + 2 → ¬ (r 0 = r j ∧ v = y (j + 1)) := by
      rintro v hv j hj ⟨h1, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact hv rfl
      · exact hrX j h0 hj h1.symm
    have hPX : ∀ v, ¬ P (r 0) v := fun v h => (hP _ _ h).1 rfl
    intro o v hoP
    rcases o with _ | t
    · -- the new row
      by_cases hvO : ¬ E v ∧ ¬ D v
      · obtain ⟨h1, h2⟩ := hvO
        obtain ⟨h3, h4⟩ := bkO (gO h1 h2)
        rw [MNO h1 h2, AXO h1 h2, MEX (gO h3 h4), ANE (gO h3 h4), hfg, hhb (gO h1 h2), hfg]
        exact ⟨rfl, rfl⟩
      · have hv : E v ∨ D v := by tauto
        have hv1 : v ≠ y 1 := by
          rintro rfl; rcases hv with h | h
          · exact hO1.1 h
          · exact hO1.2 h
        obtain ⟨q1, q2⟩ := hq (r 0) v (hPX v) (hrow0 v hv1)
        have ht0 := hnX v
        rw [MNE hv, Ar _ ht0]
        generalize S.a (S.mate (r 0) v) v = w at *
        have hwE : ¬ E w := by
          intro h
          rcases hv with h' | h'
          · exact hE1 h (by rw [q2]; exact h')
          · exact hE2 h (by rw [q2]; exact h')
        rw [ANn hwE, q2]
        refine ⟨?_, rfl⟩
        by_cases hwD : D w
        · obtain ⟨j, h1, h2, rfl⟩ := hwD
          refine MDn j _ h1 h2 ht0 ?_ q1
          intro h
          rw [h, hrj j h1 h2] at q1
          exact hrX j (by omega) (by omega) q1
        · exact MOn hwE hwD q1
    · by_cases ht : t = r 0
      · subst ht
        by_cases hvE : E v
        · have hw := bkO hvE
          have h1 := hE1 (hhE (hE1 hvE) (hE2 hvE))
          have h2 := hE2 (hhE (hE1 hvE) (hE2 hvE))
          rw [MEX hvE, ANE hvE, MNO h1 h2, AXO h1 h2, hgf, hbh (hE2 hvE), hgf]
          exact ⟨rfl, rfl⟩
        · by_cases hvD : D v
          · obtain ⟨j, h1, h2, rfl⟩ := hvD
            have hj0 : r j ≠ r 0 := hrX _ (by omega) (by omega)
            rw [MDX j h1 h2, Ar _ hj0, hstep j (by omega)]
            rcases Nat.lt_or_ge j (δ + 1) with h3 | h3
            · have e1 := MDp (j + 1) (by omega) (by omega)
              have e2 := AXD (j + 1) (by omega) (by omega)
              rw [Nat.add_sub_cancel] at e1 e2
              exact ⟨e1, e2⟩
            · have : j = δ + 1 := by omega
              subst this
              have e1 := hmate (δ + 1) (by omega)
              rw [show δ + 1 + 1 = δ + 2 by ring, hyp, hrp] at e1
              rw [show δ + 1 + 1 = δ + 2 by ring, hyp, MEr hE0 hj0, e1, AX0]
              exact ⟨rfl, rfl⟩
          · by_cases hv1 : v = y 1
            · subst hv1
              have e1 : S.mate (r 0) (y 1) = r 1 := hmate 0 (by omega)
              have hj0 : r 1 ≠ r 0 := hrX _ (by omega) (by omega)
              have e2 := MDp 2 le_rfl (by omega)
              have e3 := AXD 2 le_rfl (by omega)
              rw [MOo hvE hvD (by rw [e1]; exact hj0), e1, Ar _ hj0, hstep 1 (by omega)]
              exact ⟨e2, e3⟩
            · obtain ⟨q1, q2⟩ := hq (r 0) v (hPX v) (hrow0 v hv1)
              have ht0 := hnX v
              rw [MOo hvE hvD ht0, Ar _ ht0]
              generalize S.a (S.mate (r 0) v) v = w at *
              have hwE : E w := by
                by_contra h
                by_cases h' : D w
                · have := hD1 h'; rw [q2] at this; exact hvE this
                · have := hO h h'; rw [q2] at this; exact this.elim hvE hvD
              have hw0 : w ≠ y 0 := by rintro rfl; exact hv1 (q2.symm.trans hf0)
              rw [MEr hwE ht0, q1, AXE hwE hw0, q2]
              exact ⟨rfl, rfl⟩
      · have htP : ¬ P t v := hoP t rfl
        by_cases ht0 : S.mate t v = r 0
        · -- the old partner is `X`
          rcases hcol0 t v ht0 with hne | ⟨rfl, rfl⟩
          · obtain ⟨q1, q2⟩ := hq t v htP hne
            rw [ht0] at q1 q2
            by_cases hvE : E v
            · by_cases hv0 : v = y 0
              · exfalso
                subst hv0
                have e1 := hmate (δ + 1) (by omega)
                rw [show δ + 1 + 1 = δ + 2 by ring, hyp, hrp] at e1
                have : t = r (δ + 1) := hminj (y 0) (ht0.trans e1.symm)
                exact hne (δ + 1) (by omega) ⟨this, hyp.symm⟩
              · rw [MEr hvE ht, ht0, AXE hvE hv0,
                  MOo (hE1 hvE) (hE2 hvE) (by rw [q1]; exact ht), q1, Ar _ ht, q2]
                exact ⟨rfl, rfl⟩
            · have hmn : S'.mate (some t) v = none := by
                by_cases hvD : D v
                · obtain ⟨j, h1, h2, rfl⟩ := hvD
                  refine MDn j t h1 h2 ht ?_ ht0
                  rintro rfl
                  rw [hrj j h1 h2] at ht0
                  exact hrX j (by omega) (by omega) ht0
                · exact MOn hvE hvD ht0
              have hw : E (S.a (r 0) v) ∨ D (S.a (r 0) v) := by
                by_cases hvD : D v
                · exact Or.inl (hD1 hvD)
                · exact hO hvE hvD
              rw [hmn, ANn hvE, MNE hw, q1, Ar _ ht, q2]
              exact ⟨rfl, rfl⟩
          · -- the last corner of the face
            have e1 := hstep (δ + 1) (by omega)
            rw [show δ + 1 + 1 = δ + 2 by ring, hyp] at e1
            rw [MEr hE0 ht, ht0, AX0, MDX (δ + 1) (by omega) le_rfl, Ar _ ht, e1]
            exact ⟨rfl, rfl⟩
        · by_cases hfc : ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ t = r (j - 1) ∧ v = y j
          · -- the other corners of the face
            obtain ⟨j, h1, h2, rfl, rfl⟩ := hfc
            rw [MDp j h1 h2, AXD j h1 h2]
            have e1 := hstep (j - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e1
            rw [Ar _ ht, e1]
            refine ⟨?_, rfl⟩
            rcases Nat.lt_or_ge j 3 with h3 | h3
            · have : j = 2 := by omega
              subst this
              have e2 : S.mate (r 0) (y 1) = r 1 := hmate 0 (by omega)
              show S'.mate (some (r 0)) (y 1) = some (r 1)
              rw [MOo hO1.1 hO1.2 (by rw [e2]; exact ht), e2]
            · exact MDX (j - 1) (by omega) (by omega)
          · -- an old quadrangle
            have hm : S'.mate (some t) v = some (S.mate t v) := by
              by_cases hvE : E v
              · exact MEr hvE ht
              · by_cases hvD : D v
                · obtain ⟨j, h1, h2, rfl⟩ := hvD
                  exact MDo j t h1 h2 ht (fun h => hfc ⟨j, h1, h2, h, rfl⟩) ht0
                · exact MOo hvE hvD ht0
            obtain ⟨q1, q2⟩ := hq t v htP (by
              rintro j hj ⟨rfl, rfl⟩
              rcases Nat.eq_zero_or_pos j with rfl | h0
              · exact ht rfl
              · rcases Nat.lt_or_ge (j + 1) (δ + 2) with h3 | h3
                · exact hfc ⟨j + 1, by omega, by omega, by rw [Nat.add_sub_cancel], rfl⟩
                · have : j = δ + 1 := by omega
                  subst this
                  rw [hmate _ hj] at ht0
                  exact ht0 hrp)
            rw [hm, Ar _ ht0]
            have hm2 : S'.mate (some (S.mate t v)) (S.a (S.mate t v) v) = some t := by
              have hav : ∀ {t' w}, S.mate t v = t' → S.a t' v = w → S.mate t' w = t →
                  S.a t w = v → S'.mate (some t') w = some t := by
                intro t' w hh1 hh2 hh3 hh4
                have ht'0 : t' ≠ r 0 := hh1 ▸ ht0
                by_cases hwE : E w
                · rw [MEr hwE ht'0, hh3]
                · by_cases hwD : D w
                  · obtain ⟨j, h1, h2, rfl⟩ := hwD
                    rw [MDo j t' h1 h2 ht'0 ?_ (by rw [hh3]; exact ht), hh3]
                    rintro rfl
                    rw [hrj j h1 h2] at hh3
                    subst hh3
                    rw [hstep j (by omega)] at hh4
                    have e1 := hstep (j - 1) (by omega)
                    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e1
                    have e2 : y (j - 1) = y (j + 1) := by
                      rw [hh4]; exact hainj _ (e1.trans hh2.symm)
                    rcases Nat.lt_or_ge (j + 1) (δ + 2) with h3 | h3
                    · have := hyi _ _ (by omega) h3 e2; omega
                    · have h4 : j + 1 = δ + 2 := by omega
                      rw [h4, hyp] at e2
                      have := hyi _ _ (by omega) (by omega) e2; omega
                  · rw [MOo hwE hwD (by rw [hh3]; exact ht), hh3]
              exact hav rfl rfl q1 q2
            rw [hm2, Ar _ ht, q2]
            exact ⟨rfl, rfl⟩
  · -- the old steps
    intro t u h
    by_cases ht : t = r 0
    · subst ht
      by_cases huE : E u
      · exact ⟨some (r 0), AXE huE (fun h' => h ⟨rfl, h'⟩)⟩
      · exact ⟨none, ANn huE⟩
    · exact ⟨some t, Ar u ht⟩

end rop

end WhiteGenus
