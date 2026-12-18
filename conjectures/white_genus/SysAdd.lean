import conjectures.white_genus.Diag

/-!
# One more row for a good row system (number of symbols `≡ 2 (mod 4)`)

`Sys.addRow`: from a good row system `S` on the rows `ρ` and the symbols `σ`, with
`card σ ≡ 2 (mod 4)`, a row `X` and a symbol `e₀`, a good row system `S'` on the rows
`Option ρ` (the new row is `none`) such that

* every old step survives: if `v` follows `u` in the old row `r`, then `v` follows `u` in some
  new row;
* there is a new step from `(S.a X)^[3] e₀` back to `e₀`.

(PROOF.md, section 4, "Expanding a letter", the case of even `k`; the rule below is a uniform
version of it. Tested by machine on the systems of section 2 for `m ≤ 29`.)

## The construction

Write `f = S.a X` (a bijection of `σ`, one single cycle of length `s = card σ`),
`x i = f^[i] e₀`, and call a symbol *even* or *odd* according to the parity of its index `i`
(well defined because `s` is even; `e₀` is even and `f` changes the parity).

Rows of `S'`:
* `S'.a (some r) = S.a r` for `r ≠ X`;
* `S'.a (some X) u = f u` for `u` even, `f⁻¹ (f⁻¹ (f⁻¹ u))` for `u` odd
  (indices: even `i ↦ i + 1`, odd `j ↦ j - 3`);
* `S'.a none u = f (f (f u))` for `u` even, `f u` for `u` odd
  (indices: even `i ↦ i + 3`, odd `j ↦ j + 1`).

Links of `S'`:
* at an even symbol `v`: `mate' (some r) v = some (S.mate r v)` for `r ≠ X`,
  `mate' (some X) v = none`, `mate' none v = some (S.mate X v)`
  (the old cycle with `X, none` in the place of `X`);
* at an odd symbol `v`: `mate' (some r) v = none` if `S.mate r v = X`, and
  `some (S.mate r v)` otherwise (for every `r`, also `r = X`), `mate' none v = some X`
  (the old cycle with `none, X` in the place of `X`).

## Why it is good

* `acyc`, row `some X`: two steps from an even symbol give `f⁻¹ (f⁻¹ u)`, so all even symbols
  are on one cycle, and every odd symbol is the image of an even one.
  Row `none`: two steps from an odd symbol give `f^[4] u`; the odd symbols are
  `f^[2t] u`, and `4 q ≡ 2 t (mod s)` can be solved for `q` because `s / 2` is odd
  (`q = t / 2` for even `t`, `q = (t + s / 2) / 2` for odd `t`, using `f^[s] = id`).
* `mcyc`: the new link at `v` is the old one with one row inserted next to `X`; from
  `some r` one reaches `some (S.mate r v)` in one or two steps.
* `quad`, for `(r', v)`, with `t = mate' r' v` and `w = S'.a t v`:
  - `r' = some X`, `v` even (index `i`): `t = none`, `w = x (i + 3)`, odd;
    `mate' none w = some X` and `S'.a (some X) w = x i`.
  - `r' = none`, `v` odd (index `j`): `t = some X`, `w = x (j - 3)`, even;
    `mate' (some X) w = none` and `S'.a none w = x j`.
  - `r' = none`, `v` even: `t = some t₀` with `t₀ = S.mate X v`; the old rule at `(X, v)`
    gives `w₀ = S.a t₀ v` with `S.mate t₀ w₀ = X` and `f w₀ = v`, so `w₀` is odd. If
    `t₀ ≠ X` then `w = w₀`, `mate' (some t₀) w = none`, `S'.a none w = f w = v`. If
    `t₀ = X` then `w = f v = w₀` again.
  - `r' = some X`, `v` odd: if `t₀ = S.mate X v ≠ X`: `t = some t₀`, `w = S.a t₀ v` is even
    (`f w = v`), `mate' (some t₀) w = some (S.mate t₀ w) = some X`, `S'.a (some X) w = f w`.
    If `t₀ = X`: `t = none`, `w = f v`, and the old rule gives `S.mate X (f v) = X`,
    `f (f v) = v`.
  - `r' = some r`, `r ≠ X`: `t₀ = S.mate r v`. If `t₀ ≠ X` everything is as in `S` (the old
    rule gives `S.mate t₀ w = r ≠ X`). If `t₀ = X`: for `v` even `t = some X` and
    `w = f v`; for `v` odd `t = none` and `w = f v`; the old rule gives
    `S.mate X (f v) = r` and `S.a r (f v) = v`.
  (All of this also holds in the degenerate case `s = 2`.)
-/

namespace WhiteGenus

open Function

private theorem sysadd_period {σ : Type} [Fintype σ] (f : σ → σ) (e₀ : σ)
    (h : ∀ u v : σ, ∃ i, f^[i] u = v) :
    minimalPeriod f e₀ = Fintype.card σ := by
  obtain ⟨j, hj⟩ := h (f e₀) e₀
  have hper : IsPeriodicPt f (j + 1) e₀ := by
    show f^[j+1] e₀ = e₀
    rw [iterate_succ_apply]; exact hj
  have hpos := hper.minimalPeriod_pos (Nat.succ_pos j)
  set p := minimalPeriod f e₀ with hp
  let φ : Fin p → σ := fun i => f^[i.val] e₀
  have hinj : Injective φ := by
    intro a b hab
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := e₀) a.isLt b.isLt hab)
  have hsurj : Surjective φ := by
    intro u
    obtain ⟨i, hi⟩ := h e₀ u
    refine ⟨⟨i % p, Nat.mod_lt _ hpos⟩, ?_⟩
    simp only [φ, hp]
    rw [iterate_mod_minimalPeriod_eq]; exact hi
  have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simpa using this

private theorem sysadd_iter_id {σ : Type} [Fintype σ] (f : σ → σ) (e₀ : σ)
    (h : ∀ u v : σ, ∃ i, f^[i] u = v) (u : σ) : f^[Fintype.card σ] u = u := by
  obtain ⟨i, rfl⟩ := h e₀ u
  rw [← iterate_add_apply, add_comm, iterate_add_apply, ← sysadd_period f e₀ h,
    iterate_minimalPeriod]

private theorem sysadd_parity {σ : Type} [Fintype σ] (f : σ → σ) (e₀ : σ)
    (h : ∀ u v : σ, ∃ i, f^[i] u = v) (hs : Fintype.card σ % 2 = 0) (u : σ) :
    ((∃ k, f^[2 * k] e₀ = f u) ↔ ¬ ∃ k, f^[2 * k] e₀ = u) := by
  have hp := sysadd_period f e₀ h
  have hpos : 0 < minimalPeriod f e₀ := by
    rw [hp]; exact Fintype.card_pos_iff.mpr ⟨e₀⟩
  constructor
  · rintro ⟨k', hk'⟩ ⟨k, rfl⟩
    rw [← iterate_succ_apply' f] at hk'
    rw [← iterate_mod_minimalPeriod_eq (n := 2 * k'),
      ← iterate_mod_minimalPeriod_eq (n := (2 * k).succ)] at hk'
    have := iterate_injOn_Iio_minimalPeriod (f := f) (x := e₀)
      (Set.mem_Iio.mpr (Nat.mod_lt _ hpos)) (Set.mem_Iio.mpr (Nat.mod_lt _ hpos)) hk'
    have hd : 2 ∣ minimalPeriod f e₀ := by rw [hp]; omega
    have h1 := Nat.mod_mod_of_dvd (2 * k') hd
    have h2 := Nat.mod_mod_of_dvd ((2 * k).succ) hd
    rw [this] at h1
    omega
  · intro hn
    obtain ⟨i, rfl⟩ := h e₀ u
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · exact absurd ⟨k, rfl⟩ hn
    · exact ⟨k + 1, by rw [← iterate_succ_apply' f, show (2 * k + 1).succ = 2 * (k + 1) by omega]⟩


/-- The new system. -/
private noncomputable def sysadd_S {ρ σ : Type} (S : Sys ρ σ) (X : ρ) (g : σ → σ)
    (E : σ → Prop) : Sys (Option ρ) σ := by
  classical
  exact
  { a := fun o u => match o with
      | some r => if r = X then (if E u then S.a X u else g (g (g u))) else S.a r u
      | none => if E u then S.a X (S.a X (S.a X u)) else S.a X u
    mate := fun o v => match o with
      | some r => if E v then (if r = X then none else some (S.mate r v))
          else (if S.mate r v = X then none else some (S.mate r v))
      | none => if E v then some (S.mate X v) else some X }

section core
variable {ρ σ : Type} {S : Sys ρ σ} {X : ρ} {g : σ → σ} {E : σ → Prop}

private theorem sa_r {r : ρ} (h : r ≠ X) (u : σ) : (sysadd_S S X g E).a (some r) u = S.a r u := by
  simp [sysadd_S, h]
private theorem sa_Xe {u : σ} (h : E u) : (sysadd_S S X g E).a (some X) u = S.a X u := by
  simp [sysadd_S, h]
private theorem sa_Xo {u : σ} (h : ¬ E u) : (sysadd_S S X g E).a (some X) u = g (g (g u)) := by
  simp [sysadd_S, h]
private theorem sa_Ne {u : σ} (h : E u) : (sysadd_S S X g E).a none u = S.a X (S.a X (S.a X u)) := by
  simp [sysadd_S, h]
private theorem sa_No {u : σ} (h : ¬ E u) : (sysadd_S S X g E).a none u = S.a X u := by
  simp [sysadd_S, h]
private theorem sm_re {r : ρ} (h : r ≠ X) {v : σ} (hv : E v) :
    (sysadd_S S X g E).mate (some r) v = some (S.mate r v) := by
  simp [sysadd_S, h, hv]
private theorem sm_Xe {v : σ} (hv : E v) : (sysadd_S S X g E).mate (some X) v = none := by
  simp [sysadd_S, hv]
private theorem sm_Ne {v : σ} (hv : E v) : (sysadd_S S X g E).mate none v = some (S.mate X v) := by
  simp [sysadd_S, hv]
private theorem sm_oX {r : ρ} {v : σ} (hv : ¬ E v) (h : S.mate r v = X) :
    (sysadd_S S X g E).mate (some r) v = none := by
  simp [sysadd_S, hv, h]
private theorem sm_o {r : ρ} {v : σ} (hv : ¬ E v) (h : S.mate r v ≠ X) :
    (sysadd_S S X g E).mate (some r) v = some (S.mate r v) := by
  simp [sysadd_S, hv, h]
private theorem sm_No {v : σ} (hv : ¬ E v) : (sysadd_S S X g E).mate none v = some X := by
  simp [sysadd_S, hv]


end core

private theorem sysadd_glue {σ : Type} (A : σ → σ) (P : σ → Prop)
    (hP : ∀ u v, P u → P v → ∃ i, A^[i] u = v) (h1 : ∀ u, P u ∨ P (A u))
    (h2 : ∀ v, P v ∨ ∃ w, P w ∧ A w = v) : ∀ u v : σ, ∃ i, A^[i] u = v := by
  intro u v
  obtain ⟨u', i0, hu', hi0⟩ : ∃ u' i0, P u' ∧ A^[i0] u = u' := by
    rcases h1 u with h | h
    · exact ⟨u, 0, h, rfl⟩
    · exact ⟨A u, 1, h, rfl⟩
  obtain ⟨v', i1, hv', hi1⟩ : ∃ v' i1, P v' ∧ A^[i1] v' = v := by
    rcases h2 v with h | ⟨w, hw, rfl⟩
    · exact ⟨v, 0, h, rfl⟩
    · exact ⟨w, 1, hw, rfl⟩
  obtain ⟨i, hi⟩ := hP u' v' hu' hv'
  exact ⟨i1 + i + i0, by rw [iterate_add_apply, iterate_add_apply, hi0, hi, hi1]⟩

private theorem sysadd_oglue {ρ : Type} (F : Option ρ → Option ρ) (G : ρ → ρ)
    (hG : ∀ r t, ∃ i, G^[i] r = t) (hstep : ∀ r, ∃ i, F^[i] (some r) = some (G r))
    (hin : ∃ r i, F^[i] (some r) = none) (hout : ∃ r, F none = some r) :
    ∀ x y : Option ρ, ∃ i, F^[i] x = y := by
  have hk : ∀ k r, ∃ i, F^[i] (some r) = some (G^[k] r) := by
    intro k
    induction k with
    | zero => intro r; exact ⟨0, rfl⟩
    | succ k ih =>
      intro r
      obtain ⟨i, hi⟩ := ih r
      obtain ⟨j, hj⟩ := hstep (G^[k] r)
      exact ⟨j + i, by rw [iterate_add_apply, hi, hj, iterate_succ_apply']⟩
  have hss : ∀ r t, ∃ i, F^[i] (some r) = some t := by
    intro r t
    obtain ⟨k, rfl⟩ := hG r t
    exact hk k r
  obtain ⟨r₁, i₁, h₁⟩ := hin
  obtain ⟨r₂, h₂⟩ := hout
  have hsn : ∀ r, ∃ i, F^[i] (some r) = none := by
    intro r
    obtain ⟨i, hi⟩ := hss r r₁
    exact ⟨i₁ + i, by rw [iterate_add_apply, hi, h₁]⟩
  have hns : ∀ t, ∃ i, F^[i] none = some t := by
    intro t
    obtain ⟨i, hi⟩ := hss r₂ t
    exact ⟨i + 1, by rw [iterate_add_apply]; simp [h₂, hi]⟩
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact ⟨0, rfl⟩
    | some t => exact hns t
  | some r =>
    cases y with
    | none => exact hsn r
    | some t => exact hss r t

private theorem sysadd_good {ρ σ : Type} [Finite σ] (S : Sys ρ σ) (hS : S.Good) (X : ρ)
    (g : σ → σ) (E : σ → Prop)
    (hfg : ∀ u, S.a X (g u) = u) (hgf : ∀ u, g (S.a X u) = u)
    (hEf : ∀ u, E (S.a X u) ↔ ¬ E u)
    (hev : ∀ u v, E u → E v → ∃ k, g^[2 * k] u = v)
    (hod : ∀ u v, ¬ E u → ¬ E v → ∃ q, (S.a X)^[4 * q] u = v) :
    (sysadd_S S X g E).Good := by
  classical
  have hEg : ∀ u, E (g u) ↔ ¬ E u := by
    intro u; have := hEf (g u); rw [hfg] at this; tauto
  -- evaluation helpers
  have fodd : ∀ {u}, E u → ¬ E (S.a X u) := fun h h' => (hEf _).mp h' h
  have feven : ∀ {u}, ¬ E u → E (S.a X u) := fun h => (hEf _).mpr h
  have godd : ∀ {u}, E u → ¬ E (g u) := fun h h' => (hEg _).mp h' h
  have geven : ∀ {u}, ¬ E u → E (g u) := fun h => (hEg _).mpr h
  refine ⟨?_, ?_, ?_⟩
  · intro o
    cases o with
    | none =>
      apply sysadd_glue _ (fun u => ¬ E u)
      · intro u v hu _
        have key : ∀ q u, ¬ E u →
            ((sysadd_S S X g E).a none)^[2 * q] u = (S.a X)^[4 * q] u := by
          intro q
          induction q with
          | zero => intro u _; rfl
          | succ q ih =>
            intro u hu
            have h2 : ((sysadd_S S X g E).a none)^[2] u = (S.a X)^[4] u := by
              simp only [iterate_succ_apply, iterate_zero_apply]
              rw [sa_No hu, sa_Ne (feven hu)]
            rw [show 2 * (q + 1) = 2 * q + 2 by ring, show 4 * (q + 1) = 4 * q + 4 by ring,
              iterate_add_apply, iterate_add_apply, h2, ih]
            have : E (S.a X u) := feven hu
            have : ¬ E (S.a X (S.a X u)) := fodd this
            have : E (S.a X (S.a X (S.a X u))) := feven this
            exact fodd this
        obtain ⟨q, hq⟩ := hod u v hu ‹_›
        exact ⟨2 * q, by rw [key q u hu, hq]⟩
      · intro u
        by_cases hu : E u
        · right; rw [sa_Ne hu]; exact fodd (feven (fodd hu))
        · left; exact hu
      · intro v
        by_cases hv : E v
        · right; exact ⟨g v, godd hv, by rw [sa_No (godd hv), hfg]⟩
        · left; exact hv
    | some r =>
      by_cases hr : r = X
      · subst hr
        apply sysadd_glue _ E
        · intro u v hu hv
          have key : ∀ k u, E u →
              ((sysadd_S S r g E).a (some r))^[2 * k] u = g^[2 * k] u := by
            intro k
            induction k with
            | zero => intro u _; rfl
            | succ k ih =>
              intro u hu
              have h2 : ((sysadd_S S r g E).a (some r))^[2] u = g^[2] u := by
                simp only [iterate_succ_apply, iterate_zero_apply]
                rw [sa_Xe hu, sa_Xo (fodd hu), hgf]
              rw [show 2 * (k + 1) = 2 * k + 2 by ring,
                iterate_add_apply, iterate_add_apply, h2, ih]
              simp only [iterate_succ_apply, iterate_zero_apply]
              exact geven (godd hu)
          obtain ⟨k, hk⟩ := hev u v hu hv
          exact ⟨2 * k, by rw [key k u hu, hk]⟩
        · intro u
          by_cases hu : E u
          · left; exact hu
          · right; rw [sa_Xo hu]; exact geven (godd (geven hu))
        · intro v
          by_cases hv : E v
          · left; exact hv
          · right; exact ⟨g v, geven hv, by rw [sa_Xe (geven hv), hfg]⟩
      · have : (sysadd_S S X g E).a (some r) = S.a r := funext (sa_r hr)
        rw [this]; exact hS.acyc r
  · intro v
    apply sysadd_oglue _ (fun x => S.mate x v) (hS.mcyc v)
    · intro r
      by_cases hv : E v
      · by_cases hr : r = X
        · subst hr
          exact ⟨2, by simp only [iterate_succ_apply, iterate_zero_apply]; rw [sm_Xe hv, sm_Ne hv]⟩
        · exact ⟨1, by simp only [iterate_succ_apply, iterate_zero_apply]; rw [sm_re hr hv]⟩
      · by_cases ht : S.mate r v = X
        · exact ⟨2, by simp only [iterate_succ_apply, iterate_zero_apply]; rw [sm_oX hv ht, sm_No hv, ht]⟩
        · exact ⟨1, by simp only [iterate_succ_apply, iterate_zero_apply]; rw [sm_o hv ht]⟩
    · by_cases hv : E v
      · exact ⟨X, 1, by simp only [iterate_succ_apply, iterate_zero_apply]; rw [sm_Xe hv]⟩
      · obtain ⟨r, hr⟩ := diag_msurj hS v X
        exact ⟨r, 1, by simp only [iterate_succ_apply, iterate_zero_apply]; rw [sm_oX hv hr]⟩
    · by_cases hv : E v
      · exact ⟨_, sm_Ne hv⟩
      · exact ⟨_, sm_No hv⟩
  · intro o v
    cases o with
    | none =>
      by_cases hv : E v
      · rw [sm_Ne hv]
        obtain ⟨q1, q2⟩ := hS.quad X v
        by_cases ht : S.mate X v = X
        · rw [ht] at q1 q2 ⊢
          rw [sa_Xe hv, sm_oX (fodd hv) q1, sa_No (fodd hv), q2]
          exact ⟨rfl, rfl⟩
        · rw [sa_r ht]
          have ho : ¬ E (S.a (S.mate X v) v) := by
            intro h; exact (hEf _).mp (by rw [q2]; exact hv) h
          rw [sm_oX ho q1, sa_No ho, q2]
          exact ⟨rfl, rfl⟩
      · rw [sm_No hv, sa_Xo hv]
        have hw : E (g (g (g v))) := geven (godd (geven hv))
        rw [sm_Xe hw, sa_Ne hw, hfg, hfg, hfg]
        exact ⟨rfl, rfl⟩
    | some r =>
      by_cases hr : r = X
      · subst hr
        by_cases hv : E v
        · rw [sm_Xe hv, sa_Ne hv]
          have hw : ¬ E (S.a r (S.a r (S.a r v))) := fodd (feven (fodd hv))
          rw [sm_No hw, sa_Xo hw, hgf, hgf, hgf]
          exact ⟨rfl, rfl⟩
        · obtain ⟨q1, q2⟩ := hS.quad r v
          by_cases ht : S.mate r v = r
          · rw [sm_oX hv ht, sa_No hv]
            rw [ht] at q1 q2
            rw [sm_Ne (feven hv), q1, sa_Xe (feven hv), q2]
            exact ⟨rfl, rfl⟩
          · rw [sm_o hv ht, sa_r ht]
            have he : E (S.a (S.mate r v) v) := by
              by_contra h; exact hv (q2 ▸ feven h)
            rw [sm_re ht he, q1, sa_Xe he, q2]
            exact ⟨rfl, rfl⟩
      · obtain ⟨q1, q2⟩ := hS.quad r v
        by_cases ht : S.mate r v = X
        · by_cases hv : E v
          · rw [sm_re hr hv, ht, sa_Xe hv]
            rw [ht] at q1 q2
            rw [sm_o (fodd hv) (by rw [q1]; exact hr), q1, sa_r hr, q2]
            exact ⟨rfl, rfl⟩
          · rw [sm_oX hv ht, sa_No hv]
            rw [ht] at q1 q2
            rw [sm_Ne (feven hv), q1, sa_r hr, q2]
            exact ⟨rfl, rfl⟩
        · have hm : (sysadd_S S X g E).mate (some r) v = some (S.mate r v) := by
            by_cases hv : E v
            · exact sm_re hr hv
            · exact sm_o hv ht
          rw [hm, sa_r ht]
          have hm2 : (sysadd_S S X g E).mate (some (S.mate r v)) (S.a (S.mate r v) v) = some r := by
            by_cases hw : E (S.a (S.mate r v) v)
            · rw [sm_re ht hw, q1]
            · rw [sm_o hw (by rw [q1]; exact hr), q1]
          rw [hm2, sa_r hr, q2]
          exact ⟨rfl, rfl⟩


private theorem sysadd_par {σ : Type} (f : σ → σ) (E : σ → Prop) (hEf : ∀ u, E (f u) ↔ ¬ E u)
    (k : ℕ) (u : σ) : (E (f^[2 * k] u) ↔ E u) ∧ (E (f^[2 * k + 1] u) ↔ ¬ E u) := by
  induction k with
  | zero => simp only [Nat.mul_zero, iterate_zero_apply, zero_add, iterate_one]; exact ⟨trivial, hEf u⟩
  | succ k ih =>
    have h1 : f^[2 * (k + 1)] u = f (f^[2 * k + 1] u) := by
      rw [← iterate_succ_apply' f, show (2 * k + 1).succ = 2 * (k + 1) by omega]
    have h2 : f^[2 * (k + 1) + 1] u = f (f (f^[2 * k + 1] u)) := by
      rw [← iterate_succ_apply' f, ← iterate_succ_apply' f,
        show (2 * k + 1).succ.succ = 2 * (k + 1) + 1 by omega]
    rw [h1, h2, hEf, hEf, hEf, ih.2]
    tauto

private theorem sysadd_back {σ : Type} (f g : σ → σ) (hgf : ∀ u, g (f u) = u) (j : ℕ) (v : σ) :
    g^[j] (f^[j] v) = v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply, iterate_succ_apply', hgf, ih]

/-- One more row for a good row system whose number of symbols is `2` modulo `4`: every old
step survives, and there is a new step from `(S.a X)^[3] e₀` to `e₀`. -/
theorem Sys.addRow {ρ σ : Type} [Fintype σ] (S : Sys ρ σ) (hS : S.Good)
    (hs : Fintype.card σ % 4 = 2) (X : ρ) (e₀ : σ) :
    ∃ S' : Sys (Option ρ) σ, S'.Good ∧
      (∀ (r : ρ) (u : σ), ∃ r' : Option ρ, S'.a r' u = S.a r u) ∧
      (∃ r' : Option ρ, S'.a r' ((S.a X)^[3] e₀) = e₀) := by
  classical
  have hb : Bijective (S.a X) := ⟨diag_ainj hS X, diag_surj _ (hS.acyc X)⟩
  let g : σ → σ := (Equiv.ofBijective _ hb).symm
  have hfg : ∀ u, S.a X (g u) = u := fun u => (Equiv.ofBijective _ hb).apply_symm_apply u
  have hgf : ∀ u, g (S.a X u) = u := fun u => (Equiv.ofBijective _ hb).symm_apply_apply u
  let E : σ → Prop := fun u => ∃ k, (S.a X)^[2 * k] e₀ = u
  have hEf : ∀ u, E (S.a X u) ↔ ¬ E u :=
    sysadd_parity (S.a X) e₀ (hS.acyc X) (by omega)
  have hE0 : E e₀ := ⟨0, rfl⟩
  have hev : ∀ u v, E u → E v → ∃ k, g^[2 * k] u = v := by
    intro u v hu hv
    obtain ⟨j, hj⟩ := hS.acyc X v u
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact ⟨k, by rw [← hj, sysadd_back _ _ hgf]⟩
    · exfalso
      have := (sysadd_par _ E hEf k v).2
      rw [hj] at this
      exact (this.mp hu) hv
  have hod : ∀ u v, ¬ E u → ¬ E v → ∃ q, (S.a X)^[4 * q] u = v := by
    intro u v hu hv
    obtain ⟨j, hj⟩ := hS.acyc X u v
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
    · obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' t
      · exact ⟨q, by rw [← hj, show 2 * (2 * q) = 4 * q by ring]⟩
      · refine ⟨q + (Fintype.card σ + 2) / 4, ?_⟩
        rw [show 4 * (q + (Fintype.card σ + 2) / 4) = 2 * (2 * q + 1) + Fintype.card σ by omega,
          iterate_add_apply, sysadd_iter_id _ e₀ (hS.acyc X), hj]
    · exfalso
      have := (sysadd_par _ E hEf t u).2
      rw [hj] at this
      exact hv (this.mpr hu)
  refine ⟨sysadd_S S X g E, sysadd_good S hS X g E hfg hgf hEf hev hod, ?_, ?_⟩
  · intro r u
    by_cases hr : r = X
    · subst hr
      by_cases hu : E u
      · exact ⟨some r, sa_Xe hu⟩
      · exact ⟨none, sa_No hu⟩
    · exact ⟨some r, sa_r hr u⟩
  · refine ⟨some X, ?_⟩
    have h3 : ¬ E ((S.a X)^[3] e₀) := by
      rw [show (S.a X)^[3] e₀ = (S.a X)^[2 * 1 + 1] e₀ from rfl]
      exact ((sysadd_par _ E hEf 1 e₀).2).not.mpr (not_not.mpr hE0)
    rw [sa_Xo h3]
    simp only [iterate_succ_apply', iterate_zero_apply, hgf]

end WhiteGenus
