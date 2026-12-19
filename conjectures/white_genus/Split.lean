import conjectures.white_genus.Diag

/-!
# Row systems with one split symbol, and their diagonals

PROOF.md, section 1 ("We also use a system with exactly one link in two cycles").

When `m + n ≡ 0 (mod 4)` and the number `l` of rows is odd, no good row system exists
(`(l - 2)(m + n - 2) / 4` is not an integer). The substitute is a *split* system: everything
as in `Sys.Good`, except that around one symbol `v₀` the rows form exactly two cycles, one
through the row `X` and one through the row `Y`.

**`diagonals1`.** Let `S` be split at `v₀`, let the symbols be split into `B` and `C` by `e`
with every pair `b ∈ B`, `c ∈ C` consecutive in some row `D b c`, as in `diagonals`. Let
`r₁` be a row of the cycle of `X` and `r₂` a row of the cycle of `Y` (around `v₀`), write
`tᵢ = S.mate rᵢ v₀` and `wᵢ = S.a tᵢ v₀` (the faces `wᵢ, rᵢ, v₀, tᵢ` of the two rows at
`v₀`), and suppose that `v₀`, `w₁`, `w₂` all lie in `B` (so no diagonal is drawn in these
two faces). Then there is a rotation system of `K_{l,m,n}` with
`2 F + 2 = l (m + n) + 2 m n`: one face fewer than in `diagonals`.

Construction: let `S⁺` be `S` with the two successors at `v₀` interchanged,
`S⁺.mate r₁ v₀ = t₂` and `S⁺.mate r₂ v₀ = t₁` (everything else as in `S`). Around `v₀` the
rows now form one cycle (the two cycles are joined). Take the rotations `diag_rot S⁺ e D` of
`Diag.lean` (same rule, with `S⁺` in the place of `S`; `diag_rot`, `diag_E`, `diag_nbr`,
`diag_N` there do not need a good system). Faces: the two quadrangles
`w₁, r₁, v₀, t₁` and `w₂, r₂, v₀, t₂` are replaced by one octagon with the eight darts

`r₁ → v₀ → t₂ → w₂ → r₂ → v₀ → t₁ → w₁ → r₁`;

every other face is as in `diagonals` (a triangle or a quadrangle), because `S⁺` satisfies
the quadrangle rule at every `(r, v)` except `(r₁, v₀)`, `(r₂, v₀)`, `(t₁, w₁)`, `(t₂, w₂)`,
and these four are exactly the corners of the two faces above. The octagon has four darts
that start at a row, so its weight is `4`, and `faces_tight1` (`Tight.lean`) gives the count.
(Tested by machine on 46 split systems.)
-/

namespace WhiteGenus

open Function

/-- A row system that is good except that the rows around the symbol `v₀` form two cycles,
one through `X` and one through `Y`. -/
structure Sys.Split {ρ σ : Type} (S : Sys ρ σ) (v₀ : σ) (X Y : ρ) : Prop where
  acyc : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (S.a r)^[i] u = v
  mcyc : ∀ (v : σ), v ≠ v₀ → ∀ (r t : ρ), ∃ i : ℕ, (fun x => S.mate x v)^[i] r = t
  mcyc₀ : ∀ r : ρ, (∃ i : ℕ, (fun x => S.mate x v₀)^[i] X = r) ∨
    (∃ i : ℕ, (fun x => S.mate x v₀)^[i] Y = r)
  sep : ∀ i : ℕ, (fun x => S.mate x v₀)^[i] X ≠ Y
  quad : ∀ (r : ρ) (v : σ),
    S.mate (S.mate r v) (S.a (S.mate r v) v) = r ∧ S.a r (S.a (S.mate r v) v) = v

section d1sec

variable {ρ σ : Type} [DecidableEq ρ] {m n : ℕ}

/-- The quadrangle rule of a system at `(r, v)`. -/
def d1_Q (T : Sys ρ σ) (r : ρ) (v : σ) : Prop :=
  T.mate (T.mate r v) (T.a (T.mate r v) v) = r ∧ T.a r (T.a (T.mate r v) v) = v

omit [DecidableEq ρ] in
theorem d1_ainj [Finite σ] {T : Sys ρ σ} (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (r : ρ) : Injective (T.a r) :=
  Finite.injective_iff_surjective.mpr (diag_surj _ (hac r))

omit [DecidableEq ρ] in
theorem d1_back [Finite σ] {T : Sys ρ σ} (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    {r : ρ} {u v : σ} (hq : d1_Q T r v) (h : T.a r u = v) :
    T.a (T.mate r v) v = u :=
  d1_ainj hac r (hq.2.trans h.symm)

omit [DecidableEq ρ] in
theorem d1_back2 [Finite σ] {T : Sys ρ σ}
    (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    {r : ρ} {u v : σ} (hq : d1_Q T r v) (h : T.a r u = v) :
    T.mate (T.mate r v) u = r := by
  have := hq.1
  rwa [d1_back hac hq h] at this

variable {T : Sys ρ σ} (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)

theorem d1_face_row (r : ρ) (v : σ) (hq : d1_Q T r v) :
    (diag_N T e D)^[3] (.inl r, .inr v) = (.inl r, .inr v) ∨
    (diag_N T e D)^[4] (.inl r, .inr v) = (.inl r, .inr v) := by
  obtain ⟨t, ht⟩ : ∃ t, T.mate r v = t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, T.a t v = u := ⟨_, rfl⟩
  have hau : T.a r u = v := by rw [← hu, ← ht]; exact hq.2
  have hmu : T.mate t u = r := by rw [← hu, ← ht]; exact hq.1
  have h3 : diag_rot T e D (.inl r) (.inr u) = .inr v := by rw [diag_rot_row, hau]
  have h2 : diag_rot T e D (.inl t) (.inr v) = .inr u := by rw [diag_rot_row, hu]
  rcases hv : e v with b | c
  · by_cases hd : ∃ c, e u = .inr c ∧ D b c = t
    · obtain ⟨c, hc, hDc⟩ := hd
      left
      have h1 := diag_rot_B_diag T e D hv ht hu hc hDc
      have h2 : diag_rot T e D (.inr u) (.inr v) = .inl r := by
        rw [diag_rot_CB T e D hc hv, hDc, hmu]
      show diag_N T e D (diag_N T e D (diag_N T e D _)) = _
      simp only [diag_N, h1, h2, h3]
    · right
      push Not at hd
      have h1 := diag_rot_B_nd T e D hv ht hu hd
      have h2' : diag_rot T e D (.inr u) (.inl t) = .inl r := by
        rcases hu' : e u with b' | c'
        · exact diag_rot_B_nd T e D hu' hmu hau (fun c hc => by rw [hv] at hc; cases hc)
        · exact diag_rot_C_nd T e D hu' hmu hau (fun b' hb' => by
            rw [hv] at hb'; cases hb'; exact hd c' hu')
      show diag_N T e D (diag_N T e D (diag_N T e D (diag_N T e D _))) = _
      simp only [diag_N, h1, h2, h2', h3]
  · by_cases hd : ∃ b, e u = .inl b ∧ D b c = r
    · obtain ⟨b, hb, hDb⟩ := hd
      left
      have h1 := diag_rot_C_diag T e D hv ht hu hb hDb
      have h2 : diag_rot T e D (.inr u) (.inr v) = .inl r := by
        rw [diag_rot_BC T e D hb hv, hDb]
      show diag_N T e D (diag_N T e D (diag_N T e D _)) = _
      simp only [diag_N, h1, h2, h3]
    · right
      push Not at hd
      have h1 := diag_rot_C_nd T e D hv ht hu hd
      have h2' : diag_rot T e D (.inr u) (.inl t) = .inl r := by
        rcases hu' : e u with b' | c'
        · exact diag_rot_B_nd T e D hu' hmu hau (fun c'' hc => by
            rw [hv] at hc; cases hc; exact hd b' hu')
        · exact diag_rot_C_nd T e D hu' hmu hau (fun b hb => by rw [hv] at hb; cases hb)
      show diag_N T e D (diag_N T e D (diag_N T e D (diag_N T e D _))) = _
      simp only [diag_N, h1, h2, h2', h3]

variable {e D}

theorem d1_face_BC1 [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s1 s2 : σ} {b : Fin m} {c : Fin n} (hs1 : e s1 = .inl b) (hs2 : e s2 = .inr c) :
    (diag_N T e D)^[3] (.inr s1, .inr s2) = (.inr s1, .inr s2) := by
  have har : T.a (D b c) s1 = s2 := by
    rw [← e.symm_apply_apply s1, ← e.symm_apply_apply s2, hs1, hs2, hD]
  have hq := hqC (D b c) s2 c hs2
  have h1 := diag_rot_CB T e D hs2 hs1
  have h2 : diag_rot T e D (.inl (T.mate (D b c) s2)) (.inr s2) = .inr s1 := by
    rw [diag_rot_row, d1_back hac hq har]
  have h3 := diag_rot_B_diag T e D hs1 (d1_back2 hac hq har) har hs2 rfl
  show diag_N T e D (diag_N T e D (diag_N T e D _)) = _
  simp only [diag_N, h1, h2, h3]

theorem d1_face_BC2 [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s1 s2 : σ} {b : Fin m} {c : Fin n} (hs1 : e s1 = .inr c) (hs2 : e s2 = .inl b) :
    (diag_N T e D)^[3] (.inr s1, .inr s2) = (.inr s1, .inr s2) := by
  have har : T.a (D b c) s2 = s1 := by
    rw [← e.symm_apply_apply s1, ← e.symm_apply_apply s2, hs1, hs2, hD]
  have h1 := diag_rot_BC T e D hs2 hs1
  have h2 : diag_rot T e D (.inl (D b c)) (.inr s2) = .inr s1 := by
    rw [diag_rot_row, har]
  have h3 := diag_rot_C_diag T e D hs1 rfl (d1_back hac (hqC _ _ c hs1) har) hs2 rfl
  show diag_N T e D (diag_N T e D (diag_N T e D _)) = _
  simp only [diag_N, h1, h2, h3]

variable (e D)

theorem d1_cycB
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s : σ} {b : Fin m} (hs : e s = .inl b) (y z : ρ ⊕ σ)
    (hy : ∀ u, y = .inr u → ∃ c, e u = .inr c) (hz : ∀ u, z = .inr u → ∃ c, e u = .inr c) :
    ∃ i, (diag_rot T e D (.inr s))^[i] y = z := by
  set g := diag_rot T e D (.inr s) with hg
  have step : ∀ t, ∃ j, g^[j] (.inl t) = .inl (T.mate t s) := by
    intro t
    by_cases hd : ∃ c, e (T.a (T.mate t s) s) = .inr c ∧ D b c = T.mate t s
    · obtain ⟨c, hc, hDc⟩ := hd
      exact ⟨2, by
        show g (g _) = _
        rw [hg, diag_rot_B_diag T e D hs rfl rfl hc hDc, diag_rot_BC T e D hs hc, hDc]⟩
    · push Not at hd
      exact ⟨1, diag_rot_B_nd T e D hs rfl rfl hd⟩
  have multi : ∀ i t, ∃ j, g^[j] (.inl t) = .inl ((fun x => T.mate x s)^[i] t) := by
    intro i
    induction i with
    | zero => intro t; exact ⟨0, rfl⟩
    | succ i ih =>
      intro t
      obtain ⟨j1, h1⟩ := step t
      obtain ⟨j2, h2⟩ := ih (T.mate t s)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ t j, g^[j] y = .inl t := by
    rcases y with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨c, hc⟩ := hy u rfl
      exact ⟨D b c, 1, diag_rot_BC T e D hs hc⟩
  have hto : ∃ t j, g^[j] (.inl t) = z := by
    rcases z with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨c, hc⟩ := hz u rfl
      obtain ⟨t, htm⟩ := diag_surj _ (hmc s) (D b c)
      have har : T.a (D b c) s = u := by
        rw [← e.symm_apply_apply s, ← e.symm_apply_apply u, hs, hc, hD]
      exact ⟨t, 1, diag_rot_B_diag T e D hs htm har hc rfl⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hmc s t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem d1_cycC [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s : σ} {c : Fin n} (hs : e s = .inr c) (y z : ρ ⊕ σ)
    (hy : ∀ u, y = .inr u → ∃ b, e u = .inl b) (hz : ∀ u, z = .inr u → ∃ b, e u = .inl b) :
    ∃ i, (diag_rot T e D (.inr s))^[i] y = z := by
  set g := diag_rot T e D (.inr s) with hg
  have step : ∀ t, ∃ j, g^[j] (.inl t) = .inl (T.mate t s) := by
    intro t
    by_cases hd : ∃ b, e (T.a (T.mate t s) s) = .inl b ∧ D b c = t
    · obtain ⟨b, hb, hDb⟩ := hd
      exact ⟨2, by
        show g (g _) = _
        rw [hg, diag_rot_C_diag T e D hs rfl rfl hb hDb, diag_rot_CB T e D hs hb, hDb]⟩
    · push Not at hd
      exact ⟨1, diag_rot_C_nd T e D hs rfl rfl hd⟩
  have multi : ∀ i t, ∃ j, g^[j] (.inl t) = .inl ((fun x => T.mate x s)^[i] t) := by
    intro i
    induction i with
    | zero => intro t; exact ⟨0, rfl⟩
    | succ i ih =>
      intro t
      obtain ⟨j1, h1⟩ := step t
      obtain ⟨j2, h2⟩ := ih (T.mate t s)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ t j, g^[j] y = .inl t := by
    rcases y with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨b, hb⟩ := hy u rfl
      exact ⟨_, 1, diag_rot_CB T e D hs hb⟩
  have hto : ∃ t j, g^[j] (.inl t) = z := by
    rcases z with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨b, hb⟩ := hz u rfl
      have har : T.a (D b c) u = s := by
        rw [← e.symm_apply_apply s, ← e.symm_apply_apply u, hs, hb, hD]
      exact ⟨D b c, 1, diag_rot_C_diag T e D hs rfl (d1_back hac (hqC _ _ c hs) har) hb rfl⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hmc s t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem d1_cycR (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v) (r : ρ) (u w : σ) :
    ∃ i, (diag_rot T e D (.inl r))^[i] (.inr u) = .inr w := by
  obtain ⟨i, hi⟩ := hac r u w
  refine ⟨i, ?_⟩
  have hsc : Semiconj (Sum.inr : σ → ρ ⊕ σ) (T.a r) (diag_rot T e D (.inl r)) := fun _ => rfl
  rw [← hi]
  exact (hsc.iterate_right i u).symm

variable {l : ℕ} (f : ρ ≃ Fin l)

theorem d1_cyc [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) (x y z : ρ ⊕ σ)
    (hy : part (diag_E e f y) ≠ part (diag_E e f x))
    (hz : part (diag_E e f z) ≠ part (diag_E e f x)) :
    ∃ i, (diag_rot T e D x)^[i] y = z := by
  rcases x with r | s
  · rcases y with t | u
    · exact absurd rfl hy
    rcases z with t | w
    · exact absurd rfl hz
    exact d1_cycR e D hac r u w
  · rcases hs : e s with b | c
    · rw [diag_P_B e f hs] at hy hz
      refine d1_cycB e D hmc hD hs y z ?_ ?_
      · rintro u rfl
        rcases hu : e u with b' | c
        · rw [diag_P_B e f hu] at hy; exact absurd rfl hy
        · exact ⟨c, rfl⟩
      · rintro u rfl
        rcases hu : e u with b' | c
        · rw [diag_P_B e f hu] at hz; exact absurd rfl hz
        · exact ⟨c, rfl⟩
    · rw [diag_P_C e f hs] at hy hz
      refine d1_cycC e D hac hmc hqC hD hs y z ?_ ?_
      · rintro u rfl
        rcases hu : e u with b | c'
        · exact ⟨b, rfl⟩
        · rw [diag_P_C e f hu] at hy; exact absurd rfl hy
      · rintro u rfl
        rcases hu : e u with b | c'
        · exact ⟨b, rfl⟩
        · rw [diag_P_C e f hu] at hz; exact absurd rfl hz

def d1_R [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) : Rot l m n where
  rot v u := diag_E e f (diag_rot T e D ((diag_E e f).symm v) ((diag_E e f).symm u))
  nbr v u h := by
    have := diag_nbr (S := T) e D f ((diag_E e f).symm v) ((diag_E e f).symm u)
    simp only [Equiv.apply_symm_apply] at this
    exact this h
  cyc v u w hu hw := by
    obtain ⟨i, hi⟩ := d1_cyc e D f hac hmc hqC hD ((diag_E e f).symm v) ((diag_E e f).symm u)
      ((diag_E e f).symm w) (by simpa using hu) (by simpa using hw)
    refine ⟨i, ?_⟩
    have hsc : Semiconj (diag_E e f) (diag_rot T e D ((diag_E e f).symm v))
        (fun u => diag_E e f (diag_rot T e D ((diag_E e f).symm v) ((diag_E e f).symm u))) :=
      fun y => by simp
    have := hsc.iterate_right i ((diag_E e f).symm u)
    simp only [hi, Equiv.apply_symm_apply] at this
    exact this.symm

theorem d1_next_iter [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) (k : ℕ)
    (d : Dart l m n) :
    ((d1_R e D f hac hmc hqC hD).next^[k] d).1 = Prod.map (diag_E e f) (diag_E e f)
      ((diag_N T e D)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    show (((d1_R e D f hac hmc hqC hD).next^[k] d).1.2,
      (d1_R e D f hac hmc hqC hD).rot ((d1_R e D f hac hmc hqC hD).next^[k] d).1.2
        ((d1_R e D f hac hmc hqC hD).next^[k] d).1.1) = _
    rw [ih]
    generalize (diag_N T e D)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2) = q
    obtain ⟨q1, q2⟩ := q
    simp [diag_N, d1_R]

theorem d1_period [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t)
    (hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) (k : ℕ)
    (d : Dart l m n)
    (h : (diag_N T e D)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2) =
      ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2)) :
    (d1_R e D f hac hmc hqC hD).next^[k] d = d := by
  apply Subtype.ext
  rw [d1_next_iter, h]
  simp


end d1sec

theorem d1_symm {α : Type} [Fintype α] [DecidableEq α] {g : α → α} (hg : Injective g)
    {x y : α} (h : ∃ i, g^[i] x = y) : ∃ j, g^[j] y = x := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨k, hk, hkx⟩ := exists_period hg x
  refine ⟨k * i - i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hk), iterate_mul,
    iterate_fixed hkx]

theorem d1_trans {α : Type} {g : α → α} {x y z : α} (h1 : ∃ i, g^[i] x = y)
    (h2 : ∃ i, g^[i] y = z) : ∃ i, g^[i] x = z := by
  obtain ⟨i, rfl⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  exact ⟨j + i, by rw [iterate_add_apply]⟩

theorem d1_reach {α : Type} (f g : α → α) (a b : α) (hfg : ∀ x, x ≠ a → x ≠ b → g x = f x) :
    ∀ (k : ℕ) (r : α), (∀ j, f^[j] r ≠ a) → f^[k] r = b → ∃ i, g^[i] r = b := by
  intro k
  induction k with
  | zero => intro r _ h; exact ⟨0, h⟩
  | succ k ih =>
    intro r ha hb
    by_cases hrb : r = b
    · exact ⟨0, hrb⟩
    · have hra : r ≠ a := ha 0
      obtain ⟨i, hi⟩ := ih (f r) (fun j => by rw [← iterate_succ_apply]; exact ha (j + 1))
        (by rw [← iterate_succ_apply]; exact hb)
      exact ⟨i + 1, by rw [iterate_succ_apply, hfg r hra hrb]; exact hi⟩

/-- `S` with the successors of `r₁` and `r₂` around `v₀` interchanged. -/
def d1_plus {ρ σ : Type} [DecidableEq ρ] [DecidableEq σ] (S : Sys ρ σ) (v₀ : σ) (r₁ r₂ : ρ) :
    Sys ρ σ where
  a := S.a
  mate r v := S.mate (if v = v₀ then Equiv.swap r₁ r₂ r else r) v


/-- Diagonals for a split system: one face fewer than for a good system. -/
theorem diagonals1 {ρ σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {l m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hl1 : 1 ≤ l) (hl : Fintype.card ρ = l)
    (S : Sys ρ σ) (v₀ : σ) (X Y : ρ) (hS : S.Split v₀ X Y)
    (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    (r₁ r₂ : ρ)
    (h₁ : ∃ i : ℕ, (fun x => S.mate x v₀)^[i] X = r₁)
    (h₂ : ∃ i : ℕ, (fun x => S.mate x v₀)^[i] Y = r₂)
    (hv : ∃ b, e v₀ = Sum.inl b)
    (hw₁ : ∃ b, e (S.a (S.mate r₁ v₀) v₀) = Sum.inl b)
    (hw₂ : ∃ b, e (S.a (S.mate r₂ v₀) v₀) = Sum.inl b) :
    ∃ R : Rot l m n, 2 * R.faces + 2 = l * (m + n) + 2 * (m * n) := by
  -- basic facts about `S`
  have hsig : ∀ v : σ, ∃ u, u ≠ v := by
    intro v
    by_cases h : e.symm (Sum.inl ⟨0, hm⟩) = v
    · refine ⟨e.symm (Sum.inr ⟨0, hn⟩), fun h' => ?_⟩
      rw [← h] at h'
      have := congrArg e h'
      simp at this
    · exact ⟨_, h⟩
  have hane : ∀ t v, S.a t v ≠ v := by
    intro t v h
    obtain ⟨u, hu⟩ := hsig v
    obtain ⟨i, hi⟩ := hS.acyc t v u
    rw [iterate_fixed h] at hi
    exact hu hi.symm
  have hainj : ∀ r, Injective (S.a r) := d1_ainj hS.acyc
  have hminj : ∀ v, Injective (fun x => S.mate x v) := by
    intro v r r' h
    have h' : S.mate r v = S.mate r' v := h
    have q := (hS.quad r v).1
    have q' := (hS.quad r' v).1
    rw [h'] at q
    exact q.symm.trans q'
  set f0 := fun x => S.mate x v₀ with hf0
  -- the two cycles around `v₀`
  have notAB : ∀ r, (∃ i, f0^[i] X = r) → (∃ i, f0^[i] Y = r) → False := by
    intro r hX hY
    obtain ⟨i, hi⟩ := d1_trans hX (d1_symm (hminj v₀) hY)
    exact hS.sep i hi
  obtain ⟨t₁, ht₁⟩ : ∃ t, S.mate r₁ v₀ = t := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t, S.mate r₂ v₀ = t := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁d⟩ : ∃ w, S.a t₁ v₀ = w := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂d⟩ : ∃ w, S.a t₂ v₀ = w := ⟨_, rfl⟩
  rw [ht₁, hw₁d] at hw₁
  rw [ht₂, hw₂d] at hw₂
  obtain ⟨b₀, hb₀⟩ := hv
  obtain ⟨b₁, hb₁⟩ := hw₁
  obtain ⟨b₂, hb₂⟩ := hw₂
  have hq1 := hS.quad r₁ v₀
  have hq2 := hS.quad r₂ v₀
  rw [ht₁, hw₁d] at hq1
  rw [ht₂, hw₂d] at hq2
  -- hq1 : S.mate t₁ w₁ = r₁ ∧ S.a r₁ w₁ = v₀
  have hw₁v : w₁ ≠ v₀ := hw₁d ▸ hane t₁ v₀
  have hw₂v : w₂ ≠ v₀ := hw₂d ▸ hane t₂ v₀
  have hr12 : r₁ ≠ r₂ := by
    intro h; subst h; exact notAB _ h₁ h₂
  have hXt₁ : ∃ i, f0^[i] X = t₁ := d1_trans h₁ ⟨1, ht₁⟩
  have hYt₂ : ∃ i, f0^[i] Y = t₂ := d1_trans h₂ ⟨1, ht₂⟩
  -- the new system
  set T := d1_plus S v₀ r₁ r₂ with hT
  have hTa : T.a = S.a := rfl
  have hTne : ∀ r v, v ≠ v₀ → T.mate r v = S.mate r v := by
    intro r v h; simp [hT, d1_plus, h]
  have hT0 : ∀ r, r ≠ r₁ → r ≠ r₂ → T.mate r v₀ = S.mate r v₀ := by
    intro r h1 h2; simp [hT, d1_plus, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hT1 : T.mate r₁ v₀ = t₂ := by simp [hT, d1_plus, ht₂]
  have hT2 : T.mate r₂ v₀ = t₁ := by simp [hT, d1_plus, ht₁]
  set g := fun x => T.mate x v₀ with hg
  have hginj : Injective g := by
    have : g = f0 ∘ Equiv.swap r₁ r₂ := by funext x; simp [hg, hT, d1_plus, hf0]
    rw [this]; exact (hminj v₀).comp (Equiv.injective _)
  have hfg : ∀ x, x ≠ r₁ → x ≠ r₂ → g x = f0 x := fun x h1 h2 => hT0 x h1 h2
  have cA : ∀ r, (∃ i, f0^[i] X = r) → ∃ i, g^[i] r = r₁ := by
    intro r hr
    obtain ⟨k, hk⟩ := d1_trans (d1_symm (hminj v₀) hr) h₁
    refine d1_reach f0 g r₂ r₁ (fun x a b => hfg x b a) k r ?_ hk
    intro j hj
    exact notAB r₂ (d1_trans hr ⟨j, hj⟩) h₂
  have cB : ∀ r, (∃ i, f0^[i] Y = r) → ∃ i, g^[i] r = r₂ := by
    intro r hr
    obtain ⟨k, hk⟩ := d1_trans (d1_symm (hminj v₀) hr) h₂
    refine d1_reach f0 g r₁ r₂ hfg k r ?_ hk
    intro j hj
    exact notAB r₁ h₁ (d1_trans hr ⟨j, hj⟩)
  have c21 : ∃ i, g^[i] r₂ = r₁ := d1_trans ⟨1, hT2⟩ (cA t₁ hXt₁)
  have call : ∀ r, ∃ i, g^[i] r = r₁ := by
    intro r
    rcases hS.mcyc₀ r with h | h
    · exact cA r h
    · exact d1_trans (cB r h) c21
  have hmcT : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => T.mate x v)^[i] r = t := by
    intro v r t
    by_cases hv : v = v₀
    · subst hv
      exact d1_trans (call r) (d1_symm hginj (call t))
    · have : (fun x => T.mate x v) = fun x => S.mate x v := funext fun x => hTne x v hv
      rw [this]; exact hS.mcyc v hv r t
  have hacT : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v := hS.acyc
  -- the quadrangle rule of `T`
  have hQ : ∀ r v, ¬(v = v₀ ∧ (r = r₁ ∨ r = r₂)) → ¬(r = t₁ ∧ v = w₁) → ¬(r = t₂ ∧ v = w₂) →
      d1_Q T r v := by
    intro r v hx1 hx2 hx3
    by_cases hv : v = v₀
    · subst hv
      have h1 : r ≠ r₁ := fun h => hx1 ⟨rfl, Or.inl h⟩
      have h2 : r ≠ r₂ := fun h => hx1 ⟨rfl, Or.inr h⟩
      unfold d1_Q
      rw [hT0 r h1 h2, hTa, hTne _ _ (hane _ _)]
      exact hS.quad r v
    · unfold d1_Q
      rw [hTne r v hv, hTa]
      refine ⟨?_, (hS.quad r v).2⟩
      by_cases hw : S.a (S.mate r v) v = v₀
      · rw [hw]
        have hq := hS.quad r v
        rw [hw] at hq
        by_cases ht1 : S.mate r v = r₁
        · exfalso
          have hw' := hw
          rw [ht1] at hw'
          have hvw : v = w₁ := hainj r₁ (hw'.trans hq1.2.symm)
          refine hx2 ⟨hminj w₁ ?_, hvw⟩
          show S.mate r w₁ = S.mate t₁ w₁
          rw [← hvw, ht1, hvw, hq1.1]
        by_cases ht2 : S.mate r v = r₂
        · exfalso
          have hw' := hw
          rw [ht2] at hw'
          have hvw : v = w₂ := hainj r₂ (hw'.trans hq2.2.symm)
          refine hx3 ⟨hminj w₂ ?_, hvw⟩
          show S.mate r w₂ = S.mate t₂ w₂
          rw [← hvw, ht2, hvw, hq2.1]
        rw [hT0 _ ht1 ht2]
        exact hq.1
      · rw [hTne _ _ hw]
        exact (hS.quad r v).1
  have hqC : ∀ (r : ρ) (v : σ) (c : Fin n), e v = .inr c → d1_Q T r v := by
    intro r v c hc
    refine hQ r v ?_ ?_ ?_
    · rintro ⟨rfl, -⟩; rw [hb₀] at hc; cases hc
    · rintro ⟨-, rfl⟩; rw [hb₁] at hc; cases hc
    · rintro ⟨-, rfl⟩; rw [hb₂] at hc; cases hc
  -- the rotation system
  set f := Fintype.equivFinOfCardEq hl
  set E := diag_E e f with hE
  have hDT : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c) := hD
  set R := d1_R e D f hacT hmcT hqC hDT with hR
  set N := diag_N T e D with hN
  have hnB : ∀ (w : σ) (b : Fin m), e w = .inl b → ∀ c, e w = .inr c → False := by
    intro w b hb c hc; rw [hb] at hc; cases hc
  have s1 : N (.inl r₁, .inr v₀) = (.inr v₀, .inl t₂) := by
    show (_, _) = _
    rw [diag_rot_B_nd T e D hb₀ hT1 (show T.a t₂ v₀ = w₂ from hw₂d)
      (fun c hc => (hnB _ _ hb₂ c hc).elim)]
  have s2 : N (.inr v₀, .inl t₂) = (.inl t₂, .inr w₂) := by
    show (_, _) = _
    rw [diag_rot_row, show T.a t₂ v₀ = w₂ from hw₂d]
  have s3 : N (.inl t₂, .inr w₂) = (.inr w₂, .inl r₂) := by
    show (_, _) = _
    rw [diag_rot_B_nd T e D hb₂ ((hTne t₂ w₂ hw₂v).trans hq2.1) (show T.a r₂ w₂ = v₀ from hq2.2)
      (fun c hc => (hnB _ _ hb₀ c hc).elim)]
  have s4 : N (.inr w₂, .inl r₂) = (.inl r₂, .inr v₀) := by
    show (_, _) = _
    rw [diag_rot_row, show T.a r₂ w₂ = v₀ from hq2.2]
  have s5 : N (.inl r₂, .inr v₀) = (.inr v₀, .inl t₁) := by
    show (_, _) = _
    rw [diag_rot_B_nd T e D hb₀ hT2 (show T.a t₁ v₀ = w₁ from hw₁d)
      (fun c hc => (hnB _ _ hb₁ c hc).elim)]
  have s6 : N (.inr v₀, .inl t₁) = (.inl t₁, .inr w₁) := by
    show (_, _) = _
    rw [diag_rot_row, show T.a t₁ v₀ = w₁ from hw₁d]
  have s7 : N (.inl t₁, .inr w₁) = (.inr w₁, .inl r₁) := by
    show (_, _) = _
    rw [diag_rot_B_nd T e D hb₁ ((hTne t₁ w₁ hw₁v).trans hq1.1) (show T.a r₁ w₁ = v₀ from hq1.2)
      (fun c hc => (hnB _ _ hb₀ c hc).elim)]
  have s8 : N (.inr w₁, .inl r₁) = (.inl r₁, .inr v₀) := by
    show (_, _) = _
    rw [diag_rot_row, show T.a r₁ w₁ = v₀ from hq1.2]
  -- the octagon
  have i1 : N^[1] (.inl r₁, .inr v₀) = (.inr v₀, .inl t₂) := s1
  have i2 : N^[2] (.inl r₁, .inr v₀) = (.inl t₂, .inr w₂) := by rw [iterate_succ_apply', i1, s2]
  have i3 : N^[3] (.inl r₁, .inr v₀) = (.inr w₂, .inl r₂) := by rw [iterate_succ_apply', i2, s3]
  have i4 : N^[4] (.inl r₁, .inr v₀) = (.inl r₂, .inr v₀) := by rw [iterate_succ_apply', i3, s4]
  have i5 : N^[5] (.inl r₁, .inr v₀) = (.inr v₀, .inl t₁) := by rw [iterate_succ_apply', i4, s5]
  have i6 : N^[6] (.inl r₁, .inr v₀) = (.inl t₁, .inr w₁) := by rw [iterate_succ_apply', i5, s6]
  have i7 : N^[7] (.inl r₁, .inr v₀) = (.inr w₁, .inl r₁) := by rw [iterate_succ_apply', i6, s7]
  have i8 : N^[8] (.inl r₁, .inr v₀) = (.inl r₁, .inr v₀) := by
    rw [iterate_succ_apply', i7, s8]
  have hd0p : part (E (.inl r₁)) ≠ part (E (.inr v₀)) := by
    rw [diag_P_inl, diag_P_B e f hb₀]; decide
  set d₀ : Dart l m n := ⟨(E (.inl r₁), E (.inr v₀)), hd0p⟩ with hd₀
  have hsymm0 : (E.symm d₀.1.1, E.symm d₀.1.2) = (.inl r₁, .inr v₀) := by simp [hd₀]
  have hit : ∀ k, (R.next^[k] d₀).1 = Prod.map E E (N^[k] (.inl r₁, .inr v₀)) := by
    intro k
    rw [hR, d1_next_iter, ← hE, hsymm0]
  have hmem : ∀ (d : Dart l m n) (k : ℕ),
      (E.symm d.1.1, E.symm d.1.2) = N^[k] (.inl r₁, .inr v₀) → d ∈ orb R.next d₀ := by
    intro d k h
    have : R.next^[k] d₀ = d := by
      apply Subtype.ext; rw [hit, ← h]; simp
    rw [← this]; exact iterate_mem_orb _ _ _
  have h8 : R.next^[8] d₀ = d₀ := by
    rw [hR]; apply d1_period; rw [← hE, hsymm0]; exact i8
  have hEinj : Injective (Prod.map E E) := fun p q h =>
    Prod.ext (E.injective (congrArg Prod.fst h)) (E.injective (congrArg Prod.snd h))
  have hmin : ∀ j, 0 < j → j < 8 → R.next^[j] d₀ ≠ d₀ := by
    intro j hj0 hj8 h
    have h' := congrArg Subtype.val h
    rw [hit] at h'
    have h'' : N^[j] (.inl r₁, .inr v₀) = (.inl r₁, .inr v₀) := hEinj h'
    interval_cases j
    · rw [i1] at h''; simp at h''
    · rw [i2] at h''; simp at h''; exact hw₂v h''.2
    · rw [i3] at h''; simp at h''
    · rw [i4] at h''; simp at h''; exact hr12 h''.symm
    · rw [i5] at h''; simp at h''
    · rw [i6] at h''; simp at h''; exact hw₁v h''.2
    · rw [i7] at h''; simp at h''
  have hwt : ∀ k, wt (R.next^[k] d₀) =
      (if part (E (N^[k] (.inl r₁, .inr v₀)).1) = 0 then 1 else 0) +
      (if part (E (N^[k] (.inl r₁, .inr v₀)).1) ≠ 0 ∧
        part (E (N^[k] (.inl r₁, .inr v₀)).2) ≠ 0 then 1 else 0) := by
    intro k; unfold wt; rw [hit]; rfl
  have h0 : ∑ x ∈ orb R.next d₀, wt x = 4 := by
    rw [sum_orb_eq (by norm_num) h8 hmin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hwt 0, hwt 1, hwt 2, hwt 3, hwt 4, hwt 5, hwt 6, hwt 7, i1, i2, i3, i4, i5, i6, i7]
    simp [hE, diag_P_inl, diag_P_B e f hb₀, diag_P_B e f hb₁, diag_P_B e f hb₂]
  refine ⟨R, faces_tight1 hn hm hl1 R d₀ h0 ?_ ?_⟩
  · intro d hd hd0
    rcases hx : E.symm d.1.1 with r | s
    · rcases hy : E.symm d.1.2 with t | v
      · exfalso; apply d.2
        rw [← E.apply_symm_apply d.1.1, ← E.apply_symm_apply d.1.2, hx, hy]; rfl
      · have hq : d1_Q T r v := by
          refine hQ r v ?_ ?_ ?_
          · rintro ⟨rfl, rfl | rfl⟩
            · exact hd (hmem d 0 (by rw [hx, hy]; rfl))
            · exact hd (hmem d 4 (by rw [hx, hy, i4]))
          · rintro ⟨rfl, rfl⟩; exact hd (hmem d 6 (by rw [hx, hy, i6]))
          · rintro ⟨rfl, rfl⟩; exact hd (hmem d 2 (by rw [hx, hy, i2]))
        rcases d1_face_row e D r v hq with h | h
        · left; rw [hR]; apply d1_period; rw [← hE, hx, hy]; exact h
        · right; rw [hR]; apply d1_period; rw [← hE, hx, hy]; exact h
    · exfalso
      rw [← E.apply_symm_apply d.1.1, hx] at hd0
      rcases hs : e s with b | c
      · rw [diag_P_B e f hs] at hd0; exact absurd hd0 (by decide)
      · rw [diag_P_C e f hs] at hd0; exact absurd hd0 (by decide)
  · intro d _ h1 h2
    have hd := d.2
    rw [← E.apply_symm_apply d.1.1] at h1 hd
    rw [← E.apply_symm_apply d.1.2] at h2 hd
    rw [hR]
    apply d1_period
    rw [← hE]
    rcases hx : E.symm d.1.1 with r | s1
    · rw [hx] at h1; exact absurd (diag_P_inl e f r) h1
    rcases hy : E.symm d.1.2 with t | s2
    · rw [hy] at h2; exact absurd (diag_P_inl e f t) h2
    rw [hx, hy] at hd
    rcases hs1 : e s1 with b | c <;> rcases hs2 : e s2 with b' | c'
    · rw [diag_P_B e f hs1, diag_P_B e f hs2] at hd; exact absurd rfl hd
    · exact d1_face_BC1 hacT hqC hDT hs1 hs2
    · exact d1_face_BC2 hacT hqC hDT hs1 hs2
    · rw [diag_P_C e f hs1, diag_P_C e f hs2] at hd; exact absurd rfl hd

end WhiteGenus
