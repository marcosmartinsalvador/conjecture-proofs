import conjectures.white_genus.Split

/-!
# Local versions of the diagonal lemmas

Helpers for `SplitC.lean` (`diagonals1C`) and `DiagHex.lean` (`diagonalsHex`).

* `dl_R`: a rotation system of `K_{l,m,n}` from any rotation `rot` on rows and symbols that
  sends neighbours to neighbours and is one cycle around every vertex; `dl_N` is its face map
  on pairs, `dl_next_iter` and `dl_period` move face periods from `dl_N` to `Rot.next`.
* `dl_agree`: two maps that agree off a set have the same iterates until the set is met.
* `dl_face_BC1`, `dl_face_BC2`: as `d1_face_BC1`, `d1_face_BC2` (`Split.lean`), with the
  quadrangle rule only at the pairs `(D b c, c)`.
* `dl_cycB`, `dl_cycC`: as `d1_cycB`, `d1_cycC`, with the cycle of rows and the quadrangle
  rule only at the one symbol `s` itself.
-/

namespace WhiteGenus

open Function

theorem dl_agree {α : Type} (N N' : α → α) (B : α → Prop) (hB : ∀ q, ¬B q → N' q = N q)
    (p : α) : ∀ k, (∀ j, j < k → ¬B (N^[j] p)) → N'^[k] p = N^[k] p := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [iterate_succ_apply', iterate_succ_apply', ih (fun j hj => h j (by omega)),
      hB _ (h k (by omega))]

section dlsec

variable {ρ σ : Type} [DecidableEq ρ] {m n : ℕ}

/-- The face map on pairs for a rotation `rot`. -/
def dl_N (rot : ρ ⊕ σ → ρ ⊕ σ → ρ ⊕ σ) (p : (ρ ⊕ σ) × (ρ ⊕ σ)) : (ρ ⊕ σ) × (ρ ⊕ σ) :=
  (p.2, rot p.2 p.1)

variable (e : σ ≃ Fin m ⊕ Fin n) {l : ℕ} (f : ρ ≃ Fin l)

/-- The rotation system given by a rotation `rot` on rows and symbols. -/
def dl_R (rot : ρ ⊕ σ → ρ ⊕ σ → ρ ⊕ σ)
    (hnbr : ∀ x y, part (diag_E e f y) ≠ part (diag_E e f x) →
      part (diag_E e f (rot x y)) ≠ part (diag_E e f x))
    (hcyc : ∀ x y z, part (diag_E e f y) ≠ part (diag_E e f x) →
      part (diag_E e f z) ≠ part (diag_E e f x) → ∃ i, (rot x)^[i] y = z) : Rot l m n where
  rot v u := diag_E e f (rot ((diag_E e f).symm v) ((diag_E e f).symm u))
  nbr v u h := by
    have := hnbr ((diag_E e f).symm v) ((diag_E e f).symm u)
    simp only [Equiv.apply_symm_apply] at this
    exact this h
  cyc v u w hu hw := by
    obtain ⟨i, hi⟩ := hcyc ((diag_E e f).symm v) ((diag_E e f).symm u)
      ((diag_E e f).symm w) (by simpa using hu) (by simpa using hw)
    refine ⟨i, ?_⟩
    have hsc : Semiconj (diag_E e f) (rot ((diag_E e f).symm v))
        (fun u => diag_E e f (rot ((diag_E e f).symm v) ((diag_E e f).symm u))) :=
      fun y => by simp
    have := hsc.iterate_right i ((diag_E e f).symm u)
    simp only [hi, Equiv.apply_symm_apply] at this
    exact this.symm

theorem dl_next_iter (rot : ρ ⊕ σ → ρ ⊕ σ → ρ ⊕ σ) hnbr hcyc (k : ℕ) (d : Dart l m n) :
    ((dl_R e f rot hnbr hcyc).next^[k] d).1 = Prod.map (diag_E e f) (diag_E e f)
      ((dl_N rot)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    show (((dl_R e f rot hnbr hcyc).next^[k] d).1.2,
      (dl_R e f rot hnbr hcyc).rot ((dl_R e f rot hnbr hcyc).next^[k] d).1.2
        ((dl_R e f rot hnbr hcyc).next^[k] d).1.1) = _
    rw [ih]
    generalize (dl_N rot)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2) = q
    obtain ⟨q1, q2⟩ := q
    simp [dl_N, dl_R]

theorem dl_period (rot : ρ ⊕ σ → ρ ⊕ σ → ρ ⊕ σ) hnbr hcyc (k : ℕ) (d : Dart l m n)
    (h : (dl_N rot)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2) =
      ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2)) :
    (dl_R e f rot hnbr hcyc).next^[k] d = d := by
  apply Subtype.ext
  rw [dl_next_iter, h]
  simp

variable {T : Sys ρ σ} {e} {D : Fin m → Fin n → ρ}

theorem dl_face_BC1 [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hDq : ∀ b c, d1_Q T (D b c) (e.symm (Sum.inr c)))
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s1 s2 : σ} {b : Fin m} {c : Fin n} (hs1 : e s1 = .inl b) (hs2 : e s2 = .inr c) :
    (diag_N T e D)^[3] (.inr s1, .inr s2) = (.inr s1, .inr s2) := by
  have har : T.a (D b c) s1 = s2 := by
    rw [← e.symm_apply_apply s1, ← e.symm_apply_apply s2, hs1, hs2, hD]
  have hq : d1_Q T (D b c) s2 := by
    have := hDq b c
    rwa [← hs2, e.symm_apply_apply] at this
  have h1 := diag_rot_CB T e D hs2 hs1
  have h2 : diag_rot T e D (.inl (T.mate (D b c) s2)) (.inr s2) = .inr s1 := by
    rw [diag_rot_row, d1_back hac hq har]
  have h3 := diag_rot_B_diag T e D hs1 (d1_back2 hac hq har) har hs2 rfl
  show diag_N T e D (diag_N T e D (diag_N T e D _)) = _
  simp only [diag_N, h1, h2, h3]

theorem dl_face_BC2 [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hDq : ∀ b c, d1_Q T (D b c) (e.symm (Sum.inr c)))
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s1 s2 : σ} {b : Fin m} {c : Fin n} (hs1 : e s1 = .inr c) (hs2 : e s2 = .inl b) :
    (diag_N T e D)^[3] (.inr s1, .inr s2) = (.inr s1, .inr s2) := by
  have har : T.a (D b c) s2 = s1 := by
    rw [← e.symm_apply_apply s1, ← e.symm_apply_apply s2, hs1, hs2, hD]
  have hq : d1_Q T (D b c) s1 := by
    have := hDq b c
    rwa [← hs1, e.symm_apply_apply] at this
  have h1 := diag_rot_BC T e D hs2 hs1
  have h2 : diag_rot T e D (.inl (D b c)) (.inr s2) = .inr s1 := by
    rw [diag_rot_row, har]
  have h3 := diag_rot_C_diag T e D hs1 rfl (d1_back hac hq har) hs2 rfl
  show diag_N T e D (diag_N T e D (diag_N T e D _)) = _
  simp only [diag_N, h1, h2, h3]

variable (e D)

theorem dl_cycB (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s : σ} (hms : ∀ (r t : ρ), ∃ i : ℕ, (fun x => T.mate x s)^[i] r = t)
    {b : Fin m} (hs : e s = .inl b) (y z : ρ ⊕ σ)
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
      obtain ⟨t, htm⟩ := diag_surj _ hms (D b c)
      have har : T.a (D b c) s = u := by
        rw [← e.symm_apply_apply s, ← e.symm_apply_apply u, hs, hc, hD]
      exact ⟨t, 1, diag_rot_B_diag T e D hs htm har hc rfl⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hms t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem dl_cycC [Finite σ] (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (T.a r)^[i] u = v)
    (hD : ∀ b c, T.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s : σ} (hms : ∀ (r t : ρ), ∃ i : ℕ, (fun x => T.mate x s)^[i] r = t)
    {c : Fin n} (hs : e s = .inr c) (hqs : ∀ b, d1_Q T (D b c) s) (y z : ρ ⊕ σ)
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
      exact ⟨D b c, 1, diag_rot_C_diag T e D hs rfl (d1_back hac (hqs b) har) hb rfl⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hms t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

end dlsec

end WhiteGenus
