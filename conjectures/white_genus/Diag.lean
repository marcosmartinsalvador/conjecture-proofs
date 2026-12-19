import conjectures.white_genus.Tight

/-!
# Row systems (quadrangulations of `K_{l,s}`) and their diagonals

PROOF.md, section 1 ("Pairing transitions"). A *row system* has rows `ρ` (the part of size
`l`) and symbols `σ` (the other two parts together, `s = m + n` symbols).

* `a r u` is the symbol that follows `u` in the cyclic list of row `r` (the rotation at `r`);
* `mate r v` is the row that follows `r` in the rotation at the symbol `v`.

It is *good* when every row is one cycle through all symbols (`acyc`), the rows around every
symbol form one cycle (`mcyc`), and every face is a quadrangle (`quad`): the step `u → v` of
row `r` (that is, `a r u = v`) is paired with the step `v → u` of the row `t = mate r v`, and
then `r` follows `t` around `u`. In the form used here: with `t = mate r v` and `w = a t v`,
`mate t w = r` and `a r w = v`; the face is `w, r, v, t`.

**Diagonals.** Let the symbols be split into `B` (`m` symbols) and `C` (`n` symbols) by `e`,
and suppose that for every `b ∈ B`, `c ∈ C` some row `D b c` has `c` immediately after `b`.
Then the edge `bc` can be drawn as a diagonal of the quadrangle `b, D b c, c, t`
(`t = mate (D b c) c`), and the result is a rotation system of `K_{l,m,n}` whose faces are
triangles through all three parts and quadrangles with two opposite vertices in the rows.
Its rotations (write `row r`, `b`, `c` for the three kinds of vertices):

* at a row `r`: unchanged, `u ↦ a r u`;
* at `b ∈ B`: a row `t` is followed by `c'` if `c' := a (mate t b) b` lies in `C` and
  `D b c' = mate t b`, and by the row `mate t b` otherwise; `c` is followed by the row
  `D b c`;
* at `c ∈ C`: a row `r` is followed by `b'` if `b' := a (mate r c) c` lies in `B` and
  `D b' c = r`, and by the row `mate r c` otherwise; `b` is followed by the row
  `mate (D b c) c`.

Faces: the quadrangle `b, r, c, t` with `r = D b c`, `t = mate r c` becomes the two triangles
`b, r, c` and `c, t, b`; every other quadrangle `w, r, v, t` stays. So `faces_tight` applies.
(The rule was tested on 100 systems before it was written here.)
-/

open Function

namespace WhiteGenus

/-- A row system: `a r u` follows `u` in row `r`; `mate r v` follows `r` around `v`. -/
structure Sys (ρ σ : Type) where
  a : ρ → σ → σ
  mate : ρ → σ → ρ

/-- The row system is a quadrangulation of the complete bipartite graph on rows and symbols. -/
structure Sys.Good {ρ σ : Type} (S : Sys ρ σ) : Prop where
  acyc : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (S.a r)^[i] u = v
  mcyc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => S.mate x v)^[i] r = t
  quad : ∀ (r : ρ) (v : σ),
    S.mate (S.mate r v) (S.a (S.mate r v) v) = r ∧ S.a r (S.a (S.mate r v) v) = v

section diagsec

variable {ρ σ : Type} [DecidableEq ρ] {m n : ℕ} (S : Sys ρ σ) (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)

def diag_rot (x y : ρ ⊕ σ) : ρ ⊕ σ :=
  match x, y with
  | .inl r, .inr u => .inr (S.a r u)
  | .inl _, .inl t => .inl t
  | .inr s, .inl t =>
    match e s, e (S.a (S.mate t s) s) with
    | .inl b, .inr c =>
      if D b c = S.mate t s then .inr (S.a (S.mate t s) s) else .inl (S.mate t s)
    | .inl _, .inl _ => .inl (S.mate t s)
    | .inr c, .inl b => if D b c = t then .inr (S.a (S.mate t s) s) else .inl (S.mate t s)
    | .inr _, .inr _ => .inl (S.mate t s)
  | .inr s, .inr u =>
    match e s, e u with
    | .inl b, .inr c => .inl (D b c)
    | .inr c, .inl b => .inl (S.mate (D b c) s)
    | _, _ => .inr u

theorem diag_rot_row (r : ρ) (u : σ) : diag_rot S e D (.inl r) (.inr u) = .inr (S.a r u) := rfl

theorem diag_rot_B_diag {s w : σ} {b : Fin m} {c : Fin n} {t t' : ρ} (hs : e s = .inl b)
    (ht : S.mate t s = t') (hu : S.a t' s = w) (hc : e w = .inr c) (hD : D b c = t') :
    diag_rot S e D (.inr s) (.inl t) = .inr w := by
  subst ht hu
  simp [diag_rot, hs, hc, hD]

theorem diag_rot_B_nd {s w : σ} {b : Fin m} {t t' : ρ} (hs : e s = .inl b)
    (ht : S.mate t s = t') (hu : S.a t' s = w) (h : ∀ c, e w = .inr c → D b c ≠ t') :
    diag_rot S e D (.inr s) (.inl t) = .inl t' := by
  subst ht hu
  rcases hc : e (S.a (S.mate t s) s) with b' | c
  · simp [diag_rot, hs, hc]
  · simp [diag_rot, hs, hc, h c hc]

theorem diag_rot_C_diag {s w : σ} {b : Fin m} {c : Fin n} {r r' : ρ} (hs : e s = .inr c)
    (ht : S.mate r s = r') (hu : S.a r' s = w) (hb : e w = .inl b) (hD : D b c = r) :
    diag_rot S e D (.inr s) (.inl r) = .inr w := by
  subst ht hu
  simp [diag_rot, hs, hb, hD]

theorem diag_rot_C_nd {s w : σ} {c : Fin n} {r r' : ρ} (hs : e s = .inr c)
    (ht : S.mate r s = r') (hu : S.a r' s = w) (h : ∀ b, e w = .inl b → D b c ≠ r) :
    diag_rot S e D (.inr s) (.inl r) = .inl r' := by
  subst ht hu
  rcases hb : e (S.a (S.mate r s) s) with b | c'
  · simp [diag_rot, hs, hb, h b hb]
  · simp [diag_rot, hs, hb]

theorem diag_rot_BC {s u : σ} {b : Fin m} {c : Fin n} (hs : e s = .inl b) (hu : e u = .inr c) :
    diag_rot S e D (.inr s) (.inr u) = .inl (D b c) := by
  simp [diag_rot, hs, hu]

theorem diag_rot_CB {s u : σ} {b : Fin m} {c : Fin n} (hs : e s = .inr c) (hu : e u = .inl b) :
    diag_rot S e D (.inr s) (.inr u) = .inl (S.mate (D b c) s) := by
  simp [diag_rot, hs, hu]


def diag_N (p : (ρ ⊕ σ) × (ρ ⊕ σ)) : (ρ ⊕ σ) × (ρ ⊕ σ) := (p.2, diag_rot S e D p.2 p.1)

theorem diag_surj {α : Type} (g : α → α) (h : ∀ x y, ∃ i, g^[i] x = y) : Surjective g := by
  intro y
  obtain ⟨i, hi⟩ := h (g y) y
  cases i with
  | zero => exact ⟨y, hi⟩
  | succ i => exact ⟨g^[i] (g y), by rw [← iterate_succ_apply' g i]; exact hi⟩

variable {S}

theorem diag_ainj [Finite σ] (hS : S.Good) (r : ρ) : Injective (S.a r) :=
  Finite.injective_iff_surjective.mpr (diag_surj _ (hS.acyc r))

theorem diag_msurj (hS : S.Good) (v : σ) : Surjective (fun x => S.mate x v) :=
  diag_surj _ (hS.mcyc v)

theorem diag_back [Finite σ] (hS : S.Good) {r : ρ} {u v : σ} (h : S.a r u = v) :
    S.a (S.mate r v) v = u :=
  diag_ainj hS r ((hS.quad r v).2.trans h.symm)

theorem diag_back2 [Finite σ] (hS : S.Good) {r : ρ} {u v : σ} (h : S.a r u = v) :
    S.mate (S.mate r v) u = r := by
  have := (hS.quad r v).1
  rwa [diag_back hS h] at this

theorem diag_face_row [Finite σ] (hS : S.Good) (r : ρ) (v : σ) :
    (diag_N S e D)^[3] (.inl r, .inr v) = (.inl r, .inr v) ∨
    (diag_N S e D)^[4] (.inl r, .inr v) = (.inl r, .inr v) := by
  obtain ⟨t, ht⟩ : ∃ t, S.mate r v = t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, S.a t v = u := ⟨_, rfl⟩
  have hau : S.a r u = v := by rw [← hu, ← ht]; exact (hS.quad r v).2
  have hmu : S.mate t u = r := by rw [← hu, ← ht]; exact (hS.quad r v).1
  have h3 : diag_rot S e D (.inl r) (.inr u) = .inr v := by rw [diag_rot_row, hau]
  have h2 : diag_rot S e D (.inl t) (.inr v) = .inr u := by rw [diag_rot_row, hu]
  rcases hv : e v with b | c
  · by_cases hd : ∃ c, e u = .inr c ∧ D b c = t
    · obtain ⟨c, hc, hDc⟩ := hd
      left
      have h1 := diag_rot_B_diag S e D hv ht hu hc hDc
      have h2 : diag_rot S e D (.inr u) (.inr v) = .inl r := by
        rw [diag_rot_CB S e D hc hv, hDc, hmu]
      show diag_N S e D (diag_N S e D (diag_N S e D _)) = _
      simp only [diag_N, h1, h2, h3]
    · right
      push Not at hd
      have h1 := diag_rot_B_nd S e D hv ht hu hd
      have h2' : diag_rot S e D (.inr u) (.inl t) = .inl r := by
        rcases hu' : e u with b' | c'
        · exact diag_rot_B_nd S e D hu' hmu hau (fun c hc => by rw [hv] at hc; cases hc)
        · exact diag_rot_C_nd S e D hu' hmu hau (fun b' hb' => by
            rw [hv] at hb'; cases hb'; exact hd c' hu')
      show diag_N S e D (diag_N S e D (diag_N S e D (diag_N S e D _))) = _
      simp only [diag_N, h1, h2, h2', h3]
  · by_cases hd : ∃ b, e u = .inl b ∧ D b c = r
    · obtain ⟨b, hb, hDb⟩ := hd
      left
      have h1 := diag_rot_C_diag S e D hv ht hu hb hDb
      have h2 : diag_rot S e D (.inr u) (.inr v) = .inl r := by
        rw [diag_rot_BC S e D hb hv, hDb]
      show diag_N S e D (diag_N S e D (diag_N S e D _)) = _
      simp only [diag_N, h1, h2, h3]
    · right
      push Not at hd
      have h1 := diag_rot_C_nd S e D hv ht hu hd
      have h2' : diag_rot S e D (.inr u) (.inl t) = .inl r := by
        rcases hu' : e u with b' | c'
        · exact diag_rot_B_nd S e D hu' hmu hau (fun c'' hc => by
            rw [hv] at hc; cases hc; exact hd b' hu')
        · exact diag_rot_C_nd S e D hu' hmu hau (fun b hb => by rw [hv] at hb; cases hb)
      show diag_N S e D (diag_N S e D (diag_N S e D (diag_N S e D _))) = _
      simp only [diag_N, h1, h2, h2', h3]

variable {e D}

theorem diag_face_BC1 [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s1 s2 : σ} {b : Fin m} {c : Fin n} (hs1 : e s1 = .inl b) (hs2 : e s2 = .inr c) :
    (diag_N S e D)^[3] (.inr s1, .inr s2) = (.inr s1, .inr s2) := by
  have har : S.a (D b c) s1 = s2 := by
    rw [← e.symm_apply_apply s1, ← e.symm_apply_apply s2, hs1, hs2, hD]
  have h1 := diag_rot_CB S e D hs2 hs1
  have h2 : diag_rot S e D (.inl (S.mate (D b c) s2)) (.inr s2) = .inr s1 := by
    rw [diag_rot_row, diag_back hS har]
  have h3 := diag_rot_B_diag S e D hs1 (diag_back2 hS har) har hs2 rfl
  show diag_N S e D (diag_N S e D (diag_N S e D _)) = _
  simp only [diag_N, h1, h2, h3]

theorem diag_face_BC2 [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s1 s2 : σ} {b : Fin m} {c : Fin n} (hs1 : e s1 = .inr c) (hs2 : e s2 = .inl b) :
    (diag_N S e D)^[3] (.inr s1, .inr s2) = (.inr s1, .inr s2) := by
  have har : S.a (D b c) s2 = s1 := by
    rw [← e.symm_apply_apply s1, ← e.symm_apply_apply s2, hs1, hs2, hD]
  have h1 := diag_rot_BC S e D hs2 hs1
  have h2 : diag_rot S e D (.inl (D b c)) (.inr s2) = .inr s1 := by
    rw [diag_rot_row, har]
  have h3 := diag_rot_C_diag S e D hs1 rfl (diag_back hS har) hs2 rfl
  show diag_N S e D (diag_N S e D (diag_N S e D _)) = _
  simp only [diag_N, h1, h2, h3]

variable (e D)

theorem diag_cycB [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s : σ} {b : Fin m} (hs : e s = .inl b) (y z : ρ ⊕ σ)
    (hy : ∀ u, y = .inr u → ∃ c, e u = .inr c) (hz : ∀ u, z = .inr u → ∃ c, e u = .inr c) :
    ∃ i, (diag_rot S e D (.inr s))^[i] y = z := by
  set g := diag_rot S e D (.inr s) with hg
  have step : ∀ t, ∃ j, g^[j] (.inl t) = .inl (S.mate t s) := by
    intro t
    by_cases hd : ∃ c, e (S.a (S.mate t s) s) = .inr c ∧ D b c = S.mate t s
    · obtain ⟨c, hc, hDc⟩ := hd
      exact ⟨2, by
        show g (g _) = _
        rw [hg, diag_rot_B_diag S e D hs rfl rfl hc hDc, diag_rot_BC S e D hs hc, hDc]⟩
    · push Not at hd
      exact ⟨1, diag_rot_B_nd S e D hs rfl rfl hd⟩
  have multi : ∀ i t, ∃ j, g^[j] (.inl t) = .inl ((fun x => S.mate x s)^[i] t) := by
    intro i
    induction i with
    | zero => intro t; exact ⟨0, rfl⟩
    | succ i ih =>
      intro t
      obtain ⟨j1, h1⟩ := step t
      obtain ⟨j2, h2⟩ := ih (S.mate t s)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ t j, g^[j] y = .inl t := by
    rcases y with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨c, hc⟩ := hy u rfl
      exact ⟨D b c, 1, diag_rot_BC S e D hs hc⟩
  have hto : ∃ t j, g^[j] (.inl t) = z := by
    rcases z with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨c, hc⟩ := hz u rfl
      obtain ⟨t, htm⟩ := diag_msurj hS s (D b c)
      have har : S.a (D b c) s = u := by
        rw [← e.symm_apply_apply s, ← e.symm_apply_apply u, hs, hc, hD]
      exact ⟨t, 1, diag_rot_B_diag S e D hs htm har hc rfl⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hS.mcyc s t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem diag_cycC [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {s : σ} {c : Fin n} (hs : e s = .inr c) (y z : ρ ⊕ σ)
    (hy : ∀ u, y = .inr u → ∃ b, e u = .inl b) (hz : ∀ u, z = .inr u → ∃ b, e u = .inl b) :
    ∃ i, (diag_rot S e D (.inr s))^[i] y = z := by
  set g := diag_rot S e D (.inr s) with hg
  have step : ∀ t, ∃ j, g^[j] (.inl t) = .inl (S.mate t s) := by
    intro t
    by_cases hd : ∃ b, e (S.a (S.mate t s) s) = .inl b ∧ D b c = t
    · obtain ⟨b, hb, hDb⟩ := hd
      exact ⟨2, by
        show g (g _) = _
        rw [hg, diag_rot_C_diag S e D hs rfl rfl hb hDb, diag_rot_CB S e D hs hb, hDb]⟩
    · push Not at hd
      exact ⟨1, diag_rot_C_nd S e D hs rfl rfl hd⟩
  have multi : ∀ i t, ∃ j, g^[j] (.inl t) = .inl ((fun x => S.mate x s)^[i] t) := by
    intro i
    induction i with
    | zero => intro t; exact ⟨0, rfl⟩
    | succ i ih =>
      intro t
      obtain ⟨j1, h1⟩ := step t
      obtain ⟨j2, h2⟩ := ih (S.mate t s)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ t j, g^[j] y = .inl t := by
    rcases y with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨b, hb⟩ := hy u rfl
      exact ⟨_, 1, diag_rot_CB S e D hs hb⟩
  have hto : ∃ t j, g^[j] (.inl t) = z := by
    rcases z with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨b, hb⟩ := hz u rfl
      have har : S.a (D b c) u = s := by
        rw [← e.symm_apply_apply s, ← e.symm_apply_apply u, hs, hb, hD]
      exact ⟨D b c, 1, diag_rot_C_diag S e D hs rfl (diag_back hS har) hb rfl⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hS.mcyc s t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem diag_cycR (hS : S.Good) (r : ρ) (u w : σ) :
    ∃ i, (diag_rot S e D (.inl r))^[i] (.inr u) = .inr w := by
  obtain ⟨i, hi⟩ := hS.acyc r u w
  refine ⟨i, ?_⟩
  have hsc : Semiconj (Sum.inr : σ → ρ ⊕ σ) (S.a r) (diag_rot S e D (.inl r)) := fun _ => rfl
  rw [← hi]
  exact (hsc.iterate_right i u).symm

variable {l : ℕ} (f : ρ ≃ Fin l)

def diag_E : ρ ⊕ σ ≃ V l m n := Equiv.sumCongr f e

theorem diag_P_inl (r : ρ) : part (diag_E e f (.inl r)) = 0 := rfl

theorem diag_P_B {s : σ} {b : Fin m} (hs : e s = .inl b) : part (diag_E e f (.inr s)) = 1 := by
  simp [diag_E, hs, part]

theorem diag_P_C {s : σ} {c : Fin n} (hs : e s = .inr c) : part (diag_E e f (.inr s)) = 2 := by
  simp [diag_E, hs, part]

theorem diag_nbr (x y : ρ ⊕ σ) (h : part (diag_E e f y) ≠ part (diag_E e f x)) :
    part (diag_E e f (diag_rot S e D x y)) ≠ part (diag_E e f x) := by
  rcases x with r | s <;> rcases y with t | u
  · exact absurd rfl h
  · rw [diag_rot_row, diag_P_inl]
    rcases hu : e (S.a r u) with b | c
    · rw [diag_P_B e f hu]; decide
    · rw [diag_P_C e f hu]; decide
  · rcases hs : e s with b | c
    · rw [diag_P_B e f hs]
      by_cases hd : ∃ c, e (S.a (S.mate t s) s) = .inr c ∧ D b c = S.mate t s
      · obtain ⟨c, hc, hDc⟩ := hd
        rw [diag_rot_B_diag S e D hs rfl rfl hc hDc, diag_P_C e f hc]; decide
      · push Not at hd
        rw [diag_rot_B_nd S e D hs rfl rfl hd, diag_P_inl]; decide
    · rw [diag_P_C e f hs]
      by_cases hd : ∃ b, e (S.a (S.mate t s) s) = .inl b ∧ D b c = t
      · obtain ⟨b, hb, hDb⟩ := hd
        rw [diag_rot_C_diag S e D hs rfl rfl hb hDb, diag_P_B e f hb]; decide
      · push Not at hd
        rw [diag_rot_C_nd S e D hs rfl rfl hd, diag_P_inl]; decide
  · rcases hs : e s with b | c <;> rcases hu : e u with b' | c'
    · rw [diag_P_B e f hs, diag_P_B e f hu] at h; exact absurd rfl h
    · rw [diag_rot_BC S e D hs hu, diag_P_inl, diag_P_B e f hs]; decide
    · rw [diag_rot_CB S e D hs hu, diag_P_inl, diag_P_C e f hs]; decide
    · rw [diag_P_C e f hs, diag_P_C e f hu] at h; exact absurd rfl h

theorem diag_cyc [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) (x y z : ρ ⊕ σ)
    (hy : part (diag_E e f y) ≠ part (diag_E e f x))
    (hz : part (diag_E e f z) ≠ part (diag_E e f x)) :
    ∃ i, (diag_rot S e D x)^[i] y = z := by
  rcases x with r | s
  · rcases y with t | u
    · exact absurd rfl hy
    rcases z with t | w
    · exact absurd rfl hz
    exact diag_cycR e D hS r u w
  · rcases hs : e s with b | c
    · rw [diag_P_B e f hs] at hy hz
      refine diag_cycB e D hS hD hs y z ?_ ?_
      · rintro u rfl
        rcases hu : e u with b' | c
        · rw [diag_P_B e f hu] at hy; exact absurd rfl hy
        · exact ⟨c, rfl⟩
      · rintro u rfl
        rcases hu : e u with b' | c
        · rw [diag_P_B e f hu] at hz; exact absurd rfl hz
        · exact ⟨c, rfl⟩
    · rw [diag_P_C e f hs] at hy hz
      refine diag_cycC e D hS hD hs y z ?_ ?_
      · rintro u rfl
        rcases hu : e u with b | c'
        · exact ⟨b, rfl⟩
        · rw [diag_P_C e f hu] at hy; exact absurd rfl hy
      · rintro u rfl
        rcases hu : e u with b | c'
        · exact ⟨b, rfl⟩
        · rw [diag_P_C e f hu] at hz; exact absurd rfl hz

def diag_R [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) : Rot l m n where
  rot v u := diag_E e f (diag_rot S e D ((diag_E e f).symm v) ((diag_E e f).symm u))
  nbr v u h := by
    have := diag_nbr (S := S) e D f ((diag_E e f).symm v) ((diag_E e f).symm u)
    simp only [Equiv.apply_symm_apply] at this
    exact this h
  cyc v u w hu hw := by
    obtain ⟨i, hi⟩ := diag_cyc e D f hS hD ((diag_E e f).symm v) ((diag_E e f).symm u)
      ((diag_E e f).symm w) (by simpa using hu) (by simpa using hw)
    refine ⟨i, ?_⟩
    have hsc : Semiconj (diag_E e f) (diag_rot S e D ((diag_E e f).symm v))
        (fun u => diag_E e f (diag_rot S e D ((diag_E e f).symm v) ((diag_E e f).symm u))) :=
      fun y => by simp
    have := hsc.iterate_right i ((diag_E e f).symm u)
    simp only [hi, Equiv.apply_symm_apply] at this
    exact this.symm

theorem diag_next_iter [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) (k : ℕ)
    (d : Dart l m n) :
    ((diag_R e D f hS hD).next^[k] d).1 = Prod.map (diag_E e f) (diag_E e f)
      ((diag_N S e D)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    show (((diag_R e D f hS hD).next^[k] d).1.2,
      (diag_R e D f hS hD).rot ((diag_R e D f hS hD).next^[k] d).1.2
        ((diag_R e D f hS hD).next^[k] d).1.1) = _
    rw [ih]
    generalize (diag_N S e D)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2) = q
    obtain ⟨q1, q2⟩ := q
    simp [diag_N, diag_R]

theorem diag_period [Finite σ] (hS : S.Good)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) (k : ℕ)
    (d : Dart l m n)
    (h : (diag_N S e D)^[k] ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2) =
      ((diag_E e f).symm d.1.1, (diag_E e f).symm d.1.2)) :
    (diag_R e D f hS hD).next^[k] d = d := by
  apply Subtype.ext
  rw [diag_next_iter, h]
  simp

end diagsec

/-- Diagonals: a good row system with `l` rows whose symbols are split into `m + n`, such that
every pair `b ∈ B`, `c ∈ C` is consecutive (`b` then `c`) in some row, gives a rotation system
of `K_{l,m,n}` with `l (m + n) / 2 + m n` faces. -/
theorem diagonals {ρ σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {l m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hl1 : 1 ≤ l) (hl : Fintype.card ρ = l)
    (S : Sys ρ σ) (hS : S.Good) (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) :
    ∃ R : Rot l m n, 2 * R.faces = l * (m + n) + 2 * (m * n) := by
  set f := Fintype.equivFinOfCardEq hl
  set E := diag_E e f with hE
  refine ⟨diag_R e D f hS hD, faces_tight hn hm hl1 _ ?_ ?_⟩
  · intro d hd0
    have hd := d.2
    rcases hx : E.symm d.1.1 with r | s
    · rcases hy : E.symm d.1.2 with t | v
      · exfalso; apply hd
        rw [← E.apply_symm_apply d.1.1, ← E.apply_symm_apply d.1.2, hx, hy]; rfl
      · rcases diag_face_row e D hS r v with h | h
        · left; apply diag_period; rw [← hE, hx, hy]; exact h
        · right; apply diag_period; rw [← hE, hx, hy]; exact h
    · exfalso
      rw [← E.apply_symm_apply d.1.1, hx] at hd0
      rcases hs : e s with b | c
      · rw [diag_P_B e f hs] at hd0; exact absurd hd0 (by decide)
      · rw [diag_P_C e f hs] at hd0; exact absurd hd0 (by decide)
  · intro d h1 h2
    have hd := d.2
    rw [← E.apply_symm_apply d.1.1] at h1 hd
    rw [← E.apply_symm_apply d.1.2] at h2 hd
    apply diag_period
    rw [← hE]
    rcases hx : E.symm d.1.1 with r | s1
    · rw [hx] at h1; exact absurd (diag_P_inl e f r) h1
    rcases hy : E.symm d.1.2 with t | s2
    · rw [hy] at h2; exact absurd (diag_P_inl e f t) h2
    rw [hx, hy] at hd
    rcases hs1 : e s1 with b | c <;> rcases hs2 : e s2 with b' | c'
    · rw [diag_P_B e f hs1, diag_P_B e f hs2] at hd; exact absurd rfl hd
    · exact diag_face_BC1 hS hD hs1 hs2
    · exact diag_face_BC2 hS hD hs1 hs2
    · rw [diag_P_C e f hs1, diag_P_C e f hs2] at hd; exact absurd rfl hd


end WhiteGenus
