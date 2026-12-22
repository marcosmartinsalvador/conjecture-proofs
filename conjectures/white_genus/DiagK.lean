import conjectures.white_genus.DiagLocal

/-!
# Diagonals for any row system

`Sys.phi S` is the face map of a row system `S` on the pairs (row, symbol): the pair `(r, v)`
stands for the arrival at the symbol `v` along the row `r`; the next arrival on the same face
is `(t, S.a t v)` with `t = S.mate r v`. So the faces of the quadrangulation (or, more
generally, of the map of `K_{l,s}`) given by `S` are the orbits of `Sys.phi S`, and
`S.Good` says that `Sys.phi S` is an involution.

`faces_ge_phi`: if every row is one cycle, the rows around every symbol are one cycle, and
for every pair `b`, `c` some row `D b c` has the step `b → c`, then some rotation system of
`K_{l,m,n}` has at least `norb (Sys.phi S) + m n` faces. No condition on the lengths of the
faces is needed: the edge `b c` is drawn next to the path `b, D b c, c`, and cuts a triangle
off the face at that corner.

Proof. `kd_rot` is the rotation (`c` is inserted at `b` just before the row `D b c`, and `b`
at `c` just after it). `kd_Psi` sends every dart either to a pair `(b, c)` (the darts of the
triangle cut off) or to an orbit of `Sys.phi S`; it is constant along the faces and onto, so
there are at least as many faces as values (`faces_ge_of_map`).
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

/-- The face map of a row system on the pairs (row, symbol). -/
def Sys.phi {ρ σ : Type} (S : Sys ρ σ) (p : ρ × σ) : ρ × σ :=
  (S.mate p.1 p.2, S.a (S.mate p.1 p.2) p.2)

/-- A map that is constant along the faces and onto bounds the number of faces from below. -/
theorem faces_ge_of_map {l m n : ℕ} (R : Rot l m n) {β : Type} [Fintype β]
    (Ψ : Dart l m n → β) (hinv : ∀ d, Ψ (R.next d) = Ψ d) (hsurj : Surjective Ψ) :
    Fintype.card β ≤ R.faces := by
  classical
  have hit : ∀ i d, Ψ (R.next^[i] d) = Ψ d := by
    intro i
    induction i with
    | zero => intro d; rfl
    | succ i ih => intro d; rw [iterate_succ_apply', hinv, ih]
  rw [faces_eq, norb]
  obtain ⟨g, hg⟩ := hsurj.hasRightInverse
  refine Finset.card_le_card_of_injOn (s := Finset.univ) (fun b => orb R.next (g b)) ?_ ?_
  · intro b _; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro b _ b' _ h
    have h1 : g b' ∈ orb R.next (g b) := by
      have h' : orb R.next (g b) = orb R.next (g b') := h
      rw [h']; exact mem_orb_self _ _
    obtain ⟨i, hi⟩ := mem_orb.1 h1
    rw [← hg b, ← hg b', ← hi, hit]

section kd

variable {ρ σ : Type} [DecidableEq ρ] {m n : ℕ} (S : Sys ρ σ) (g : ρ → σ → σ)
  (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)

/-- The rotation with the diagonals. `g r` is the inverse of `S.a r`. -/
def kd_rot (x y : ρ ⊕ σ) : ρ ⊕ σ :=
  match x, y with
  | .inl r, .inr u => .inr (S.a r u)
  | .inl _, .inl t => .inl t
  | .inr s, .inl t =>
    match e s with
    | .inl b =>
      match e (S.a (S.mate t s) s) with
      | .inr c => if D b c = S.mate t s then .inr (S.a (S.mate t s) s) else .inl (S.mate t s)
      | .inl _ => .inl (S.mate t s)
    | .inr c =>
      match e (g t s) with
      | .inl b => if D b c = t then .inr (g t s) else .inl (S.mate t s)
      | .inr _ => .inl (S.mate t s)
  | .inr s, .inr u =>
    match e s, e u with
    | .inl b, .inr c => .inl (D b c)
    | .inr c, .inl b => .inl (S.mate (D b c) s)
    | _, _ => .inr u

theorem kd_row (r : ρ) (u : σ) : kd_rot S g e D (.inl r) (.inr u) = .inr (S.a r u) := rfl

theorem kd_B_diag {s : σ} {b : Fin m} {c : Fin n} {t : ρ} (hs : e s = .inl b)
    (hc : e (S.a (S.mate t s) s) = .inr c) (hD : D b c = S.mate t s) :
    kd_rot S g e D (.inr s) (.inl t) = .inr (S.a (S.mate t s) s) := by
  simp only [kd_rot, hs, hc, hD, ite_true]

theorem kd_B_nd {s : σ} {b : Fin m} {t : ρ} (hs : e s = .inl b)
    (h : ∀ c, e (S.a (S.mate t s) s) = .inr c → D b c ≠ S.mate t s) :
    kd_rot S g e D (.inr s) (.inl t) = .inl (S.mate t s) := by
  rcases hc : e (S.a (S.mate t s) s) with b' | c
  · simp only [kd_rot, hs, hc]
  · simp only [kd_rot, hs, hc, ite_eq_right (h c hc)]

theorem kd_C_diag {s : σ} {b : Fin m} {c : Fin n} {t : ρ} (hs : e s = .inr c)
    (hb : e (g t s) = .inl b) (hD : D b c = t) :
    kd_rot S g e D (.inr s) (.inl t) = .inr (g t s) := by
  simp only [kd_rot, hs, hb, hD, ite_true]

theorem kd_C_nd {s : σ} {c : Fin n} {t : ρ} (hs : e s = .inr c)
    (h : ∀ b, e (g t s) = .inl b → D b c ≠ t) :
    kd_rot S g e D (.inr s) (.inl t) = .inl (S.mate t s) := by
  rcases hb : e (g t s) with b | c'
  · simp only [kd_rot, hs, hb, ite_eq_right (h b hb)]
  · simp only [kd_rot, hs, hb]

theorem kd_BC {s u : σ} {b : Fin m} {c : Fin n} (hs : e s = .inl b) (hu : e u = .inr c) :
    kd_rot S g e D (.inr s) (.inr u) = .inl (D b c) := by
  simp only [kd_rot, hs, hu]

theorem kd_CB {s u : σ} {b : Fin m} {c : Fin n} (hs : e s = .inr c) (hu : e u = .inl b) :
    kd_rot S g e D (.inr s) (.inr u) = .inl (S.mate (D b c) s) := by
  simp only [kd_rot, hs, hu]

variable {S g e D}

theorem kd_cycR (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (S.a r)^[i] u = v) (r : ρ) (u v : σ) :
    ∃ i, (kd_rot S g e D (.inl r))^[i] (.inr u) = .inr v := by
  obtain ⟨i, hi⟩ := hac r u v
  refine ⟨i, ?_⟩
  have : ∀ j w, (kd_rot S g e D (.inl r))^[j] (.inr w) = .inr ((S.a r)^[j] w) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih => intro w; rw [iterate_succ_apply, kd_row, ih, iterate_succ_apply]
  rw [this, hi]

/-- Around a symbol: the cycle of rows with some symbols inserted is one cycle. -/
theorem kd_cyc_gen {F : ρ ⊕ σ → ρ ⊕ σ} {G : ρ → ρ} (P : σ → Prop)
    (hG : ∀ r t, ∃ i : ℕ, G^[i] r = t)
    (hstep : ∀ t, ∃ j, F^[j] (.inl t) = .inl (G t))
    (hfrom : ∀ u, P u → ∃ t, F (.inr u) = .inl t)
    (hto : ∀ u, P u → ∃ t, F (.inl t) = .inr u)
    (y z : ρ ⊕ σ) (hy : ∀ u, y = .inr u → P u) (hz : ∀ u, z = .inr u → P u) :
    ∃ i, F^[i] y = z := by
  have multi : ∀ i t, ∃ j, F^[j] (.inl t) = .inl (G^[i] t) := by
    intro i
    induction i with
    | zero => intro t; exact ⟨0, rfl⟩
    | succ i ih =>
      intro t
      obtain ⟨j1, h1⟩ := hstep t
      obtain ⟨j2, h2⟩ := ih (G t)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have h1 : ∃ t j, F^[j] y = .inl t := by
    rcases y with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨t, ht⟩ := hfrom u (hy u rfl); exact ⟨t, 1, ht⟩
  have h2 : ∃ t j, F^[j] (.inl t) = z := by
    rcases z with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨t, ht⟩ := hto u (hz u rfl); exact ⟨t, 1, ht⟩
  obtain ⟨t1, j1, h1⟩ := h1
  obtain ⟨t2, j3, h3⟩ := h2
  obtain ⟨i, hi⟩ := hG t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

variable (hga : ∀ r u, g r (S.a r u) = u) (hag : ∀ r u, S.a r (g r u) = u)
  (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))

include hga hag hD

omit [DecidableEq ρ] hga hag in
theorem kd_hD' {s u : σ} {b : Fin m} {c : Fin n} (hs : e s = .inl b) (hu : e u = .inr c) :
    S.a (D b c) s = u := by
  rw [← e.symm_apply_apply s, ← e.symm_apply_apply u, hs, hu, hD]

theorem kd_cyc (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (S.a r)^[i] u = v)
    (hmc : ∀ (v : σ) (r t : ρ), ∃ i : ℕ, (fun x => S.mate x v)^[i] r = t)
    {l : ℕ} (f : ρ ≃ Fin l) (x y z : ρ ⊕ σ)
    (hy : part (diag_E e f y) ≠ part (diag_E e f x))
    (hz : part (diag_E e f z) ≠ part (diag_E e f x)) :
    ∃ i, (kd_rot S g e D x)^[i] y = z := by
  rcases x with r | s
  · rcases y with t | u
    · exact absurd rfl hy
    rcases z with t | w
    · exact absurd rfl hz
    exact kd_cycR hac r u w
  · rcases hs : e s with b | c
    · refine kd_cyc_gen (G := fun x => S.mate x s) (fun u => ∃ c, e u = .inr c) (hmc s)
        ?_ ?_ ?_ y z ?_ ?_
      · intro t
        by_cases hd : ∃ c, e (S.a (S.mate t s) s) = .inr c ∧ D b c = S.mate t s
        · obtain ⟨c, hc, hDc⟩ := hd
          refine ⟨2, ?_⟩
          show kd_rot S g e D _ (kd_rot S g e D _ _) = _
          rw [kd_B_diag S g e D hs hc hDc, kd_BC S g e D hs hc, hDc]
        · push Not at hd
          exact ⟨1, kd_B_nd S g e D hs hd⟩
      · rintro u ⟨c, hc⟩; exact ⟨_, kd_BC S g e D hs hc⟩
      · rintro u ⟨c, hc⟩
        obtain ⟨t, ht⟩ := diag_surj _ (hmc s) (D b c)
        have ht' : S.mate t s = D b c := ht
        have h1 : S.a (S.mate t s) s = u := by rw [ht']; exact kd_hD' hD hs hc
        refine ⟨t, ?_⟩
        rw [kd_B_diag S g e D hs (by rw [h1]; exact hc) ht'.symm, h1]
      · rintro u rfl
        rcases hu : e u with b' | c
        · rw [diag_P_B e f hu, diag_P_B e f hs] at hy; exact absurd rfl hy
        · exact ⟨c, rfl⟩
      · rintro u rfl
        rcases hu : e u with b' | c
        · rw [diag_P_B e f hu, diag_P_B e f hs] at hz; exact absurd rfl hz
        · exact ⟨c, rfl⟩
    · refine kd_cyc_gen (G := fun x => S.mate x s) (fun u => ∃ b, e u = .inl b) (hmc s)
        ?_ ?_ ?_ y z ?_ ?_
      · intro t
        by_cases hd : ∃ b, e (g t s) = .inl b ∧ D b c = t
        · obtain ⟨b, hb, hDb⟩ := hd
          refine ⟨2, ?_⟩
          show kd_rot S g e D _ (kd_rot S g e D _ _) = _
          rw [kd_C_diag S g e D hs hb hDb, kd_CB S g e D hs hb, hDb]
        · push Not at hd
          exact ⟨1, kd_C_nd S g e D hs hd⟩
      · rintro u ⟨b, hb⟩; exact ⟨_, kd_CB S g e D hs hb⟩
      · rintro u ⟨b, hb⟩
        have h1 : g (D b c) s = u := by rw [← kd_hD' hD hb hs, hga]
        refine ⟨D b c, ?_⟩
        rw [kd_C_diag S g e D hs (by rw [h1]; exact hb) rfl, h1]
      · rintro u rfl
        rcases hu : e u with b | c'
        · exact ⟨b, rfl⟩
        · rw [diag_P_C e f hu, diag_P_C e f hs] at hy; exact absurd rfl hy
      · rintro u rfl
        rcases hu : e u with b | c'
        · exact ⟨b, rfl⟩
        · rw [diag_P_C e f hu, diag_P_C e f hs] at hz; exact absurd rfl hz

omit hga hag hD in
theorem kd_nbr {l : ℕ} (f : ρ ≃ Fin l) (x y : ρ ⊕ σ)
    (h : part (diag_E e f y) ≠ part (diag_E e f x)) :
    part (diag_E e f (kd_rot S g e D x y)) ≠ part (diag_E e f x) := by
  rcases x with r | s
  · rcases y with t | u
    · exact absurd rfl h
    rw [kd_row, diag_P_inl]
    rcases hu : e (S.a r u) with b | c
    · rw [diag_P_B e f hu]; decide
    · rw [diag_P_C e f hu]; decide
  · rcases y with t | u
    · rcases hs : e s with b | c
      · rw [diag_P_B e f hs]
        by_cases hd : ∃ c, e (S.a (S.mate t s) s) = .inr c ∧ D b c = S.mate t s
        · obtain ⟨c, hc, hDc⟩ := hd
          rw [kd_B_diag S g e D hs hc hDc, diag_P_C e f hc]; decide
        · push Not at hd
          rw [kd_B_nd S g e D hs hd, diag_P_inl]; decide
      · rw [diag_P_C e f hs]
        by_cases hd : ∃ b, e (g t s) = .inl b ∧ D b c = t
        · obtain ⟨b, hb, hDb⟩ := hd
          rw [kd_C_diag S g e D hs hb hDb, diag_P_B e f hb]; decide
        · push Not at hd
          rw [kd_C_nd S g e D hs hd, diag_P_inl]; decide
    · rcases hs : e s with b | c <;> rcases hu : e u with b' | c'
      · rw [diag_P_B e f hs, diag_P_B e f hu] at h; exact absurd rfl h
      · rw [kd_BC S g e D hs hu, diag_P_inl, diag_P_B e f hs]; decide
      · rw [kd_CB S g e D hs hu, diag_P_inl, diag_P_C e f hs]; decide
      · rw [diag_P_C e f hs, diag_P_C e f hu] at h; exact absurd rfl h

end kd

section psi

variable {ρ σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ] {m n : ℕ}
  (S : Sys ρ σ) (g : ρ → σ → σ) (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)

/-- The value of a dart: a pair `(b, c)`, or an orbit of the face map of `S`. -/
noncomputable def kd_Psi (p : (ρ ⊕ σ) × (ρ ⊕ σ)) :
    Finset (ρ × σ) ⊕ (Fin m × Fin n) :=
  match p.1, p.2 with
  | .inl r, .inr v =>
    match e v, e (g r v) with
    | .inr c, .inl b => if D b c = r then .inr (b, c) else .inl (orb S.phi (r, v))
    | _, _ => .inl (orb S.phi (r, v))
  | .inr v, .inl t =>
    match e v, e (S.a t v) with
    | .inl b, .inr c => if D b c = t then .inr (b, c) else .inl (orb S.phi (t, S.a t v))
    | _, _ => .inl (orb S.phi (t, S.a t v))
  | .inr v, .inr u =>
    match e v, e u with
    | .inl b, .inr c => .inl (orb S.phi (D b c, u))
    | .inr c, .inl b => .inr (b, c)
    | _, _ => .inl ∅
  | .inl _, .inl _ => .inl ∅

variable {S g e D}

theorem kd_Psi_row_nd {r : ρ} {v : σ}
    (h : ∀ b c, e v = .inr c → e (g r v) = .inl b → D b c ≠ r) :
    kd_Psi S g e D (.inl r, .inr v) = .inl (orb S.phi (r, v)) := by
  rcases h1 : e v with b | c <;> rcases h2 : e (g r v) with b' | c'
  · simp only [kd_Psi, h1, h2]
  · simp only [kd_Psi, h1, h2]
  · simp only [kd_Psi, h1, h2, ite_eq_right (h b' c h1 h2)]
  · simp only [kd_Psi, h1, h2]

theorem kd_Psi_row_d {r : ρ} {v : σ} {b : Fin m} {c : Fin n} (h1 : e v = .inr c)
    (h2 : e (g r v) = .inl b) (h : D b c = r) :
    kd_Psi S g e D (.inl r, .inr v) = .inr (b, c) := by
  simp only [kd_Psi, h1, h2, h, ite_true]

theorem kd_Psi_sym_nd {t : ρ} {v : σ}
    (h : ∀ b c, e v = .inl b → e (S.a t v) = .inr c → D b c ≠ t) :
    kd_Psi S g e D (.inr v, .inl t) = .inl (orb S.phi (t, S.a t v)) := by
  rcases h1 : e v with b | c <;> rcases h2 : e (S.a t v) with b' | c'
  · simp only [kd_Psi, h1, h2]
  · simp only [kd_Psi, h1, h2, ite_eq_right (h b c' h1 h2)]
  · simp only [kd_Psi, h1, h2]
  · simp only [kd_Psi, h1, h2]

theorem kd_Psi_sym_d {t : ρ} {v : σ} {b : Fin m} {c : Fin n} (h1 : e v = .inl b)
    (h2 : e (S.a t v) = .inr c) (h : D b c = t) :
    kd_Psi S g e D (.inr v, .inl t) = .inr (b, c) := by
  simp only [kd_Psi, h1, h2, h, ite_true]

theorem kd_Psi_BC {v u : σ} {b : Fin m} {c : Fin n} (h1 : e v = .inl b) (h2 : e u = .inr c) :
    kd_Psi S g e D (.inr v, .inr u) = .inl (orb S.phi (D b c, u)) := by
  simp only [kd_Psi, h1, h2]

theorem kd_Psi_CB {v u : σ} {b : Fin m} {c : Fin n} (h1 : e v = .inr c) (h2 : e u = .inl b) :
    kd_Psi S g e D (.inr v, .inr u) = .inr (b, c) := by
  simp only [kd_Psi, h1, h2]

theorem kd_orb_phi (hinj : Injective S.phi) (p : ρ × σ) : orb S.phi (S.phi p) = orb S.phi p :=
  orb_eq_of_mem hinj (iterate_mem_orb S.phi p 1)

variable (hga : ∀ r u, g r (S.a r u) = u) (hag : ∀ r u, S.a r (g r u) = u)
  (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
  (hinj : Injective S.phi)

include hga hag hD hinj

/-- `kd_Psi` is constant along the faces. -/
theorem kd_Psi_inv {l : ℕ} (f : ρ ≃ Fin l) (x y : ρ ⊕ σ)
    (h : part (diag_E e f x) ≠ part (diag_E e f y)) :
    kd_Psi S g e D (y, kd_rot S g e D y x) = kd_Psi S g e D (x, y) := by
  rcases x with r | s
  · rcases y with t | v
    · exact absurd rfl h
    -- from a row to a symbol
    rcases hv : e v with b | c
    · have hb : ∀ (b' : Fin m) (c : Fin n), e v = .inr c → e (g r v) = .inl b' → D b' c ≠ r := by
        intro b' c h1; rw [hv] at h1; cases h1
      rw [kd_Psi_row_nd hb]
      by_cases hd : ∃ c, e (S.a (S.mate r v) v) = .inr c ∧ D b c = S.mate r v
      · obtain ⟨c, hc, hDc⟩ := hd
        rw [kd_B_diag S g e D hv hc hDc, kd_Psi_BC hv hc, hDc]
        exact congrArg Sum.inl (kd_orb_phi hinj (r, v))
      · push Not at hd
        rw [kd_B_nd S g e D hv hd, kd_Psi_sym_nd (fun b' c h1 h2 => ?_)]
        · exact congrArg Sum.inl (kd_orb_phi hinj (r, v))
        · rw [hv] at h1; cases h1; exact hd c h2
    · by_cases hd : ∃ b, e (g r v) = .inl b ∧ D b c = r
      · obtain ⟨b, hb, hDb⟩ := hd
        rw [kd_C_diag S g e D hv hb hDb, kd_Psi_CB hv hb, kd_Psi_row_d hv hb hDb]
      · push Not at hd
        rw [kd_C_nd S g e D hv hd, kd_Psi_row_nd (fun b c' h1 h2 => ?_),
          kd_Psi_sym_nd (fun b c' h1 => ?_)]
        · exact congrArg Sum.inl (kd_orb_phi hinj (r, v))
        · rw [hv] at h1; cases h1
        · rw [hv] at h1; cases h1; exact hd b h2
  · rcases y with t | v
    · -- from a symbol to a row
      rw [kd_row]
      by_cases hd : ∃ b c, e s = .inl b ∧ e (S.a t s) = .inr c ∧ D b c = t
      · obtain ⟨b, c, h1, h2, h3⟩ := hd
        rw [kd_Psi_sym_d h1 h2 h3, kd_Psi_row_d h2 (by rw [hga]; exact h1) h3]
      · push Not at hd
        rw [kd_Psi_sym_nd (fun b c h1 h2 => hd b c h1 h2), kd_Psi_row_nd (fun b c h1 h2 => ?_)]
        rw [hga] at h2
        exact hd b c h2 h1
    · -- between two symbols
      rcases hs : e s with b | c <;> rcases hv : e v with b' | c'
      · rw [diag_P_B e f hs, diag_P_B e f hv] at h; exact absurd rfl h
      · rw [kd_CB S g e D hv hs, kd_Psi_BC hs hv, kd_Psi_sym_nd (fun b c h1 => ?_)]
        · exact congrArg Sum.inl (kd_orb_phi hinj (D b c', v))
        · rw [hv] at h1; cases h1
      · rw [kd_BC S g e D hv hs, kd_Psi_CB hs hv]
        exact kd_Psi_sym_d hv (by rw [kd_hD' hD hv hs]; exact hs) rfl
      · rw [diag_P_C e f hs, diag_P_C e f hv] at h; exact absurd rfl h

end psi

/-- **Diagonals for any row system.** -/
theorem faces_ge_phi {ρ σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {l m n : ℕ}
    (hl : Fintype.card ρ = l) (S : Sys ρ σ)
    (hac : ∀ (r : ρ) (x y : σ), ∃ i : ℕ, (S.a r)^[i] x = y)
    (hmc : ∀ (x : σ) (r t : ρ), ∃ i : ℕ, (fun z => S.mate z x)^[i] r = t)
    (hinj : Injective S.phi)
    (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c)) :
    ∃ R : Rot l m n, norb S.phi + m * n ≤ R.faces := by
  classical
  have hb : ∀ r, Bijective (S.a r) := fun r =>
    ⟨Finite.injective_iff_surjective.mpr (diag_surj _ (hac r)), diag_surj _ (hac r)⟩
  let g : ρ → σ → σ := fun r => (Equiv.ofBijective _ (hb r)).symm
  have hga : ∀ r u, g r (S.a r u) = u := fun r u =>
    (Equiv.ofBijective _ (hb r)).symm_apply_apply u
  have hag : ∀ r u, S.a r (g r u) = u := fun r u =>
    (Equiv.ofBijective _ (hb r)).apply_symm_apply u
  set f := Fintype.equivFinOfCardEq hl
  set E := diag_E e f with hE
  set R := dl_R e f (kd_rot S g e D) (fun x y h => kd_nbr f x y h)
    (fun x y z hy hz => kd_cyc hga hag hD hac hmc f x y z hy hz) with hR
  let β := {s // s ∈ Finset.univ.image (orb S.phi)} ⊕ (Fin m × Fin n)
  have hβ : Fintype.card β = norb S.phi + m * n := by
    have h1 : Fintype.card β = _ := Fintype.card_sum
    rw [h1, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl
  let Q : Dart l m n → Finset (ρ × σ) ⊕ (Fin m × Fin n) :=
    fun d => kd_Psi S g e D (E.symm d.1.1, E.symm d.1.2)
  have hQinv : ∀ d, Q (R.next d) = Q d := by
    intro d
    have hd := d.2
    rw [← E.apply_symm_apply d.1.1, ← E.apply_symm_apply d.1.2] at hd
    have := kd_Psi_inv hga hag hD hinj f _ _ hd
    show kd_Psi S g e D (E.symm d.1.2, E.symm (R.rot d.1.2 d.1.1)) = _
    have h2 : E.symm (R.rot d.1.2 d.1.1) =
        kd_rot S g e D (E.symm d.1.2) (E.symm d.1.1) := by
      rw [hR]; exact E.symm_apply_apply _
    rw [h2]; exact this
  -- the values that count
  let ι : β → Finset (ρ × σ) ⊕ (Fin m × Fin n) := Sum.map Subtype.val id
  have hι : Injective ι := Sum.map_injective.mpr ⟨Subtype.val_injective, injective_id⟩
  have hrange : ∀ d, ∃ b, ι b = Q d := by
    intro d
    have hsub : ∀ p, ∃ b, ι b = Sum.inl (orb S.phi p) := fun p =>
      ⟨Sum.inl ⟨orb S.phi p, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩
    have hsub2 : ∀ p, ∃ b, ι b = Sum.inr p := fun p => ⟨Sum.inr p, rfl⟩
    have hd := d.2
    rw [← E.apply_symm_apply d.1.1, ← E.apply_symm_apply d.1.2] at hd
    show ∃ b, ι b = kd_Psi S g e D (E.symm d.1.1, E.symm d.1.2)
    rcases hx : E.symm d.1.1 with r | s <;> rcases hy : E.symm d.1.2 with t | v
    · rw [hx, hy] at hd; exact absurd rfl hd
    · by_cases h : ∃ b c, e v = .inr c ∧ e (g r v) = .inl b ∧ D b c = r
      · obtain ⟨b, c, h1, h2, h3⟩ := h
        rw [kd_Psi_row_d h1 h2 h3]; exact hsub2 _
      · push Not at h
        rw [kd_Psi_row_nd (fun b c h1 h2 => h b c h1 h2)]; exact hsub _
    · by_cases h : ∃ b c, e s = .inl b ∧ e (S.a t s) = .inr c ∧ D b c = t
      · obtain ⟨b, c, h1, h2, h3⟩ := h
        rw [kd_Psi_sym_d h1 h2 h3]; exact hsub2 _
      · push Not at h
        rw [kd_Psi_sym_nd (fun b c h1 h2 => h b c h1 h2)]; exact hsub _
    · rw [hx, hy] at hd
      rcases hs : e s with b | c <;> rcases hv : e v with b' | c'
      · rw [diag_P_B e f hs, diag_P_B e f hv] at hd; exact absurd rfl hd
      · rw [kd_Psi_BC hs hv]; exact hsub _
      · rw [kd_Psi_CB hs hv]; exact hsub2 _
      · rw [diag_P_C e f hs, diag_P_C e f hv] at hd; exact absurd rfl hd
  choose Ψ hΨ using hrange
  refine ⟨R, ?_⟩
  rw [← hβ]
  refine faces_ge_of_map R Ψ (fun d => hι (by rw [hΨ, hΨ, hQinv])) ?_
  -- onto
  have hdart : ∀ x y : ρ ⊕ σ, part (E x) ≠ part (E y) → ∀ b, ι b = kd_Psi S g e D (x, y) →
      ∃ d, Ψ d = b := by
    intro x y hxy b hb
    refine ⟨⟨(E x, E y), hxy⟩, hι ?_⟩
    rw [hΨ, hb]
    show kd_Psi S g e D (E.symm (E x), E.symm (E y)) = _
    rw [E.symm_apply_apply, E.symm_apply_apply]
  have hBC : ∀ {s u : σ} {b : Fin m} {c : Fin n}, e s = .inl b → e u = .inr c →
      part (E (.inr s)) ≠ part (E (.inr u)) := by
    intro s u b c h1 h2
    rw [hE, diag_P_B e f h1, diag_P_C e f h2]; decide
  rintro (⟨s, hs⟩ | ⟨b, c⟩)
  · obtain ⟨⟨r, v⟩, -, rfl⟩ := Finset.mem_image.mp hs
    by_cases h : ∃ b c, e v = .inr c ∧ e (g r v) = .inl b ∧ D b c = r
    · obtain ⟨b, c, h1, h2, h3⟩ := h
      refine hdart (.inr (g r v)) (.inr v) (hBC h2 h1) _ ?_
      rw [kd_Psi_BC h2 h1, h3]; rfl
    · push Not at h
      refine hdart (.inl r) (.inr v) ?_ _ ?_
      · rcases hv : e v with b | c
        · rw [hE, diag_P_B e f hv, diag_P_inl]; decide
        · rw [hE, diag_P_C e f hv, diag_P_inl]; decide
      · rw [kd_Psi_row_nd (fun b c h1 h2 => h b c h1 h2)]; rfl
  · refine hdart (.inr (e.symm (.inr c))) (.inr (e.symm (.inl b))) ?_ _ ?_
    · exact (hBC (b := b) (c := c) (by simp) (by simp)).symm
    · rw [kd_Psi_CB (b := b) (c := c) (by simp) (by simp)]; rfl

end WhiteGenus
