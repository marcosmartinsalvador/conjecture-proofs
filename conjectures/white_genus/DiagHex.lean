import conjectures.white_genus.DiagLocal

/-!
# Diagonals for a row system with one hexagonal face

PROOF.md, section 8 ("Use a single triple of steps `u → v → w → u` as one hexagonal face …
We need no diagonal in this face"). When `(l - 2)(m + n - 2) ≡ 3 (mod 4)` no good row system
with `l` rows exists; the substitute has one hexagonal face and quadrangles otherwise.

**Setting.** `S` is a row system in which every row is one cycle (`hac`) and the rows around
every symbol form one cycle (`hmc`). Three rows `r₁, r₂, r₃` (distinct) and three symbols
`u, v, w` form the hexagonal face `u, r₁, v, r₂, w, r₃`: the row `r₁` has the step `u → v`,
`r₂` has `v → w`, `r₃` has `w → u`, and around `v` the row `r₁` is followed by `r₂`, around `w`
the row `r₂` by `r₃`, around `u` the row `r₃` by `r₁` (`hex1`, `hex2`, `hex3`). The
quadrangle rule (`d1_Q`, `Split.lean`) holds at every `(r, x)` other than the three corners
`(r₁, v)`, `(r₂, w)`, `(r₃, u)` (`hq`). The symbols are split into `B` and `C` by `e`, and
`D b c` is a row in which `b` is immediately followed by `c` (`hD`), chosen so that the
quadrangle rule holds at `(D b c, c)` (`hDq`): so no step of the hexagon is used for a
diagonal.

**Rotations.** `diag_rot S e D`, exactly as in `diagonals` and `diagonals1`.

**Faces.** `d1_face_row` gives a triangle or a quadrangle for every dart `(row r, x)` at which
the quadrangle rule holds; the faces through two symbols are triangles as in `d1_face_BC1`,
`d1_face_BC2`, which only use the quadrangle rule at `(D b c, c)`. The three corners lie on

`(r₁, v) → (v, r₂) → (r₂, w) → (w, r₃) → (r₃, u) → (u, r₁) → (r₁, v)`,

a hexagon with three darts that start at a row: weight `3`. `faces_tight_exc` (`Tight.lean`)
gives `2 F + 1 = l (m + n) + 2 m n`.
(Tested by machine on 55 systems of section 8.)

**Proof layout.** `hex_corner`: around a hexagon corner a row is followed by its mate (no
diagonal sits there, because the quadrangle rule fails at the corner while `hDq` holds at
every diagonal). The rotation system is `dl_R` (`DiagLocal.lean`) for `diag_rot S e D`;
cyclicity at the symbols comes from `dl_cycB`, `dl_cycC`, the faces through two symbols from
`dl_face_BC1`, `dl_face_BC2`.
-/

namespace WhiteGenus

open Function

/-- At a corner of the hexagon no diagonal is drawn: around `v` the row `ra` is followed by
its mate `rb`. -/
theorem hex_corner {ρ σ : Type} [DecidableEq ρ] {m n : ℕ} (S : Sys ρ σ)
    (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hDq : ∀ b c, d1_Q S (D b c) (e.symm (Sum.inr c)))
    {ra rb rc rd : ρ} {v w u : σ}
    (h1 : S.mate ra v = rb) (h2 : S.a rb v = w) (h3 : S.mate rb w = rc) (h4 : S.a rc w = u)
    (h5 : S.mate rc u = rd) (hne1 : rd ≠ rb) (hne2 : rc ≠ ra) :
    diag_rot S e D (.inr v) (.inl ra) = .inl rb := by
  rcases hv : e v with b | c
  · refine diag_rot_B_nd S e D hv h1 h2 (fun c hc hDc => ?_)
    have := hDq b c
    rw [← hc, e.symm_apply_apply, hDc] at this
    have h := this.1
    rw [h3, h4, h5] at h
    exact hne1 h
  · refine diag_rot_C_nd S e D hv h1 h2 (fun b hb hDb => ?_)
    have := hDq b c
    rw [← hv, e.symm_apply_apply, hDb] at this
    have h := this.1
    rw [h1, h2, h3] at h
    exact hne2 h

/-- Diagonals for a row system with one hexagonal face: half a face fewer than for a good
system. -/
theorem diagonalsHex {ρ σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {l m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hl1 : 1 ≤ l) (hl : Fintype.card ρ = l)
    (S : Sys ρ σ)
    (hac : ∀ (r : ρ) (x y : σ), ∃ i : ℕ, (S.a r)^[i] x = y)
    (hmc : ∀ (x : σ) (r t : ρ), ∃ i : ℕ, (fun z => S.mate z x)^[i] r = t)
    (r₁ r₂ r₃ : ρ) (u v w : σ) (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃) (h31 : r₃ ≠ r₁)
    (hex1 : S.mate r₁ v = r₂ ∧ S.a r₂ v = w)
    (hex2 : S.mate r₂ w = r₃ ∧ S.a r₃ w = u)
    (hex3 : S.mate r₃ u = r₁ ∧ S.a r₁ u = v)
    (hq : ∀ (r : ρ) (x : σ), ¬(r = r₁ ∧ x = v) → ¬(r = r₂ ∧ x = w) → ¬(r = r₃ ∧ x = u) →
      d1_Q S r x)
    (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    (hDq : ∀ b c, d1_Q S (D b c) (e.symm (Sum.inr c))) :
    ∃ R : Rot l m n, 2 * R.faces + 1 = l * (m + n) + 2 * (m * n) := by
  set f := Fintype.equivFinOfCardEq hl
  set E := diag_E e f with hE
  have hps : ∀ x : σ, part (E (.inr x)) ≠ 0 := by
    intro x
    rcases hx : e x with b | c
    · rw [diag_P_B e f hx]; decide
    · rw [diag_P_C e f hx]; decide
  have hcyc : ∀ x y z, part (E y) ≠ part (E x) → part (E z) ≠ part (E x) →
      ∃ i, (diag_rot S e D x)^[i] y = z := by
    intro x y z hy hz
    rcases x with r | s
    · rcases y with t | u
      · exact absurd rfl hy
      rcases z with t | w
      · exact absurd rfl hz
      exact d1_cycR e D hac r u w
    · rcases hs : e s with b | c
      · rw [diag_P_B e f hs] at hy hz
        refine dl_cycB e D hD (hmc s) hs y z ?_ ?_
        · rintro u rfl
          rcases hu : e u with b' | c
          · rw [diag_P_B e f hu] at hy; exact absurd rfl hy
          · exact ⟨c, rfl⟩
        · rintro u rfl
          rcases hu : e u with b' | c
          · rw [diag_P_B e f hu] at hz; exact absurd rfl hz
          · exact ⟨c, rfl⟩
      · rw [diag_P_C e f hs] at hy hz
        refine dl_cycC e D hac hD (hmc s) hs (fun b => ?_) y z ?_ ?_
        · have := hDq b c
          rwa [← hs, e.symm_apply_apply] at this
        · rintro u rfl
          rcases hu : e u with b | c'
          · exact ⟨b, rfl⟩
          · rw [diag_P_C e f hu] at hy; exact absurd rfl hy
        · rintro u rfl
          rcases hu : e u with b | c'
          · exact ⟨b, rfl⟩
          · rw [diag_P_C e f hu] at hz; exact absurd rfl hz
  have hnbr : ∀ x y, part (E y) ≠ part (E x) → part (E (diag_rot S e D x y)) ≠ part (E x) :=
    fun x y h => diag_nbr (S := S) e D f x y h
  set R := dl_R e f (diag_rot S e D) hnbr hcyc with hR
  set N := dl_N (diag_rot S e D) with hN
  -- the hexagon
  have s1 : N (.inl r₁, .inr v) = (.inr v, .inl r₂) := by
    show (_, _) = _
    rw [hex_corner S e D hDq hex1.1 hex1.2 hex2.1 hex2.2 hex3.1 h12 h31]
  have s2 : N (.inr v, .inl r₂) = (.inl r₂, .inr w) := by
    show (_, _) = _
    rw [diag_rot_row, hex1.2]
  have s3 : N (.inl r₂, .inr w) = (.inr w, .inl r₃) := by
    show (_, _) = _
    rw [hex_corner S e D hDq hex2.1 hex2.2 hex3.1 hex3.2 hex1.1 h23 h12]
  have s4 : N (.inr w, .inl r₃) = (.inl r₃, .inr u) := by
    show (_, _) = _
    rw [diag_rot_row, hex2.2]
  have s5 : N (.inl r₃, .inr u) = (.inr u, .inl r₁) := by
    show (_, _) = _
    rw [hex_corner S e D hDq hex3.1 hex3.2 hex1.1 hex1.2 hex2.1 h31 h23]
  have s6 : N (.inr u, .inl r₁) = (.inl r₁, .inr v) := by
    show (_, _) = _
    rw [diag_rot_row, hex3.2]
  have i1 : N^[1] (.inl r₁, .inr v) = (.inr v, .inl r₂) := s1
  have i2 : N^[2] (.inl r₁, .inr v) = (.inl r₂, .inr w) := by rw [iterate_succ_apply', i1, s2]
  have i3 : N^[3] (.inl r₁, .inr v) = (.inr w, .inl r₃) := by rw [iterate_succ_apply', i2, s3]
  have i4 : N^[4] (.inl r₁, .inr v) = (.inl r₃, .inr u) := by rw [iterate_succ_apply', i3, s4]
  have i5 : N^[5] (.inl r₁, .inr v) = (.inr u, .inl r₁) := by rw [iterate_succ_apply', i4, s5]
  have i6 : N^[6] (.inl r₁, .inr v) = (.inl r₁, .inr v) := by rw [iterate_succ_apply', i5, s6]
  have hd0p : part (E (.inl r₁)) ≠ part (E (.inr v)) := by
    rw [diag_P_inl]; exact (hps v).symm
  set d₀ : Dart l m n := ⟨(E (.inl r₁), E (.inr v)), hd0p⟩ with hd₀
  have hsymm0 : (E.symm d₀.1.1, E.symm d₀.1.2) = (.inl r₁, .inr v) := by simp [hd₀]
  have hit : ∀ k, (R.next^[k] d₀).1 = Prod.map E E (N^[k] (.inl r₁, .inr v)) := by
    intro k
    rw [hR, dl_next_iter, ← hE, hsymm0]
  have hmem : ∀ (d : Dart l m n) (k : ℕ),
      (E.symm d.1.1, E.symm d.1.2) = N^[k] (.inl r₁, .inr v) → d ∈ orb R.next d₀ := by
    intro d k h
    have : R.next^[k] d₀ = d := by
      apply Subtype.ext; rw [hit, ← h]; simp
    rw [← this]; exact iterate_mem_orb _ _ _
  have h6 : R.next^[6] d₀ = d₀ := by
    rw [hR]; apply dl_period; rw [← hE, hsymm0]; exact i6
  have hEinj : Injective (Prod.map E E) := fun p q h =>
    Prod.ext (E.injective (congrArg Prod.fst h)) (E.injective (congrArg Prod.snd h))
  have hmin : ∀ j, 0 < j → j < 6 → R.next^[j] d₀ ≠ d₀ := by
    intro j hj0 hj6 h
    have h' := congrArg Subtype.val h
    rw [hit] at h'
    have h'' : N^[j] (.inl r₁, .inr v) = (.inl r₁, .inr v) := hEinj h'
    interval_cases j
    · rw [i1] at h''; simp at h''
    · rw [i2] at h''; simp at h''; exact h12 h''.1.symm
    · rw [i3] at h''; simp at h''
    · rw [i4] at h''; simp at h''; exact h31 h''.1
    · rw [i5] at h''; simp at h''
  have hwt : ∀ k, wt (R.next^[k] d₀) =
      (if part (E (N^[k] (.inl r₁, .inr v)).1) = 0 then 1 else 0) +
      (if part (E (N^[k] (.inl r₁, .inr v)).1) ≠ 0 ∧
        part (E (N^[k] (.inl r₁, .inr v)).2) ≠ 0 then 1 else 0) := by
    intro k; unfold wt; rw [hit]; rfl
  have h0 : ∑ x ∈ orb R.next d₀, wt x = 2 + 1 := by
    rw [sum_orb_eq (by norm_num) h6 hmin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hwt 0, hwt 1, hwt 2, hwt 3, hwt 4, hwt 5, i1, i2, i3, i4, i5]
    have hp0 : ∀ r, part (E (.inl r)) = 0 := fun r => diag_P_inl e f r
    simp [hp0, hps]
  refine ⟨R, faces_tight_exc hn hm hl1 R d₀ 1 h0 ?_ ?_⟩
  · intro d hd hd0
    rcases hx : E.symm d.1.1 with r | s
    · rcases hy : E.symm d.1.2 with t | x
      · exfalso; apply d.2
        rw [← E.apply_symm_apply d.1.1, ← E.apply_symm_apply d.1.2, hx, hy]; rfl
      · have hqx : d1_Q S r x := by
          refine hq r x ?_ ?_ ?_
          · rintro ⟨rfl, rfl⟩; exact hd (hmem d 0 (by rw [hx, hy]; rfl))
          · rintro ⟨rfl, rfl⟩; exact hd (hmem d 2 (by rw [hx, hy, i2]))
          · rintro ⟨rfl, rfl⟩; exact hd (hmem d 4 (by rw [hx, hy, i4]))
        rcases d1_face_row e D r x hqx with h | h
        · left; rw [hR]; apply dl_period; rw [← hE, hx, hy]; exact h
        · right; rw [hR]; apply dl_period; rw [← hE, hx, hy]; exact h
    · exfalso
      rw [← E.apply_symm_apply d.1.1, hx] at hd0
      exact hps s hd0
  · intro d _ h1 h2
    have hd := d.2
    rw [← E.apply_symm_apply d.1.1] at h1 hd
    rw [← E.apply_symm_apply d.1.2] at h2 hd
    rw [hR]
    apply dl_period
    rw [← hE]
    rcases hx : E.symm d.1.1 with r | s1
    · rw [hx] at h1; exact absurd (diag_P_inl e f r) h1
    rcases hy : E.symm d.1.2 with t | s2
    · rw [hy] at h2; exact absurd (diag_P_inl e f t) h2
    rw [hx, hy] at hd
    rcases hs1 : e s1 with b | c <;> rcases hs2 : e s2 with b' | c'
    · rw [diag_P_B e f hs1, diag_P_B e f hs2] at hd; exact absurd rfl hd
    · exact dl_face_BC1 hac hDq hD hs1 hs2
    · exact dl_face_BC2 hac hDq hD hs1 hs2
    · rw [diag_P_C e f hs1, diag_P_C e f hs2] at hd; exact absurd rfl hd

end WhiteGenus
