import conjectures.white_genus.DiagLocal

/-!
# Diagonals for a row system that is split at a symbol of `C`

PROOF.md, section 8 ("This proves the bound for `l = m` by joining the closing link as in
Section 1"). `diagonals1` (`Split.lean`) joins the two cycles of a split system at a symbol
`v₀` of `B` whose two faces carry no diagonal. In section 8 the split symbol is a mark, a
symbol of `C`, and every face at a mark carries a diagonal. This file does the join there.

**Setting.** `S` is split at `v₀` (`Sys.Split`, so the quadrangle rule holds everywhere and
only the rows around `v₀` form two cycles, through `X` and through `Y`). The symbols are
split into `B` and `C` by `e`, with `e v₀ = inr c₀`, and `D b c` is a row in which `b` is
immediately followed by `c` (`hD`), as in `diagonals`. Let `b₁, b₂ ∈ B` be such that the row
`r₁ = D b₁ c₀` lies in the cycle of `X` and `r₂ = D b₂ c₀` in the cycle of `Y`. Write
`wᵢ = e.symm (inl bᵢ)` (so `S.a rᵢ wᵢ = v₀`) and `tᵢ = S.mate rᵢ v₀` (so `S.a tᵢ v₀ = wᵢ` and
`S.mate tᵢ wᵢ = rᵢ` by the quadrangle rule).

**Rotations.** Let `T = d1_plus S v₀ r₁ r₂` (`Split.lean`: `S` with the successors of `r₁`
and `r₂` around `v₀` interchanged; around `v₀` its rows form one cycle). Take the rotations
of `Diag.lean` computed in `S`, except that a symbol followed around a symbol is computed in
`T`:

`rot x y = diag_rot T e D x y` if `x = inr s`, `y = inr u`, and `diag_rot S e D x y` otherwise.

The only values that differ from `diag_rot S e D`: around `v₀`, the symbol `w₁` is followed by
the row `t₂` (not `t₁`) and `w₂` by `t₁` (not `t₂`). Around `v₀` the old rotation has two
cycles `…, r, [b], S.mate r v₀, …` (a row, then the symbol `b` with `D b c₀ = r` if there is
one, then the next row); the new one goes `…, r₁, w₁, t₂, …, r₂, w₂, t₁, …`: one cycle, the
cycle of `T` with the same symbols inserted.

**Faces.** Let `N = diag_N S e D` and `N'` the same map for the new rotations. `N` satisfies
the conclusions of `d1_face_row`, `d1_face_BC1`, `d1_face_BC2` for `S` itself (every face is a
triangle or a quadrangle), and `N' p = N p` except at the two darts `d₁ = (inr w₁, inr v₀)`
and `d₂ = (inr w₂, inr v₀)`, where `N' d₁ = N d₂ = (inr v₀, inl t₂)` and
`N' d₂ = N d₁ = (inr v₀, inl t₁)`. The two triangles of `N` through `d₁` and `d₂`,

`(w₁, v₀) → (v₀, t₁) → (t₁, w₁)` and `(w₂, v₀) → (v₀, t₂) → (t₂, w₂)`,

become one hexagon of `N'`:

`(w₁, v₀) → (v₀, t₂) → (t₂, w₂) → (w₂, v₀) → (v₀, t₁) → (t₁, w₁) → (w₁, v₀)`.

Its weight is `4` (two darts from `B` to `C`, two darts that start at a row). Every other face
of `N'` is a face of `N` that avoids `d₁` and `d₂`, so `faces_tight1` gives
`2 F + 2 = l (m + n) + 2 m n`.
(Tested by machine on 64 split systems of section 8.)

**Proof layout.** `sc_rot` is the rotation above; `sc_one_cycle` joins the two cycles around
`v₀` (as in `diagonals1`), `sc_cyc0` shows that the new rotation around `v₀` is one cycle, and
`sc_key` shows that a face of `N` avoiding the two triangles through `d₁`, `d₂` is a face of
`N'`. The rotation system is `dl_R` (`DiagLocal.lean`).
-/

namespace WhiteGenus

open Function

/-- The rotation of `diagonals1C`: `diag_rot S e D`, except that around `v₀` the symbol `w₁`
is followed by the row `t₂` and `w₂` by `t₁`. -/
def sc_rot {ρ σ : Type} [DecidableEq ρ] [DecidableEq σ] {m n : ℕ} (S : Sys ρ σ)
    (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ) (v₀ w₁ w₂ : σ) (t₁ t₂ : ρ)
    (x y : ρ ⊕ σ) : ρ ⊕ σ :=
  if x = .inr v₀ ∧ y = .inr w₁ then .inl t₂
  else if x = .inr v₀ ∧ y = .inr w₂ then .inl t₁ else diag_rot S e D x y

section scsec

variable {ρ σ : Type} [DecidableEq ρ] [DecidableEq σ] {m n : ℕ} (S : Sys ρ σ)
  (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ) (v₀ w₁ w₂ : σ) (t₁ t₂ : ρ)

theorem sc_rot_eq {x y : ρ ⊕ σ} (h1 : ¬(x = .inr v₀ ∧ y = .inr w₁))
    (h2 : ¬(x = .inr v₀ ∧ y = .inr w₂)) :
    sc_rot S e D v₀ w₁ w₂ t₁ t₂ x y = diag_rot S e D x y := by
  unfold sc_rot; rw [if_neg h1, if_neg h2]

theorem sc_rot_1 : sc_rot S e D v₀ w₁ w₂ t₁ t₂ (.inr v₀) (.inr w₁) = .inl t₂ := by
  unfold sc_rot; rw [if_pos ⟨rfl, rfl⟩]

theorem sc_rot_2 (h : w₁ ≠ w₂) :
    sc_rot S e D v₀ w₁ w₂ t₁ t₂ (.inr v₀) (.inr w₂) = .inl t₁ := by
  unfold sc_rot
  rw [if_neg (fun h' => h (Sum.inr_injective h'.2).symm), if_pos ⟨rfl, rfl⟩]

end scsec

/-- Two maps `N`, `N'` that agree off `d₁`, `d₂`, where `N` has the triangles
`d₁, a₁, b₁` and `d₂, a₂, b₂`: an `N`-cycle that avoids these six points is an `N'`-cycle. -/
theorem sc_key {α : Type} (N N' : α → α) (d₁ d₂ a₁ b₁ a₂ b₂ : α)
    (hB : ∀ q, q ≠ d₁ → q ≠ d₂ → N' q = N q)
    (t1 : N d₁ = a₁) (t2 : N a₁ = b₁) (t3 : N b₁ = d₁)
    (u1 : N d₂ = a₂) (u2 : N a₂ = b₂) (u3 : N b₂ = d₂)
    (p : α) (k : ℕ) (hk : N^[k] p = p)
    (hp : p ≠ d₁ ∧ p ≠ a₁ ∧ p ≠ b₁ ∧ p ≠ d₂ ∧ p ≠ a₂ ∧ p ≠ b₂) : N'^[k] p = p := by
  by_cases h : ∀ j, j < k → ¬(N^[j] p = d₁ ∨ N^[j] p = d₂)
  · rw [dl_agree N N' (fun q => q = d₁ ∨ q = d₂) (fun q hq => hB q (fun h => hq (Or.inl h))
      (fun h => hq (Or.inr h))) p k h, hk]
  · exfalso
    push Not at h
    obtain ⟨j, hj, hjd⟩ := h
    have hback : N^[k - j] (N^[j] p) = p := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, hk]
    have tri1 : ∀ q, N^[q] d₁ = d₁ ∨ N^[q] d₁ = a₁ ∨ N^[q] d₁ = b₁ := by
      intro q
      induction q with
      | zero => left; rfl
      | succ q ih =>
        rw [iterate_succ_apply']
        rcases ih with h | h | h <;> rw [h]
        · right; left; exact t1
        · right; right; exact t2
        · left; exact t3
    have tri2 : ∀ q, N^[q] d₂ = d₂ ∨ N^[q] d₂ = a₂ ∨ N^[q] d₂ = b₂ := by
      intro q
      induction q with
      | zero => left; rfl
      | succ q ih =>
        rw [iterate_succ_apply']
        rcases ih with h | h | h <;> rw [h]
        · right; left; exact u1
        · right; right; exact u2
        · left; exact u3
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hp
    rcases hjd with h | h
    · rw [h] at hback
      rcases tri1 (k - j) with h' | h' | h' <;> rw [h'] at hback
      · exact n1 hback.symm
      · exact n2 hback.symm
      · exact n3 hback.symm
    · rw [h] at hback
      rcases tri2 (k - j) with h' | h' | h' <;> rw [h'] at hback
      · exact n4 hback.symm
      · exact n5 hback.symm
      · exact n6 hback.symm

/-- The two cycles around `v₀` are joined by interchanging the successors of `r₁` and `r₂`. -/
theorem sc_one_cycle {ρ σ : Type} [Fintype ρ] [DecidableEq ρ] (S : Sys ρ σ) (v₀ : σ)
    (X Y : ρ) (hS : S.Split v₀ X Y) (r₁ r₂ : ρ)
    (h₁ : ∃ i : ℕ, (fun x => S.mate x v₀)^[i] X = r₁)
    (h₂ : ∃ i : ℕ, (fun x => S.mate x v₀)^[i] Y = r₂) :
    r₁ ≠ r₂ ∧ ∀ r t : ρ, ∃ i : ℕ, (fun x => S.mate (Equiv.swap r₁ r₂ x) v₀)^[i] r = t := by
  have hminj : ∀ v, Injective (fun x => S.mate x v) := by
    intro v r r' h
    have h' : S.mate r v = S.mate r' v := h
    have q := (hS.quad r v).1
    have q' := (hS.quad r' v).1
    rw [h'] at q
    exact q.symm.trans q'
  set f0 := fun x => S.mate x v₀ with hf0
  have notAB : ∀ r, (∃ i, f0^[i] X = r) → (∃ i, f0^[i] Y = r) → False := by
    intro r hX hY
    obtain ⟨i, hi⟩ := d1_trans hX (d1_symm (hminj v₀) hY)
    exact hS.sep i hi
  have hr12 : r₁ ≠ r₂ := by
    intro h; subst h; exact notAB _ h₁ h₂
  set g := fun x => S.mate (Equiv.swap r₁ r₂ x) v₀ with hg
  have hginj : Injective g := (hminj v₀).comp (Equiv.injective _)
  have hfg : ∀ x, x ≠ r₁ → x ≠ r₂ → g x = f0 x := fun x h1 h2 => by
    simp [hg, hf0, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hT2 : g r₂ = S.mate r₁ v₀ := by simp [hg]
  have hXt₁ : ∃ i, f0^[i] X = S.mate r₁ v₀ := d1_trans h₁ ⟨1, rfl⟩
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
  have c21 : ∃ i, g^[i] r₂ = r₁ := d1_trans ⟨1, hT2⟩ (cA _ hXt₁)
  have call : ∀ r, ∃ i, g^[i] r = r₁ := by
    intro r
    rcases hS.mcyc₀ r with h | h
    · exact cA r h
    · exact d1_trans (cB r h) c21
  exact ⟨hr12, fun r t => d1_trans (call r) (d1_symm hginj (call t))⟩

/-- Around `v₀` the new rotation is one cycle (on the rows and the symbols of `B`). -/
theorem sc_cyc0 {ρ σ : Type} [Fintype ρ] [DecidableEq ρ] [DecidableEq σ] [Finite σ] {m n : ℕ}
    (S : Sys ρ σ) (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hac : ∀ (r : ρ) (u v : σ), ∃ i : ℕ, (S.a r)^[i] u = v)
    (hQ : ∀ r v, d1_Q S r v)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    {v₀ : σ} {c₀ : Fin n} (hv : e v₀ = .inr c₀) {b₁ b₂ : Fin m}
    {w₁ w₂ : σ} (hw₁ : e w₁ = .inl b₁) (hw₂ : e w₂ = .inl b₂) (hw12 : w₁ ≠ w₂)
    {t₁ t₂ : ρ} (ht₁ : S.mate (D b₁ c₀) v₀ = t₁) (ht₂ : S.mate (D b₂ c₀) v₀ = t₂)
    (hone : ∀ r t : ρ, ∃ i : ℕ,
      (fun x => S.mate (Equiv.swap (D b₁ c₀) (D b₂ c₀) x) v₀)^[i] r = t)
    (y z : ρ ⊕ σ)
    (hy : ∀ u, y = .inr u → ∃ b, e u = .inl b) (hz : ∀ u, z = .inr u → ∃ b, e u = .inl b) :
    ∃ i, (sc_rot S e D v₀ w₁ w₂ t₁ t₂ (.inr v₀))^[i] y = z := by
  set g := sc_rot S e D v₀ w₁ w₂ t₁ t₂ (.inr v₀) with hg
  set gT := fun x => S.mate (Equiv.swap (D b₁ c₀) (D b₂ c₀) x) v₀ with hgT
  have gl : ∀ t, g (.inl t) = diag_rot S e D (.inr v₀) (.inl t) := fun t =>
    sc_rot_eq S e D v₀ w₁ w₂ t₁ t₂ (by simp) (by simp)
  have hv' : e.symm (Sum.inr c₀) = v₀ := by rw [← hv, e.symm_apply_apply]
  have har : ∀ b, S.a (D b c₀) (e.symm (Sum.inl b)) = v₀ := fun b => by rw [hD, hv']
  have hback : ∀ b, S.a (S.mate (D b c₀) v₀) v₀ = e.symm (Sum.inl b) := fun b =>
    d1_back hac (hQ _ _) (har b)
  have hw₁' : e.symm (Sum.inl b₁) = w₁ := by rw [← hw₁, e.symm_apply_apply]
  have hw₂' : e.symm (Sum.inl b₂) = w₂ := by rw [← hw₂, e.symm_apply_apply]
  have step : ∀ t, ∃ j, g^[j] (.inl t) = .inl (gT t) := by
    intro t
    by_cases h1 : t = D b₁ c₀
    · rw [h1]
      have hgt : gT (D b₁ c₀) = t₂ := by simp [hgT, ht₂]
      rw [hgt]
      refine ⟨2, ?_⟩
      show g (g _) = _
      rw [gl, diag_rot_C_diag S e D hv ht₁ ((ht₁ ▸ hback b₁).trans hw₁') hw₁ rfl, hg,
        sc_rot_1]
    by_cases h2 : t = D b₂ c₀
    · rw [h2]
      have hgt : gT (D b₂ c₀) = t₁ := by simp [hgT, ht₁]
      rw [hgt]
      refine ⟨2, ?_⟩
      show g (g _) = _
      rw [gl, diag_rot_C_diag S e D hv ht₂ ((ht₂ ▸ hback b₂).trans hw₂') hw₂ rfl, hg,
        sc_rot_2 S e D v₀ w₁ w₂ t₁ t₂ hw12]
    have hgt : gT t = S.mate t v₀ := by
      simp [hgT, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hgt]
    by_cases hd : ∃ b, e (S.a (S.mate t v₀) v₀) = .inl b ∧ D b c₀ = t
    · obtain ⟨b, hb, hDb⟩ := hd
      have hn1 : S.a (S.mate t v₀) v₀ ≠ w₁ := by
        intro h; rw [h, hw₁] at hb; cases hb; exact h1 hDb.symm
      have hn2 : S.a (S.mate t v₀) v₀ ≠ w₂ := by
        intro h; rw [h, hw₂] at hb; cases hb; exact h2 hDb.symm
      refine ⟨2, ?_⟩
      show g (g _) = _
      rw [gl, diag_rot_C_diag S e D hv rfl rfl hb hDb, hg,
        sc_rot_eq S e D v₀ w₁ w₂ t₁ t₂ (fun h => hn1 (Sum.inr_injective h.2))
          (fun h => hn2 (Sum.inr_injective h.2)),
        diag_rot_CB S e D hv hb, hDb]
    · push Not at hd
      exact ⟨1, by show g _ = _; rw [gl, diag_rot_C_nd S e D hv rfl rfl hd]⟩
  have multi : ∀ i t, ∃ j, g^[j] (.inl t) = .inl (gT^[i] t) := by
    intro i
    induction i with
    | zero => intro t; exact ⟨0, rfl⟩
    | succ i ih =>
      intro t
      obtain ⟨j1, h1⟩ := step t
      obtain ⟨j2, h2⟩ := ih (gT t)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ t j, g^[j] y = .inl t := by
    rcases y with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨b, hb⟩ := hy u rfl
      by_cases h1 : u = w₁
      · subst h1; exact ⟨t₂, 1, sc_rot_1 S e D v₀ u w₂ t₁ t₂⟩
      by_cases h2 : u = w₂
      · subst h2; exact ⟨t₁, 1, sc_rot_2 S e D v₀ w₁ u t₁ t₂ hw12⟩
      refine ⟨S.mate (D b c₀) v₀, 1, ?_⟩
      show g _ = _
      rw [hg, sc_rot_eq S e D v₀ w₁ w₂ t₁ t₂ (fun h => h1 (Sum.inr_injective h.2))
        (fun h => h2 (Sum.inr_injective h.2)), diag_rot_CB S e D hv hb]
  have hto : ∃ t j, g^[j] (.inl t) = z := by
    rcases z with t | u
    · exact ⟨t, 0, rfl⟩
    · obtain ⟨b, hb⟩ := hz u rfl
      have hu' : e.symm (Sum.inl b) = u := by rw [← hb, e.symm_apply_apply]
      exact ⟨D b c₀, 1, by
        show g _ = _
        rw [gl, diag_rot_C_diag S e D hv rfl ((hback b).trans hu') hb rfl]⟩
  obtain ⟨t1, j1, h1⟩ := hfrom
  obtain ⟨t2, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := hone t1 t2
  obtain ⟨j2, h2⟩ := multi i t1
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

/-- Diagonals for a system split at a symbol of `C`: one face fewer than for a good system. -/
theorem diagonals1C {ρ σ : Type} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {l m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hl1 : 1 ≤ l) (hl : Fintype.card ρ = l)
    (S : Sys ρ σ) (v₀ : σ) (X Y : ρ) (hS : S.Split v₀ X Y)
    (e : σ ≃ Fin m ⊕ Fin n) (D : Fin m → Fin n → ρ)
    (hD : ∀ b c, S.a (D b c) (e.symm (Sum.inl b)) = e.symm (Sum.inr c))
    (c₀ : Fin n) (hv : e v₀ = Sum.inr c₀) (b₁ b₂ : Fin m)
    (h₁ : ∃ i : ℕ, (fun x => S.mate x v₀)^[i] X = D b₁ c₀)
    (h₂ : ∃ i : ℕ, (fun x => S.mate x v₀)^[i] Y = D b₂ c₀) :
    ∃ R : Rot l m n, 2 * R.faces + 2 = l * (m + n) + 2 * (m * n) := by
  have hQ : ∀ r v, d1_Q S r v := hS.quad
  obtain ⟨hr12, hone⟩ := sc_one_cycle S v₀ X Y hS (D b₁ c₀) (D b₂ c₀) h₁ h₂
  set r₁ := D b₁ c₀ with hr₁
  set r₂ := D b₂ c₀ with hr₂
  set w₁ := e.symm (Sum.inl b₁) with hw₁
  set w₂ := e.symm (Sum.inl b₂) with hw₂
  set t₁ := S.mate r₁ v₀ with ht₁
  set t₂ := S.mate r₂ v₀ with ht₂
  have hw₁e : e w₁ = .inl b₁ := by simp [hw₁]
  have hw₂e : e w₂ = .inl b₂ := by simp [hw₂]
  have hw12 : w₁ ≠ w₂ := by
    intro h
    have h' := hw₁e
    rw [h, hw₂e] at h'
    cases h'
    exact hr12 rfl
  have hv' : e.symm (Sum.inr c₀) = v₀ := by rw [← hv, e.symm_apply_apply]
  have ha1 : S.a r₁ w₁ = v₀ := by rw [hr₁, hw₁, hD, hv']
  have ha2 : S.a r₂ w₂ = v₀ := by rw [hr₂, hw₂, hD, hv']
  have hb1 : S.a t₁ v₀ = w₁ := d1_back hS.acyc (hQ _ _) ha1
  have hb2 : S.a t₂ v₀ = w₂ := d1_back hS.acyc (hQ _ _) ha2
  have hm1 : S.mate t₁ w₁ = r₁ := d1_back2 hS.acyc (hQ _ _) ha1
  have hm2 : S.mate t₂ w₂ = r₂ := d1_back2 hS.acyc (hQ _ _) ha2
  have hw1v : w₁ ≠ v₀ := by intro h; rw [h, hv] at hw₁e; cases hw₁e
  have hw2v : w₂ ≠ v₀ := by intro h; rw [h, hv] at hw₂e; cases hw₂e
  -- the rotation system
  set f := Fintype.equivFinOfCardEq hl
  set E := diag_E e f with hE
  have hps : ∀ x : σ, part (E (.inr x)) ≠ 0 := by
    intro x
    rcases hx : e x with b | c
    · rw [diag_P_B e f hx]; decide
    · rw [diag_P_C e f hx]; decide
  have hp0 : ∀ r, part (E (.inl r)) = 0 := fun r => diag_P_inl e f r
  set rot := sc_rot S e D v₀ w₁ w₂ t₁ t₂ with hrot
  have hnbr : ∀ x y, part (E y) ≠ part (E x) → part (E (rot x y)) ≠ part (E x) := by
    intro x y h
    rw [hrot]
    unfold sc_rot
    split_ifs with h1 h2
    · rw [h1.1, hp0]; exact (hps v₀).symm
    · rw [h2.1, hp0]; exact (hps v₀).symm
    · exact diag_nbr (S := S) e D f x y h
  have hcyc : ∀ x y z, part (E y) ≠ part (E x) → part (E z) ≠ part (E x) →
      ∃ i, (rot x)^[i] y = z := by
    intro x y z hy hz
    rcases x with r | s
    · have hfun : rot (.inl r) = diag_rot S e D (.inl r) :=
        funext fun y => sc_rot_eq S e D v₀ w₁ w₂ t₁ t₂ (by simp) (by simp)
      rw [hfun]
      rcases y with t | u
      · exact absurd rfl hy
      rcases z with t | w
      · exact absurd rfl hz
      exact d1_cycR e D hS.acyc r u w
    · by_cases hs0 : s = v₀
      · rw [hs0] at hy hz ⊢
        rw [diag_P_C e f hv] at hy hz
        refine sc_cyc0 S e D hS.acyc hQ hD hv hw₁e hw₂e hw12 ht₁.symm ht₂.symm hone y z ?_ ?_
        · rintro u rfl
          rcases hu : e u with b | c'
          · exact ⟨b, rfl⟩
          · rw [diag_P_C e f hu] at hy; exact absurd rfl hy
        · rintro u rfl
          rcases hu : e u with b | c'
          · exact ⟨b, rfl⟩
          · rw [diag_P_C e f hu] at hz; exact absurd rfl hz
      · have hfun : rot (.inr s) = diag_rot S e D (.inr s) :=
          funext fun y => sc_rot_eq S e D v₀ w₁ w₂ t₁ t₂
            (fun h => hs0 (Sum.inr_injective h.1)) (fun h => hs0 (Sum.inr_injective h.1))
        rw [hfun]
        rcases hs : e s with b | c
        · rw [diag_P_B e f hs] at hy hz
          refine dl_cycB e D hD (hS.mcyc s hs0) hs y z ?_ ?_
          · rintro u rfl
            rcases hu : e u with b' | c
            · rw [diag_P_B e f hu] at hy; exact absurd rfl hy
            · exact ⟨c, rfl⟩
          · rintro u rfl
            rcases hu : e u with b' | c
            · rw [diag_P_B e f hu] at hz; exact absurd rfl hz
            · exact ⟨c, rfl⟩
        · rw [diag_P_C e f hs] at hy hz
          refine dl_cycC e D hS.acyc hD (hS.mcyc s hs0) hs (fun b => hQ _ _) y z ?_ ?_
          · rintro u rfl
            rcases hu : e u with b | c'
            · exact ⟨b, rfl⟩
            · rw [diag_P_C e f hu] at hy; exact absurd rfl hy
          · rintro u rfl
            rcases hu : e u with b | c'
            · exact ⟨b, rfl⟩
            · rw [diag_P_C e f hu] at hz; exact absurd rfl hz
  set R := dl_R e f rot hnbr hcyc with hR
  set N := diag_N S e D with hN
  set N' := dl_N rot with hN'
  have hN'v : ∀ a b, N' (a, b) = (b, rot b a) := fun _ _ => rfl
  have hNv : ∀ a b, N (a, b) = (b, diag_rot S e D b a) := fun _ _ => rfl
  -- the two triangles of `N`
  have t1 : N (.inr w₁, .inr v₀) = (.inr v₀, .inl t₁) := by
    rw [hNv, diag_rot_CB S e D hv hw₁e]
  have t2 : N (.inr v₀, .inl t₁) = (.inl t₁, .inr w₁) := by
    rw [hNv, diag_rot_row, hb1]
  have t3 : N (.inl t₁, .inr w₁) = (.inr w₁, .inr v₀) := by
    rw [hNv, diag_rot_B_diag S e D hw₁e hm1 ha1 hv rfl]
  have u1 : N (.inr w₂, .inr v₀) = (.inr v₀, .inl t₂) := by
    rw [hNv, diag_rot_CB S e D hv hw₂e]
  have u2 : N (.inr v₀, .inl t₂) = (.inl t₂, .inr w₂) := by
    rw [hNv, diag_rot_row, hb2]
  have u3 : N (.inl t₂, .inr w₂) = (.inr w₂, .inr v₀) := by
    rw [hNv, diag_rot_B_diag S e D hw₂e hm2 ha2 hv rfl]
  have hB : ∀ q, q ≠ (.inr w₁, .inr v₀) → q ≠ (.inr w₂, .inr v₀) → N' q = N q := by
    rintro ⟨q1, q2⟩ h1 h2
    rw [hN'v, hNv, hrot, sc_rot_eq S e D v₀ w₁ w₂ t₁ t₂
      (by rintro ⟨rfl, rfl⟩; exact h1 rfl) (by rintro ⟨rfl, rfl⟩; exact h2 rfl)]
  -- the hexagon of `N'`
  have x1 : N' (.inr w₁, .inr v₀) = (.inr v₀, .inl t₂) := by
    rw [hN'v, hrot, sc_rot_1]
  have x2 : N' (.inr v₀, .inl t₂) = (.inl t₂, .inr w₂) := by
    rw [hB _ (by simp) (by simp), u2]
  have x3 : N' (.inl t₂, .inr w₂) = (.inr w₂, .inr v₀) := by
    rw [hB _ (by simp) (by simp), u3]
  have x4 : N' (.inr w₂, .inr v₀) = (.inr v₀, .inl t₁) := by
    rw [hN'v, hrot, sc_rot_2 S e D v₀ w₁ w₂ t₁ t₂ hw12]
  have x5 : N' (.inr v₀, .inl t₁) = (.inl t₁, .inr w₁) := by
    rw [hB _ (by simp) (by simp), t2]
  have x6 : N' (.inl t₁, .inr w₁) = (.inr w₁, .inr v₀) := by
    rw [hB _ (by simp) (by simp), t3]
  have i1 : N'^[1] (.inr w₁, .inr v₀) = (.inr v₀, .inl t₂) := x1
  have i2 : N'^[2] (.inr w₁, .inr v₀) = (.inl t₂, .inr w₂) := by
    rw [iterate_succ_apply', i1, x2]
  have i3 : N'^[3] (.inr w₁, .inr v₀) = (.inr w₂, .inr v₀) := by
    rw [iterate_succ_apply', i2, x3]
  have i4 : N'^[4] (.inr w₁, .inr v₀) = (.inr v₀, .inl t₁) := by
    rw [iterate_succ_apply', i3, x4]
  have i5 : N'^[5] (.inr w₁, .inr v₀) = (.inl t₁, .inr w₁) := by
    rw [iterate_succ_apply', i4, x5]
  have i6 : N'^[6] (.inr w₁, .inr v₀) = (.inr w₁, .inr v₀) := by
    rw [iterate_succ_apply', i5, x6]
  have hd0p : part (E (.inr w₁)) ≠ part (E (.inr v₀)) := by
    rw [diag_P_B e f hw₁e, diag_P_C e f hv]; decide
  set d₀ : Dart l m n := ⟨(E (.inr w₁), E (.inr v₀)), hd0p⟩ with hd₀
  have hsymm0 : (E.symm d₀.1.1, E.symm d₀.1.2) = (.inr w₁, .inr v₀) := by simp [hd₀]
  have hit : ∀ k, (R.next^[k] d₀).1 = Prod.map E E (N'^[k] (.inr w₁, .inr v₀)) := by
    intro k
    rw [hR, dl_next_iter, ← hE, hsymm0]
  have hmem : ∀ (d : Dart l m n) (k : ℕ),
      (E.symm d.1.1, E.symm d.1.2) = N'^[k] (.inr w₁, .inr v₀) → d ∈ orb R.next d₀ := by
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
    have h'' : N'^[j] (.inr w₁, .inr v₀) = (.inr w₁, .inr v₀) := hEinj h'
    interval_cases j
    · rw [i1] at h''; simp at h''
    · rw [i2] at h''; simp at h''
    · rw [i3] at h''; simp at h''; exact hw12 h''.symm
    · rw [i4] at h''; simp at h''
    · rw [i5] at h''; simp at h''
  have hwt : ∀ k, wt (R.next^[k] d₀) =
      (if part (E (N'^[k] (.inr w₁, .inr v₀)).1) = 0 then 1 else 0) +
      (if part (E (N'^[k] (.inr w₁, .inr v₀)).1) ≠ 0 ∧
        part (E (N'^[k] (.inr w₁, .inr v₀)).2) ≠ 0 then 1 else 0) := by
    intro k; unfold wt; rw [hit]; rfl
  have h0 : ∑ x ∈ orb R.next d₀, wt x = 4 := by
    rw [sum_orb_eq (by norm_num) h6 hmin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hwt 0, hwt 1, hwt 2, hwt 3, hwt 4, hwt 5, i1, i2, i3, i4, i5]
    simp [hp0, hps]
  -- every other face of `N'` is a face of `N`
  have hfix : ∀ d : Dart l m n, d ∉ orb R.next d₀ → ∀ k,
      N^[k] (E.symm d.1.1, E.symm d.1.2) = (E.symm d.1.1, E.symm d.1.2) →
      R.next^[k] d = d := by
    intro d hd k hk
    have hn : ∀ j, (E.symm d.1.1, E.symm d.1.2) ≠ N'^[j] (.inr w₁, .inr v₀) :=
      fun j h => hd (hmem d j h)
    rw [hR]; apply dl_period; rw [← hE]
    exact sc_key N N' _ _ _ _ _ _ hB t1 t2 t3 u1 u2 u3 _ k hk
      ⟨hn 0, fun h => hn 4 (h.trans i4.symm), fun h => hn 5 (h.trans i5.symm),
        fun h => hn 3 (h.trans i3.symm), fun h => hn 1 (h.trans i1.symm),
        fun h => hn 2 (h.trans i2.symm)⟩
  refine ⟨R, faces_tight1 hn hm hl1 R d₀ h0 ?_ ?_⟩
  · intro d hd hd0
    rcases hx : E.symm d.1.1 with r | s
    · rcases hy : E.symm d.1.2 with t | x
      · exfalso; apply d.2
        rw [← E.apply_symm_apply d.1.1, ← E.apply_symm_apply d.1.2, hx, hy]; rfl
      · rcases d1_face_row e D r x (hQ r x) with h | h
        · left; apply hfix d hd; rw [hx, hy]; exact h
        · right; apply hfix d hd; rw [hx, hy]; exact h
    · exfalso
      rw [← E.apply_symm_apply d.1.1, hx] at hd0
      exact hps s hd0
  · intro d hd h1 h2
    have hdd := d.2
    rw [← E.apply_symm_apply d.1.1] at h1 hdd
    rw [← E.apply_symm_apply d.1.2] at h2 hdd
    apply hfix d hd
    rcases hx : E.symm d.1.1 with r | s1
    · rw [hx] at h1; exact absurd (diag_P_inl e f r) h1
    rcases hy : E.symm d.1.2 with t | s2
    · rw [hy] at h2; exact absurd (diag_P_inl e f t) h2
    rw [hx, hy] at hdd
    rcases hs1 : e s1 with b | c <;> rcases hs2 : e s2 with b' | c'
    · rw [diag_P_B e f hs1, diag_P_B e f hs2] at hdd; exact absurd rfl hdd
    · exact d1_face_BC1 hS.acyc (fun r v _ _ => hQ r v) hD hs1 hs2
    · exact d1_face_BC2 hS.acyc (fun r v _ _ => hQ r v) hD hs1 hs2
    · rw [diag_P_C e f hs1, diag_P_C e f hs2] at hdd; exact absurd rfl hdd

end WhiteGenus
