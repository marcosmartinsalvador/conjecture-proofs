import conjectures.tight_triples_lift.Local

/-!
# Sevenfold: from the finite check to every edge of every ring

At ring position `I`, any three distinct labelled vertices on the groups `ρ I`, `ρ (I+1)`
(not all on one group; on the special ring: not all on `ρ (I+1)`) form a window of one of
the orders of that ring.
-/

namespace TightLift

private theorem rc_idx (t : ℕ) (τ : Template) (u j a : ℕ) (hja : j + a < 14) :
    tmplIdx t τ (7 * u + j + a) = τ.d * u + extH τ (j + a) + (t - 1) := by
  unfold tmplIdx extH
  by_cases h : j + a < 7
  · simp only [h, ↓reduceIte]
    have h1 : (7 * u + j + a) / 7 = u := by omega
    have h2 : (7 * u + j + a) % 7 = j + a := by omega
    rw [h1, h2]
  · simp only [h, ↓reduceIte]
    have h1 : (7 * u + j + a) / 7 = u + 1 := by omega
    have h2 : (7 * u + j + a) % 7 = j + a - 7 := by omega
    rw [h1, h2, Nat.mul_succ]
    omega

private theorem rc_ext (τ : Template) (j a : ℕ) (ha : a ≤ 2) :
    extH τ (j + a) = baseH τ j + locE τ j a := by
  unfold locE
  have : baseH τ j ≤ extH τ (j + a) := by
    unfold baseH
    interval_cases a <;> simp
  omega

private theorem rc_per {β : Type*} (f : ℕ → β) (t : ℕ) (hf : ∀ i, f (i + t) = f i) (x k : ℕ) :
    f (x + t * k) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]

private theorem rc_solve (t : ℕ) (ht : Odd t) (d B I : ℕ) (hd : d = 1 ∨ d = 2) :
    ∃ u k, d * u + B + (t - 1) = I + t * k := by
  obtain ⟨m, rfl⟩ := ht
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub]
  rcases hd with rfl | rfl
  · exact ⟨I + 1 + 2 * m * B, B + 1, by ring⟩
  · exact ⟨(m + 1) * (I + 1 + 2 * m * B), B + 1 + (I + 1 + 2 * m * B), by ring⟩

theorem ring_cover {G : Type*} [DecidableEq G] (t : ℕ) (ht : Odd t) (h7 : 7 ≤ t)
    (ρ : ℕ → G) (hρ : ∀ i, ρ (i + t) = ρ i) (special : Bool) (I : ℕ)
    (e0 e1 e2 : ℕ) (y0 y1 y2 : ZMod 7) (he0 : e0 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (h01 : (e0, y0) ≠ (e1, y1)) (h12 : (e1, y1) ≠ (e2, y2)) (h02 : (e0, y0) ≠ (e2, y2))
    (hv : if special = true then ¬(e0 = 1 ∧ e1 = 1 ∧ e2 = 1) else ¬(e0 = e1 ∧ e1 = e2)) :
    ∃ τ s c, Allowed special τ s c ∧ ∃ pos,
      win (tmplOrder t ρ τ s c) pos =
        {(ρ (I + e0), y0), (ρ (I + e1), y1), (ρ (I + e2), y2)} := by
  set δ : ZMod 7 := fseq t (I + 1) - fseq t I with hδdef
  have hδ : δ = 1 ∨ δ = -1 := by
    rcases fseq_step t ht h7 I with h | h
    · left; rw [hδdef, h]; ring
    · right; rw [hδdef, h]; ring
  obtain ⟨τ, s, c', hA, j, hj, hS⟩ :=
    local_cover special δ hδ e0 e1 e2 y0 y1 y2 he0 he1 he2 h01 h12 h02 hv
  have hgood : τ.Good := by
    rcases hA with h | ⟨-, h, -, -⟩
    · exact rows_good special (τ, s) h
    · exact singles_good τ h
  -- each side of the window is 0 or 1
  have hE : ∀ a, a ≤ 2 → locE τ j a ≤ 1 := by
    intro a ha
    have hmem : (locE τ j a, locY τ s c' δ j a) ∈
        ({(locE τ j 0, locY τ s c' δ j 0), (locE τ j 1, locY τ s c' δ j 1),
          (locE τ j 2, locY τ s c' δ j 2)} : Finset (ℕ × ZMod 7)) := by
      interval_cases a <;> simp
    rw [hS] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨u, k, hk⟩ := rc_solve t ht τ.d (baseH τ j) I hgood.2.2
  refine ⟨τ, s, c' - s * fseq t I, ?_, 7 * u + j, ?_⟩
  · rcases hA with h | ⟨hsp, h, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hsp, h, rfl, by ring⟩
  · have key : ∀ a, a ≤ 2 → tmplOrder t ρ τ s (c' - s * fseq t I) (7 * u + j + a) =
        (ρ (I + locE τ j a), locY τ s c' δ j a) := by
      intro a ha
      have hidx : tmplIdx t τ (7 * u + j + a) = (I + locE τ j a) + t * k := by
        rw [rc_idx t τ u j a (by omega), rc_ext τ j a ha]
        omega
      have hmod : (7 * u + j + a) % 7 = (j + a) % 7 := by omega
      have hf : fseq t (I + locE τ j a) = fseq t I + δ * ((locE τ j a : ℕ) : ZMod 7) := by
        have := hE a ha
        interval_cases (locE τ j a)
        · simp
        · rw [hδdef]; push_cast; ring
      unfold tmplOrder locY
      rw [hidx, rc_per ρ t hρ, rc_per (fseq t) t (fseq_per t), hmod, hf]
      congr 1
      ring
    have k0 := key 0 (by norm_num)
    have k1 := key 1 (by norm_num)
    have k2 := key 2 (by norm_num)
    simp only [Nat.add_zero] at k0
    unfold win
    rw [k0, k1, show 7 * u + j + 2 = 7 * u + j + 2 from rfl, k2]
    have himg := congrArg (Finset.image fun x : ℕ × ZMod 7 => (ρ (I + x.1), x.2)) hS
    simp only [Finset.image_insert, Finset.image_singleton] at himg
    exact himg

end TightLift
