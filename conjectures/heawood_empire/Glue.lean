import conjectures.heawood_empire.Surg

/-!
# Two copies of a border glued crosswise

`e i` and `w i` are directed borders that run from the same empire to the same empire, at different
countries.  Cut along both and glue crosswise: the two countries at their starts become one, so do the
two at their ends, and one handle appears.
-/

open Function

namespace HeawoodEmpire
namespace Darts
variable {D K L ι : Type}

/-- The four sides that are cut: `e, w` and their other sides. -/
def spec (E : Darts D) (e w : ι → D) (p : ι × Fin 4) : D :=
  match p.2 with
  | 0 => e p.1
  | 1 => w p.1
  | 2 => E.rev (e p.1)
  | 3 => E.rev (w p.1)

def sw4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
def rv4 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem sw4_sw4 (k) : sw4 (sw4 k) = k := by revert k; decide
theorem sw4_ne (k) : sw4 k ≠ k := by revert k; decide
theorem rv4_sw4 (k) : rv4 (sw4 k) = sw4 (rv4 k) := by revert k; decide
theorem rv4_ne (k) : rv4 (sw4 k) ≠ k := by revert k; decide

theorem rev_spec (E : Darts D) (e w : ι → D) (i : ι) (k : Fin 4) :
    E.rev (spec E e w (i, k)) = spec E e w (i, rv4 k) := by
  fin_cases k <;> simp [spec, rv4, E.rev_rev]

open Classical in
/-- Which side takes the place of a side. -/
noncomputable def swp (E : Darts D) (e w : ι → D) (d : D) : D :=
  if h : ∃ p, spec E e w p = d then spec E e w (h.choose.1, sw4 h.choose.2) else d

section
variable {E : Darts D} {vt : D → K} (T : Tw E vt) {e w : ι → D}
  (hi : Injective fun p : ι × Fin 4 => vt (spec E e w p))
include hi

theorem spec_inj : Injective (spec E e w) := fun _ _ h => hi (congrArg vt h)

theorem swp_spec (i k) : swp E e w (spec E e w (i, k)) = spec E e w (i, sw4 k) := by
  classical
  have h : ∃ p, spec E e w p = spec E e w (i, k) := ⟨_, rfl⟩
  have h2 : h.choose = (i, k) := spec_inj hi h.choose_spec
  rw [swp, dite_eq_left h, h2]

omit hi in
theorem swp_out {d : D} (h : ∀ p, spec E e w p ≠ d) : swp E e w d = d := by
  classical
  rw [swp, dite_eq_right (by push Not; exact h)]

theorem swp_swp (d : D) : swp E e w (swp E e w d) = d := by
  by_cases h : ∃ p, spec E e w p = d
  · obtain ⟨⟨i, k⟩, rfl⟩ := h
    rw [swp_spec hi, swp_spec hi, sw4_sw4]
  · push Not at h
    rw [swp_out h, swp_out h]

theorem rev_swp (d : D) : E.rev (swp E e w d) = swp E e w (E.rev d) := by
  by_cases h : ∃ p, spec E e w p = d
  · obtain ⟨⟨i, k⟩, rfl⟩ := h
    rw [swp_spec hi, rev_spec, rev_spec, swp_spec hi, rv4_sw4]
  · push Not at h
    rw [swp_out h, swp_out]
    rintro ⟨i, k⟩ h2
    refine h (i, rv4 k) ?_
    rw [← rev_spec, h2, E.rev_rev]

variable [Fintype D]

include T in
/-- What is constant round the new countries was constant round the old ones. -/
theorem glue_inv {g : D → Prop} (hg : ∀ d, g (E.rev (swp E e w d)) = g (E.nxt d)) (d : D) :
    g (E.rev d) = g (E.nxt d) := by
  classical
  -- `φ` turns round a country
  let φ : D → D := fun x => E.nxt (E.rev x)
  have φi : Injective φ := fun a b h => by
    have := E.nxt_inj h
    rw [← E.rev_rev a, this, E.rev_rev]
  have φv : ∀ x, vt (φ x) = vt x := fun x => by
    change vt (E.nxt (E.rev x)) = vt x
    rw [← T.hv, E.rev_rev]
  -- away from the cut sides nothing changes
  have h1 : ∀ x, (∀ p, spec E e w p ≠ x) → g x = g (φ x) := fun x hx => by
    have := hg (E.rev x)
    rw [swp_out, E.rev_rev] at this
    · exact this
    · rintro ⟨i, k⟩ h2
      refine hx (i, rv4 k) ?_
      rw [← rev_spec, h2, E.rev_rev]
  -- each country has at most one cut side, so it is all right there too
  have h2 : ∀ x, g x = g (φ x) := by
    intro x
    by_contra hne
    have hx : ∃ p, spec E e w p = x := by
      by_contra h
      push Not at h
      exact hne (h1 x h)
    obtain ⟨p, rfl⟩ := hx
    have h3 : ∀ y, vt y = vt (spec E e w p) → y ≠ spec E e w p → g y = g (φ y) := by
      intro y hy hn
      refine h1 y fun q hq => hn ?_
      rw [← hq] at hy ⊢
      rw [hi hy]
    let F := Finset.univ.filter fun y => vt y = vt (spec E e w p)
    have h4 : ∑ y ∈ F, (if g (φ y) then (1 : ℤ) else 0) = ∑ y ∈ F, if g y then (1 : ℤ) else 0 := by
      refine Finset.sum_bijective φ (Finite.injective_iff_bijective.1 φi) (fun y => ?_) fun y _ => rfl
      simp [F, φv]
    have h5 : ∑ y ∈ F, ((if g (φ y) then (1 : ℤ) else 0) - if g y then (1 : ℤ) else 0) =
        (if g (φ (spec E e w p)) then (1 : ℤ) else 0) - if g (spec E e w p) then (1 : ℤ) else 0 := by
      refine Finset.sum_eq_single_of_mem _ (by simp [F]) fun y hy hn => ?_
      rw [h3 y (by simpa [F] using hy) hn, sub_self]
    rw [Finset.sum_sub_distrib] at h5
    have h6 : (if g (φ (spec E e w p)) then (1 : ℤ) else 0) = if g (spec E e w p) then (1 : ℤ) else 0 := by
      linarith
    by_cases a : g (φ (spec E e w p)) <;> by_cases b : g (spec E e w p) <;> simp [a, b] at h6 hne
  have := h2 (E.rev d)
  rwa [show φ (E.rev d) = E.nxt d from by simp [φ, E.rev_rev]] at this

/-- The glued map. -/
noncomputable def glue (T : Tw E vt) (hi : Injective fun p : ι × Fin 4 => vt (spec E e w p)) : Darts D where
  nxt := E.nxt
  nxt3 := E.nxt3
  nxt_ne := E.nxt_ne
  rev := fun d => E.rev (swp E e w d)
  rev_rev := fun d => by rw [← rev_swp hi, swp_swp hi, E.rev_rev]
  rev_ne := fun d => by
    by_cases h : ∃ p, spec E e w p = d
    · obtain ⟨⟨i, k⟩, rfl⟩ := h
      rw [swp_spec hi, rev_spec]
      intro h
      exact rv4_ne k (congrArg Prod.snd (spec_inj hi h))
    · push Not at h
      rw [swp_out h]; exact E.rev_ne d
  tw := fun _ => false
  tw_rev := fun _ => rfl
  root := E.root
  conn := fun g h1 h2 => E.conn g h1 fun d => by
    exact (glue_inv T hi (g := g) (fun d => (h2 d).trans (h1 d).symm) d).trans (h1 d)

theorem glue_tw [DecidableEq K] (π : K → L) (hs : Surjective π)
    (h0 : ∀ i, π (vt (e i)) = π (vt (w i)) ∧ π (vt (E.rev (e i))) = π (vt (E.rev (w i))))
    (h1 : ∀ x y, π x = π y → x = y ∨ ∃ i k, x = vt (spec E e w (i, k)) ∧ y = vt (spec E e w (i, sw4 k))) :
    Tw (glue T hi) fun d => π (vt d) := by
  have h2 : ∀ i k, π (vt (spec E e w (i, sw4 k))) = π (vt (spec E e w (i, k))) := by
    intro i k
    obtain ⟨a, b⟩ := h0 i
    fin_cases k <;> simp [spec, sw4, a, b]
  refine ⟨fun _ => rfl, fun d => ?_, hs.comp T.sur, fun g hg d d' h => ?_⟩
  · change π (vt (E.rev (swp E e w d))) = π (vt (E.nxt d))
    rw [← T.hv]
    by_cases h : ∃ p, spec E e w p = d
    · obtain ⟨⟨i, k⟩, rfl⟩ := h
      rw [swp_spec hi, rev_spec, rev_spec, rv4_sw4, h2]
    · push Not at h
      rw [swp_out h]
  · have h3 := T.sep g fun d => glue_inv T hi hg d
    rcases h1 _ _ h with h | ⟨i, k, h, h'⟩
    · exact h3 _ _ h
    · rw [h3 _ _ h, h3 _ _ h']
      have h4 := hg (E.rev (spec E e w (i, sw4 k)))
      change g (E.rev (swp E e w (E.rev _))) = g (E.nxt (E.rev _)) at h4
      rw [rev_swp hi, E.rev_rev, swp_spec hi, sw4_sw4] at h4
      have h5 : g (E.nxt (E.rev (spec E e w (i, sw4 k)))) = g (spec E e w (i, sw4 k)) :=
        h3 _ _ (by rw [← T.hv, E.rev_rev])
      exact h4.trans h5
end

end Darts
end HeawoodEmpire
