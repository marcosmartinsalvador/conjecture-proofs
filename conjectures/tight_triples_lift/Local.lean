import conjectures.tight_triples_lift.Template

/-!
# Sevenfold: the finite check at one edge of a ring

A window of an order starts at some slot `j` of a block and uses the ring positions
`I + e_a` (`a = 0, 1, 2`) with `e_a ∈ {0, 1}`, where `I` is the lowest of the three. Seen
from that anchor, with `δ = f(I+1) - f(I) = ±1`, its three entries are
`(e_a, p_{j+a} + c + s δ e_a)`. The check: for each sign of `δ`, the windows of the ordinary
table give every triple of the 14 points `(e, y)` that meets both sides, and those of the
special table also give every triple inside side `0`.
-/

namespace TightLift

/-- Heights continued into the next block: `h_7 = d + h_0`, `h_8 = d + h_1`. -/
def extH (τ : Template) (x : ℕ) : ℕ :=
  if x < 7 then τ.h.getD x 0 else τ.d + τ.h.getD (x - 7) 0

/-- The lowest of the three heights of the window starting at slot `j`. -/
def baseH (τ : Template) (j : ℕ) : ℕ :=
  min (extH τ j) (min (extH τ (j + 1)) (extH τ (j + 2)))

/-- The side (`0` or `1`) of the `a`-th entry of the window starting at slot `j`. -/
def locE (τ : Template) (j a : ℕ) : ℕ := extH τ (j + a) - baseH τ j

/-- The label of the `a`-th entry of that window, seen from the anchor. -/
def locY (τ : Template) (s c δ : ZMod 7) (j a : ℕ) : ZMod 7 :=
  ((τ.p.getD ((j + a) % 7) 0 : ℕ) : ZMod 7) + c + s * δ * ((locE τ j a : ℕ) : ZMod 7)

/-- A point `(e, y)` as a number below 14. -/
def ptCode (e : ℕ) (y : ZMod 7) : ℕ := 7 * e + y.val

/-- A triple of numbers below 14, as one number that does not depend on their order. -/
def sortCode (u v w : ℕ) : ℕ :=
  min u (min v w) + 14 * (u + v + w - min u (min v w) - max u (max v w))
    + 196 * max u (max v w)

/-- The code of the window of `τ` with slope `s`, shift `c`, starting at slot `j`. -/
def locCode (τ : Template) (s c δ : ZMod 7) (j : ℕ) : ℕ :=
  sortCode (ptCode (locE τ j 0) (locY τ s c δ j 0)) (ptCode (locE τ j 1) (locY τ s c δ j 1))
    (ptCode (locE τ j 2) (locY τ s c δ j 2))

/-- The seven shifts. -/
def shifts : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]

/-- The codes of all windows at one edge. -/
def localWins (special : Bool) (δ : ZMod 7) : List ℕ :=
  ((rows special).flatMap fun r =>
      shifts.flatMap fun c => (List.range 7).map fun j => locCode r.1 r.2 c δ j) ++
    (if special then singles.flatMap fun τ => (List.range 7).map fun j => locCode τ 0 0 δ j
      else [])

/-- The codes of the triples to be covered: `a < b < c < 14` with `a` on side `0`, and
(unless the ring is special) `c` on side `1`. -/
def targets (special : Bool) : List ℕ :=
  (List.range 14).flatMap fun a => (List.range 14).flatMap fun b =>
    (List.range 14).filterMap fun c =>
      if a < b ∧ b < c ∧ a < 7 ∧ (special = true ∨ 7 ≤ c) then some (a + 14 * b + 196 * c)
      else none

/-- The finite check, done by the kernel. -/
theorem local_check (special : Bool) (δ : ZMod 7) (hδ : δ = 1 ∨ δ = -1) :
    ∀ x ∈ targets special, x ∈ localWins special δ := by
  rcases hδ with rfl | rfl <;> cases special <;> decide +kernel

/-- Which (template, slope, shift) are used on a ring. -/
def Allowed (special : Bool) (τ : Template) (s c : ZMod 7) : Prop :=
  (τ, s) ∈ rows special ∨ (special = true ∧ τ ∈ singles ∧ s = 0 ∧ c = 0)

private theorem lc_sort3 (x y z : ℕ) :
    min x (min y z) ≤ x + y + z - min x (min y z) - max x (max y z) ∧
    x + y + z - min x (min y z) - max x (max y z) ≤ max x (max y z) ∧
    (x = min x (min y z) ∨ x = x + y + z - min x (min y z) - max x (max y z) ∨
      x = max x (max y z)) ∧
    (y = min x (min y z) ∨ y = x + y + z - min x (min y z) - max x (max y z) ∨
      y = max x (max y z)) ∧
    (z = min x (min y z) ∨ z = x + y + z - min x (min y z) - max x (max y z) ∨
      z = max x (max y z)) ∧
    (min x (min y z) = x ∨ min x (min y z) = y ∨ min x (min y z) = z) ∧
    (x + y + z - min x (min y z) - max x (max y z) = x ∨
      x + y + z - min x (min y z) - max x (max y z) = y ∨
      x + y + z - min x (min y z) - max x (max y z) = z) ∧
    (max x (max y z) = x ∨ max x (max y z) = y ∨ max x (max y z) = z) := by
  omega

private theorem lc_sort_eq {u0 u1 u2 v0 v1 v2 : ℕ}
    (hv0 : v0 < 14) (hv1 : v1 < 14) (hv2 : v2 < 14)
    (h : sortCode v0 v1 v2 = sortCode u0 u1 u2) :
    (v0 = u0 ∨ v0 = u1 ∨ v0 = u2) ∧ (v1 = u0 ∨ v1 = u1 ∨ v1 = u2) ∧
    (v2 = u0 ∨ v2 = u1 ∨ v2 = u2) ∧ (u0 = v0 ∨ u0 = v1 ∨ u0 = v2) ∧
    (u1 = v0 ∨ u1 = v1 ∨ u1 = v2) ∧ (u2 = v0 ∨ u2 = v1 ∨ u2 = v2) := by
  unfold sortCode at h
  obtain ⟨hu1', hu2', hx, hy, hz, hm, hd, hM⟩ := lc_sort3 u0 u1 u2
  obtain ⟨hv1', hv2', hx', hy', hz', hm', hd', hM'⟩ := lc_sort3 v0 v1 v2
  generalize min u0 (min u1 u2) = mu at *
  generalize max u0 (max u1 u2) = Mu at *
  generalize u0 + u1 + u2 - mu - Mu = du at *
  generalize min v0 (min v1 v2) = mv at *
  generalize max v0 (max v1 v2) = Mv at *
  generalize v0 + v1 + v2 - mv - Mv = dv at *
  have hlt : mu < 14 ∧ du < 14 ∧ Mu < 14 ∧ mv < 14 ∧ dv < 14 ∧ Mv < 14 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have e : mv = mu ∧ dv = du ∧ Mv = Mu := by omega
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hx' with h | h | h <;> [rcases hm with h' | h' | h'; rcases hd with h' | h' | h';
      rcases hM with h' | h' | h'] <;> simp_all
  · rcases hy' with h | h | h <;> [rcases hm with h' | h' | h'; rcases hd with h' | h' | h';
      rcases hM with h' | h' | h'] <;> simp_all
  · rcases hz' with h | h | h <;> [rcases hm with h' | h' | h'; rcases hd with h' | h' | h';
      rcases hM with h' | h' | h'] <;> simp_all
  · rcases hx with h | h | h <;> [rcases hm' with h' | h' | h'; rcases hd' with h' | h' | h';
      rcases hM' with h' | h' | h'] <;> simp_all
  · rcases hy with h | h | h <;> [rcases hm' with h' | h' | h'; rcases hd' with h' | h' | h';
      rcases hM' with h' | h' | h'] <;> simp_all
  · rcases hz with h | h | h <;> [rcases hm' with h' | h' | h'; rcases hd' with h' | h' | h';
      rcases hM' with h' | h' | h'] <;> simp_all

private theorem lc_target (special : Bool) (u0 u1 u2 : ℕ) (hu0 : u0 < 14) (hu1 : u1 < 14) (hu2 : u2 < 14)
    (h01 : u0 ≠ u1) (h12 : u1 ≠ u2) (h02 : u0 ≠ u2)
    (hlo : u0 < 7 ∨ u1 < 7 ∨ u2 < 7) (hhi : special = true ∨ 7 ≤ u0 ∨ 7 ≤ u1 ∨ 7 ≤ u2) :
    sortCode u0 u1 u2 ∈ targets special := by
  unfold targets
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]

  refine ⟨min u0 (min u1 u2), by omega, u0 + u1 + u2 - min u0 (min u1 u2) - max u0 (max u1 u2),
    by omega, max u0 (max u1 u2), by omega, ?_⟩
  split
  · rfl
  · rename_i hn
    exfalso
    apply hn
    cases special
    · simp only [Bool.false_eq_true, false_or] at hhi ⊢
      omega
    · simp only [true_or, and_true]
      omega


private theorem lc_locE_rows (special : Bool) :
    ∀ r ∈ rows special, ∀ j < 7, ∀ a < 3, locE r.1 j a ≤ 1 := by
  cases special <;> decide

private theorem lc_locE_singles : ∀ τ ∈ singles, ∀ j < 7, ∀ a < 3, locE τ j a ≤ 1 := by
  decide

private theorem lc_pt_inj {e e' : ℕ} {y y' : ZMod 7} (_he : e ≤ 1) (he' : e' ≤ 1)
    (h : ptCode e y = ptCode e' y') : (e, y) = (e', y') := by
  unfold ptCode at h
  have hy := y.val_lt
  have hy' := y'.val_lt
  have h1 : e = e' := by omega
  have h2 : y.val = y'.val := by omega
  subst h1
  rw [Prod.mk.injEq]
  exact ⟨rfl, ZMod.val_injective 7 h2⟩

private theorem lc_pt_lt {e : ℕ} {y : ZMod 7} (he : e ≤ 1) : ptCode e y < 14 := by
  unfold ptCode; have := y.val_lt; omega

/-- Equal codes give equal windows. -/
private theorem lc_window (τ : Template) (s c δ : ZMod 7) (j : ℕ)
    (hE : ∀ a < 3, locE τ j a ≤ 1)
    (e0 e1 e2 : ℕ) (y0 y1 y2 : ZMod 7) (he0 : e0 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (h : locCode τ s c δ j = sortCode (ptCode e0 y0) (ptCode e1 y1) (ptCode e2 y2)) :
    ({(locE τ j 0, locY τ s c δ j 0), (locE τ j 1, locY τ s c δ j 1),
        (locE τ j 2, locY τ s c δ j 2)} : Finset (ℕ × ZMod 7)) =
      {(e0, y0), (e1, y1), (e2, y2)} := by
  have hq0 := hE 0 (by norm_num)
  have hq1 := hE 1 (by norm_num)
  have hq2 := hE 2 (by norm_num)
  unfold locCode at h
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ :=
    lc_sort_eq (lc_pt_lt hq0) (lc_pt_lt hq1) (lc_pt_lt hq2) h
  ext ⟨x, y⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h' | h' | h')
    · rcases a0 with k | k | k
      · exact Or.inl (h' ▸ lc_pt_inj hq0 he0 k)
      · exact Or.inr (Or.inl (h' ▸ lc_pt_inj hq0 he1 k))
      · exact Or.inr (Or.inr (h' ▸ lc_pt_inj hq0 he2 k))
    · rcases a1 with k | k | k
      · exact Or.inl (h' ▸ lc_pt_inj hq1 he0 k)
      · exact Or.inr (Or.inl (h' ▸ lc_pt_inj hq1 he1 k))
      · exact Or.inr (Or.inr (h' ▸ lc_pt_inj hq1 he2 k))
    · rcases a2 with k | k | k
      · exact Or.inl (h' ▸ lc_pt_inj hq2 he0 k)
      · exact Or.inr (Or.inl (h' ▸ lc_pt_inj hq2 he1 k))
      · exact Or.inr (Or.inr (h' ▸ lc_pt_inj hq2 he2 k))
  · rintro (h' | h' | h')
    · rcases b0 with k | k | k
      · exact Or.inl (h' ▸ lc_pt_inj he0 hq0 k)
      · exact Or.inr (Or.inl (h' ▸ lc_pt_inj he0 hq1 k))
      · exact Or.inr (Or.inr (h' ▸ lc_pt_inj he0 hq2 k))
    · rcases b1 with k | k | k
      · exact Or.inl (h' ▸ lc_pt_inj he1 hq0 k)
      · exact Or.inr (Or.inl (h' ▸ lc_pt_inj he1 hq1 k))
      · exact Or.inr (Or.inr (h' ▸ lc_pt_inj he1 hq2 k))
    · rcases b2 with k | k | k
      · exact Or.inl (h' ▸ lc_pt_inj he2 hq0 k)
      · exact Or.inr (Or.inl (h' ▸ lc_pt_inj he2 hq1 k))
      · exact Or.inr (Or.inr (h' ▸ lc_pt_inj he2 hq2 k))

/-- The finite check in usable form: any three distinct points `(e, y)`, not all on one
side (special ring: not all on side `1`), are the entries of a window. -/
theorem local_cover (special : Bool) (δ : ZMod 7) (hδ : δ = 1 ∨ δ = -1)
    (e0 e1 e2 : ℕ) (y0 y1 y2 : ZMod 7) (he0 : e0 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (h01 : (e0, y0) ≠ (e1, y1)) (h12 : (e1, y1) ≠ (e2, y2)) (h02 : (e0, y0) ≠ (e2, y2))
    (hv : if special = true then ¬(e0 = 1 ∧ e1 = 1 ∧ e2 = 1) else ¬(e0 = e1 ∧ e1 = e2)) :
    ∃ τ s c, Allowed special τ s c ∧ ∃ j < 7,
      ({(locE τ j 0, locY τ s c δ j 0), (locE τ j 1, locY τ s c δ j 1),
        (locE τ j 2, locY τ s c δ j 2)} : Finset (ℕ × ZMod 7)) =
      {(e0, y0), (e1, y1), (e2, y2)} := by
  have n01 : ptCode e0 y0 ≠ ptCode e1 y1 := fun k => h01 (lc_pt_inj he0 he1 k)
  have n12 : ptCode e1 y1 ≠ ptCode e2 y2 := fun k => h12 (lc_pt_inj he1 he2 k)
  have n02 : ptCode e0 y0 ≠ ptCode e2 y2 := fun k => h02 (lc_pt_inj he0 he2 k)
  have v0 := y0.val_lt
  have v1 := y1.val_lt
  have v2 := y2.val_lt
  have hT : sortCode (ptCode e0 y0) (ptCode e1 y1) (ptCode e2 y2) ∈ targets special := by
    apply lc_target special _ _ _ (lc_pt_lt he0) (lc_pt_lt he1) (lc_pt_lt he2) n01 n12 n02
    · unfold ptCode
      cases special
      · simp only [Bool.false_eq_true, ite_false] at hv
        omega
      · simp only [ite_true] at hv
        omega
    · unfold ptCode
      cases special
      · simp only [Bool.false_eq_true, ite_false] at hv
        right
        omega
      · exact Or.inl rfl
  have hW := local_check special δ hδ _ hT
  unfold localWins at hW
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hW
  rcases hW with ⟨r, hr, c, -, j, hj, hc⟩ | hW
  · refine ⟨r.1, r.2, c, Or.inl hr, j, hj, ?_⟩
    exact lc_window r.1 r.2 c δ j (lc_locE_rows special r hr j hj) e0 e1 e2 y0 y1 y2
      he0 he1 he2 hc
  · cases special
    · simp at hW
    · simp only [ite_true, List.mem_flatMap, List.mem_map, List.mem_range] at hW
      obtain ⟨τ, hτ, j, hj, hc⟩ := hW
      refine ⟨τ, 0, 0, Or.inr ⟨rfl, hτ, rfl, rfl⟩, j, hj, ?_⟩
      exact lc_window τ 0 0 δ j (lc_locE_singles τ hτ j hj) e0 e1 e2 y0 y1 y2
        he0 he1 he2 hc

end TightLift
