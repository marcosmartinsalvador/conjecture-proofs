import conjectures.white_genus.OrbSwap
import conjectures.white_genus.Lower

/-!
# The diamond sum at a row (PROOF.md, section 1)

`R` is a rotation system of `K_{l,m,n}` and `Q` one of the complete bipartite graph
`K_{p,s}`, `s = m + n` (as `Rot p (m + n) 0`: the third part is empty). Delete the last row
`X` of `R` and the last row `Y` of `Q`, and identify the `s` symbols of `R` with the `s`
symbols of `Q` so that the rotation at `Y` is the reverse of the rotation at `X`. The result
is a rotation system `R'` of `K_{l+p-2,m,n}`, and

  `R.faces + Q.faces ≤ R'.faces + s`

(with equality when no face meets `X` or `Y` twice; only the inequality is needed, because
the lower bound for the genus is known).

**Construction.** Symbols of `R`: `x : Fin m ⊕ Fin n` (the vertex `inr x`). Let `ρ x` be the
symbol after `x` around `X` (`R.rot X (inr x) = inr (ρ x)`); `ρ` is one cycle through all
symbols. Symbols of `Q`: the vertices `inr (inl j)`, `j : Fin (m + n)`; around `Y` they also
form one cycle. Choose a bijection `e` from the symbols of `R` to those of `Q` with
`Q.rot Y (e (ρ x)) = e x` (send `ρ^[i] x₀` to `(Q.rot Y)^[k - i] y₀`, `k` a multiple of `s`).
Rows of `R'`: the rows of `R` other than `X`, then the rows of `Q` other than `Y`. Rotations:

* at a row of `R`: as in `R`; at a row `b` of `Q`: as in `Q`, read through `e`;
* at a symbol `x`: the cyclic list of `x` in `R`, with `X` replaced by the cyclic list of
  `e x` in `Q` cut open at `Y`. So after a neighbour `u` from `R` comes `R.rot x u`, unless
  that is `X`; then comes `Q.rot (e x) Y`. After a row `b` of `Q` comes `Q.rot (e x) b`,
  unless that is `Y`; then comes `R.rot x X`. (`l ≥ 2` and `p ≥ 2` make `R.rot x X ≠ X` and
  `Q.rot (e x) Y ≠ Y`.)

**Faces.** Let `D = Dart l m n ⊕ Dart p (m + n) 0` with the map `f = Sum.map R.next Q.next`;
it has `R.faces + Q.faces` orbits (`norb_sum`). For every symbol `x` there are six darts

  `a0 = (p_x → x)`, `a1 = (x → X)`, `a2 = (X → ρ x)` in `R` (`p_x` the vertex before `X`
  around `x`), and
  `c0 = (u → e (ρ x))`, `c1 = (e (ρ x) → Y)`, `c2 = (Y → e x)` in `Q` (`u` the row before
  `Y` around `e (ρ x)`),

with `f a0 = a1`, `f a1 = a2`, `f c0 = c1`, `f c1 = c2`. Let `g` be `f` changed at four of
them: `g a0 = f c2`, `g c0 = f a2`, `g a2 = c1`, `g c2 = a1`. By `norb_surgeries`,
`norb f ≤ norb g`. The darts `a1, a2, c1, c2` form orbits of `g` with four points
(`a1 ↦ a2 ↦ c1 ↦ c2 ↦ a1`), one for each symbol, and the other darts of `D` are in bijection
with the darts of `R'`, compatibly with `g` and `R'.next`: `g a0 = f c2 = (e x → Q.rot (e x) Y)`
is the dart of `R'` after `(p_x → x)`, and `g c0 = f a2 = (ρ x → R.rot (ρ x) X)` is the dart of
`R'` after `(u → ρ x)`. So `norb g = R'.faces + s` (`norb_extend` with `k = 4`), and the
inequality follows.

(Tested by machine on 3,000 random pairs of rotation systems: no violation, equality in
about 40 % of them.)
-/

open Function

namespace WhiteGenus

/-! ### Generic facts: one cycle through all points, and conjugating two such cycles -/

private theorem ds_iter {α β : Type} (f : α → α) (g : β → β) (e : α → β) (P : α → Prop)
    (hP : ∀ z, P z → P (f z)) (h : ∀ z, P z → g (e z) = e (f z)) :
    ∀ (i : ℕ) (z : α), P z → g^[i] (e z) = e (f^[i] z) := by
  intro i
  induction i with
  | zero => intro z _; rfl
  | succ i ih =>
    intro z hz
    rw [iterate_succ_apply, iterate_succ_apply, h z hz, ih (f z) (hP z hz)]

private theorem ds_period {α : Type} [Fintype α] (ρ : α → α) (hρ : Injective ρ)
    (htr : ∀ x y, ∃ i, ρ^[i] x = y) (x0 : α) :
    0 < minimalPeriod ρ x0 ∧ minimalPeriod ρ x0 = Fintype.card α := by
  classical
  obtain ⟨k, hk, hkp⟩ := exists_period hρ x0
  have hp : 0 < minimalPeriod ρ x0 := IsPeriodicPt.minimalPeriod_pos hk hkp
  refine ⟨hp, ?_⟩
  set p := minimalPeriod ρ x0
  have h1 : (Finset.range p).image (fun i => ρ^[i] x0) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨i, hi⟩ := htr x0 y
    rw [Finset.mem_image]
    exact ⟨i % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), by rw [iterate_mod_minimalPeriod_eq, hi]⟩
  have h2 : ((Finset.range p).image (fun i => ρ^[i] x0)).card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb)).mp hab
  rw [h1, Finset.card_univ] at h2
  exact h2.symm

private theorem ds_modeq {α : Type} (f : α → α) (x : α) (hp : 0 < minimalPeriod f x) (a b : ℕ) :
    f^[a] x = f^[b] x ↔ a % minimalPeriod f x = b % minimalPeriod f x := by
  rw [← iterate_mod_minimalPeriod_eq (n := a), ← iterate_mod_minimalPeriod_eq (n := b)]
  exact iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

/-- Two cycles through all points of two sets of the same size are conjugate, one of them
read backwards. -/
private theorem ds_conj {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hc : Fintype.card α = Fintype.card β) (ρ : α → α) (σ : β → β) (hρ : Injective ρ)
    (hσ : Injective σ) (htρ : ∀ x y, ∃ i, ρ^[i] x = y) (htσ : ∀ x y, ∃ i, σ^[i] x = y)
    (x0 : α) (y0 : β) : ∃ e : α ≃ β, ∀ x, σ (e (ρ x)) = e x := by
  classical
  obtain ⟨hpρ, hNρ⟩ := ds_period ρ hρ htρ x0
  obtain ⟨hpσ, hNσ⟩ := ds_period σ hσ htσ y0
  set N := Fintype.card α
  have mρ := ds_modeq ρ x0 hpρ
  have mσ := ds_modeq σ y0 hpσ
  rw [hNρ] at mρ
  rw [hNσ, ← hc] at mσ
  have hN : 0 < N := by rw [← hNρ]; exact hpρ
  let idx : α → ℕ := fun x => Nat.find (htρ x0 x)
  have hidx : ∀ x, ρ^[idx x] x0 = x := fun x => Nat.find_spec (htρ x0 x)
  have hlt : ∀ x, idx x < N := by
    intro x
    have h1 : ρ^[idx x % N] x0 = x := by
      rw [(mρ _ _).2 (Nat.mod_mod _ _), hidx]
    have := Nat.find_min' (htρ x0 x) h1
    exact lt_of_le_of_lt this (Nat.mod_lt _ hN)
  have hidx_inj : ∀ x x', idx x = idx x' → x = x' := by
    intro x x' h
    rw [← hidx x, ← hidx x', h]
  have hmod : ∀ a, a < N → a % N = a := fun a ha => Nat.mod_eq_of_lt ha
  have hstep : ∀ x, idx (ρ x) = (idx x + 1) % N := by
    intro x
    have h1 : ρ^[idx (ρ x)] x0 = ρ^[idx x + 1] x0 := by
      rw [hidx, iterate_succ_apply', hidx]
    have := (mρ _ _).1 h1
    rwa [hmod _ (hlt _)] at this
  let E : α → β := fun x => σ^[N - idx x] y0
  have hE : ∀ x, σ (E (ρ x)) = E x := by
    intro x
    show σ (σ^[N - idx (ρ x)] y0) = σ^[N - idx x] y0
    rw [← iterate_succ_apply' σ, hstep]
    apply (mσ _ _).2
    have hx := hlt x
    rcases Nat.lt_or_ge (idx x + 1) N with h | h
    · rw [hmod _ h]
      congr 1
      omega
    · have he : idx x + 1 = N := by omega
      rw [he, Nat.mod_self, Nat.sub_zero, show N.succ = N + 1 from rfl, Nat.add_mod_left,
        show N - idx x = 1 by omega]
  have hEi : Injective E := by
    intro x x' h
    have := (mσ _ _).1 h
    apply hidx_inj
    have h1 := hlt x
    have h2 := hlt x'
    by_cases hx : idx x = 0 <;> by_cases hx' : idx x' = 0
    · omega
    · rw [hx, Nat.sub_zero, Nat.mod_self, hmod _ (by omega)] at this; omega
    · rw [hx', Nat.sub_zero, Nat.mod_self, hmod _ (by omega)] at this; omega
    · rw [hmod _ (by omega), hmod _ (by omega)] at this; omega
  have hEb : Bijective E := (Fintype.bijective_iff_injective_and_card E).2 ⟨hEi, hc⟩
  exact ⟨Equiv.ofBijective E hEb, hE⟩

/-! ### Gluing two cycles at a point of each -/

section glue

variable {α β T : Type} (r : α → α) (q : β → β) (X : α) (Y : β) (NA : α → Prop)
  (NB : β → Prop) (φ : α → T) (ψ : β → T) (g : T → T)

private theorem ds_chain (z : T) (hrA : ∀ a, NA a → NA (r a))
    (g1 : ∀ a, NA a → a ≠ X → r a = X → g (φ a) = z)
    (g2 : ∀ a, NA a → a ≠ X → r a ≠ X → g (φ a) = φ (r a)) :
    ∀ i a, NA a → a ≠ X → r^[i + 1] a = X → ∃ j, g^[j] (φ a) = z := by
  intro i
  induction i with
  | zero =>
    intro a ha haX h
    exact ⟨1, by rw [iterate_one]; exact g1 a ha haX h⟩
  | succ i ih =>
    intro a ha haX h
    by_cases hr : r a = X
    · exact ⟨1, by rw [iterate_one]; exact g1 a ha haX hr⟩
    · rw [iterate_succ_apply] at h
      obtain ⟨j, hj⟩ := ih (r a) (hrA a ha) hr h
      exact ⟨j + 1, by rw [iterate_succ_apply, g2 a ha haX hr, hj]⟩

open Classical in
private theorem ds_skip (z : T) (hrA : ∀ a, NA a → NA (r a)) (hX : NA X) (hrX : r X ≠ X)
    (g1 : ∀ a, NA a → a ≠ X → r a = X → g (φ a) = z)
    (g2 : ∀ a, NA a → a ≠ X → r a ≠ X → g (φ a) = φ (r a))
    (hz : ∃ j, g^[j] z = φ (r X)) :
    ∀ i a, NA a → a ≠ X → ∃ j, g^[j] (φ a) = φ (if r^[i] a = X then r X else r^[i] a) := by
  intro i a ha haX
  have hNi : ∀ i, NA (r^[i] a) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => rw [iterate_succ_apply']; exact hrA _ ih
  induction i with
  | zero => exact ⟨0, by simp [haX]⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    rw [iterate_succ_apply']
    by_cases hv : r^[i] a = X
    · rw [hv, if_neg hrX]
      rw [hv, if_pos rfl] at hj
      exact ⟨j, hj⟩
    · rw [if_neg hv] at hj
      by_cases hr : r (r^[i] a) = X
      · rw [if_pos hr]
        obtain ⟨j', hj'⟩ := hz
        refine ⟨j' + 1 + j, ?_⟩
        rw [iterate_add_apply, iterate_add_apply, hj, iterate_one,
          g1 _ (hNi i) hv hr, hj']
      · rw [if_neg hr]
        exact ⟨1 + j, by rw [iterate_add_apply, hj, iterate_one, g2 _ (hNi i) hv hr]⟩

/-- From a point of the first cycle (other than `X`), every point of both cycles (other than
`X` and `Y`) is reached. -/
private theorem ds_glue (hrA : ∀ a, NA a → NA (r a)) (hqB : ∀ b, NB b → NB (q b))
    (hX : NA X) (hY : NB Y) (hrX : r X ≠ X) (hqY : q Y ≠ Y)
    (cycA : ∀ a a', NA a → NA a' → ∃ i, r^[i] a = a')
    (cycB : ∀ b b', NB b → NB b' → ∃ i, q^[i] b = b')
    (gA1 : ∀ a, NA a → a ≠ X → r a = X → g (φ a) = ψ (q Y))
    (gA2 : ∀ a, NA a → a ≠ X → r a ≠ X → g (φ a) = φ (r a))
    (gB1 : ∀ b, NB b → b ≠ Y → q b = Y → g (ψ b) = φ (r X))
    (gB2 : ∀ b, NB b → b ≠ Y → q b ≠ Y → g (ψ b) = ψ (q b))
    (a : α) (ha : NA a) (haX : a ≠ X) :
    (∀ a', NA a' → a' ≠ X → ∃ i, g^[i] (φ a) = φ a') ∧
    (∀ b', NB b' → b' ≠ Y → ∃ i, g^[i] (φ a) = ψ b') := by
  -- the chain on each side
  have chA := ds_chain r X NA φ g (ψ (q Y)) hrA gA1 gA2
  have chB := ds_chain q Y NB ψ g (φ (r X)) hqB gB1 gB2
  have hzA : ∃ j, g^[j] (ψ (q Y)) = φ (r X) := by
    obtain ⟨i, hi⟩ := cycB (q Y) Y (hqB Y hY) hY
    cases i with
    | zero => exact absurd hi hqY
    | succ i => exact chB i (q Y) (hqB Y hY) hqY hi
  have hzB : ∃ j, g^[j] (φ (r X)) = ψ (q Y) := by
    obtain ⟨i, hi⟩ := cycA (r X) X (hrA X hX) hX
    cases i with
    | zero => exact absurd hi hrX
    | succ i => exact chA i (r X) (hrA X hX) hrX hi
  have skA := ds_skip r X NA φ g (ψ (q Y)) hrA hX hrX gA1 gA2 hzA
  have skB := ds_skip q Y NB ψ g (φ (r X)) hqB hY hqY gB1 gB2 hzB
  constructor
  · intro a' ha' ha'X
    obtain ⟨i, hi⟩ := cycA a a' ha ha'
    obtain ⟨j, hj⟩ := skA i a ha haX
    rw [hi, if_neg ha'X] at hj
    exact ⟨j, hj⟩
  · intro b' hb' hb'Y
    obtain ⟨i, hi⟩ := cycA a X ha hX
    cases i with
    | zero => exact absurd hi haX
    | succ i =>
      obtain ⟨j1, hj1⟩ := chA i a ha haX hi
      obtain ⟨i2, hi2⟩ := cycB (q Y) b' (hqB Y hY) hb'
      obtain ⟨j2, hj2⟩ := skB i2 (q Y) (hqB Y hY) hqY
      rw [hi2, if_neg hb'Y] at hj2
      exact ⟨j2 + j1, by rw [iterate_add_apply, hj1, hj2]⟩

end glue


/-! ### The construction -/

section build

variable {L P m n : ℕ}

/-- Row `k` of the sum, cut off at the last row. -/
def ds_fx (L P k : ℕ) : Fin (L + P + 1) := ⟨min k (L + P), by omega⟩

/-- The deleted rows. -/
def ds_X : V (L + 1) m n := .inl (Fin.last L)
def ds_Y {P s : ℕ} : V (P + 2) s 0 := .inl (Fin.last (P + 1))

/-- The vertices of `R` and of `Q` in the sum. -/
def ds_φR (P : ℕ) : V (L + 1) m n → V (L + P + 1) m n
  | .inl a => .inl (ds_fx L P a.val)
  | .inr x => .inr x

def ds_φQ (L : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) : V (P + 2) (m + n) 0 → V (L + P + 1) m n
  | .inl b => .inl (ds_fx L P (L + b.val))
  | .inr (.inl j) => .inr (e.symm j)
  | .inr (.inr z) => z.elim0

def ds_ψR : V (L + P + 1) m n → V (L + 1) m n
  | .inl c => .inl ⟨min c.val L, by omega⟩
  | .inr x => .inr x

def ds_ψQ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) : V (L + P + 1) m n → V (P + 2) (m + n) 0
  | .inl c => .inl ⟨c.val - L, by omega⟩
  | .inr x => .inr (.inl (e x))

/-- The rows of `Q` in the sum. -/
def ds_qrow : V (L + P + 1) m n → Bool
  | .inl c => decide (L ≤ c.val)
  | .inr _ => false

theorem ds_part_X : part (ds_X : V (L + 1) m n) = 0 := rfl
theorem ds_part_Y {P s : ℕ} : part (ds_Y : V (P + 2) s 0) = 0 := rfl

theorem ds_part_inr {l m n : ℕ} (y : Fin m ⊕ Fin n) : part (Sum.inr y : V l m n) ≠ 0 := by
  cases y <;> simp [part]

theorem ds_part_inr_eq {l l' m n : ℕ} (y : Fin m ⊕ Fin n) :
    part (Sum.inr y : V l m n) = part (Sum.inr y : V l' m n) := by
  cases y <;> rfl

theorem ds_sym {l m n : ℕ} (w : V l m n) (h : part w ≠ 0) : ∃ y, w = .inr y := by
  rcases w with a | y
  · exact absurd rfl h
  · exact ⟨y, rfl⟩

theorem ds_row {l m n : ℕ} (w : V l m n) (h : part w = 0) : ∃ a, w = .inl a := by
  rcases w with a | y
  · exact ⟨a, rfl⟩
  · exact absurd h (ds_part_inr y)

/-- In `K_{p, s}` (empty third part) the vertices outside part 0 are the symbols. -/
theorem ds_symQ {P s : ℕ} (w : V P s 0) (h : part w ≠ 0) : ∃ j, w = .inr (.inl j) := by
  rcases w with a | j | z
  · exact absurd rfl h
  · exact ⟨j, rfl⟩
  · exact z.elim0

theorem ds_part_symQ {P s : ℕ} (j : Fin s) : part (Sum.inr (Sum.inl j) : V P s 0) = 1 := rfl

theorem ds_part_φR (w : V (L + 1) m n) : part (ds_φR P w) = part w := by
  rcases w with a | y | y <;> rfl

theorem ds_part_ψR (u : V (L + P + 1) m n) : part (ds_ψR u) = part u := by
  rcases u with a | y | y <;> rfl

theorem ds_part_φQ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (w : V (P + 2) (m + n) 0) :
    part (ds_φQ L e w) = 0 ↔ part w = 0 := by
  rcases w with a | j | z
  · simp [ds_φQ, part]
  · simp only [ds_φQ, ds_part_symQ]
    constructor
    · intro h; exact absurd h (ds_part_inr _)
    · intro h; exact absurd h (by decide)
  · exact z.elim0

theorem ds_part_ψQ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (u : V (L + P + 1) m n) :
    part (ds_ψQ e u) = 0 ↔ part u = 0 := by
  rcases u with a | y
  · simp [ds_ψQ, part]
  · simp only [ds_ψQ, ds_part_symQ]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (ds_part_inr _)

theorem ds_ψR_φR (w : V (L + 1) m n) (hw : w ≠ ds_X) : ds_ψR (ds_φR P w) = w := by
  rcases w with a | y
  · have : a.val < L := by
      have : a ≠ Fin.last L := fun h => hw (by rw [h]; rfl)
      have := Fin.val_lt_last this
      simpa using this
    simp only [ds_φR, ds_ψR, ds_fx, Sum.inl.injEq]
    ext; simp; omega
  · rfl

theorem ds_ψQ_φQ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (w : V (P + 2) (m + n) 0)
    (hw : w ≠ ds_Y) : ds_ψQ (L := L) e (ds_φQ L e w) = w := by
  rcases w with b | j | z
  · have : b.val < P + 1 := by
      have : b ≠ Fin.last (P + 1) := fun h => hw (by rw [h]; rfl)
      have := Fin.val_lt_last this
      simpa using this
    simp only [ds_φQ, ds_ψQ, ds_fx, Sum.inl.injEq]
    ext; simp; omega
  · simp [ds_φQ, ds_ψQ]
  · exact z.elim0

theorem ds_φR_ψR (u : V (L + P + 1) m n) (hu : ds_qrow u = false) : ds_φR P (ds_ψR u) = u := by
  rcases u with c | y
  · simp only [ds_qrow, decide_eq_false_iff_not, not_le] at hu
    simp only [ds_φR, ds_ψR, ds_fx, Sum.inl.injEq]
    ext; simp; omega
  · rfl

theorem ds_φQ_ψQ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (u : V (L + P + 1) m n)
    (hu : ds_qrow u = true ∨ part u ≠ 0) : ds_φQ L e (ds_ψQ e u) = u := by
  rcases u with c | y
  · have : L ≤ c.val := by
      rcases hu with h | h
      · simpa [ds_qrow] using h
      · exact absurd rfl h
    simp only [ds_φQ, ds_ψQ, ds_fx, Sum.inl.injEq]
    ext; simp; omega
  · simp [ds_φQ, ds_ψQ]

theorem ds_qrow_φR (w : V (L + 1) m n) (hw : w ≠ ds_X) : ds_qrow (ds_φR P w) = false := by
  rcases w with a | y
  · have : a.val < L := by
      have : a ≠ Fin.last L := fun h => hw (by rw [h]; rfl)
      have := Fin.val_lt_last this
      simpa using this
    simp [ds_φR, ds_qrow, ds_fx]; omega
  · rfl

theorem ds_qrow_φQ (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (b : Fin (P + 2)) :
    ds_qrow (ds_φQ L e (.inl b)) = true := by
  simp [ds_φQ, ds_qrow, ds_fx]

theorem ds_ψR_ne (u : V (L + P + 1) m n) (hu : ds_qrow u = false) : ds_ψR u ≠ ds_X := by
  intro h
  have := congrArg (ds_φR P) h
  rw [ds_φR_ψR u hu] at this
  rw [this] at hu
  simp [ds_φR, ds_X, ds_qrow, ds_fx] at hu

theorem ds_ψQ_ne (e : (Fin m ⊕ Fin n) ≃ Fin (m + n)) (u : V (L + P + 1) m n) :
    ds_ψQ e u ≠ ds_Y := by
  rcases u with c | y
  · simp only [ds_ψQ, ds_Y, ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
    omega
  · simp [ds_ψQ, ds_Y]

variable (R : Rot (L + 1) m n) (Q : Rot (P + 2) (m + n) 0) (e : (Fin m ⊕ Fin n) ≃ Fin (m + n))

/-- The rotation of the sum. -/
def ds_rot (v u : V (L + P + 1) m n) : V (L + P + 1) m n :=
  match v with
  | .inl c =>
    if c.val < L then ds_φR P (R.rot (ds_ψR v) (ds_ψR u))
    else ds_φQ L e (Q.rot (ds_ψQ e v) (ds_ψQ e u))
  | .inr x =>
    if ds_qrow u = true then
      (if Q.rot (.inr (.inl (e x))) (ds_ψQ e u) = ds_Y then ds_φR P (R.rot (.inr x) ds_X)
       else ds_φQ L e (Q.rot (.inr (.inl (e x))) (ds_ψQ e u)))
    else
      (if R.rot (.inr x) (ds_ψR u) = ds_X then ds_φQ L e (Q.rot (.inr (.inl (e x))) ds_Y)
       else ds_φR P (R.rot (.inr x) (ds_ψR u)))

theorem ds_rot_inl_lt (c : Fin (L + P + 1)) (hc : c.val < L) (u : V (L + P + 1) m n) :
    ds_rot R Q e (.inl c) u = ds_φR P (R.rot (ds_ψR (.inl c)) (ds_ψR u)) := if_pos hc

theorem ds_rot_inl_ge (c : Fin (L + P + 1)) (hc : ¬ c.val < L) (u : V (L + P + 1) m n) :
    ds_rot R Q e (.inl c) u = ds_φQ L e (Q.rot (ds_ψQ e (.inl c)) (ds_ψQ e u)) := if_neg hc

theorem ds_rot_inr_q (x : Fin m ⊕ Fin n) (u : V (L + P + 1) m n) (hu : ds_qrow u = true) :
    ds_rot R Q e (.inr x) u =
      if Q.rot (.inr (.inl (e x))) (ds_ψQ e u) = ds_Y then ds_φR P (R.rot (.inr x) ds_X)
      else ds_φQ L e (Q.rot (.inr (.inl (e x))) (ds_ψQ e u)) := if_pos hu

theorem ds_rot_inr_r (x : Fin m ⊕ Fin n) (u : V (L + P + 1) m n) (hu : ds_qrow u = false) :
    ds_rot R Q e (.inr x) u =
      if R.rot (.inr x) (ds_ψR u) = ds_X then ds_φQ L e (Q.rot (.inr (.inl (e x))) ds_Y)
      else ds_φR P (R.rot (.inr x) (ds_ψR u)) := if_neg (by simp [hu])

/-- At a row of `R`. -/
theorem ds_rowR (a w : V (L + 1) m n) (ha : a ≠ ds_X) (hpa : part a = 0) (hw : part w ≠ 0) :
    ds_rot R Q e (ds_φR P a) (ds_φR P w) = ds_φR P (R.rot a w) := by
  obtain ⟨a', rfl⟩ := ds_row a hpa
  have hq := ds_qrow_φR (P := P) _ ha
  have hlt : (ds_fx L P a'.val).val < L := by simpa [ds_φR, ds_qrow] using hq
  have hwX : w ≠ ds_X := fun h => hw (by rw [h]; rfl)
  rw [show (ds_φR P (Sum.inl a') : V (L + P + 1) m n) = .inl (ds_fx L P a'.val) from rfl,
    ds_rot_inl_lt R Q e _ hlt,
    show (Sum.inl (ds_fx L P a'.val) : V (L + P + 1) m n) = ds_φR P (Sum.inl a') from rfl,
    ds_ψR_φR _ ha, ds_ψR_φR _ hwX]

/-- At a row of `Q`. -/
theorem ds_rowQ (b w : V (P + 2) (m + n) 0) (hb : b ≠ ds_Y) (hpb : part b = 0)
    (hw : part w ≠ 0) :
    ds_rot R Q e (ds_φQ L e b) (ds_φQ L e w) = ds_φQ L e (Q.rot b w) := by
  obtain ⟨b', rfl⟩ := ds_row b hpb
  have hge : ¬ (ds_fx L P (L + b'.val)).val < L := by simp [ds_fx]
  have hwY : w ≠ ds_Y := fun h => hw (by rw [h]; rfl)
  rw [show (ds_φQ L e (Sum.inl b') : V (L + P + 1) m n) = .inl (ds_fx L P (L + b'.val)) from rfl,
    ds_rot_inl_ge R Q e _ hge,
    show (Sum.inl (ds_fx L P (L + b'.val)) : V (L + P + 1) m n) = ds_φQ L e (Sum.inl b') from rfl,
    ds_ψQ_φQ e _ hb, ds_ψQ_φQ e _ hwY]

/-- At a symbol, after a vertex of `R`. -/
theorem ds_symR (x : Fin m ⊕ Fin n) (a : V (L + 1) m n) (ha : a ≠ ds_X) :
    ds_rot R Q e (.inr x) (ds_φR P a) =
      if R.rot (.inr x) a = ds_X then ds_φQ L e (Q.rot (.inr (.inl (e x))) ds_Y)
      else ds_φR P (R.rot (.inr x) a) := by
  rw [ds_rot_inr_r R Q e x _ (ds_qrow_φR _ ha), ds_ψR_φR _ ha]

/-- At a symbol, after a row of `Q`. -/
theorem ds_symQ' (x : Fin m ⊕ Fin n) (b : V (P + 2) (m + n) 0) (hb : b ≠ ds_Y)
    (hpb : part b = 0) :
    ds_rot R Q e (.inr x) (ds_φQ L e b) =
      if Q.rot (.inr (.inl (e x))) b = ds_Y then ds_φR P (R.rot (.inr x) ds_X)
      else ds_φQ L e (Q.rot (.inr (.inl (e x))) b) := by
  obtain ⟨b', rfl⟩ := ds_row b hpb
  rw [ds_rot_inr_q R Q e x _ (ds_qrow_φQ e b'), ds_ψQ_φQ e _ hb]

theorem ds_Qrow_of (w : V (P + 2) (m + n) 0) (j : Fin (m + n))
    (h : part w ≠ part (Sum.inr (Sum.inl j) : V (P + 2) (m + n) 0)) : part w = 0 := by
  by_contra h0
  obtain ⟨k, rfl⟩ := ds_symQ w h0
  exact h rfl

theorem ds_nbr (v u : V (L + P + 1) m n) (h : part u ≠ part v) :
    part (ds_rot R Q e v u) ≠ part v := by
  rcases v with c | x
  · obtain ⟨y, rfl⟩ := ds_sym u (fun h' => h (by rw [h']; rfl))
    show part (ds_rot R Q e (.inl c) (.inr y)) ≠ 0
    by_cases hc : c.val < L
    · rw [ds_rot_inl_lt R Q e c hc, ds_part_φR]
      have := R.nbr (ds_ψR (.inl c)) (ds_ψR (.inr y)) (by
        rw [ds_part_ψR, ds_part_ψR]; exact h)
      rwa [ds_part_ψR] at this
    · rw [ds_rot_inl_ge R Q e c hc]
      intro h0
      rw [ds_part_φQ] at h0
      have := Q.nbr (ds_ψQ e (.inl c)) (.inr (.inl (e y))) (by
        show (1 : Fin 3) ≠ 0; decide)
      exact this h0
  · have hx : part (Sum.inr x : V (L + P + 1) m n) = part (Sum.inr x : V (L + 1) m n) :=
      ds_part_inr_eq x
    have hX : part (ds_X : V (L + 1) m n) ≠ part (Sum.inr x : V (L + 1) m n) :=
      fun h' => ds_part_inr x (h'.symm.trans ds_part_X)
    have hrowQ : ∀ w : V (P + 2) (m + n) 0, part (ds_φQ L e w) = 0 →
        part (ds_φQ L e w) ≠ part (Sum.inr x : V (L + P + 1) m n) := by
      intro w hw h'
      rw [hw] at h'
      exact ds_part_inr x h'.symm
    have hQ : ∀ w, part w ≠ part (Sum.inr (Sum.inl (e x)) : V (P + 2) (m + n) 0) →
        part (ds_φQ L e (Q.rot (.inr (.inl (e x))) w)) = 0 := by
      intro w hw
      rw [ds_part_φQ]
      exact ds_Qrow_of _ (e x) (Q.nbr _ _ hw)
    cases hq : ds_qrow u
    · rw [ds_rot_inr_r R Q e x u hq]
      split_ifs
      · exact hrowQ _ (hQ _ (by show (0 : Fin 3) ≠ 1; decide))
      · rw [ds_part_φR, hx]
        apply R.nbr
        rw [ds_part_ψR, ← hx]; exact h
    · rw [ds_rot_inr_q R Q e x u hq]
      split_ifs
      · rw [ds_part_φR, hx]
        exact R.nbr _ _ hX
      · apply hrowQ _ (hQ _ _)
        rcases u with c | y
        · simp [ds_ψQ, part]
        · simp [ds_qrow] at hq

variable (hL : 1 ≤ L)

include hL in
theorem ds_cyc (v u w : V (L + P + 1) m n) (hu : part u ≠ part v) (hw : part w ≠ part v) :
    ∃ i, (ds_rot R Q e v)^[i] u = w := by
  rcases v with c | x
  · obtain ⟨y, rfl⟩ := ds_sym u (fun h' => hu (by rw [h']; rfl))
    obtain ⟨y', rfl⟩ := ds_sym w (fun h' => hw (by rw [h']; rfl))
    by_cases hc : c.val < L
    · set a : V (L + 1) m n := ds_ψR (.inl c)
      have hqc : ds_qrow (Sum.inl c : V (L + P + 1) m n) = false := by simp [ds_qrow, hc]
      have haX : a ≠ ds_X := ds_ψR_ne _ hqc
      have hpa : part a = 0 := rfl
      have hφa : ds_φR P a = .inl c := ds_φR_ψR _ hqc
      obtain ⟨i, hi⟩ := R.cyc a (.inr y) (.inr y') (ds_part_inr y) (ds_part_inr y')
      refine ⟨i, ?_⟩
      have := ds_iter (R.rot a) (ds_rot R Q e (.inl c)) (ds_φR P) (fun z => part z ≠ 0)
        (fun z hz => by
          have := R.nbr a z (by rw [hpa]; exact hz)
          rwa [hpa] at this)
        (fun z hz => by rw [← hφa]; exact ds_rowR R Q e a z haX hpa hz) i (.inr y)
        (ds_part_inr y)
      rw [show (Sum.inr y : V (L + P + 1) m n) = ds_φR P (.inr y) from rfl, this, hi]
      rfl
    · set b : V (P + 2) (m + n) 0 := ds_ψQ e (.inl c)
      have hqc : ds_qrow (Sum.inl c : V (L + P + 1) m n) = true := by simp [ds_qrow]; omega
      have hbY : b ≠ ds_Y := ds_ψQ_ne e _
      have hpb : part b = 0 := rfl
      have hφb : ds_φQ L e b = .inl c := ds_φQ_ψQ e _ (Or.inl hqc)
      have hy : ∀ y : Fin m ⊕ Fin n,
          (Sum.inr y : V (L + P + 1) m n) = ds_φQ L e (.inr (.inl (e y))) := by
        intro y; simp [ds_φQ]
      obtain ⟨i, hi⟩ := Q.cyc b (.inr (.inl (e y))) (.inr (.inl (e y')))
        (by show (1 : Fin 3) ≠ 0; decide) (by show (1 : Fin 3) ≠ 0; decide)
      refine ⟨i, ?_⟩
      have := ds_iter (Q.rot b) (ds_rot R Q e (.inl c)) (ds_φQ L e) (fun z => part z ≠ 0)
        (fun z hz => by
          have := Q.nbr b z (by rw [hpb]; exact hz)
          rwa [hpb] at this)
        (fun z hz => by rw [← hφb]; exact ds_rowQ R Q e b z hbY hpb hz) i
        (.inr (.inl (e y))) (by show (1 : Fin 3) ≠ 0; decide)
      rw [hy y, this, hi, ← hy]
  · -- at a symbol: two cycles glued
    have hx : part (Sum.inr x : V (L + P + 1) m n) = part (Sum.inr x : V (L + 1) m n) :=
      ds_part_inr_eq x
    set NA : V (L + 1) m n → Prop := fun a => part a ≠ part (Sum.inr x : V (L + 1) m n)
    set NB : V (P + 2) (m + n) 0 → Prop :=
      fun b => part b ≠ part (Sum.inr (Sum.inl (e x)) : V (P + 2) (m + n) 0)
    have hX : NA ds_X := fun h' => ds_part_inr x (h'.symm.trans ds_part_X)
    have hY : NB ds_Y := by show (0 : Fin 3) ≠ 1; decide
    have hrX : R.rot (.inr x) ds_X ≠ ds_X := by
      apply rot_ne R (.inr x) (u := ds_X) (w := .inl ⟨0, by omega⟩) hX
        (fun h' => ds_part_inr x h'.symm)
      simp only [ds_X, ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
      omega
    have hqY : Q.rot (.inr (.inl (e x))) ds_Y ≠ ds_Y := by
      apply rot_ne Q _ (u := ds_Y) (w := .inl ⟨0, by omega⟩) hY (by show (0 : Fin 3) ≠ 1; decide)
      simp [ds_Y, Fin.ext_iff]
    have hNB0 : ∀ b, NB b → part b = 0 := fun b hb => ds_Qrow_of b (e x) hb
    have gA1 : ∀ a, NA a → a ≠ ds_X → R.rot (.inr x) a = ds_X →
        ds_rot R Q e (.inr x) (ds_φR P a) = ds_φQ L e (Q.rot (.inr (.inl (e x))) ds_Y) := by
      intro a _ haX h'
      rw [ds_symR R Q e x a haX, if_pos h']
    have gA2 : ∀ a, NA a → a ≠ ds_X → R.rot (.inr x) a ≠ ds_X →
        ds_rot R Q e (.inr x) (ds_φR P a) = ds_φR P (R.rot (.inr x) a) := by
      intro a _ haX h'
      rw [ds_symR R Q e x a haX, if_neg h']
    have gB1 : ∀ b, NB b → b ≠ ds_Y → Q.rot (.inr (.inl (e x))) b = ds_Y →
        ds_rot R Q e (.inr x) (ds_φQ L e b) = ds_φR P (R.rot (.inr x) ds_X) := by
      intro b hb hbY h'
      rw [ds_symQ' R Q e x b hbY (hNB0 b hb), if_pos h']
    have gB2 : ∀ b, NB b → b ≠ ds_Y → Q.rot (.inr (.inl (e x))) b ≠ ds_Y →
        ds_rot R Q e (.inr x) (ds_φQ L e b) = ds_φQ L e (Q.rot (.inr (.inl (e x))) b) := by
      intro b hb hbY h'
      rw [ds_symQ' R Q e x b hbY (hNB0 b hb), if_neg h']
    have hrA : ∀ a, NA a → NA (R.rot (.inr x) a) := fun a ha => R.nbr _ _ ha
    have hqB : ∀ b, NB b → NB (Q.rot (.inr (.inl (e x))) b) := fun b hb => Q.nbr _ _ hb
    have cycA : ∀ a a', NA a → NA a' → ∃ i, (R.rot (.inr x))^[i] a = a' :=
      fun a a' ha ha' => R.cyc _ a a' ha ha'
    have cycB : ∀ b b', NB b → NB b' → ∃ i, (Q.rot (.inr (.inl (e x))))^[i] b = b' :=
      fun b b' hb hb' => Q.cyc _ b b' hb hb'
    have hcl : ∀ u : V (L + P + 1) m n, part u ≠ part (Sum.inr x : V (L + P + 1) m n) →
        (∃ a, NA a ∧ a ≠ ds_X ∧ u = ds_φR P a) ∨ (∃ b, NB b ∧ b ≠ ds_Y ∧ u = ds_φQ L e b) := by
      intro u hu
      rcases u with c | y
      · by_cases hc : c.val < L
        · have hqc : ds_qrow (Sum.inl c : V (L + P + 1) m n) = false := by simp [ds_qrow, hc]
          exact Or.inl ⟨ds_ψR (.inl c), by show part (ds_ψR _) ≠ _; rw [ds_part_ψR, ← hx]; exact hu,
            ds_ψR_ne _ hqc,
            (ds_φR_ψR _ hqc).symm⟩
        · have hqc : ds_qrow (Sum.inl c : V (L + P + 1) m n) = true := by
            simp [ds_qrow]; omega
          exact Or.inr ⟨ds_ψQ e (.inl c), by show (0 : Fin 3) ≠ 1; decide, ds_ψQ_ne e _,
            (ds_φQ_ψQ e _ (Or.inl hqc)).symm⟩
      · exact Or.inl ⟨.inr y, by
          show part (Sum.inr y : V (L + 1) m n) ≠ _
          rw [ds_part_inr_eq y (l' := L + P + 1), ← hx]; exact hu, by simp [ds_X], rfl⟩
    rcases hcl u hu with ⟨a, ha, haX, rfl⟩ | ⟨b, hb, hbY, rfl⟩
    · have := ds_glue (R.rot (.inr x)) (Q.rot (.inr (.inl (e x)))) ds_X ds_Y NA NB (ds_φR P)
        (ds_φQ L e) (ds_rot R Q e (.inr x)) hrA hqB hX hY hrX hqY cycA cycB gA1 gA2 gB1 gB2
        a ha haX
      rcases hcl w hw with ⟨a', ha', ha'X, rfl⟩ | ⟨b', hb', hb'Y, rfl⟩
      · exact this.1 a' ha' ha'X
      · exact this.2 b' hb' hb'Y
    · have := ds_glue (Q.rot (.inr (.inl (e x)))) (R.rot (.inr x)) ds_Y ds_X NB NA (ds_φQ L e)
        (ds_φR P) (ds_rot R Q e (.inr x)) hqB hrA hY hX hqY hrX cycB cycA gB1 gB2 gA1 gA2
        b hb hbY
      rcases hcl w hw with ⟨a', ha', ha'X, rfl⟩ | ⟨b', hb', hb'Y, rfl⟩
      · exact this.2 a' ha' ha'X
      · exact this.1 b' hb' hb'Y

/-- The rotation system of the sum. -/
def ds_R' : Rot (L + P + 1) m n where
  rot := ds_rot R Q e
  nbr := ds_nbr R Q e
  cyc := ds_cyc R Q e hL

omit hL in
theorem ds_pred {l m n : ℕ} (R : Rot l m n) (v w : V l m n) (hw : part w ≠ part v) :
    ∃ p, part p ≠ part v ∧ R.rot v p = w := by
  obtain ⟨i, hi⟩ := R.cyc v (R.rot v w) w (R.nbr v w hw) hw
  have hcl : ∀ j, part ((R.rot v)^[j] (R.rot v w)) ≠ part v := by
    intro j
    induction j with
    | zero => exact R.nbr v w hw
    | succ j ih => rw [iterate_succ_apply']; exact R.nbr _ _ ih
  cases i with
  | zero => exact ⟨w, hw, hi⟩
  | succ i =>
    rw [iterate_succ_apply'] at hi
    exact ⟨_, hcl i, hi⟩

/-- The symbol after `x` around `X`. -/
def ds_ρ (x : Fin m ⊕ Fin n) : Fin m ⊕ Fin n :=
  match R.rot ds_X (.inr x) with
  | .inr z => z
  | .inl _ => x

omit hL in
theorem ds_rotX (x : Fin m ⊕ Fin n) : R.rot ds_X (.inr x) = .inr (ds_ρ R x) := by
  have h := R.nbr ds_X (.inr x) (by rw [ds_part_X]; exact ds_part_inr x)
  unfold ds_ρ
  generalize R.rot ds_X (.inr x) = w at h ⊢
  rcases w with a | z
  · exact absurd rfl h
  · rfl

/-- The symbol after `j` around `Y`. -/
def ds_σ (j : Fin (m + n)) : Fin (m + n) :=
  match Q.rot ds_Y (.inr (.inl j)) with
  | .inr (.inl k) => k
  | _ => j

omit hL in
theorem ds_rotY (j : Fin (m + n)) : Q.rot ds_Y (.inr (.inl j)) = .inr (.inl (ds_σ Q j)) := by
  have h := Q.nbr ds_Y (.inr (.inl j)) (by show (1 : Fin 3) ≠ 0; decide)
  unfold ds_σ
  generalize Q.rot ds_Y (.inr (.inl j)) = w at h ⊢
  rcases w with a | k | z
  · exact absurd rfl h
  · rfl
  · exact z.elim0

omit hL in
theorem ds_ρ_inj : Injective (ds_ρ R) := by
  intro y y' h
  have := rot_inj R ds_X (u := .inr y) (u' := .inr y') (by rw [ds_part_X]; exact ds_part_inr y)
    (by rw [ds_part_X]; exact ds_part_inr y') (by rw [ds_rotX, ds_rotX, h])
  exact Sum.inr_injective this

omit hL in
theorem ds_ρ_tr (y y' : Fin m ⊕ Fin n) : ∃ i, (ds_ρ R)^[i] y = y' := by
  obtain ⟨i, hi⟩ := R.cyc ds_X (.inr y) (.inr y') (by rw [ds_part_X]; exact ds_part_inr y)
    (by rw [ds_part_X]; exact ds_part_inr y')
  refine ⟨i, Sum.inr_injective (α := Fin (L + 1)) ?_⟩
  rw [← hi]
  exact (ds_iter (ds_ρ R) (R.rot ds_X) Sum.inr (fun _ => True) (fun _ _ => trivial)
    (fun z _ => ds_rotX R z) i y trivial).symm

omit hL in
theorem ds_σ_inj : Injective (ds_σ Q) := by
  intro y y' h
  have := rot_inj Q ds_Y (u := .inr (.inl y)) (u' := .inr (.inl y'))
    (by show (1 : Fin 3) ≠ 0; decide) (by show (1 : Fin 3) ≠ 0; decide)
    (by rw [ds_rotY, ds_rotY, h])
  exact Sum.inl_injective (Sum.inr_injective this)

omit hL in
theorem ds_σ_tr (y y' : Fin (m + n)) : ∃ i, (ds_σ Q)^[i] y = y' := by
  obtain ⟨i, hi⟩ := Q.cyc ds_Y (.inr (.inl y)) (.inr (.inl y'))
    (by show (1 : Fin 3) ≠ 0; decide) (by show (1 : Fin 3) ≠ 0; decide)
  refine ⟨i, Sum.inl_injective (β := Fin 0) (Sum.inr_injective (α := Fin (P + 2)) ?_)⟩
  rw [← hi]
  exact (ds_iter (ds_σ Q) (Q.rot ds_Y) (fun j => Sum.inr (Sum.inl j)) (fun _ => True)
    (fun _ _ => trivial) (fun z _ => ds_rotY Q z) i y trivial).symm

/-! #### Darts -/

abbrev ds_D (L P m n : ℕ) : Type := Dart (L + 1) m n ⊕ Dart (P + 2) (m + n) 0

theorem ds_ne_XS (x : Fin m ⊕ Fin n) :
    part (ds_X : V (L + 1) m n) ≠ part (Sum.inr x : V (L + 1) m n) :=
  fun h => ds_part_inr x (h.symm.trans ds_part_X)

theorem ds_ne_SX (x : Fin m ⊕ Fin n) :
    part (Sum.inr x : V (L + 1) m n) ≠ part (ds_X : V (L + 1) m n) :=
  fun h => ds_part_inr x (h.trans ds_part_X)

theorem ds_ne_YS (j : Fin (m + n)) :
    part (ds_Y : V (P + 2) (m + n) 0) ≠ part (Sum.inr (Sum.inl j) : V (P + 2) (m + n) 0) := by
  show (0 : Fin 3) ≠ 1; decide

theorem ds_ne_SY (j : Fin (m + n)) :
    part (Sum.inr (Sum.inl j) : V (P + 2) (m + n) 0) ≠ part (ds_Y : V (P + 2) (m + n) 0) := by
  show (1 : Fin 3) ≠ 0; decide

noncomputable def ds_pX (x : Fin m ⊕ Fin n) : V (L + 1) m n :=
  Classical.choose (ds_pred R (.inr x) ds_X (ds_ne_XS x))

omit hL in
theorem ds_pX_spec (x : Fin m ⊕ Fin n) :
    part (ds_pX R x) ≠ part (Sum.inr x : V (L + 1) m n) ∧ R.rot (.inr x) (ds_pX R x) = ds_X :=
  Classical.choose_spec (ds_pred R (.inr x) ds_X (ds_ne_XS x))

noncomputable def ds_uY (j : Fin (m + n)) : V (P + 2) (m + n) 0 :=
  Classical.choose (ds_pred Q (.inr (.inl j)) ds_Y (ds_ne_YS j))

omit hL in
theorem ds_uY_spec (j : Fin (m + n)) :
    part (ds_uY Q j) ≠ part (Sum.inr (Sum.inl j) : V (P + 2) (m + n) 0) ∧
      Q.rot (.inr (.inl j)) (ds_uY Q j) = ds_Y :=
  Classical.choose_spec (ds_pred Q (.inr (.inl j)) ds_Y (ds_ne_YS j))

noncomputable def ds_a0 (x : Fin m ⊕ Fin n) : ds_D L P m n :=
  .inl ⟨(ds_pX R x, .inr x), (ds_pX_spec R x).1⟩
def ds_a1 (x : Fin m ⊕ Fin n) : ds_D L P m n := .inl ⟨(.inr x, ds_X), ds_ne_SX x⟩
def ds_a2 (x : Fin m ⊕ Fin n) : ds_D L P m n := .inl ⟨(ds_X, .inr (ds_ρ R x)), ds_ne_XS _⟩
noncomputable def ds_c0 (x : Fin m ⊕ Fin n) : ds_D L P m n :=
  .inr ⟨(ds_uY Q (e (ds_ρ R x)), .inr (.inl (e (ds_ρ R x)))), (ds_uY_spec Q _).1⟩
def ds_c1 (x : Fin m ⊕ Fin n) : ds_D L P m n :=
  .inr ⟨(.inr (.inl (e (ds_ρ R x))), ds_Y), ds_ne_SY _⟩
def ds_c2 (x : Fin m ⊕ Fin n) : ds_D L P m n := .inr ⟨(ds_Y, .inr (.inl (e x))), ds_ne_YS _⟩

/-- The map `g` on the darts of `R` and `Q`. -/
def ds_gR (d : Dart (L + 1) m n) : ds_D L P m n :=
  match d with
  | ⟨(u, .inr x), h⟩ =>
    if R.rot (.inr x) u = ds_X then .inr (Q.next ⟨(ds_Y, .inr (.inl (e x))), ds_ne_YS _⟩)
    else if u = ds_X then .inr ⟨(.inr (.inl (e x)), ds_Y), ds_ne_SY _⟩
    else .inl (R.next ⟨(u, .inr x), h⟩)
  | ⟨(u, .inl a), h⟩ => .inl (R.next ⟨(u, .inl a), h⟩)

def ds_gQ (d : Dart (P + 2) (m + n) 0) : ds_D L P m n :=
  match d with
  | ⟨(u, .inr (.inl j)), h⟩ =>
    if Q.rot (.inr (.inl j)) u = ds_Y then .inl (R.next ⟨(ds_X, .inr (e.symm j)), ds_ne_XS _⟩)
    else if u = ds_Y then .inl ⟨(.inr (e.symm j), ds_X), ds_ne_SX _⟩
    else .inr (Q.next ⟨(u, .inr (.inl j)), h⟩)
  | ⟨(u, .inl a), h⟩ => .inr (Q.next ⟨(u, .inl a), h⟩)
  | ⟨(_, .inr (.inr z)), _⟩ => z.elim0

def ds_g : ds_D L P m n → ds_D L P m n := Sum.elim (ds_gR R Q e) (ds_gQ R Q e)

omit hL in
theorem ds_ψQ_part_ne (u v : V (L + P + 1) m n) (h : part u ≠ part v)
    (hq : ds_qrow u = true ∨ ds_qrow v = true) :
    part (ds_ψQ e u) ≠ part (ds_ψQ e v) := by
  rcases u with c | x <;> rcases v with c' | y
  · exact absurd rfl h
  · show (0 : Fin 3) ≠ 1; decide
  · show (1 : Fin 3) ≠ 0; decide
  · simp [ds_qrow] at hq

/-- The darts of the sum among those of `R` and `Q`. -/
def ds_ι (d : Dart (L + P + 1) m n) : ds_D L P m n :=
  if h : ds_qrow d.1.1 = true ∨ ds_qrow d.1.2 = true then
    .inr ⟨(ds_ψQ e d.1.1, ds_ψQ e d.1.2), ds_ψQ_part_ne e _ _ d.2 h⟩
  else .inl ⟨(ds_ψR d.1.1, ds_ψR d.1.2), by rw [ds_part_ψR, ds_part_ψR]; exact d.2⟩

omit hL in
theorem ds_ι_R (a b : V (L + 1) m n) (ha : a ≠ ds_X) (hb : b ≠ ds_X) (hab : part a ≠ part b) :
    ds_ι e ⟨(ds_φR P a, ds_φR P b), by rw [ds_part_φR, ds_part_φR]; exact hab⟩ =
      .inl ⟨(a, b), hab⟩ := by
  unfold ds_ι
  rw [dif_neg (by simp [ds_qrow_φR _ ha, ds_qrow_φR _ hb])]
  congr 1
  apply Subtype.ext
  simp only [ds_ψR_φR _ ha, ds_ψR_φR _ hb]

omit hL in
theorem ds_qrow_or (a b : V (P + 2) (m + n) 0) (hab : part a ≠ part b) :
    ds_qrow (ds_φQ L e a) = true ∨ ds_qrow (ds_φQ L e b) = true := by
  rcases a with a | j | z
  · exact Or.inl (ds_qrow_φQ e a)
  · rcases b with b | k | z
    · exact Or.inr (ds_qrow_φQ e b)
    · exact absurd rfl hab
    · exact z.elim0
  · exact z.elim0

omit hL in
theorem ds_φQ_part_ne (a b : V (P + 2) (m + n) 0) (hab : part a ≠ part b) :
    part (ds_φQ L e a) ≠ part (ds_φQ L e b) := by
  rcases a with a | j | z
  · rcases b with b | k | z
    · exact absurd rfl hab
    · show part (Sum.inl _ : V (L + P + 1) m n) ≠ part (Sum.inr (e.symm k) : V (L + P + 1) m n)
      exact fun h => ds_part_inr _ h.symm
    · exact z.elim0
  · rcases b with b | k | z
    · show part (Sum.inr (e.symm j) : V (L + P + 1) m n) ≠ part (Sum.inl _ : V (L + P + 1) m n)
      exact fun h => ds_part_inr _ h
    · exact absurd rfl hab
    · exact z.elim0
  · exact z.elim0

omit hL in
theorem ds_ι_Q (a b : V (P + 2) (m + n) 0) (ha : a ≠ ds_Y) (hb : b ≠ ds_Y)
    (hab : part a ≠ part b) :
    ds_ι e ⟨(ds_φQ L e a, ds_φQ L e b), ds_φQ_part_ne e a b hab⟩ = .inr ⟨(a, b), hab⟩ := by
  unfold ds_ι
  rw [dif_pos (ds_qrow_or e a b hab)]
  congr 1
  apply Subtype.ext
  simp only [ds_ψQ_φQ e _ ha, ds_ψQ_φQ e _ hb]

theorem ds_gR_sym (u : V (L + 1) m n) (x : Fin m ⊕ Fin n) (h) :
    ds_gR R Q e ⟨(u, .inr x), h⟩ =
      if R.rot (.inr x) u = ds_X then .inr (Q.next ⟨(ds_Y, .inr (.inl (e x))), ds_ne_YS _⟩)
      else if u = ds_X then .inr ⟨(.inr (.inl (e x)), ds_Y), ds_ne_SY _⟩
      else .inl (R.next ⟨(u, .inr x), h⟩) := rfl

theorem ds_gR_row (u : V (L + 1) m n) (a : Fin (L + 1)) (h) :
    ds_gR R Q e ⟨(u, .inl a), h⟩ = .inl (R.next ⟨(u, .inl a), h⟩) := rfl

theorem ds_gQ_sym (u : V (P + 2) (m + n) 0) (j : Fin (m + n)) (h) :
    ds_gQ R Q e ⟨(u, .inr (.inl j)), h⟩ =
      if Q.rot (.inr (.inl j)) u = ds_Y then .inl (R.next ⟨(ds_X, .inr (e.symm j)), ds_ne_XS _⟩)
      else if u = ds_Y then .inl ⟨(.inr (e.symm j), ds_X), ds_ne_SX _⟩
      else .inr (Q.next ⟨(u, .inr (.inl j)), h⟩) := rfl

theorem ds_gQ_row (u : V (P + 2) (m + n) 0) (a : Fin (P + 2)) (h) :
    ds_gQ R Q e ⟨(u, .inl a), h⟩ = .inr (Q.next ⟨(u, .inl a), h⟩) := rfl

include hL in
theorem ds_hrX (x : Fin m ⊕ Fin n) : R.rot (.inr x) ds_X ≠ ds_X := by
  apply rot_ne R (.inr x) (u := ds_X) (w := .inl ⟨0, by omega⟩) (ds_ne_XS x)
    (fun h' => ds_part_inr x h'.symm)
  simp only [ds_X, ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
  omega

theorem ds_hqY (j : Fin (m + n)) : Q.rot (.inr (.inl j)) ds_Y ≠ ds_Y := by
  apply rot_ne Q _ (u := ds_Y) (w := .inl ⟨0, by omega⟩) (ds_ne_YS j)
    (by show (0 : Fin 3) ≠ 1; decide)
  simp [ds_Y, Fin.ext_iff]

theorem ds_φR_sym (x : Fin m ⊕ Fin n) :
    (ds_φR P (.inr x) : V (L + P + 1) m n) = ds_φQ L e (.inr (.inl (e x))) := by
  simp [ds_φR, ds_φQ]

include hL in
theorem ds_next_val (u v : V (L + P + 1) m n) (h) :
    ((ds_R' R Q e hL).next ⟨(u, v), h⟩).1 = (v, ds_rot R Q e v u) := rfl

include hL in
theorem ds_comm_R (a b : V (L + 1) m n) (ha : a ≠ ds_X) (hb : b ≠ ds_X) (hab : part a ≠ part b)
    (hd : part (ds_φR P a) ≠ part (ds_φR P b)) :
    ds_g R Q e (ds_ι e ⟨(ds_φR P a, ds_φR P b), hd⟩) =
      ds_ι e ((ds_R' R Q e hL).next ⟨(ds_φR P a, ds_φR P b), hd⟩) := by
  rw [ds_ι_R e a b ha hb hab]
  rcases b with b' | x
  · have hpa : part a ≠ 0 := hab
    have hw := R.nbr (.inl b') a hab
    have hwX : R.rot (.inl b') a ≠ ds_X := fun h' => hw (by rw [h']; rfl)
    have hnext : (ds_R' R Q e hL).next ⟨(ds_φR P a, ds_φR P (.inl b')), hd⟩ =
        ⟨(ds_φR P (.inl b'), ds_φR P (R.rot (.inl b') a)), by
          rw [ds_part_φR, ds_part_φR]; exact fun h' => hw h'.symm⟩ := by
      apply Subtype.ext
      rw [ds_next_val]
      rw [ds_rowR R Q e _ _ hb rfl hpa]
    rw [hnext, ds_ι_R e _ _ hb hwX (fun h' => hw h'.symm)]
    rfl
  · by_cases hr : R.rot (.inr x) a = ds_X
    · have hw := Q.nbr (.inr (.inl (e x))) ds_Y (ds_ne_YS (e x))
      have hnext : (ds_R' R Q e hL).next ⟨(ds_φR P a, ds_φR P (.inr x)), hd⟩ =
          ⟨(ds_φQ L e (.inr (.inl (e x))), ds_φQ L e (Q.rot (.inr (.inl (e x))) ds_Y)),
            ds_φQ_part_ne e _ _ (fun h' => hw h'.symm)⟩ := by
        apply Subtype.ext
        change (Sum.inr x, ds_rot R Q e (.inr x) (ds_φR P a)) =
          (ds_φQ L e (.inr (.inl (e x))), ds_φQ L e (Q.rot (.inr (.inl (e x))) ds_Y))
        rw [ds_symR R Q e x a ha, if_pos hr, ← ds_φR_sym e x]
        rfl
      rw [hnext, ds_ι_Q e _ _ (by simp [ds_Y]) (ds_hqY Q _) (fun h' => hw h'.symm)]
      show ds_gR R Q e ⟨(a, .inr x), hab⟩ = _
      rw [ds_gR_sym, if_pos hr]
      rfl
    · have hw := R.nbr (.inr x) a hab
      have hnext : (ds_R' R Q e hL).next ⟨(ds_φR P a, ds_φR P (.inr x)), hd⟩ =
          ⟨(ds_φR P (.inr x), ds_φR P (R.rot (.inr x) a)), by
            rw [ds_part_φR, ds_part_φR]; exact fun h' => hw h'.symm⟩ := by
        apply Subtype.ext
        change (Sum.inr x, ds_rot R Q e (.inr x) (ds_φR P a)) =
          (Sum.inr x, ds_φR P (R.rot (.inr x) a))
        rw [ds_symR R Q e x a ha, if_neg hr]
      rw [hnext, ds_ι_R e _ _ (by simp [ds_X]) hr (fun h' => hw h'.symm)]
      show ds_gR R Q e ⟨(a, .inr x), hab⟩ = _
      rw [ds_gR_sym, if_neg hr, if_neg ha]
      rfl

include hL in
theorem ds_comm_Q (a b : V (P + 2) (m + n) 0) (ha : a ≠ ds_Y) (hb : b ≠ ds_Y)
    (hab : part a ≠ part b) (hd : part (ds_φQ L e a) ≠ part (ds_φQ L e b)) :
    ds_g R Q e (ds_ι e ⟨(ds_φQ L e a, ds_φQ L e b), hd⟩) =
      ds_ι e ((ds_R' R Q e hL).next ⟨(ds_φQ L e a, ds_φQ L e b), hd⟩) := by
  rw [ds_ι_Q e a b ha hb hab]
  rcases b with b' | j | z
  · have hpa : part a ≠ 0 := hab
    have hw := Q.nbr (.inl b') a hab
    have hwY : Q.rot (.inl b') a ≠ ds_Y := fun h' => hw (by rw [h']; rfl)
    have hnext : (ds_R' R Q e hL).next ⟨(ds_φQ L e a, ds_φQ L e (.inl b')), hd⟩ =
        ⟨(ds_φQ L e (.inl b'), ds_φQ L e (Q.rot (.inl b') a)),
          ds_φQ_part_ne e _ _ (fun h' => hw h'.symm)⟩ := by
      apply Subtype.ext
      rw [ds_next_val]
      rw [ds_rowQ R Q e _ _ hb rfl hpa]
    rw [hnext, ds_ι_Q e _ _ hb hwY (fun h' => hw h'.symm)]
    rfl
  · have hpa : part a = 0 := ds_Qrow_of a j hab
    have hj : e (e.symm j) = j := e.apply_symm_apply j
    have hsym : (ds_φQ L e (.inr (.inl j)) : V (L + P + 1) m n) = .inr (e.symm j) := rfl
    by_cases hq : Q.rot (.inr (.inl j)) a = ds_Y
    · have hw := R.nbr (.inr (e.symm j)) ds_X (ds_ne_XS _)
      have hnext : (ds_R' R Q e hL).next ⟨(ds_φQ L e a, ds_φQ L e (.inr (.inl j))), hd⟩ =
          ⟨(ds_φR P (.inr (e.symm j)), ds_φR P (R.rot (.inr (e.symm j)) ds_X)), by
            rw [ds_part_φR, ds_part_φR]; exact fun h' => hw h'.symm⟩ := by
        apply Subtype.ext
        change (Sum.inr (e.symm j), ds_rot R Q e (.inr (e.symm j)) (ds_φQ L e a)) =
          (Sum.inr (e.symm j), ds_φR P (R.rot (.inr (e.symm j)) ds_X))
        rw [ds_symQ' R Q e (e.symm j) a ha hpa, hj, if_pos hq]
      rw [hnext, ds_ι_R e _ _ (by simp [ds_X]) (ds_hrX R hL _) (fun h' => hw h'.symm)]
      show ds_gQ R Q e ⟨(a, .inr (.inl j)), hab⟩ = _
      rw [ds_gQ_sym, if_pos hq]
      rfl
    · have hw := Q.nbr (.inr (.inl j)) a hab
      have hnext : (ds_R' R Q e hL).next ⟨(ds_φQ L e a, ds_φQ L e (.inr (.inl j))), hd⟩ =
          ⟨(ds_φQ L e (.inr (.inl j)), ds_φQ L e (Q.rot (.inr (.inl j)) a)),
            ds_φQ_part_ne e _ _ (fun h' => hw h'.symm)⟩ := by
        apply Subtype.ext
        change (Sum.inr (e.symm j), ds_rot R Q e (.inr (e.symm j)) (ds_φQ L e a)) =
          (Sum.inr (e.symm j), ds_φQ L e (Q.rot (.inr (.inl j)) a))
        rw [ds_symQ' R Q e (e.symm j) a ha hpa, hj, if_neg hq]
      rw [hnext, ds_ι_Q e _ _ (by simp [ds_Y]) hq (fun h' => hw h'.symm)]
      show ds_gQ R Q e ⟨(a, .inr (.inl j)), hab⟩ = _
      rw [ds_gQ_sym, if_neg hq, if_neg ha]
      rfl
  · exact z.elim0

theorem ds_class (d : Dart (L + P + 1) m n) :
    (∃ a b, a ≠ ds_X ∧ b ≠ ds_X ∧ part a ≠ part b ∧ d.1 = (ds_φR P a, ds_φR P b)) ∨
    (∃ a b, a ≠ ds_Y ∧ b ≠ ds_Y ∧ part a ≠ part b ∧ d.1 = (ds_φQ L e a, ds_φQ L e b)) := by
  obtain ⟨⟨u, v⟩, h⟩ := d
  by_cases hq : ds_qrow u = true ∨ ds_qrow v = true
  · right
    have hrow : ∀ w : V (L + P + 1) m n, ds_qrow w = true → part w = 0 := by
      intro w hw
      rcases w with c | y
      · rfl
      · simp [ds_qrow] at hw
    have hu : ds_qrow u = true ∨ part u ≠ 0 := by
      rcases hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr (fun h0 => h (h0.trans (hrow v hq).symm))
    have hv : ds_qrow v = true ∨ part v ≠ 0 := by
      rcases hq with hq | hq
      · exact Or.inr (fun h0 => h ((hrow u hq).trans h0.symm))
      · exact Or.inl hq
    exact ⟨ds_ψQ e u, ds_ψQ e v, ds_ψQ_ne e u, ds_ψQ_ne e v, ds_ψQ_part_ne e u v h hq,
      by rw [ds_φQ_ψQ e u hu, ds_φQ_ψQ e v hv]⟩
  · left
    simp only [not_or, Bool.not_eq_true] at hq
    exact ⟨ds_ψR u, ds_ψR v, ds_ψR_ne u hq.1, ds_ψR_ne v hq.2,
      by rw [ds_part_ψR, ds_part_ψR]; exact h, by rw [ds_φR_ψR u hq.1, ds_φR_ψR v hq.2]⟩

include hL in
theorem ds_comm (d : Dart (L + P + 1) m n) :
    ds_g R Q e (ds_ι e d) = ds_ι e ((ds_R' R Q e hL).next d) := by
  rcases ds_class e d with ⟨a, b, ha, hb, hab, hd⟩ | ⟨a, b, ha, hb, hab, hd⟩
  · obtain ⟨⟨u, v⟩, h⟩ := d
    simp only [Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ds_comm_R R Q e hL a b ha hb hab h
  · obtain ⟨⟨u, v⟩, h⟩ := d
    simp only [Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ds_comm_Q R Q e hL a b ha hb hab h

theorem ds_ι_inj : Injective (ds_ι (L := L) (P := P) e) := by
  intro d d' h
  rcases ds_class e d with ⟨a, b, ha, hb, hab, hd⟩ | ⟨a, b, ha, hb, hab, hd⟩ <;>
  rcases ds_class e d' with ⟨a', b', ha', hb', hab', hd'⟩ | ⟨a', b', ha', hb', hab', hd'⟩ <;>
  obtain ⟨⟨u, v⟩, hh⟩ := d <;> obtain ⟨⟨u', v'⟩, hh'⟩ := d' <;>
  simp only [Prod.mk.injEq] at hd hd' <;>
  obtain ⟨rfl, rfl⟩ := hd <;> obtain ⟨rfl, rfl⟩ := hd'
  · rw [ds_ι_R e a b ha hb hab, ds_ι_R e a' b' ha' hb' hab'] at h
    simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [ds_ι_R e a b ha hb hab, ds_ι_Q e a' b' ha' hb' hab'] at h
    simp at h
  · rw [ds_ι_Q e a b ha hb hab, ds_ι_R e a' b' ha' hb' hab'] at h
    simp at h
  · rw [ds_ι_Q e a b ha hb hab, ds_ι_Q e a' b' ha' hb' hab'] at h
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem ds_ρ_surj : Surjective (ds_ρ R) := Finite.injective_iff_surjective.mp (ds_ρ_inj R)

/-- The darts of `R` and `Q` outside the image. -/
theorem ds_compl (y : ds_D L P m n) (hy : y ∉ Set.range (ds_ι (L := L) (P := P) e)) :
    ∃ x, y = ds_a1 x ∨ y = ds_a2 R x ∨ y = ds_c1 R e x ∨ y = ds_c2 e x := by
  rcases y with ⟨⟨u, v⟩, h⟩ | ⟨⟨u, v⟩, h⟩
  · by_cases hu : u = ds_X
    · subst hu
      obtain ⟨y', rfl⟩ := ds_sym v (fun h' => h (ds_part_X.trans h'.symm))
      obtain ⟨x, rfl⟩ := ds_ρ_surj R y'
      exact ⟨x, Or.inr (Or.inl rfl)⟩
    · by_cases hv : v = ds_X
      · subst hv
        obtain ⟨x, rfl⟩ := ds_sym u (fun h' => h (h'.trans ds_part_X.symm))
        exact ⟨x, Or.inl rfl⟩
      · exact absurd ⟨_, ds_ι_R e u v hu hv h⟩ hy
  · by_cases hu : u = ds_Y
    · subst hu
      obtain ⟨j, rfl⟩ := ds_symQ v (fun h' => h (ds_part_Y.trans h'.symm))
      refine ⟨e.symm j, Or.inr (Or.inr (Or.inr ?_))⟩
      simp [ds_c2]
    · by_cases hv : v = ds_Y
      · subst hv
        obtain ⟨j, rfl⟩ := ds_symQ u (fun h' => h (h'.trans ds_part_Y.symm))
        obtain ⟨x, hx⟩ := ds_ρ_surj R (e.symm j)
        refine ⟨x, Or.inr (Or.inr (Or.inl ?_))⟩
        simp [ds_c1, hx]
      · exact absurd ⟨_, ds_ι_Q e u v hu hv h⟩ hy

variable (he : ∀ x, ds_σ Q (e (ds_ρ R x)) = e x)

theorem ds_g_a1 (x : Fin m ⊕ Fin n) : ds_g R Q e (ds_a1 x) = ds_a2 R x := by
  show Sum.inl (R.next _) = _
  apply congrArg Sum.inl
  apply Subtype.ext
  show (ds_X, R.rot ds_X (.inr x)) = (ds_X, .inr (ds_ρ R x))
  rw [ds_rotX]

include hL in
theorem ds_g_a2 (x : Fin m ⊕ Fin n) : ds_g R Q e (ds_a2 R x) = ds_c1 R e x := by
  show ds_gR R Q e ⟨(ds_X, .inr (ds_ρ R x)), _⟩ = _
  rw [ds_gR_sym, if_neg (ds_hrX R hL _), if_pos rfl]
  rfl

include he in
theorem ds_g_c1 (x : Fin m ⊕ Fin n) : ds_g R Q e (ds_c1 R e x) = ds_c2 e x := by
  show Sum.inr (Q.next _) = _
  apply congrArg Sum.inr
  apply Subtype.ext
  show (ds_Y, Q.rot ds_Y (.inr (.inl (e (ds_ρ R x))))) = (ds_Y, .inr (.inl (e x)))
  rw [ds_rotY, he]

theorem ds_g_c2 (x : Fin m ⊕ Fin n) : ds_g R Q e (ds_c2 e x) = ds_a1 x := by
  show ds_gQ R Q e ⟨(ds_Y, .inr (.inl (e x))), _⟩ = _
  rw [ds_gQ_sym, if_neg (ds_hqY Q _), if_pos rfl]
  simp [ds_a1]

/-- An orbit of four distinct points. -/
theorem ds_card4 {α : Type} [Fintype α] [DecidableEq α] (g : α → α) (z0 z1 z2 z3 : α)
    (h0 : g z0 = z1) (h1 : g z1 = z2) (h2 : g z2 = z3) (h3 : g z3 = z0)
    (n01 : z0 ≠ z1) (n02 : z0 ≠ z2) (n03 : z0 ≠ z3) (n12 : z1 ≠ z2) (n13 : z1 ≠ z3)
    (n23 : z2 ≠ z3) : (orb g z0).card = 4 := by
  have hT : orb g z0 = {z0, z1, z2, z3} := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨i, rfl⟩ := mem_orb.1 hy
      clear hy
      induction i with
      | zero => simp
      | succ i ih =>
        rw [iterate_succ_apply']
        simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
        rcases ih with h | h | h | h <;> rw [h] <;> simp [h0, h1, h2, h3]
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact mem_orb.2 ⟨0, rfl⟩
      · exact mem_orb.2 ⟨1, by simp [h0]⟩
      · exact mem_orb.2 ⟨2, by simp [h0, h1]⟩
      · exact mem_orb.2 ⟨3, by simp [h0, h1, h2]⟩
  rw [hT, Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
    Finset.card_insert_of_notMem (by simp [n12, n13]), Finset.card_pair n23]

include hL he in
theorem ds_orb4 (y : ds_D L P m n) (hy : y ∉ Set.range (ds_ι (L := L) (P := P) e)) :
    (orb (ds_g R Q e) y).card = 4 := by
  obtain ⟨x, hx⟩ := ds_compl R e y hy
  have g1 := ds_g_a1 R Q e (P := P) x
  have g2 := ds_g_a2 R Q e hL x
  have g3 := ds_g_c1 R Q e he x
  have g4 := ds_g_c2 R Q e (L := L) x
  have n12 : (ds_a1 x : ds_D L P m n) ≠ ds_a2 R x := by simp [ds_a1, ds_a2, ds_X]
  have n13 : (ds_a1 x : ds_D L P m n) ≠ ds_c1 R e x := by simp [ds_a1, ds_c1]
  have n14 : (ds_a1 x : ds_D L P m n) ≠ ds_c2 e x := by simp [ds_a1, ds_c2]
  have n23 : (ds_a2 R x : ds_D L P m n) ≠ ds_c1 R e x := by simp [ds_a2, ds_c1]
  have n24 : (ds_a2 R x : ds_D L P m n) ≠ ds_c2 e x := by simp [ds_a2, ds_c2]
  have n34 : (ds_c1 R e x : ds_D L P m n) ≠ ds_c2 e x := by simp [ds_c1, ds_c2, ds_Y]
  rcases hx with rfl | rfl | rfl | rfl
  · exact ds_card4 _ _ _ _ _ g1 g2 g3 g4 n12 n13 n14 n23 n24 n34
  · exact ds_card4 _ _ _ _ _ g2 g3 g4 g1 n23 n24 n12.symm n34 n13.symm n14.symm
  · exact ds_card4 _ _ _ _ _ g3 g4 g1 g2 n34 n13.symm n23.symm n14.symm n24.symm n12
  · exact ds_card4 _ _ _ _ _ g4 g1 g2 g3 n14.symm n24.symm n34.symm n12 n13 n23

include hL he in
theorem ds_g_surj : Surjective (ds_g R Q e) := by
  intro y
  by_cases hy : y ∈ Set.range (ds_ι (L := L) (P := P) e)
  · obtain ⟨d, rfl⟩ := hy
    obtain ⟨d', rfl⟩ := (Finite.injective_iff_surjective.mp (next_inj (ds_R' R Q e hL))) d
    exact ⟨_, ds_comm R Q e hL d'⟩
  · obtain ⟨x, hx⟩ := ds_compl R e y hy
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨_, ds_g_c2 R Q e x⟩
    · exact ⟨_, ds_g_a1 R Q e x⟩
    · exact ⟨_, ds_g_a2 R Q e hL x⟩
    · exact ⟨_, ds_g_c1 R Q e he x⟩

/-- The six darts of the surgery at a symbol. -/
noncomputable def ds_pt (q : Fin 6) (x : Fin m ⊕ Fin n) : ds_D L P m n :=
  match q with
  | ⟨0, _⟩ => ds_a0 R x
  | ⟨1, _⟩ => ds_a1 x
  | ⟨2, _⟩ => ds_a2 R x
  | ⟨3, _⟩ => ds_c0 R Q e x
  | ⟨4, _⟩ => ds_c1 R e x
  | _ => ds_c2 e x

/-- Which of the six darts. -/
def ds_kind : ds_D L P m n → ℕ
  | .inl d => if d.1.2 = ds_X then 1 else if d.1.1 = ds_X then 2 else 0
  | .inr d => if d.1.2 = ds_Y then 4 else if d.1.1 = ds_Y then 5 else 3

include hL in
theorem ds_pX_ne (x : Fin m ⊕ Fin n) : ds_pX R x ≠ ds_X := by
  intro h
  have := (ds_pX_spec R x).2
  rw [h] at this
  exact ds_hrX R hL x this

theorem ds_uY_ne (j : Fin (m + n)) : ds_uY Q j ≠ ds_Y := by
  intro h
  have := (ds_uY_spec Q j).2
  rw [h] at this
  exact ds_hqY Q j this

include hL in
theorem ds_kind_pt (q : Fin 6) (x : Fin m ⊕ Fin n) : ds_kind (ds_pt R Q e q x) = q.val := by
  fin_cases q
  · show ds_kind (ds_a0 (P := P) R x) = 0
    simp only [ds_kind, ds_a0]
    rw [if_neg (by simp [ds_X]), if_neg (ds_pX_ne R hL x)]
  · show ds_kind (ds_a1 (L := L) (P := P) x) = 1
    simp [ds_kind, ds_a1]
  · show ds_kind (ds_a2 (P := P) R x) = 2
    simp [ds_kind, ds_a2, ds_X]
  · show ds_kind (ds_c0 R Q e x) = 3
    simp only [ds_kind, ds_c0]
    rw [if_neg (by simp [ds_Y]), if_neg (ds_uY_ne Q _)]
  · show ds_kind (ds_c1 (L := L) R e x) = 4
    simp [ds_kind, ds_c1]
  · show ds_kind (ds_c2 (L := L) (P := P) e x) = 5
    simp [ds_kind, ds_c2, ds_Y]

include hL in
theorem ds_pt_inj : Injective (fun q : Fin 6 × (Fin m ⊕ Fin n) => ds_pt R Q e q.1 q.2) := by
  rintro ⟨q, x⟩ ⟨q', x'⟩ h
  simp only at h
  have hq : q = q' := Fin.ext (by
    rw [← ds_kind_pt R Q e hL q x, ← ds_kind_pt R Q e hL q' x', h])
  subst hq
  have hρ := ds_ρ_inj R
  have he' := e.injective
  fin_cases q
  · change ds_a0 R x = ds_a0 R x' at h
    simp only [ds_a0, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    rw [Sum.inr_injective h.2]
  · change (ds_a1 x : ds_D L P m n) = ds_a1 x' at h
    simp only [ds_a1, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    rw [Sum.inr_injective h.1]
  · change (ds_a2 R x : ds_D L P m n) = ds_a2 R x' at h
    simp only [ds_a2, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    rw [hρ (Sum.inr_injective h.2)]
  · change ds_c0 R Q e x = ds_c0 R Q e x' at h
    simp only [ds_c0, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    rw [hρ (he' (Sum.inl_injective h.2))]
  · change (ds_c1 R e x : ds_D L P m n) = ds_c1 R e x' at h
    simp only [ds_c1, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    rw [hρ (he' (Sum.inl_injective h.1))]
  · change (ds_c2 e x : ds_D L P m n) = ds_c2 e x' at h
    simp only [ds_c2, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    rw [he' (Sum.inl_injective h.2)]

theorem ds_f1 (x : Fin m ⊕ Fin n) :
    Sum.map R.next Q.next (ds_a0 (P := P) R x) = ds_a1 x := by
  show Sum.inl (R.next _) = _
  apply congrArg Sum.inl
  apply Subtype.ext
  show (Sum.inr x, R.rot (.inr x) (ds_pX R x)) = (Sum.inr x, ds_X)
  rw [(ds_pX_spec R x).2]

theorem ds_f4 (x : Fin m ⊕ Fin n) :
    Sum.map R.next Q.next (ds_c0 R Q e x) = ds_c1 (L := L) R e x := by
  show Sum.inr (Q.next _) = _
  apply congrArg Sum.inr
  apply Subtype.ext
  show (_, Q.rot (.inr (.inl (e (ds_ρ R x)))) (ds_uY Q (e (ds_ρ R x)))) = (_, ds_Y)
  rw [(ds_uY_spec Q _).2]

theorem ds_g0 (x : Fin m ⊕ Fin n) :
    ds_g R Q e (ds_a0 R x) = Sum.map R.next Q.next (ds_c2 e x) := by
  show ds_gR R Q e ⟨(ds_pX R x, .inr x), _⟩ = _
  rw [ds_gR_sym, if_pos (ds_pX_spec R x).2]
  rfl

theorem ds_g3 (x : Fin m ⊕ Fin n) :
    ds_g R Q e (ds_c0 R Q e x) = Sum.map R.next Q.next (ds_a2 R x) := by
  show ds_gQ R Q e ⟨(ds_uY Q (e (ds_ρ R x)), .inr (.inl (e (ds_ρ R x)))), _⟩ = _
  rw [ds_gQ_sym, if_pos (ds_uY_spec Q _).2]
  show Sum.inl (R.next _) = Sum.inl (R.next _)
  congr 2
  simp

theorem ds_gf (y : ds_D L P m n)
    (hy : ∀ x, y ≠ ds_pt R Q e 0 x ∧ y ≠ ds_pt R Q e 2 x ∧ y ≠ ds_pt R Q e 3 x ∧
      y ≠ ds_pt R Q e 5 x) :
    ds_g R Q e y = Sum.map R.next Q.next y := by
  rcases y with ⟨⟨u, v⟩, h⟩ | ⟨⟨u, v⟩, h⟩
  · rcases v with b | x
    · rfl
    · show ds_gR R Q e ⟨(u, .inr x), h⟩ = _
      rw [ds_gR_sym]
      have h0 := (hy x).1
      by_cases hr : R.rot (.inr x) u = ds_X
      · exfalso
        apply h0
        have hu : u = ds_pX R x := rot_inj R (.inr x) h (ds_pX_spec R x).1
          (hr.trans (ds_pX_spec R x).2.symm)
        subst hu
        rfl
      · rw [if_neg hr]
        by_cases hu : u = ds_X
        · exfalso
          subst hu
          obtain ⟨x', rfl⟩ := ds_ρ_surj R x
          exact (hy x').2.1 rfl
        · rw [if_neg hu]
          rfl
  · rcases v with b | j | z
    · rfl
    · show ds_gQ R Q e ⟨(u, .inr (.inl j)), h⟩ = _
      rw [ds_gQ_sym]
      by_cases hq : Q.rot (.inr (.inl j)) u = ds_Y
      · exfalso
        obtain ⟨x, hx⟩ := ds_ρ_surj R (e.symm j)
        have hj : e (ds_ρ R x) = j := by rw [hx]; simp
        have hu : u = ds_uY Q j := rot_inj Q (.inr (.inl j)) h (ds_uY_spec Q j).1
          (hq.trans (ds_uY_spec Q j).2.symm)
        apply (hy x).2.2.1
        subst hu
        show _ = ds_c0 R Q e x
        unfold ds_c0
        congr 3 <;> rw [hj]
      · rw [if_neg hq]
        by_cases hu : u = ds_Y
        · exfalso
          subst hu
          apply (hy (e.symm j)).2.2.2
          show _ = ds_c2 e (e.symm j)
          simp [ds_c2]
        · rw [if_neg hu]
          rfl
    · exact z.elim0

include hL he in
theorem ds_faces : R.faces + Q.faces ≤ (ds_R' R Q e hL).faces + (m + n) := by
  have hf : Injective (Sum.map R.next Q.next : ds_D L P m n → ds_D L P m n) :=
    (next_inj R).sumMap (next_inj Q)
  have hnf : norb (Sum.map R.next Q.next : ds_D L P m n → ds_D L P m n) = R.faces + Q.faces := by
    rw [norb_sum, ← faces_eq, ← faces_eq]
  have hle := norb_surgeries hf (ds_pt R Q e) (ds_pt_inj R Q e hL)
    (fun x => ds_f1 R Q x) (fun x => ds_g_a1 R Q e x) (fun x => ds_f4 R Q e x)
    (fun x => ds_g_c1 R Q e he x) (fun x => ds_g0 R Q e x) (fun x => ds_g3 R Q e x)
    (fun x => ds_g_a2 R Q e hL x) (fun x => ds_g_c2 R Q e x) (ds_gf R Q e)
  have hgi : Injective (ds_g R Q e) :=
    Finite.injective_iff_surjective.mpr (ds_g_surj R Q e hL he)
  have hext := norb_extend (next_inj (ds_R' R Q e hL)) hgi (ds_ι e) (ds_ι_inj e)
    (ds_comm R Q e hL) 4 (by norm_num) (ds_orb4 R Q e hL he)
  have hcard : Fintype.card (ds_D L P m n) - Fintype.card (Dart (L + P + 1) m n) =
      4 * (m + n) := by
    rw [Fintype.card_sum, card_dart, card_dart, card_dart]
    have : 2 * ((L + 1) * m + (L + 1) * n + m * n) + 2 * ((P + 2) * (m + n) + (P + 2) * 0 +
        (m + n) * 0) = 2 * ((L + P + 1) * m + (L + P + 1) * n + m * n) + 4 * (m + n) := by
      ring
    omega
  rw [hcard, ← faces_eq] at hext
  omega

end build

/-- The diamond sum of `R` and a rotation system of `K_{p,m+n}` at one row of each. -/
theorem dsum {l m n p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p) (hs : 1 ≤ m + n) (R : Rot l m n)
    (Q : Rot p (m + n) 0) :
    ∃ R' : Rot (l + p - 2) m n, R.faces + Q.faces ≤ R'.faces + (m + n) := by
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 2 := ⟨p - 2, by omega⟩
  have hL : 1 ≤ L := by omega
  have hc : Fintype.card (Fin m ⊕ Fin n) = Fintype.card (Fin (m + n)) := by simp
  obtain ⟨x0⟩ : Nonempty (Fin m ⊕ Fin n) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl ⟨0, hm⟩⟩
  obtain ⟨e, he⟩ := ds_conj hc (ds_ρ R) (ds_σ Q) (ds_ρ_inj R) (ds_σ_inj Q) (ds_ρ_tr R)
    (ds_σ_tr Q) x0 ⟨0, by omega⟩
  rw [show L + 1 + (P + 2) - 2 = L + P + 1 by omega]
  exact ⟨ds_R' R Q e hL, ds_faces R Q e hL he⟩

end WhiteGenus
