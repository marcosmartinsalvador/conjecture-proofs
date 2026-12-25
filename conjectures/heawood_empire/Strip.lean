import conjectures.heawood_empire.Tube
import conjectures.heawood_empire.Flip

/-!
# Cutting along a strip from a country back to itself

Four triangles in a row, `0 p q`, `q p r`, `r p s`, `r s 0`, lead from a country back to itself.  The three
borders in between are taken out.  What is left of the strip is two triangles, `0 r q` and `0 p s`, and
the country falls into two.  The map stays in one piece when some current, whose sum round every
triangle is zero, has a sum round the first of them that is not zero.
-/

open Function

namespace HeawoodEmpire
open TubeTab

namespace StripTab
/-- The sides: three for each triangle.  `o6` stay, `g6` go; `n4` is the next one, `r6` the other side of a border. -/
def n4 : Fin 12 → Fin 12 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
def o6 : Fin 6 → Fin 12 := ![11, 5, 2, 0, 7, 10]
def g6 : Fin 6 → Fin 12 := ![1, 3, 4, 6, 8, 9]
def r6 : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
/-- A side that stays and starts where the side that goes does. -/
def rp : Fin 6 → Fin 6 := ![4, 2, 4, 1, 5, 1]
theorem cases12 : ∀ k : Fin 12, (∃ i, k = o6 i) ∨ ∃ i, k = g6 i := by decide
theorem o6_g6 : ∀ i j, o6 i ≠ g6 j := by decide
theorem o6_inj : ∀ {i j}, o6 i = o6 j → i = j := by decide
theorem g6_inj : ∀ {i j}, g6 i = g6 j → i = j := by decide
theorem su3 : ∀ k, su (su (su k)) = k := by decide
theorem su_ne : ∀ k, su k ≠ k := by decide
end StripTab
open StripTab

namespace Darts
variable {D : Type} (E : Darts D)

/-- A strip of four triangles in a map. -/
structure Strip (r : Fin 12 → D) : Prop where
  inj : Injective r
  nx : ∀ k, E.nxt (r k) = r (n4 k)
  rv : ∀ i, E.rev (r (g6 i)) = r (g6 (r6 i))

namespace Strip
abbrev Kept (r : Fin 12 → D) : Type := {d : D // ∀ k, r (g6 k) ≠ d}

variable {E} {r : Fin 12 → D} (R : E.Strip r)

include R in
theorem kept (i : Fin 6) : ∀ k, r (g6 k) ≠ r (o6 i) := fun k h => o6_g6 i k (R.inj h).symm

include R in
theorem kept_nxt {d : D} (h : ∀ k, r (g6 k) ≠ d) (ho : ¬ ∃ i, r (o6 i) = d) :
    ∀ k, r (g6 k) ≠ E.nxt d := by
  intro k e
  have h1 : d = r (n4 (n4 (g6 k))) := by
    rw [← R.nx, ← R.nx, e, E.nxt3]
  rcases cases12 (n4 (n4 (g6 k))) with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ho ⟨i, by rw [h1, hi]⟩
  · exact h i (by rw [h1, hi])

include R in
theorem kept_rev {d : D} (h : ∀ k, r (g6 k) ≠ d) : ∀ k, r (g6 k) ≠ E.rev d := by
  intro k e
  exact h (r6 k) (by rw [← R.rv, e, E.rev_rev])

open Classical in
/-- The next side after the cut. -/
noncomputable def cnxt (d : Kept r) : Kept r :=
  if h : ∃ i, r (o6 i) = d.1 then ⟨r (o6 (su h.choose)), R.kept _⟩
  else ⟨E.nxt d.1, R.kept_nxt d.2 h⟩

theorem cnxt_old (i) : cnxt R ⟨r (o6 i), R.kept i⟩ = ⟨r (o6 (su i)), R.kept _⟩ := by
  have h : ∃ j, r (o6 j) = r (o6 i) := ⟨i, rfl⟩
  have : h.choose = i := o6_inj (R.inj h.choose_spec)
  rw [cnxt, dite_eq_left h]
  simp only [this]

theorem cnxt_out (d : Kept r) (h : ¬ ∃ i, r (o6 i) = d.1) : cnxt R d = ⟨E.nxt d.1, R.kept_nxt d.2 h⟩ := by
  rw [cnxt, dite_eq_right h]

theorem cut_cases (d : Kept r) : (∃ i, d = ⟨r (o6 i), R.kept i⟩) ∨ ¬ ∃ i, r (o6 i) = d.1 := by
  by_cases h : ∃ i, r (o6 i) = d.1
  · obtain ⟨i, h⟩ := h; exact .inl ⟨i, Subtype.ext h.symm⟩
  · exact .inr h

include R in
theorem ring_out {d : D} (h : ¬ ∃ i, r (o6 i) = d) (hk : ∀ k, r (g6 k) ≠ d) :
    ¬ ∃ i, r (o6 i) = E.nxt d := by
  rintro ⟨i, e⟩
  have h1 : d = r (n4 (n4 (o6 i))) := by rw [← R.nx, ← R.nx, e, E.nxt3]
  rcases cases12 (n4 (n4 (o6 i))) with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact h ⟨j, by rw [h1, hj]⟩
  · exact hk j (by rw [h1, hj])

theorem cnxt3 (d : Kept r) : cnxt R (cnxt R (cnxt R d)) = d := by
  rcases cut_cases R d with ⟨i, rfl⟩ | h
  · rw [cnxt_old, cnxt_old, cnxt_old]; simp only [su3]
  · have h' := ring_out R h d.2
    rw [cnxt_out R d h, cnxt_out R ⟨E.nxt d.1, R.kept_nxt d.2 h⟩ h',
      cnxt_out R ⟨E.nxt (E.nxt d.1), _⟩ (ring_out R h' (R.kept_nxt d.2 h))]
    exact Subtype.ext (E.nxt3 _)

/-- What keeps the map in one piece: a current that does not add up to zero round the cut. -/
structure Cur (E : Darts D) (r : Fin 12 → D) (κ : D → ℤ) : Prop where
  rv : ∀ d, κ (E.rev d) = -κ d
  tri : ∀ d, κ d + κ (E.nxt d) + κ (E.nxt (E.nxt d)) = 0
  ne : κ (r (o6 0)) + κ (r (o6 1)) + κ (r (o6 2)) ≠ 0

include R in
theorem cut_conn [Fintype D] {κ : D → ℤ} (hκ : Cur E r κ) (g : Kept r → Prop)
    (h1 : ∀ d, g (cnxt R d) = g d) (h2 : ∀ d, g ⟨E.rev d.1, R.kept_rev d.2⟩ = g d) :
    g ⟨r (o6 0), R.kept 0⟩ = g ⟨r (o6 3), R.kept 3⟩ := by
  classical
  by_contra hne
  let κ' : Kept r → ℤ := fun d => κ d.1
  -- the part with the value of `a0`
  let p : Kept r → Prop := fun d => g d = g ⟨r (o6 0), R.kept 0⟩
  have p1 : ∀ d, p (cnxt R d) ↔ p d := fun d => by simp only [p, h1]
  have p2 : ∀ d, p ⟨E.rev d.1, R.kept_rev d.2⟩ ↔ p d := fun d => by simp only [p, h2]
  have e1 : ∑ d ∈ Finset.univ.filter p, κ' d = 0 := by
    have : ∑ d ∈ Finset.univ.filter p, κ' d = ∑ d ∈ Finset.univ.filter p, -κ' d := by
      refine Finset.sum_bij' (fun d _ => ⟨E.rev d.1, R.kept_rev d.2⟩)
        (fun d _ => ⟨E.rev d.1, R.kept_rev d.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simpa [p2] using hd
      · intro d hd; simpa [p2] using hd
      · intro d _; simp [E.rev_rev]
      · intro d _; simp [E.rev_rev]
      · intro d _; simp only [κ', hκ.rv]; ring
    rw [Finset.sum_neg_distrib] at this; omega
  -- three times the sum, by turning in the triangles
  have inj : Injective (cnxt R) := fun a b hab => by rw [← cnxt3 R a, hab, cnxt3]
  have turn : ∀ f : Kept r → ℤ, ∑ d ∈ Finset.univ.filter p, f (cnxt R d) = ∑ d ∈ Finset.univ.filter p, f d := by
    intro f
    refine Finset.sum_bij (fun d _ => cnxt R d) ?_ (fun a _ b _ h => inj h) ?_ (fun _ _ => rfl)
    · intro d hd; simpa [p1] using hd
    · intro b hb
      obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective.1 inj) b
      exact ⟨a, by simpa [p1] using hb, rfl⟩
  have e2 : ∑ d ∈ Finset.univ.filter p, (κ' d + κ' (cnxt R d) + κ' (cnxt R (cnxt R d))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, turn (fun d => κ' (cnxt R d)), turn κ', e1]; rfl
  set c := κ (r (o6 0)) + κ (r (o6 1)) + κ (r (o6 2)) with hc
  let o : Fin 6 → Kept r := fun i => ⟨r (o6 i), R.kept i⟩
  have oinj : Injective o := fun i j h => o6_inj (R.inj (congrArg Subtype.val h))
  have co : ∀ i, cnxt R (o i) = o (su i) := fun i => cnxt_old R i
  have go : ∀ i, p (o (su i)) ↔ p (o i) := fun i => by rw [← co, p1]
  have a0 : p (o 0) := rfl
  have a1 : p (o 1) := (go 0).2 a0
  have a2 : p (o 2) := (go 1).2 a1
  have b0 : ¬ p (o 3) := fun h => hne h.symm
  have b1 : ¬ p (o 4) := fun h => b0 ((go 3).1 h)
  have b2 : ¬ p (o 5) := fun h => b1 ((go 4).1 h)
  have e3 : ∑ d ∈ Finset.univ.filter p, (κ' d + κ' (cnxt R d) + κ' (cnxt R (cnxt R d))) =
      ∑ d ∈ ({o 0, o 1, o 2} : Finset (Kept r)), (κ' d + κ' (cnxt R d) + κ' (cnxt R (cnxt R d))) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> simp [a0, a1, a2]
    · intro d hd hn
      rcases cut_cases R d with ⟨i, rfl⟩ | h
      · exfalso
        have hp : p (o i) := by simpa using hd
        have hn' : o i ∉ ({o 0, o 1, o 2} : Finset (Kept r)) := hn
        fin_cases i
        · exact hn' (by simp)
        · exact hn' (by simp)
        · exact hn' (by simp)
        · exact b0 hp
        · exact b1 hp
        · exact b2 hp
      · have h' := ring_out R h d.2
        rw [cnxt_out R d h, cnxt_out R _ h']
        exact hκ.tri d.1
  rw [e3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at e2
  · simp only [co] at e2
    have q : ∀ i, κ' (o i) = κ (r (o6 i)) := fun _ => rfl
    simp only [q, show su 0 = 1 from rfl, show su 1 = 2 from rfl, show su 2 = 0 from rfl] at e2
    exact hκ.ne (by omega)
  · simp only [Finset.mem_singleton]; exact fun h => absurd (oinj h) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact absurd (oinj h) (by decide)
    · exact absurd (oinj h) (by decide)

theorem cnxt_ne (d : Kept r) : cnxt R d ≠ d := by
  rcases cut_cases R d with ⟨i, rfl⟩ | h
  · rw [cnxt_old]
    exact fun e => su_ne i (o6_inj (R.inj (congrArg Subtype.val e)))
  · rw [cnxt_out R d h]; exact fun e => E.nxt_ne d.1 (congrArg Subtype.val e)

/-- The map after the cut. -/
noncomputable def cut [Fintype D] {κ : D → ℤ} (hκ : Cur E r κ) : Darts (Kept r) where
  nxt := cnxt R
  nxt3 := cnxt3 R
  nxt_ne := cnxt_ne R
  rev := fun d => ⟨E.rev d.1, R.kept_rev d.2⟩
  rev_rev := fun d => Subtype.ext (E.rev_rev d.1)
  rev_ne := fun d e => E.rev_ne d.1 (congrArg Subtype.val e)
  tw := fun _ => false
  tw_rev := fun _ => rfl
  root := ⟨r (o6 0), R.kept 0⟩
  conn := fun g h1 h2 => by
    classical
    have ab := cut_conn R hκ g h1 h2
    have o1 : ∀ i, g ⟨r (o6 (su i)), R.kept _⟩ = g ⟨r (o6 i), R.kept i⟩ := fun i => by
      rw [← cnxt_old R i, h1]
    have ob : ∀ i, g ⟨r (o6 i), R.kept i⟩ = g ⟨r (o6 0), R.kept 0⟩ := by
      intro i
      fin_cases i
      · rfl
      · exact o1 0
      · exact (o1 1).trans (o1 0)
      · exact ab.symm
      · exact (o1 3).trans ab.symm
      · exact (o1 4).trans ((o1 3).trans ab.symm)
    let G : D → Prop := fun d => if h : ∀ k, r (g6 k) ≠ d then g ⟨d, h⟩ else g ⟨r (o6 0), R.kept 0⟩
    have Gk : ∀ d (h : ∀ k, r (g6 k) ≠ d), G d = g ⟨d, h⟩ := fun d h => dite_eq_left h
    have Gr : ∀ k, G (r k) = g ⟨r (o6 0), R.kept 0⟩ := by
      intro k
      rcases cases12 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [Gk _ (R.kept i), ob]
      · exact dite_eq_right fun h => h i rfl
    have G1 : ∀ d, G (E.nxt d) = G d := by
      intro d
      by_cases h : ∃ k, r k = d
      · obtain ⟨k, rfl⟩ := h; rw [R.nx, Gr, Gr]
      · have a : ∀ k, r (g6 k) ≠ d := fun k e => h ⟨_, e⟩
        have b : ¬ ∃ i, r (o6 i) = d := fun ⟨i, e⟩ => h ⟨_, e⟩
        rw [Gk d a, Gk _ (R.kept_nxt a b), ← cnxt_out R ⟨d, a⟩ b, h1]
    have G2 : ∀ d, G (E.rev d) = G d := by
      intro d
      by_cases h : ∀ k, r (g6 k) ≠ d
      · rw [Gk d h, Gk _ (R.kept_rev h), h2 ⟨d, h⟩]
      · push Not at h
        obtain ⟨k, rfl⟩ := h
        rw [R.rv, Gr, Gr]
    have h := E.conn G G1 G2
    intro d
    rw [← Gk d.1 d.2, h, ← h (r (o6 0)), Gr]


section
variable [Fintype D] {κ : D → ℤ} (hκ : Cur E r κ)
@[simp] theorem cut_nxt (d) : (cut R hκ).nxt d = cnxt R d := rfl
@[simp] theorem cut_rev (d) : (cut R hκ).rev d = ⟨E.rev d.1, R.kept_rev d.2⟩ := rfl

variable {K : Type} {vt : D → K}

omit [Fintype D] in
include R in
theorem gone_vt (T : Tw E vt) (i) : vt (r (g6 i)) = vt (r (o6 (rp i))) := by
  have h : ∀ i, vt (r (g6 i)) = vt (r (n4 (g6 (r6 i)))) := fun i => by
    rw [← R.nx, ← T.hv, R.rv]
    exact congrArg (fun k => vt (r (g6 k))) ((by decide : ∀ i, i = r6 (r6 i)) i)
  fin_cases i
  · exact (h 0).trans (h 2)
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact (h 5).trans (h 3)

/-- What tells the two parts of the country apart: `α` holds on the side of the first triangle. -/
structure Side (E : Darts D) (r : Fin 12 → D) (vt : D → K) (α : D → Prop) : Prop where
  z : vt (r (o6 0)) = vt (r (o6 3))
  out : ∀ i, i ≠ 0 → i ≠ 3 → vt (r (o6 i)) ≠ vt (r (o6 3))
  a0 : α (r (o6 0))
  a3 : ¬ α (r (o6 3))
  eq : ∀ d, vt (E.nxt d) = vt (r (o6 3)) → d ≠ r (o6 2) → d ≠ r (o6 5) → (α (E.rev d) ↔ α (E.nxt d))
  a2 : α (E.rev (r (o6 2)))
  a5 : ¬ α (E.rev (r (o6 5)))

open Classical in
/-- The countries after the cut: `none` is the new one. -/
noncomputable def vS (r : Fin 12 → D) (vt : D → K) (α : D → Prop) (d : D) : Option K :=
  if vt d = vt (r (o6 3)) ∧ α d then none else some (vt d)

omit [Fintype D] in
include R in
theorem cut_card [Fintype D] [Fintype (Kept r)] : Fintype.card (Kept r) + 6 = Fintype.card D := by
  classical
  have h1 : Injective fun k => r (g6 k) := fun a b e => g6_inj (R.inj e)
  have h2 : Fintype.card (Kept r) = (Finset.univ.filter fun d : D => ∀ k, r (g6 k) ≠ d).card :=
    Fintype.card_subtype _
  have h3 : (Finset.univ.filter fun d : D => ¬ ∀ k, r (g6 k) ≠ d) = Finset.univ.image fun k => r (g6 k) := by
    ext d; simp
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D)) fun d => ∀ k, r (g6 k) ≠ d
  rw [h3, Finset.card_image_of_injective _ h1, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h4
  rw [h2]; exact h4

theorem cut_tw {α : D → Prop} (T : Tw E vt) (A : Side E r vt α) :
    Tw (cut R hκ) fun d : Kept r => vS r vt α d.1 := by
  classical
  have rv' : ∀ d, vt (E.rev d) = vt (E.nxt d) := T.hv
  have gv := gone_vt R T
  -- the start of the other side of a side that stays
  have ov : ∀ i, vt (E.rev (r (o6 i))) = vt (r (o6 (su i))) := by
    intro i
    rw [rv', R.nx]
    fin_cases i
    · exact gv 5
    · exact gv 1
    · exact A.z.symm
    · exact gv 0
    · exact gv 4
    · exact A.z
  have some_ : ∀ d, vt d ≠ vt (r (o6 3)) → vS r vt α d = some (vt d) := fun d h => by simp [vS, h]
  have hvn : ∀ d : Kept r, vS r vt α (E.rev d.1) = vS r vt α (cnxt R d).1 := by
    intro d
    rcases cut_cases R d with ⟨i, rfl⟩ | h
    · rw [cnxt_old]
      have h2 := ov i
      by_cases c : su i = 0
      · obtain rfl : i = 2 := (by decide : ∀ i, su i = 0 → i = 2) i c
        have e1 : vt (E.rev (r (o6 2))) = vt (r (o6 3)) := h2.trans A.z
        simp only [vS, e1, A.a2, show su 2 = 0 from rfl, A.z, A.a0, and_self, ite_true]
      by_cases c' : su i = 3
      · obtain rfl : i = 5 := (by decide : ∀ i, su i = 3 → i = 5) i c'
        have e1 : vt (E.rev (r (o6 5))) = vt (r (o6 3)) := h2
        simp only [vS, e1, A.a5, show su 5 = 3 from rfl, A.a3, and_false, ite_false]
      · have h3 := A.out _ c c'
        rw [some_ _ (by rw [h2]; exact h3), some_ _ h3, h2]
    · rw [cnxt_out R d h]
      by_cases c : vt (E.nxt d.1) = vt (r (o6 3))
      · have := A.eq d.1 c (fun e => h ⟨2, e.symm⟩) (fun e => h ⟨5, e.symm⟩)
        simp only [vS, rv', this]
      · rw [some_ _ (by rw [rv']; exact c), some_ _ c, rv']
  refine ⟨fun _ => rfl, hvn, fun k => ?_, fun g hg => ?_⟩
  · rcases k with _ | k
    · exact ⟨⟨_, R.kept 0⟩, by simp [vS, A.z, A.a0]⟩
    · by_cases hk : k = vt (r (o6 3))
      · exact ⟨⟨_, R.kept 3⟩, by simp [vS, A.a3, hk]⟩
      · obtain ⟨d, rfl⟩ := T.sur k
        by_cases h : ∀ k, r (g6 k) ≠ d
        · exact ⟨⟨d, h⟩, some_ _ hk⟩
        · push Not at h
          obtain ⟨i, rfl⟩ := h
          exact ⟨⟨_, R.kept (rp i)⟩, by rw [gv] at hk ⊢; exact some_ _ hk⟩
  · have hg' : ∀ d : Kept r, g ⟨E.rev d.1, R.kept_rev d.2⟩ = g (cnxt R d) := hg
    have k0 : ∀ d, vt d = vt (r (o6 3)) → ∀ k, r (g6 k) ≠ d := by
      rintro _ h i rfl
      rw [gv] at h
      have : ∀ i, rp i ≠ 0 ∧ rp i ≠ 3 := by decide
      exact A.out _ (this i).1 (this i).2 h
    have gc : ∀ {a b : D} (ha hb), a = b → g ⟨a, ha⟩ = g ⟨b, hb⟩ := by rintro a _ ha hb rfl; rfl
    -- the two parts of the country
    have part : ∀ (β : D → Prop) (c : Kept r),
        (∀ d, vt (E.nxt d) = vt (r (o6 3)) → d ≠ r (o6 2) → d ≠ r (o6 5) → (β (E.rev d) ↔ β (E.nxt d))) →
        (∀ h, β (E.rev (r (o6 2))) → g ⟨E.rev (r (o6 2)), h⟩ = g c) →
        (∀ h, β (E.rev (r (o6 5))) → g ⟨E.rev (r (o6 5)), h⟩ = g c) →
        (∀ h, β (r (o6 3)) → g ⟨r (o6 3), h⟩ = g c) → (∀ h, β (r (o6 0)) → g ⟨r (o6 0), h⟩ = g c) →
        ∀ d (h : ∀ k, r (g6 k) ≠ d), vt d = vt (r (o6 3)) → β d → g ⟨d, h⟩ = g c := by
      intro β c b1 b2 b5 b3 b0 d h hd hb
      let G : D → Prop := fun d => vt d = vt (r (o6 3)) → β d → ∀ h, g ⟨d, h⟩ = g c
      have hG : ∀ d, G (E.rev d) = G (E.nxt d) := by
        intro d
        by_cases c1 : vt (E.nxt d) = vt (r (o6 3))
        · by_cases c2 : d = r (o6 2)
          · subst c2
            refine propext ⟨fun _ _ hb h => ?_, fun _ _ hb h => b2 h hb⟩
            have e : E.nxt (r (o6 2)) = r (o6 3) := R.nx _
            rw [e] at hb
            exact (gc _ (R.kept 3) e).trans (b3 _ hb)
          by_cases c3 : d = r (o6 5)
          · subst c3
            refine propext ⟨fun _ _ hb h => ?_, fun _ _ hb h => b5 h hb⟩
            have e : E.nxt (r (o6 5)) = r (o6 0) := R.nx _
            rw [e] at hb
            exact (gc _ (R.kept 0) e).trans (b0 _ hb)
          have c4 : ∀ i, r (o6 i) ≠ d := by
            rintro i rfl
            have h1 := ov i
            rw [rv', c1] at h1
            have : ∀ i, i ≠ 2 → i ≠ 5 → su i ≠ 0 ∧ su i ≠ 3 := by decide
            have := this i (fun e => c2 (by rw [e])) (fun e => c3 (by rw [e]))
            exact A.out _ this.1 this.2 h1.symm
          have c5 : ∀ k, r (g6 k) ≠ d := by
            rintro i rfl
            refine k0 (E.rev (r (g6 i))) (by rw [rv']; exact c1) (r6 i) (R.rv i).symm
          have h1 := hg' ⟨d, c5⟩
          rw [cnxt_out R ⟨d, c5⟩ (by rintro ⟨i, e⟩; exact c4 i e)] at h1
          simp only [G, rv', b1 d c1 c2 c3]
          refine propext ⟨fun q a b h => ?_, fun q a b h => ?_⟩
          · rw [← h1]; exact q a b _
          · rw [h1]; exact q a b _
        · have c1' : vt (E.rev d) ≠ vt (r (o6 3)) := by rw [rv']; exact c1
          exact propext ⟨fun _ a => absurd a c1, fun _ a => absurd a c1'⟩
      have := T.sep G hG d (r (o6 3)) hd
      refine this.mpr ?_ hd hb h
      exact fun _ hb h => b3 h hb
    have z2 : ∀ h, g ⟨E.rev (r (o6 2)), h⟩ = g ⟨r (o6 0), R.kept 0⟩ := fun h => by
      have := hg' ⟨_, R.kept 2⟩
      rwa [cnxt_old] at this
    have z5 : ∀ h, g ⟨E.rev (r (o6 5)), h⟩ = g ⟨r (o6 3), R.kept 3⟩ := fun h => by
      have := hg' ⟨_, R.kept 5⟩
      rwa [cnxt_old] at this
    have pA := part α ⟨_, R.kept 0⟩ A.eq (fun h _ => z2 h) (fun _ q => absurd q A.a5) (fun _ q => absurd q A.a3)
      (fun _ _ => rfl)
    have pB := part (fun d => ¬ α d) ⟨_, R.kept 3⟩ (fun d a b c => not_congr (A.eq d a b c))
      (fun _ q => absurd A.a2 q) (fun h _ => z5 h) (fun _ _ => rfl) (fun _ q => absurd A.a0 q)
    -- the other countries
    let G : D → Prop := fun d => vt d ≠ vt (r (o6 3)) →
      if h : ∀ k, r (g6 k) ≠ d then g ⟨d, h⟩ else ∀ i, r (g6 i) = d → g ⟨r (o6 (rp i)), R.kept _⟩
    have G0 : ∀ d (h : ∀ k, r (g6 k) ≠ d), vt d ≠ vt (r (o6 3)) → G d = g ⟨d, h⟩ := fun d h q => by
      simp only [G, dite_eq_left h]; exact propext ⟨fun a => a q, fun a _ => a⟩
    have G1 : ∀ i, vt (r (g6 i)) ≠ vt (r (o6 3)) ∧ G (r (g6 i)) = g ⟨r (o6 (rp i)), R.kept _⟩ := fun i => by
      have q : vt (r (g6 i)) ≠ vt (r (o6 3)) := fun h => k0 _ h i rfl
      refine ⟨q, ?_⟩
      simp only [G]
      rw [dite_eq_right (fun h => h i rfl)]
      refine propext ⟨fun a => a q i rfl, fun a _ j hj => ?_⟩
      obtain rfl := g6_inj (R.inj hj); exact a
    have G2 : ∀ k, vt (r k) ≠ vt (r (o6 3)) → G (r k) = g ⟨r (o6 (if h : ∃ i, k = o6 i then h.choose else
        if h : ∃ i, k = g6 i then rp h.choose else 0)), R.kept _⟩ := by
      intro k hk
      rcases cases12 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have h : ∃ j, o6 i = o6 j := ⟨i, rfl⟩
        rw [G0 _ (R.kept i) hk]
        refine gc _ _ ?_
        rw [dite_eq_left h, ← h.choose_spec]
      · have h : ¬ ∃ j, g6 i = o6 j := fun ⟨j, e⟩ => o6_g6 _ _ e.symm
        have h' : ∃ j, g6 i = g6 j := ⟨i, rfl⟩
        rw [(G1 i).2]
        refine gc _ _ ?_
        rw [dite_eq_right h, dite_eq_left h', ← g6_inj h'.choose_spec]
    have hG : ∀ d, G (E.rev d) = G (E.nxt d) := by
      intro d
      by_cases c1 : vt (E.nxt d) = vt (r (o6 3))
      · have c1' : vt (E.rev d) = vt (r (o6 3)) := by rw [rv']; exact c1
        exact propext ⟨fun _ a => absurd c1 a, fun _ a => absurd c1' a⟩
      have c1' : vt (E.rev d) ≠ vt (r (o6 3)) := by rw [rv']; exact c1
      by_cases h : ∀ k, r (g6 k) ≠ d
      · rw [G0 _ (R.kept_rev h) c1', hg' ⟨d, h⟩]
        rcases cut_cases R ⟨d, h⟩ with ⟨i, e⟩ | h'
        · have e' : d = r (o6 i) := congrArg Subtype.val e
          subst e'
          rw [cnxt_old]
          have c2 : i ≠ 2 ∧ i ≠ 5 := by
            constructor
            · rintro rfl; exact c1 (congrArg vt (R.nx (o6 2)))
            · rintro rfl; exact c1 ((congrArg vt (R.nx (o6 5))).trans A.z)
          rw [R.nx]
          fin_cases i
          · exact (G1 5).2.symm
          · exact (G1 1).2.symm
          · exact absurd rfl c2.1
          · exact (G1 0).2.symm
          · exact (G1 4).2.symm
          · exact absurd rfl c2.2
        · rw [cnxt_out R _ h', G0 _ (R.kept_nxt h h') c1]
      · push Not at h
        obtain ⟨i, rfl⟩ := h
        rw [R.rv, (G1 _).2, R.nx]
        fin_cases i
        · exact (G0 _ (R.kept 2) (A.out 2 (by decide) (by decide))).symm
        · exact (G1 2).2.symm
        · exact (G0 _ (R.kept 1) (A.out 1 (by decide) (by decide))).symm
        · exact (G0 _ (R.kept 4) (A.out 4 (by decide) (by decide))).symm
        · exact (G1 3).2.symm
        · exact (G0 _ (R.kept 5) (A.out 5 (by decide) (by decide))).symm
    intro d d' h
    by_cases c : vt d.1 = vt (r (o6 3))
    · by_cases a : α d.1
      · have h1 : vS r vt α d.1 = none := by simp [vS, c, a]
        have h2 : vt d'.1 = vt (r (o6 3)) ∧ α d'.1 := by
          by_contra q
          have h3 : vS r vt α d'.1 = some (vt d'.1) := by simp only [vS, ite_eq_right q]
          have := h1.symm.trans (h.trans h3); simp at this
        rw [show d = ⟨d.1, d.2⟩ from rfl, pA d.1 d.2 c a, show d' = ⟨d'.1, d'.2⟩ from rfl, pA d'.1 d'.2 h2.1 h2.2]
      · have h1 : vS r vt α d.1 = some (vt d.1) := by simp [vS, a]
        have h2 : ¬ (vt d'.1 = vt (r (o6 3)) ∧ α d'.1) := by
          intro q
          have h3 : vS r vt α d'.1 = none := by simp only [vS, ite_eq_left q]
          have := h1.symm.trans (h.trans h3); simp at this
        have h3 : vS r vt α d'.1 = some (vt d'.1) := by simp only [vS, ite_eq_right h2]
        have h4 : vt d.1 = vt d'.1 := Option.some.inj (h1.symm.trans (h.trans h3))
        have h5 : vt d'.1 = vt (r (o6 3)) := h4 ▸ c
        rw [show d = ⟨d.1, d.2⟩ from rfl, pB d.1 d.2 c a, show d' = ⟨d'.1, d'.2⟩ from rfl,
          pB d'.1 d'.2 h5 (fun q => h2 ⟨h5, q⟩)]
    · have h1 : vS r vt α d.1 = some (vt d.1) := some_ _ c
      have h3 : vS r vt α d'.1 = some (vt d'.1) := by
        by_contra q
        have : vS r vt α d'.1 = none := by
          unfold vS at q ⊢; split_ifs at q ⊢ with w
          · rfl
          · exact absurd rfl q
        have := h1.symm.trans (h.trans this); simp at this
      have h4 : vt d.1 = vt d'.1 := Option.some.inj (h1.symm.trans (h.trans h3))
      have := T.sep G hG d.1 d'.1 h4
      rwa [G0 _ d.2 c, G0 _ d'.2 (h4 ▸ c)] at this
end

end Strip
end Darts
end HeawoodEmpire
