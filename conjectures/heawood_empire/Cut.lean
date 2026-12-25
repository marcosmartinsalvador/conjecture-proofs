import conjectures.heawood_empire.Tube

/-!
# Cutting a handle

The opposite of a tube.  A ring of six triangles between the triangles `a0 a1 a2` and `b0 b1 b2`
(which need not be faces) is taken out, and the two holes are closed by two triangles.  The map
stays in one piece when some current, whose sum round every face is zero, has a sum round
`a0 a1 a2` that is not zero.
-/

open Function

namespace HeawoodEmpire
open TubeTab
namespace Darts
variable {D : Type} (E : Darts D)

/-- A ring of six triangles in a map. -/
structure Ring (s : Fin 3) (r : Fin 18 → D) : Prop where
  inj : Injective r
  nx : ∀ k, E.nxt (r k) = r (nT s k)
  rv : ∀ k, E.rev (r (new k)) = r (rT (new k))

abbrev Kept (r : Fin 18 → D) : Type := {d : D // ∀ k, r (new k) ≠ d}

theorem old_new (i : Fin 6) (k : Fin 12) : old i ≠ new k := by
  intro h; have := congrArg Fin.val h; simp only [old, new] at this; omega

theorem old_inj {i j : Fin 6} (h : old i = old j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa [old] using this)

theorem su3 : ∀ k, su (su (su k)) = k := by decide
theorem su_ne : ∀ k, su k ≠ k := by decide

variable {E} {s : Fin 3} {r : Fin 18 → D} (R : E.Ring s r)

include R in
theorem Ring.kept (i : Fin 6) : ∀ k, r (new k) ≠ r (old i) := fun k h => old_new i k (R.inj h).symm

include R in
theorem Ring.kept_nxt {d : D} (h : ∀ k, r (new k) ≠ d) (ho : ¬ ∃ i, r (old i) = d) :
    ∀ k, r (new k) ≠ E.nxt d := by
  intro k e
  have h1 : d = r (nT s (nT s (new k))) := by
    rw [← R.nx, ← R.nx, e, E.nxt3]
  rcases cases18 (nT s (nT s (new k))) with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ho ⟨i, by rw [h1, hi]⟩
  · exact h i (by rw [h1, hi])

include R in
theorem Ring.kept_rev {d : D} (h : ∀ k, r (new k) ≠ d) : ∀ k, r (new k) ≠ E.rev d := by
  intro k e
  obtain ⟨l, hl⟩ := rT_new k
  exact h l (by rw [← hl, ← R.rv, e, E.rev_rev])

open Classical in
/-- The next side after the cut. -/
noncomputable def cnxt (d : Kept r) : Kept r :=
  if h : ∃ i, r (old i) = d.1 then ⟨r (old (su h.choose)), R.kept _⟩
  else ⟨E.nxt d.1, R.kept_nxt d.2 h⟩

theorem cnxt_old (i) : cnxt R ⟨r (old i), R.kept i⟩ = ⟨r (old (su i)), R.kept _⟩ := by
  have h : ∃ j, r (old j) = r (old i) := ⟨i, rfl⟩
  have : h.choose = i := old_inj (R.inj h.choose_spec)
  rw [cnxt, dite_eq_left h]
  simp only [this]

theorem cnxt_out (d : Kept r) (h : ¬ ∃ i, r (old i) = d.1) : cnxt R d = ⟨E.nxt d.1, R.kept_nxt d.2 h⟩ := by
  rw [cnxt, dite_eq_right h]

theorem cut_cases (d : Kept r) : (∃ i, d = ⟨r (old i), R.kept i⟩) ∨ ¬ ∃ i, r (old i) = d.1 := by
  by_cases h : ∃ i, r (old i) = d.1
  · obtain ⟨i, h⟩ := h; exact .inl ⟨i, Subtype.ext h.symm⟩
  · exact .inr h

include R in
theorem ring_out {d : D} (h : ¬ ∃ i, r (old i) = d) (hk : ∀ k, r (new k) ≠ d) :
    ¬ ∃ i, r (old i) = E.nxt d := by
  rintro ⟨i, e⟩
  have h1 : d = r (nT s (nT s (old i))) := by rw [← R.nx, ← R.nx, e, E.nxt3]
  rcases cases18 (nT s (nT s (old i))) with ⟨j, hj⟩ | ⟨j, hj⟩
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
structure Cur (E : Darts D) (r : Fin 18 → D) (κ : D → ℤ) : Prop where
  rv : ∀ d, κ (E.rev d) = -κ d
  tri : ∀ d, κ d + κ (E.nxt d) + κ (E.nxt (E.nxt d)) = 0
  ne : κ (r (old 0)) + κ (r (old 1)) + κ (r (old 2)) ≠ 0

include R in
theorem cut_conn [Fintype D] {κ : D → ℤ} (hκ : Cur E r κ) (g : Kept r → Prop)
    (h1 : ∀ d, g (cnxt R d) = g d) (h2 : ∀ d, g ⟨E.rev d.1, R.kept_rev d.2⟩ = g d) :
    g ⟨r (old 0), R.kept 0⟩ = g ⟨r (old 3), R.kept 3⟩ := by
  classical
  by_contra hne
  let κ' : Kept r → ℤ := fun d => κ d.1
  -- the part with the value of `a0`
  let p : Kept r → Prop := fun d => g d = g ⟨r (old 0), R.kept 0⟩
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
  set c := κ (r (old 0)) + κ (r (old 1)) + κ (r (old 2)) with hc
  let o : Fin 6 → Kept r := fun i => ⟨r (old i), R.kept i⟩
  have oinj : Injective o := fun i j h => old_inj (R.inj (congrArg Subtype.val h))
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
    have q : ∀ i, κ' (o i) = κ (r (old i)) := fun _ => rfl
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
    exact fun e => su_ne i (old_inj (R.inj (congrArg Subtype.val e)))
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
  root := ⟨r (old 0), R.kept 0⟩
  conn := fun g h1 h2 => by
    classical
    have ab := cut_conn R hκ g h1 h2
    have o1 : ∀ i, g ⟨r (old (su i)), R.kept _⟩ = g ⟨r (old i), R.kept i⟩ := fun i => by
      rw [← cnxt_old R i, h1]
    have ob : ∀ i, g ⟨r (old i), R.kept i⟩ = g ⟨r (old 0), R.kept 0⟩ := by
      intro i
      fin_cases i
      · rfl
      · exact o1 0
      · exact (o1 1).trans (o1 0)
      · exact ab.symm
      · exact (o1 3).trans ab.symm
      · exact (o1 4).trans ((o1 3).trans ab.symm)
    let G : D → Prop := fun d => if h : ∀ k, r (new k) ≠ d then g ⟨d, h⟩ else g ⟨r (old 0), R.kept 0⟩
    have Gk : ∀ d (h : ∀ k, r (new k) ≠ d), G d = g ⟨d, h⟩ := fun d h => dite_eq_left h
    have Gr : ∀ k, G (r k) = g ⟨r (old 0), R.kept 0⟩ := by
      intro k
      rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [Gk _ (R.kept i), ob]
      · exact dite_eq_right fun h => h i rfl
    have G1 : ∀ d, G (E.nxt d) = G d := by
      intro d
      by_cases h : ∃ k, r k = d
      · obtain ⟨k, rfl⟩ := h; rw [R.nx, Gr, Gr]
      · have a : ∀ k, r (new k) ≠ d := fun k e => h ⟨_, e⟩
        have b : ¬ ∃ i, r (old i) = d := fun ⟨i, e⟩ => h ⟨_, e⟩
        rw [Gk d a, Gk _ (R.kept_nxt a b), ← cnxt_out R ⟨d, a⟩ b, h1]
    have G2 : ∀ d, G (E.rev d) = G d := by
      intro d
      by_cases h : ∀ k, r (new k) ≠ d
      · rw [Gk d h, Gk _ (R.kept_rev h), h2 ⟨d, h⟩]
      · push Not at h
        obtain ⟨k, rfl⟩ := h
        rw [R.rv, Gr, Gr]
    have h := E.conn G G1 G2
    intro d
    rw [← Gk d.1 d.2, h, ← h (r (old 0)), Gr]

section
variable [Fintype D] {κ : D → ℤ} (hκ : Cur E r κ)
@[simp] theorem cut_nxt (d) : (cut R hκ).nxt d = cnxt R d := rfl
@[simp] theorem cut_rev (d) : (cut R hκ).rev d = ⟨E.rev d.1, R.kept_rev d.2⟩ := rfl

variable {K : Type} {vt : D → K}

omit [Fintype D] in
include R in
theorem ring_vt (T : Tw E vt) (k) : vt (r k) = vt (r (old (vT s k))) := by
  have p1 : ∀ k, vt (r k) = vt (r (pT s k)) := by
    intro k
    rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [pT, ite_eq_left (by simp [old])]
    · obtain ⟨l, hl⟩ := rT_new i
      have := T.hv (r (rT (new i)))
      rw [pT, ite_eq_right (by simp [new]), ← R.nx, ← this, hl, R.rv, ← hl, rT_sq]
  rw [p1, p1, p1, p1, pT4]

omit [Fintype D] in
theorem cut_vnxt (T : Tw E vt) (d : Kept r) : vt (cnxt R d).1 = vt (E.nxt d.1) := by
  rcases cut_cases R d with ⟨i, rfl⟩ | h
  · rw [cnxt_old, R.nx, ring_vt R T (nT s (old i)), vT_nold]
  · rw [cnxt_out R d h]

theorem cut_tw (T : Tw E vt) : Tw (cut R hκ) fun d : Kept r => vt d.1 := by
  classical
  refine ⟨fun _ => rfl, fun d => ?_, fun k => ?_, fun g hg => ?_⟩
  · rw [cut_nxt, cut_rev, cut_vnxt R T]; exact T.hv d.1
  · obtain ⟨d, rfl⟩ := T.sur k
    by_cases h : ∀ k, r (new k) ≠ d
    · exact ⟨⟨d, h⟩, rfl⟩
    · push Not at h
      obtain ⟨k, rfl⟩ := h
      exact ⟨⟨r (old (vT s (new k))), R.kept _⟩, (ring_vt R T _).symm⟩
  · have hu : ∀ d, ∃ y : Kept r, (∀ h : (∀ k, r (new k) ≠ d), y = ⟨d, h⟩) ∧
        ∀ k, r k = d → y = ⟨r (old (vT s k)), R.kept _⟩ := by
      intro d
      by_cases h : ∃ k, r k = d
      · obtain ⟨k, rfl⟩ := h
        refine ⟨⟨r (old (vT s k)), R.kept _⟩, fun h => ?_, fun l e => by rw [R.inj e]⟩
        rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simp only [vT_old]
        · exact absurd rfl (h i)
      · exact ⟨⟨d, fun k e => h ⟨_, e⟩⟩, fun _ => rfl, fun k e => absurd ⟨k, e⟩ h⟩
    choose u u1 u2 using hu
    let G : D → Prop := fun d => g (u d)
    have G0 : ∀ d : Kept r, G d.1 = g d := fun d => by simp only [G, u1 d.1 d.2]
    have Gr : ∀ k, G (r k) = g ⟨r (old (vT s k)), R.kept _⟩ := fun k => by
      simp only [G, u2 (r k) k rfl]
    have hG : ∀ d, G (E.rev d) = G (E.nxt d) := by
      intro d
      by_cases h : ∀ k, r (new k) ≠ d
      · have h1 := hg ⟨d, h⟩
        rw [cut_nxt, cut_rev, ← G0] at h1
        rw [h1]
        rcases cut_cases R ⟨d, h⟩ with ⟨i, e⟩ | h'
        · have e' : d = r (old i) := congrArg Subtype.val e
          rw [e, cnxt_old, e', R.nx, Gr]; simp only [vT_nold]
        · rw [cnxt_out R _ h', ← G0]
      · push Not at h
        obtain ⟨k, rfl⟩ := h
        rw [R.rv, R.nx, Gr, Gr]; simp only [vT_nnew]
    intro d d' h
    rw [← G0, ← G0]
    exact T.sep G hG d.1 d'.1 h

theorem cut_ends (T : Tw E vt) (d : Kept r) :
    ends (cut R hκ) (fun d : Kept r => vt d.1) d = ends E vt d.1 := by
  simp only [ends, cut_nxt, cut_vnxt R T]

omit [Fintype D] in
include R in
theorem cut_card [Fintype D] [Fintype (Kept r)] : Fintype.card (Kept r) + 12 = Fintype.card D := by
  classical
  have h1 : Injective fun k => r (new k) := fun a b e => by
    have := congrArg Fin.val (R.inj e); simp only [new] at this; exact Fin.ext (by omega)
  have h2 : Fintype.card (Kept r) = (Finset.univ.filter fun d : D => ∀ k, r (new k) ≠ d).card :=
    Fintype.card_subtype _
  have h3 : (Finset.univ.filter fun d : D => ¬ ∀ k, r (new k) ≠ d) = Finset.univ.image fun k => r (new k) := by
    ext d; simp
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D)) fun d => ∀ k, r (new k) ≠ d
  rw [h3, Finset.card_image_of_injective _ h1, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h4
  rw [h2]; exact h4
end

end Darts
end HeawoodEmpire
