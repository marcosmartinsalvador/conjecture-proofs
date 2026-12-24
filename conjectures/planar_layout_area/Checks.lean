import conjectures.planar_layout_area.Flag
import conjectures.planar_layout_area.Statement

/-! Small facts about the definitions in `Statement.lean`; they would fail if a definition were wrong: `K₄` is planar, `K₅` is not, and in a layout two wires never share a piece of grid line. -/

namespace PlanarLayout

open SimpleGraph

/-- counting orbits with a colouring that is constant exactly on the orbits -/
theorem card_orbits {X : Type*} {k : ℕ} (H : Subgroup (Equiv.Perm X)) (f : X → Fin k) (hs : Function.Surjective f) (h1 : ∀ h ∈ H, ∀ x, f (h x) = f x)
    (h2 : ∀ x y, f x = f y → ∃ h ∈ H, h y = x) : Nat.card (MulAction.orbitRel.Quotient H X) = k := by
  have e : MulAction.orbitRel.Quotient H X ≃ Fin k := by
    refine Equiv.ofBijective (Quotient.lift f ?_) ⟨?_, ?_⟩
    · rintro x y ⟨⟨h, hh⟩, rfl⟩
      exact h1 h hh y
    · intro a b
      induction a using Quotient.inductionOn with | _ x
      induction b using Quotient.inductionOn with | _ y
      intro hxy
      obtain ⟨h, hh, e⟩ := h2 x y hxy
      exact Quotient.sound ⟨⟨h, hh⟩, e⟩
    · intro c
      obtain ⟨x, rfl⟩ := hs c
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem clos_inv {X Y : Type*} {S : Set (Equiv.Perm X)} (f : X → Y) (h : ∀ g ∈ S, ∀ x, f (g x) = f x) : ∀ g ∈ Subgroup.closure S, ∀ x, f (g x) = f x := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro x; rfl
  | mul a b _ _ ha hb => intro x; rw [Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha => intro x; have := ha (a⁻¹ x); rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this; exact this.symm

/-- orbits with at least three points -/
theorem orb_three {D : Type*} [Fintype D] {g : Equiv.Perm D} (h1 : ∀ d, g d ≠ d) (h2 : ∀ d, g (g d) ≠ d) : 3 * orb (Subgroup.zpowers g) ≤ Fintype.card D := by
  classical
  letI : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) D) := Fintype.ofFinite _
  have h3 : ∀ q : MulAction.orbitRel.Quotient (Subgroup.zpowers g) D, 3 ≤ (Finset.univ.filter fun d => om (Subgroup.zpowers g) d = q).card := by
    intro q
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    have e : ({d, g d, g (g d)} : Finset D) ⊆ Finset.univ.filter fun x => om (Subgroup.zpowers g) x = om (Subgroup.zpowers g) d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact om_z g d
      · exact (om_z g _).trans (om_z g d)
    have c : ({d, g d, g (g d)} : Finset D).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, (h1 d).symm, (h2 d).symm, (h1 (g d)).symm, rfl⟩
    exact c ▸ Finset.card_le_card e
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := om (Subgroup.zpowers g)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun q _ => h3 q)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]; rfl

/-- `K₅` is not planar. -/
theorem K5 : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨σ, hσ, h⟩
  obtain ⟨α, hα⟩ : ∃ α : Equiv.Perm (⊤ : SimpleGraph (Fin 5)).Dart, α = Function.Involutive.toPerm Dart.symm Dart.symm_involutive := ⟨_, rfl⟩
  have a1 : ∀ d, α d = d.symm := by intro d; rw [hα]; rfl
  simp only at h
  rw [← hα] at h
  change orb (Subgroup.zpowers σ) + orb (Subgroup.zpowers (σ * α)) = orb (Subgroup.zpowers α) + 2 * orb (Subgroup.closure {σ, α}) at h
  have cd : Fintype.card (⊤ : SimpleGraph (Fin 5)).Dart = 20 := by rw [dart_card_eq_sum_degrees]; decide
  have fs : ∀ d, (σ d).fst = d.fst := fun d => ((hσ d (σ d)).1 ⟨1, by simp⟩).symm
  have V : orb (Subgroup.zpowers σ) ≤ 5 := by
    have := Nat.card_le_card_of_injective (α := MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (⊤ : SimpleGraph (Fin 5)).Dart) (β := Fin 5) (Quotient.lift (fun d => d.fst) (by
      rintro x y ⟨⟨g, k, rfl⟩, rfl⟩
      exact ((hσ y _).1 ⟨k, rfl⟩).symm)) (by
      intro a b
      induction a using Quotient.inductionOn with | _ x
      induction b using Quotient.inductionOn with | _ y
      intro hxy
      obtain ⟨k, e⟩ := (hσ y x).2 (Eq.symm hxy)
      exact Quotient.sound ⟨⟨σ ^ k, k, rfl⟩, e⟩)
    simpa [orb] using this
  have E : 20 = 2 * orb (Subgroup.zpowers α) := by
    rw [← cd]; exact orb_two (fun d => by rw [a1, a1, Dart.symm_symm]) (fun d => by rw [a1]; exact Dart.symm_ne d)
  have C : 0 < orb (Subgroup.closure {σ, α}) := by
    haveI : Nonempty (MulAction.orbitRel.Quotient (Subgroup.closure {σ, α}) (⊤ : SimpleGraph (Fin 5)).Dart) := ⟨Quotient.mk _ ⟨(0, 1), by simp⟩⟩
    exact Nat.card_pos
  -- a node has more than one edge
  have nofix : ∀ d, σ d ≠ d := by
    intro d hd
    obtain ⟨w, w1, w2⟩ : ∃ w : Fin 5, w ≠ d.fst ∧ w ≠ d.snd := by
      have : ∀ a b : Fin 5, ∃ w, w ≠ a ∧ w ≠ b := by decide
      exact this _ _
    obtain ⟨k, hk⟩ := (hσ d ⟨(d.fst, w), by simpa using w1.symm⟩).2 rfl
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hd] at hk
    exact w2 (congrArg (fun e : (⊤ : SimpleGraph (Fin 5)).Dart => e.snd) hk).symm
  have F : 3 * orb (Subgroup.zpowers (σ * α)) ≤ 20 := by
    rw [← cd]
    refine orb_three (fun d hd => ?_) fun d hd => ?_
    · rw [Equiv.Perm.mul_apply, a1] at hd
      have := fs d.symm
      rw [hd] at this
      exact d.fst_ne_snd this
    · simp only [Equiv.Perm.mul_apply, a1] at hd
      have h1 := fs (σ d.symm).symm
      rw [hd] at h1
      have h2 : σ d.symm = d.symm := Dart.ext _ _ (Prod.ext (fs _) h1.symm)
      exact nofix _ h2
  omega

/-- the edges of `K₄` around each node -/
def nx : Fin 4 → Fin 4 → Fin 4 := ![![0, 3, 1, 2], ![2, 0, 3, 0], ![3, 0, 0, 1], ![1, 2, 0, 0]]

theorem nx_ne : ∀ a b : Fin 4, a ≠ b → a ≠ nx a b := by decide

theorem nx3 : ∀ a b : Fin 4, a ≠ b → nx a (nx a (nx a b)) = b := by decide

/-- a turn around the first node -/
def tn (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(d.fst, nx d.fst d.snd), by simpa using nx_ne _ _ d.fst_ne_snd⟩

theorem tn3 (d : (⊤ : SimpleGraph (Fin 4)).Dart) : tn (tn (tn d)) = d := Dart.ext _ _ (Prod.ext rfl (nx3 _ _ d.fst_ne_snd))

def rot : Equiv.Perm (⊤ : SimpleGraph (Fin 4)).Dart := ⟨tn, fun d => tn (tn d), tn3, tn3⟩

def rev : Equiv.Perm (⊤ : SimpleGraph (Fin 4)).Dart := Function.Involutive.toPerm Dart.symm Dart.symm_involutive

/-- the face to one side of a dart, and the edge of a dart -/
def fc : Fin 4 → Fin 4 → Fin 4 := ![![0, 0, 2, 1], ![1, 0, 0, 3], ![0, 3, 0, 2], ![2, 1, 3, 0]]
def ed : Fin 4 → Fin 4 → Fin 6 := ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- `K₄` is planar. -/
theorem K4 : IsPlanar (⊤ : SimpleGraph (Fin 4)) := by
  have V : ∀ d e : (⊤ : SimpleGraph (Fin 4)).Dart, d.fst = e.fst → ∃ i : Fin 3, (rot ^ (i : ℕ)) e = d := by decide +kernel
  have F : ∀ d e : (⊤ : SimpleGraph (Fin 4)).Dart, fc d.fst d.snd = fc e.fst e.snd → ∃ i : Fin 3, ((rot * rev) ^ (i : ℕ)) e = d := by decide +kernel
  have E : ∀ d e : (⊤ : SimpleGraph (Fin 4)).Dart, ed d.fst d.snd = ed e.fst e.snd → ∃ i : Fin 2, (rev ^ (i : ℕ)) e = d := by decide +kernel
  have C : ∀ d e : (⊤ : SimpleGraph (Fin 4)).Dart, ∃ i j k : Fin 3, (rot ^ (i : ℕ) * rev * rot ^ (j : ℕ) * rev * rot ^ (k : ℕ)) e = d := by decide +kernel
  have F' : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart, fc ((rot * rev) d).fst ((rot * rev) d).snd = fc d.fst d.snd := by decide +kernel
  have E' : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart, ed (rev d).fst (rev d).snd = ed d.fst d.snd := by decide +kernel
  have pw : ∀ {Y : Type} (g : Equiv.Perm (⊤ : SimpleGraph (Fin 4)).Dart) (f : (⊤ : SimpleGraph (Fin 4)).Dart → Y), (∀ x, f (g x) = f x) → ∀ h ∈ Subgroup.zpowers g, ∀ x, f (h x) = f x := by
    intro Y g f hf h hh
    rw [Subgroup.zpowers_eq_closure] at hh
    exact clos_inv f (fun a ha x => by rw [Set.mem_singleton_iff.1 ha]; exact hf x) h hh
  refine ⟨rot, fun d e => ⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨k, rfl⟩
    exact (pw rot (fun d => d.fst) (fun _ => rfl) _ ⟨k, rfl⟩ d).symm
  · obtain ⟨i, hi⟩ := V e d h.symm
    exact ⟨(i : ℕ), by rw [zpow_natCast]; exact hi⟩
  · have v := card_orbits (k := 4) (Subgroup.zpowers rot) (fun d => d.fst) (by decide) (pw rot (fun d => d.fst) fun _ => rfl) (fun x y h => by
      obtain ⟨i, hi⟩ := V x y h
      exact ⟨_, Subgroup.npow_mem_zpowers _ _, hi⟩)
    have f := card_orbits (k := 4) (Subgroup.zpowers (rot * rev)) (fun d => fc d.fst d.snd) (by decide +kernel) (pw (rot * rev) (fun d => fc d.fst d.snd) F') (fun x y h => by
      obtain ⟨i, hi⟩ := F x y h
      exact ⟨_, Subgroup.npow_mem_zpowers _ _, hi⟩)
    have e := card_orbits (k := 6) (Subgroup.zpowers rev) (fun d => ed d.fst d.snd) (by decide +kernel) (pw rev (fun d => ed d.fst d.snd) E') (fun x y h => by
      obtain ⟨i, hi⟩ := E x y h
      exact ⟨_, Subgroup.npow_mem_zpowers _ _, hi⟩)
    have c := card_orbits (k := 1) (Subgroup.closure {rot, rev}) (fun _ => 0) (by decide) (fun _ _ _ => rfl) (fun x y _ => by
      obtain ⟨i, j, k, hi⟩ := C x y
      have a : rot ∈ Subgroup.closure {rot, rev} := Subgroup.subset_closure (by simp)
      have b : rev ∈ Subgroup.closure {rot, rev} := Subgroup.subset_closure (by simp)
      exact ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ a _) b) (Subgroup.pow_mem _ a _)) b) (Subgroup.pow_mem _ a _), hi⟩)
    exact (congrArg₂ (fun a b => a + b) v f).trans (congrArg₂ (fun a b => a + 2 * b) e c).symm

/-- In a list without repeated entries a pair of neighbours has one place. -/
theorem pair_pos {α : Type*} {l : List α} {x y : α} (h : [x, y] <:+: l) : ∃ i, l[i]? = some x ∧ l[i + 1]? = some y := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.length, by simp, by simp⟩

theorem trip_pos {α : Type*} {l : List α} {a x b : α} (h : [a, x, b] <:+: l) : ∃ i, l[i]? = some a ∧ l[i + 1]? = some x ∧ l[i + 2]? = some b := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.length, by simp, by simp, by simp⟩

theorem straight_nb {b : Bool} {l : List (ℤ × ℤ)} (hl : l.Nodup) {p q : ℤ × ℤ} (h : Straight b l p) (hq : [p, q] <:+: l ∨ [q, p] <:+: l) : if b then q.2 = p.2 else q.1 = p.1 := by
  obtain ⟨a, c, h1, h2⟩ := h
  obtain ⟨i, i1, i2, i3⟩ := trip_pos h1
  have inj : ∀ {j k : ℕ} {x : ℤ × ℤ}, l[j]? = some x → l[k]? = some x → j = k := fun {j k x} hj hk =>
    (List.getElem?_inj (List.getElem?_eq_some_iff.1 hj).1 hl).1 (hj.trans hk.symm)
  have : q = a ∨ q = c := by
    rcases hq with hq | hq
    · obtain ⟨j, j1, j2⟩ := pair_pos hq
      obtain rfl := inj j1 i2
      exact Or.inr (Option.some.inj (j2.symm.trans i3))
    · obtain ⟨j, j1, j2⟩ := pair_pos hq
      have e : j = i := by have := inj j2 i2; omega
      subst e
      exact Or.inl (Option.some.inj (j1.symm.trans i1))
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at h2 ⊢ <;> rcases this with rfl | rfl
  exacts [h2.1, h2.2, h2.1, h2.2]

/-- **Two wires never share a piece of grid line.** -/
theorem no_overlap {V : Type*} {G : SimpleGraph V} {W H : ℕ} (L : Layout G W H) {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hne : e ≠ f) {p q : ℤ × ℤ}
    (h1 : [p, q] <:+: L.wire e) (h2 : [p, q] <:+: L.wire f ∨ [q, p] <:+: L.wire f) : False := by
  have ne := (L.wire_chain e he).2
  have nf := (L.wire_chain f hf).2
  have hpq : p ≠ q := by
    have := h1.sublist.nodup ne
    simpa using this
  have key : ∀ {p q : ℤ × ℤ}, p ≠ q → ([p, q] <:+: L.wire e ∨ [q, p] <:+: L.wire e) → ([p, q] <:+: L.wire f ∨ [q, p] <:+: L.wire f) → ∃ v, v ∈ e ∧ v ∈ f ∧ p = L.node v := by
    intro p q hpq h1 h2
    have m1 : p ∈ L.wire e := by rcases h1 with h | h <;> exact h.subset (by simp)
    have m2 : p ∈ L.wire f := by rcases h2 with h | h <;> exact h.subset (by simp)
    rcases L.wire_cross e he f hf hne p m1 m2 with h | ⟨b, b1, b2⟩
    · exact h
    · have c1 := straight_nb ne b1 h1
      have c2 := straight_nb nf b2 h2
      exfalso
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] at c1 c2
      · exact hpq (Prod.ext c1.symm c2.symm)
      · exact hpq (Prod.ext c2.symm c1.symm)
  obtain ⟨u, u1, u2, rfl⟩ := key hpq (Or.inl h1) h2
  obtain ⟨v, v1, v2, rfl⟩ := key hpq.symm (Or.inr h1) h2.symm
  have huv : u ≠ v := fun h => hpq (by rw [h])
  exact hne (((Sym2.mem_and_mem_iff huv).1 ⟨u1, v1⟩).trans ((Sym2.mem_and_mem_iff huv).1 ⟨u2, v2⟩).symm)

end PlanarLayout
