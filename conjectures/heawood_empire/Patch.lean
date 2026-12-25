import conjectures.heawood_empire.Flip

/-!
# Many flips one after another, on a part of a map given by names

The flips may touch the same triangles.  `nx0` says how the named sides follow each other at the start; every
flip lists its six sides, so what the next flip meets can be read off from the list.
-/

open Function

namespace HeawoodEmpire
namespace Patch

/-- A flip: the sides `d e1 e2` and `r f1 f2` of its two triangles. -/
structure F6 (A : Type) where
  d : A
  e1 : A
  e2 : A
  r : A
  f1 : A
  f2 : A

variable {A : Type} [DecidableEq A] (nx0 : A → A)

/-- The next side after the flips (the last flip stands first in the list). -/
def nxL : List (F6 A) → A → A
  | [], x => nx0 x
  | f :: l, x => if x = f.d then f.f2 else if x = f.f2 then f.e1 else if x = f.e1 then f.d
      else if x = f.r then f.e2 else if x = f.e2 then f.f1 else if x = f.f1 then f.r else nxL l x

/-- The side that started, before the flips, at the country where this one starts now. -/
def orL : List (F6 A) → A → A
  | [], x => x
  | f :: l, x => orL l (if x = f.d then f.e2 else if x = f.r then f.f2 else x)

variable (rv : A → A → Prop)

def OkL : List (F6 A) → Prop
  | [] => True
  | f :: l => (rv f.d f.r ∧ nxL nx0 l f.d = f.e1 ∧ nxL nx0 l f.e1 = f.e2 ∧ nxL nx0 l f.r = f.f1 ∧
      nxL nx0 l f.f1 = f.f2 ∧ f.r ≠ f.d ∧ f.r ≠ f.e1 ∧ f.r ≠ f.e2) ∧ OkL l

variable {nx0 rv}

/-- Only the sides that were flipped start somewhere else. -/
theorem orL_out : ∀ (l : List (F6 A)) (x : A), (∀ f ∈ l, x ≠ f.d ∧ x ≠ f.r) → orL l x = x
  | [], _, _ => rfl
  | f :: l, x, h => by
    have h1 := h f (by simp)
    rw [orL, if_neg h1.1, if_neg h1.2]
    exact orL_out l x fun g hg => h g (List.mem_cons_of_mem _ hg)

open Classical in
theorem flips {D K : Type} {E : Darts D} {vt : D → K} (T : Tw E vt) (ι : A → D) (hi : Injective ι)
    (h0 : ∀ a, E.nxt (ι a) = ι (nx0 a)) (hr : ∀ a b, rv a b → E.rev (ι a) = ι b) :
    ∀ l : List (F6 A), OkL nx0 rv l → ∃ (E' : Darts D) (vt' : D → K), Tw E' vt' ∧ E'.rev = E.rev ∧
      (∀ a, E'.nxt (ι a) = ι (nxL nx0 l a)) ∧ (∀ a, vt' (ι a) = vt (ι (orL l a))) ∧
      ∀ x, (∀ a, x ≠ ι a) → vt' x = vt x ∧ E'.nxt x = E.nxt x
  | [], _ => ⟨E, vt, T, rfl, h0, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | f :: l, ⟨⟨a0, a1, a2, a3, a4, b1, b2, b3⟩, hl⟩ => by
    obtain ⟨E1, v1, T1, r1, n1, o1, u1⟩ := flips T ι hi h0 hr l hl
    have e1 : E1.nxt (ι f.d) = ι f.e1 := by rw [n1, a1]
    have e2 : E1.nxt (ι f.e1) = ι f.e2 := by rw [n1, a2]
    have r : E1.rev (ι f.d) = ι f.r := by rw [r1, hr _ _ a0]
    have g1 : E1.nxt (ι f.r) = ι f.f1 := by rw [n1, a3]
    have g2 : E1.nxt (ι f.f1) = ι f.f2 := by rw [n1, a4]
    have q : E1.Quad (ι f.d) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [r]; exact fun h => b1 (hi h)
      · rw [r, e1]; exact fun h => b2 (hi h)
      · rw [r, e1, e2]; exact fun h => b3 (hi h)
    refine ⟨Darts.flip q, E1.fvt v1 (ι f.d), Darts.flip_tw q T1, r1, fun a => ?_, fun a => ?_, fun x hx => ?_⟩
    · rw [Darts.flip_nxt, Darts.fnxt, e1, e2, r, g1, g2, n1]
      simp only [hi.eq_iff, nxL]
      split_ifs <;> rfl
    · rw [Darts.fvt, e1, e2, r, g1, g2, o1, o1, o1]
      simp only [hi.eq_iff, orL]
      split_ifs <;> rfl
    · obtain ⟨u2, u3⟩ := u1 x hx
      constructor
      · rw [Darts.fvt, ite_eq_right (hx _), ite_eq_right (by rw [r]; exact hx _), u2]
      · rw [Darts.flip_nxt, Darts.fnxt_out, u3]
        simp only [e1, e2, r, g1, g2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hx _, hx _, hx _, hx _, hx _, hx _⟩

end Patch
end HeawoodEmpire
