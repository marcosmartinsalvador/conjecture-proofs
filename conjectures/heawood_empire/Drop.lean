import conjectures.heawood_empire.CycMerge

/-!
# One empire too many

A two-sided triangulated map in which one empire `z` is not wanted.  Its countries, which do not touch
one another, are taken away: each leaves a corner point where at least three borders meet.
-/

open Function

namespace HeawoodEmpire
namespace Darts
variable {D : Type}

/-- `Z d`: the directed border `d` starts at a country that goes. -/
structure Drop (E : Darts D) (Z : D → Prop) : Prop where
  tw : ∀ d, E.tw d = false
  zv : ∀ d, Z (E.rev d) ↔ Z (E.nxt d)
  za : ∀ d, Z d → ¬ Z (E.nxt d)
  b1 : ∀ d, Z d → E.nxt (E.rev d) ≠ d
  b2 : ∀ d, Z d → E.nxt (E.rev (E.nxt (E.rev d))) ≠ d

namespace Drop
variable {E : Darts D} {Z : D → Prop} (H : E.Drop Z)

/-- The borders that stay. -/
abbrev Kp (E : Darts D) (Z : D → Prop) : Type := {d : D // ¬ Z d ∧ ¬ Z (E.nxt d)}

section
include H
theorem zb {d : D} (h : Z d) : ¬ Z (E.nxt (E.nxt d)) := fun h' => H.za _ h' (by rwa [E.nxt3])
theorem zn {d : D} : Z (E.nxt (E.rev d)) ↔ Z d := by rw [← H.zv, E.rev_rev]
end

open Classical in
/-- The next border at a corner point. -/
noncomputable def fw (E : Darts D) (Z : D → Prop) (d : D) : D :=
  if Z (E.nxt (E.nxt d)) then E.nxt (E.rev (E.nxt d)) else E.nxt d

open Classical in
noncomputable def bw (E : Darts D) (Z : D → Prop) (d : D) : D :=
  if Z (E.nxt (E.nxt d)) then E.nxt (E.nxt (E.rev (E.nxt (E.nxt d)))) else E.nxt (E.nxt d)

theorem fw1 {d : D} (h : Z (E.nxt (E.nxt d))) : fw E Z d = E.nxt (E.rev (E.nxt d)) := by simp [fw, h]
theorem fw0 {d : D} (h : ¬ Z (E.nxt (E.nxt d))) : fw E Z d = E.nxt d := by simp [fw, h]
theorem bw1 {d : D} (h : Z (E.nxt (E.nxt d))) : bw E Z d = E.nxt (E.nxt (E.rev (E.nxt (E.nxt d)))) := by
  simp [bw, h]
theorem bw0 {d : D} (h : ¬ Z (E.nxt (E.nxt d))) : bw E Z d = E.nxt (E.nxt d) := by simp [bw, h]

section
include H
theorem fw_mem {d : D} (h : ¬ Z d ∧ ¬ Z (E.nxt d)) : ¬ Z (fw E Z d) ∧ ¬ Z (E.nxt (fw E Z d)) := by
  by_cases k : Z (E.nxt (E.nxt d))
  · have k' : Z (E.rev (E.nxt d)) := (H.zv _).2 k
    rw [fw1 k]; exact ⟨H.za _ k', H.zb k'⟩
  · rw [fw0 k]; exact ⟨h.2, k⟩

theorem bw_mem {d : D} (h : ¬ Z d ∧ ¬ Z (E.nxt d)) : ¬ Z (bw E Z d) ∧ ¬ Z (E.nxt (bw E Z d)) := by
  by_cases k : Z (E.nxt (E.nxt d))
  · have k' := H.zn.2 k
    rw [bw1 k]; exact ⟨H.za _ k', H.zb k'⟩
  · rw [bw0 k, E.nxt3]; exact ⟨k, h.1⟩

theorem bw_fw {d : D} (h : ¬ Z d ∧ ¬ Z (E.nxt d)) : bw E Z (fw E Z d) = d := by
  by_cases k : Z (E.nxt (E.nxt d))
  · have k' : Z (E.rev (E.nxt d)) := (H.zv _).2 k
    rw [fw1 k, bw1 (by rwa [E.nxt3]), E.nxt3, E.rev_rev, E.nxt3]
  · rw [fw0 k, bw0 (by rw [E.nxt3]; exact h.1), E.nxt3]

theorem fw_bw {d : D} (h : ¬ Z d ∧ ¬ Z (E.nxt d)) : fw E Z (bw E Z d) = d := by
  by_cases k : Z (E.nxt (E.nxt d))
  · have k' := H.zn.2 k
    rw [bw1 k, fw1 (by rwa [E.nxt3]), E.nxt3, E.rev_rev, E.nxt3]
  · rw [bw0 k, fw0 (by rw [E.nxt3]; exact h.2), E.nxt3]

theorem fw_ne (d : D) : fw E Z d ≠ d := by
  intro e
  by_cases k : Z (E.nxt (E.nxt d))
  · have k' : Z (E.rev (E.nxt d)) := (H.zv _).2 k
    rw [fw1 k] at e
    refine H.b1 _ k' ?_
    rw [E.rev_rev]
    apply E.nxt_inj
    rw [E.nxt3, e]
  · rw [fw0 k] at e; exact E.nxt_ne d e

theorem fw2_ne {d : D} (h : ¬ Z d) : fw E Z (fw E Z d) ≠ d := by
  intro e
  by_cases k : Z (E.nxt (E.nxt d))
  · have k' : Z (E.rev (E.nxt d)) := (H.zv _).2 k
    rw [fw1 k, fw1 (by rwa [E.nxt3])] at e
    have e1 : E.rev (E.nxt (E.nxt (E.rev (E.nxt d)))) = E.nxt (E.nxt d) := E.nxt_inj (by rw [e, E.nxt3])
    refine H.b2 _ k ?_
    rw [← e1, E.rev_rev, E.nxt3, E.rev_rev, e1]
  · rw [fw0 k, fw0 (by rwa [E.nxt3])] at e; exact E.nxt2_ne d e

theorem rev_mem {d : D} (h : ¬ Z d ∧ ¬ Z (E.nxt d)) : ¬ Z (E.rev d) ∧ ¬ Z (E.nxt (E.rev d)) :=
  ⟨by rw [H.zv]; exact h.2, by rw [H.zn]; exact h.1⟩

theorem ex : Nonempty (Kp E Z) := by
  by_cases h : Z E.root
  · exact ⟨⟨E.nxt E.root, H.za _ h, H.zb h⟩⟩
  by_cases h' : Z (E.nxt E.root)
  · exact ⟨⟨E.nxt (E.nxt E.root), H.za _ h', by rwa [E.nxt3]⟩⟩
  · exact ⟨⟨E.root, h, h'⟩⟩
end

/-- Turning at a corner point. -/
noncomputable def eP : Equiv.Perm (Kp E Z × Bool) :=
  Involutive.toPerm (fun x => if x.2 then (⟨fw E Z x.1.1, H.fw_mem x.1.2⟩, false)
    else (⟨bw E Z x.1.1, H.bw_mem x.1.2⟩, true))
    (fun ⟨⟨d, h⟩, b⟩ => by cases b <;> simp [H.bw_fw h, H.fw_bw h])

/-- To the other end of a border. -/
def fP : Equiv.Perm (Kp E Z × Bool) :=
  Involutive.toPerm (fun x => (⟨E.rev x.1.1, H.rev_mem x.1.2⟩, !x.2)) (fun ⟨d, b⟩ => by simp [E.rev_rev])

@[simp] theorem eP_true (d : Kp E Z) : H.eP (d, true) = (⟨fw E Z d.1, H.fw_mem d.2⟩, false) := rfl
@[simp] theorem eP_false (d : Kp E Z) : H.eP (d, false) = (⟨bw E Z d.1, H.bw_mem d.2⟩, true) := rfl
@[simp] theorem fP_apply (d : Kp E Z) (b) : H.fP (d, b) = (⟨E.rev d.1, H.rev_mem d.2⟩, !b) := rfl

open Classical in
include H in
/-- A property of the borders that stay, kept by all moves, is the same everywhere. -/
theorem conn (g : Kp E Z → Prop) (h1 : ∀ d, g ⟨fw E Z d.1, H.fw_mem d.2⟩ = g d)
    (h2 : ∀ d, g ⟨E.rev d.1, H.rev_mem d.2⟩ = g d) (x y : Kp E Z) : g x = g y := by
  let G : D → Prop := fun d => if h : ¬ Z d ∧ ¬ Z (E.nxt d) then g ⟨d, h⟩ else
    if h : Z d then g ⟨E.nxt d, H.za _ h, H.zb h⟩
    else if h' : Z (E.nxt d) then g ⟨E.nxt (E.nxt d), H.za _ h', by rwa [E.nxt3]⟩ else False
  have G0 : ∀ d (h : ¬ Z d ∧ ¬ Z (E.nxt d)), G d = g ⟨d, h⟩ := fun d h => by simp only [G, dite_eq_left h]
  have G1 : ∀ d (h : Z d), G d = g ⟨E.nxt d, H.za _ h, H.zb h⟩ := fun d h => by
    simp only [G]; rw [dite_eq_right (fun k => k.1 h), dite_eq_left h]
  have G2 : ∀ d (h : Z (E.nxt d)), G d = g ⟨E.nxt (E.nxt d), H.za _ h, by
      have := H.zb h; rwa [E.nxt3] at this ⊢⟩ := fun d h => by
    have h' : ¬ Z d := by have := H.zb h; rwa [E.nxt3] at this
    simp only [G]; rw [dite_eq_right (fun k => k.2 h), dite_eq_right h', dite_eq_left h]
  have gc : ∀ {a b : D} (ha : ¬ Z a ∧ ¬ Z (E.nxt a)) (hb : ¬ Z b ∧ ¬ Z (E.nxt b)), a = b → g ⟨a, ha⟩ = g ⟨b, hb⟩ := by
    rintro a _ ha hb rfl; rfl
  have k1 : ∀ d, G (E.nxt d) = G d := by
    intro d
    by_cases a : Z d
    · rw [G0 _ ⟨H.za _ a, H.zb a⟩, G1 _ a]
    by_cases b : Z (E.nxt d)
    · rw [G1 _ b, G2 _ b]
    by_cases c : Z (E.nxt (E.nxt d))
    · rw [G2 _ c, G0 _ ⟨a, b⟩]; exact gc _ _ (E.nxt3 d)
    · rw [G0 _ ⟨b, c⟩, G0 _ ⟨a, b⟩, ← h1 ⟨d, a, b⟩]; exact gc _ _ (fw0 c).symm
  -- over a border that goes
  have k2 : ∀ d, Z d → G (E.rev d) = G d := by
    intro d a
    have a' := H.zn.2 a
    rw [G2 _ a', G1 _ a]
    have := h1 ⟨E.nxt (E.nxt (E.rev d)), H.za _ a', by have := H.zb a'; rwa [E.nxt3] at this ⊢⟩
    rw [← this]
    refine gc _ _ ?_
    rw [fw1 (by rwa [E.nxt3]), E.nxt3, E.rev_rev]
  have k3 : ∀ d, G (E.rev d) = G d := by
    intro d
    by_cases a : Z d
    · exact k2 d a
    by_cases b : Z (E.nxt d)
    · have := k2 (E.rev d) ((H.zv _).2 b)
      rw [E.rev_rev] at this; exact this.symm
    · rw [G0 _ (H.rev_mem ⟨a, b⟩), G0 _ ⟨a, b⟩]; exact h2 ⟨d, a, b⟩
  have h := E.conn G k1 k3
  rw [← G0 x.1 x.2, ← G0 y.1 y.2, h, h y.1]

/-- The map without the countries that go. -/
noncomputable def toMap : SurfaceMap (Kp E Z × Bool) where
  nonempty := ⟨(H.ex.some, false)⟩
  v := vP
  e := H.eP
  f := H.fP
  v_sq := fun ⟨d, b⟩ => by simp
  e_sq := fun ⟨d, b⟩ => by cases b <;> simp [H.bw_fw d.2, H.fw_bw d.2]
  f_sq := fun ⟨d, b⟩ => by simp [E.rev_rev]
  v_ne := fun ⟨d, b⟩ => by simp
  e_ne := fun ⟨d, b⟩ => by cases b <;> simp
  f_ne := fun ⟨d, b⟩ => by simp
  vf_comm := fun ⟨d, b⟩ => by simp
  vf_ne := fun ⟨d, b⟩ => by simp [Subtype.ext_iff, E.rev_ne]
  corner := fun ⟨⟨d, h⟩, b⟩ => by
    have b1 : bw E Z d ≠ d := fun e => H.fw_ne (bw E Z d) (by rw [H.fw_bw h, e])
    have b2 : bw E Z (bw E Z d) ≠ d := fun e => H.fw2_ne h.1 (by
      conv_lhs => rw [← e]
      rw [H.fw_bw (H.bw_mem h), H.fw_bw h])
    cases b
    · simp [Subtype.ext_iff, b1, b2]
    · simp [Subtype.ext_iff, H.fw_ne, H.fw2_ne h.1]
  connected := connected_of_inv (H.ex.some, false) (by
    intro g hv he hf
    have h0 : ∀ d b, g (d, b) = g (d, false) := by
      intro d b; cases b
      · rfl
      · exact (hv (d, false))
    have h1 := H.conn (fun d => g (d, false))
      (fun d => by rw [← h0 d true, ← he (d, true)]; rfl)
      (fun d => by have := hf (d, false); rwa [fP_apply, h0] at this)
    rintro ⟨d, b⟩
    rw [h0, h1 d])

end Drop
end Darts
end HeawoodEmpire
