import conjectures.heawood_empire.Drop

/-!
# One empire too many: counting
-/

open Function

namespace HeawoodEmpire
namespace Darts
namespace Drop
variable {D : Type} {E : Darts D} {Z : D → Prop} (H : E.Drop Z)

/-! ### The triangles that touch a country that goes -/

open Classical in
/-- The side of the triangle that starts at such a country. -/
noncomputable def zs (E : Darts D) (Z : D → Prop) (d : D) : Option D :=
  if Z d then some d else if Z (E.nxt d) then some (E.nxt d) else if Z (E.nxt (E.nxt d)) then some (E.nxt (E.nxt d))
    else none

theorem zs0 {d : D} (h : Z d) : zs E Z d = some d := by simp [zs, h]

theorem zs_none {d : D} : zs E Z d = none ↔ ¬ Z d ∧ ¬ Z (E.nxt d) ∧ ¬ Z (E.nxt (E.nxt d)) := by
  unfold zs; split_ifs <;> simp_all

section
include H
theorem zs1 {d : D} (h : Z (E.nxt d)) : zs E Z d = some (E.nxt d) := by
  have h' : ¬ Z d := by have := H.zb h; rw [E.nxt3] at this; exact this
  simp [zs, h, h']

theorem zs2 {d : D} (h : Z (E.nxt (E.nxt d))) : zs E Z d = some (E.nxt (E.nxt d)) := by
  have h' : ¬ Z d := by have := H.za _ h; rw [E.nxt3] at this; exact this
  have h2 : ¬ Z (E.nxt d) := fun k => H.za _ k h
  simp [zs, h, h', h2]

theorem zs_nxt (d : D) : zs E Z (E.nxt d) = zs E Z d := by
  by_cases a : Z d
  · rw [zs0 a, H.zs2 (by rwa [E.nxt3]), E.nxt3]
  by_cases b : Z (E.nxt d)
  · rw [zs0 b, H.zs1 b]
  by_cases c : Z (E.nxt (E.nxt d))
  · rw [H.zs1 c, H.zs2 c]
  · rw [zs_none.2 ⟨a, b, c⟩, zs_none.2 ⟨b, c, by rwa [E.nxt3]⟩]
end

/-- The corner points of the first map. -/
abbrev Co (E : Darts D) : Type := Cells E.toMap.v E.toMap.e

theorem co_v (d : D) (b) : cell E.toMap.v E.toMap.e (d, b) = cell E.toMap.v E.toMap.e (d, false) := by
  cases b
  · rfl
  · exact (cell_left (a := E.toMap.v) (b := E.toMap.e) (d, false))

theorem co_nxt (d : D) : cell E.toMap.v E.toMap.e (E.nxt d, false) = cell E.toMap.v E.toMap.e (d, false) := by
  rw [← co_v d true]
  exact (cell_right (a := E.toMap.v) (b := E.toMap.e) (d, true))

noncomputable def zq : Co E → Option D :=
  cellLift (fun x => zs E Z x.1) (fun _ => rfl) (by
    rintro ⟨d, b⟩
    cases b
    · change zs E Z (E.nxt (E.nxt d)) = _; rw [H.zs_nxt, H.zs_nxt]
    · exact H.zs_nxt d)

theorem zq_cell (d b) : H.zq (cell E.toMap.v E.toMap.e (d, b)) = zs E Z d := rfl

include H in
theorem co_ind {P : Co E → Prop} (h : ∀ d, P (cell E.toMap.v E.toMap.e (d, false))) (q) : P q := by
  induction q using cell_ind with
  | _ x => obtain ⟨d, b⟩ := x; rw [co_v]; exact h d

theorem card_co [Fintype D] : Nat.card {q : Co E // H.zq q = none} + Nat.card {d // Z d} = Nat.card (Co E) := by
  classical
  have e : {d // Z d} ≃ {q : Co E // ¬ H.zq q = none} := by
    refine Equiv.ofBijective (fun d => ⟨cell E.toMap.v E.toMap.e (d.1, false), by rw [zq_cell, zs0 d.2]; simp⟩) ⟨?_, ?_⟩
    · intro a b h
      have := congrArg H.zq (congrArg Subtype.val h)
      simp only [zq_cell, zs0 a.2, zs0 b.2] at this
      exact Subtype.ext (Option.some.inj this)
    · rintro ⟨q, hq⟩
      induction q using H.co_ind with
      | _ d =>
        rw [zq_cell, zs_none] at hq
        by_cases a : Z d
        · exact ⟨⟨d, a⟩, rfl⟩
        by_cases b : Z (E.nxt d)
        · exact ⟨⟨_, b⟩, Subtype.ext (co_nxt d)⟩
        · have c : Z (E.nxt (E.nxt d)) := by by_contra c; exact hq ⟨a, b, c⟩
          exact ⟨⟨_, c⟩, Subtype.ext ((co_nxt _).trans (co_nxt d))⟩
  rw [Nat.card_congr e, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

include H in
theorem card_kp [Fintype D] : Nat.card (Kp E Z) + 2 * Nat.card {d // Z d} = Nat.card D := by
  classical
  have e1 : {d // Z d} ≃ {d // Z (E.nxt d)} :=
    ⟨fun d => ⟨E.nxt (E.nxt d.1), by rw [E.nxt3]; exact d.2⟩, fun d => ⟨E.nxt d.1, d.2⟩,
      fun d => Subtype.ext (E.nxt3 _), fun d => Subtype.ext (E.nxt3 _)⟩
  have h1 : Nat.card D = Nat.card {d // Z d ∨ Z (E.nxt d)} + Nat.card {d // ¬ (Z d ∨ Z (E.nxt d))} := by
    rw [← Nat.card_sum]; exact (Nat.card_congr (Equiv.sumCompl _)).symm
  have h2 : Nat.card {d // Z d ∨ Z (E.nxt d)} = Nat.card {d // Z d} + Nat.card {d // Z (E.nxt d)} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr (Equiv.symm ?_)
    refine Equiv.ofBijective (Sum.elim (fun d => ⟨d.1, .inl d.2⟩) fun d => ⟨d.1, .inr d.2⟩) ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h
      · have h : a.1 = b.1 := congrArg (Subtype.val (p := fun d => Z d ∨ Z (E.nxt d))) h
        rw [Subtype.ext h]
      · have h : a.1 = b.1 := congrArg (Subtype.val (p := fun d => Z d ∨ Z (E.nxt d))) h
        exact absurd (h ▸ b.2) (H.za _ a.2)
      · have h : a.1 = b.1 := congrArg (Subtype.val (p := fun d => Z d ∨ Z (E.nxt d))) h
        exact absurd (h ▸ a.2) (H.za _ b.2)
      · have h : a.1 = b.1 := congrArg (Subtype.val (p := fun d => Z d ∨ Z (E.nxt d))) h
        rw [Subtype.ext h]
    · rintro ⟨d, h | h⟩
      · exact ⟨.inl ⟨d, h⟩, rfl⟩
      · exact ⟨.inr ⟨d, h⟩, rfl⟩
  have h3 : Nat.card {d // ¬ (Z d ∨ Z (E.nxt d))} = Nat.card (Kp E Z) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun d => by rw [not_or])
  rw [h1, h2, h3, ← Nat.card_congr e1]; ring

/-! ### The corner points of the new map -/

abbrev Cn : Type := Cells H.toMap.v H.toMap.e

theorem cn_v (d : Kp E Z) (b) : cell H.toMap.v H.toMap.e (d, b) = cell H.toMap.v H.toMap.e (d, false) := by
  cases b
  · rfl
  · exact (cell_left (a := H.toMap.v) (b := H.toMap.e) (d, false))

theorem cn_fw (d : Kp E Z) : cell H.toMap.v H.toMap.e (⟨fw E Z d.1, H.fw_mem d.2⟩, false) =
    cell H.toMap.v H.toMap.e (d, false) := by
  rw [← H.cn_v d true]
  exact (cell_right (a := H.toMap.v) (b := H.toMap.e) (d, true))

variable {K : Type} {vt : D → K} {W : K → Prop}

open Classical in
noncomputable def cg (hW : ∀ d, Z d ↔ W (vt d)) (d : Kp E Z) : {q : Co E // H.zq q = none} ⊕ {k // W k} :=
  if h : Z (E.nxt (E.nxt d.1)) then .inr ⟨vt (E.nxt (E.nxt d.1)), (hW _).1 h⟩
  else .inl ⟨cell E.toMap.v E.toMap.e (d.1, false), zs_none.2 ⟨d.2.1, d.2.2, h⟩⟩

variable (T : Tw E vt) (hW : ∀ d, Z d ↔ W (vt d))

include T in
theorem cg_fw (d : Kp E Z) : H.cg hW ⟨fw E Z d.1, H.fw_mem d.2⟩ = H.cg hW d := by
  by_cases h : Z (E.nxt (E.nxt d.1))
  · have k' : Z (E.rev (E.nxt d.1)) := (H.zv _).2 h
    have e : E.nxt (E.nxt (fw E Z d.1)) = E.rev (E.nxt d.1) := by rw [fw1 h, E.nxt3]
    have h' : Z (E.nxt (E.nxt (fw E Z d.1))) := by rw [e]; exact k'
    simp only [cg, dite_eq_left h, dite_eq_left h']
    refine congrArg _ (Subtype.ext ?_)
    simp only [e]; exact T.hv _
  · have h' : ¬ Z (E.nxt (E.nxt (fw E Z d.1))) := by rw [fw0 h, E.nxt3]; exact d.2.1
    simp only [cg, dite_eq_right h, dite_eq_right h']
    refine congrArg _ (Subtype.ext ?_)
    simp only [fw0 h]; exact co_nxt _

include T in
theorem cn_same (x y : Kp E Z) (h : H.cg hW x = H.cg hW y) :
    cell H.toMap.v H.toMap.e (x, false) = cell H.toMap.v H.toMap.e (y, false) := by
  classical
  by_cases a : Z (E.nxt (E.nxt x.1)) <;> by_cases b : Z (E.nxt (E.nxt y.1)) <;>
    simp only [cg, dite_eq_left, dite_eq_right, a, b, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Subtype.mk.injEq,
      not_false_eq_true] at h
  · -- round a country that goes
    let g : D → Prop := fun d => if k : Z d then
      cell H.toMap.v H.toMap.e ((⟨E.nxt d, H.za _ k, H.zb k⟩ : Kp E Z), false) =
        cell H.toMap.v H.toMap.e (y, false) else False
    have g1 : ∀ d (k : Z d), g d = (cell H.toMap.v H.toMap.e ((⟨E.nxt d, H.za _ k, H.zb k⟩ : Kp E Z), false) =
        cell H.toMap.v H.toMap.e (y, false)) := fun d k => dite_eq_left k
    have key := T.sep g (fun d => ?_) _ _ h
    · rw [g1 _ a, g1 _ b] at key
      have e1 : (⟨E.nxt (E.nxt (E.nxt x.1)), H.za _ a, H.zb a⟩ : Kp E Z) = x := Subtype.ext (E.nxt3 _)
      have e2 : (⟨E.nxt (E.nxt (E.nxt y.1)), H.za _ b, H.zb b⟩ : Kp E Z) = y := Subtype.ext (E.nxt3 _)
      rw [e1, e2] at key
      exact key.mpr rfl
    · by_cases k : Z (E.nxt d)
      · have k' := (H.zv d).2 k
        rw [g1 _ k, g1 _ k']
        have := H.cn_fw ⟨E.nxt (E.nxt d), H.za _ k, H.zb k⟩
        rw [← this]
        have e : fw E Z (E.nxt (E.nxt d)) = E.nxt (E.rev d) := by
          rw [fw1 (by rwa [E.nxt3]), E.nxt3]
        have e' : (⟨E.nxt (E.rev d), H.za _ k', H.zb k'⟩ : Kp E Z) = ⟨fw E Z (E.nxt (E.nxt d)),
            H.fw_mem ⟨H.za _ k, H.zb k⟩⟩ := Subtype.ext e.symm
        rw [e']
      · have k' : ¬ Z (E.rev d) := fun q => k ((H.zv d).1 q)
        simp only [g, dite_eq_right k, dite_eq_right k']
  · -- round a triangle
    let g : D × Bool → Prop := fun d => if k : ¬ Z d.1 ∧ ¬ Z (E.nxt d.1) ∧ ¬ Z (E.nxt (E.nxt d.1)) then
      cell H.toMap.v H.toMap.e ((⟨d.1, k.1, k.2.1⟩ : Kp E Z), false) = cell H.toMap.v H.toMap.e (y, false) else False
    have g1 : ∀ d (k : ¬ Z d.1 ∧ ¬ Z (E.nxt d.1) ∧ ¬ Z (E.nxt (E.nxt d.1))), g d =
        (cell H.toMap.v H.toMap.e ((⟨d.1, k.1, k.2.1⟩ : Kp E Z), false) = cell H.toMap.v H.toMap.e (y, false)) :=
      fun d k => dite_eq_left k
    have gn : ∀ d b b', g (E.nxt d, b) = g (d, b') := by
      intro d b b'
      by_cases k : ¬ Z d ∧ ¬ Z (E.nxt d) ∧ ¬ Z (E.nxt (E.nxt d))
      · have k' : ¬ Z (E.nxt d) ∧ ¬ Z (E.nxt (E.nxt d)) ∧ ¬ Z (E.nxt (E.nxt (E.nxt d))) :=
          ⟨k.2.1, k.2.2, by rw [E.nxt3]; exact k.1⟩
        rw [g1 (d, b') k, g1 (E.nxt d, b) k', ← H.cn_fw ⟨d, k.1, k.2.1⟩]
        have e' : (⟨E.nxt d, k'.1, k'.2.1⟩ : Kp E Z) = ⟨fw E Z d, H.fw_mem ⟨k.1, k.2.1⟩⟩ :=
          Subtype.ext (fw0 k.2.2).symm
        rw [e']
      · have k' : ¬ (¬ Z (E.nxt d) ∧ ¬ Z (E.nxt (E.nxt d)) ∧ ¬ Z (E.nxt (E.nxt (E.nxt d)))) := by
          rw [E.nxt3]; exact fun q => k ⟨q.2.2, q.1, q.2.1⟩
        simp only [g, dite_eq_right k, dite_eq_right k']
    have key := congrArg (cellLift (a := E.toMap.v) (b := E.toMap.e) g (fun x => rfl) (by
      rintro ⟨d, b⟩
      cases b
      · exact (gn (E.nxt d) true true).trans (gn d true false)
      · exact gn d false true)) (congrArg Subtype.val h)
    replace key : g (x.1, false) = g (y.1, false) := key
    rw [g1 (x.1, false) ⟨x.2.1, x.2.2, a⟩, g1 (y.1, false) ⟨y.2.1, y.2.2, b⟩] at key
    exact key.mpr rfl

include T hW in
theorem card_cn [Fintype D] [Fintype K] : Nat.card (Cn H) = Nat.card {q : Co E // H.zq q = none} + Nat.card {k // W k} := by
  rw [← Nat.card_sum]
  refine Nat.card_congr (cellEquiv (fun x => H.cg hW x.1) (fun _ => rfl) ?_ ?_ ?_)
  · rintro ⟨d, b⟩
    cases b
    · have := H.cg_fw T hW ⟨bw E Z d.1, H.bw_mem d.2⟩
      simp only [H.fw_bw d.2] at this
      exact this.symm
    · exact H.cg_fw T hW d
  · rintro (⟨q, hq⟩ | ⟨k, hk⟩)
    · induction q using H.co_ind with
      | _ d =>
        have h := zs_none.1 hq
        exact ⟨(⟨d, h.1, h.2.1⟩, false), by simp only [cg, dite_eq_right h.2.2]⟩
    · obtain ⟨d, rfl⟩ := T.sur k
      have h := (hW d).2 hk
      refine ⟨(⟨E.nxt d, H.za _ h, H.zb h⟩, false), ?_⟩
      have h' : Z (E.nxt (E.nxt (E.nxt d))) := by rwa [E.nxt3]
      simp only [cg, dite_eq_left h']
      exact congrArg _ (Subtype.ext (congrArg vt (E.nxt3 d)))
  · rintro ⟨x, b⟩ ⟨y, c⟩ h
    exact (H.cn_v x b).trans ((H.cn_same T hW x y h).trans (H.cn_v y c).symm)

end Drop
end Darts

/-- A map with one empire too many, whose countries go. -/
theorem Tw.drop {D K L : Type} [Fintype D] [Fintype K] {E : Darts D} {vt : D → K} (T : Tw E vt) (lab : K → L) (z : L)
    (za : ∀ d, lab (vt d) = z → lab (vt (E.nxt d)) ≠ z) (b1 : ∀ d, lab (vt d) = z → E.nxt (E.rev d) ≠ d)
    (b2 : ∀ d, lab (vt d) = z → E.nxt (E.rev (E.nxt (E.rev d))) ≠ d) {m n : ℕ} (e : {l // l ≠ z} ≃ Fin n)
    (hm : ∀ l ≠ z, Nat.card {k // lab k = l} ≤ m)
    (hj : ∀ l l', l ≠ z → l' ≠ z → l ≠ l' → (∃ d, lab (vt d) = l ∧ lab (vt (E.nxt d)) = l') ∨
      ∃ d, lab (vt d) = l' ∧ lab (vt (E.nxt d)) = l) :
    ∃ χ : ℤ, 6 * χ = 6 * Fintype.card K - Fintype.card D ∧ Possible true χ m n := by
  classical
  have H : E.Drop fun d => lab (vt d) = z := ⟨T.tw, fun d => by rw [T.hv], za, b1, b2⟩
  let Kp := Darts.Drop.Kp E fun d => lab (vt d) = z
  let V := {k : K // ¬ lab k = z}
  have hrev : ∀ d, vt (E.nxt (E.rev d)) = vt d := fun d => by rw [← T.hv, E.rev_rev]
  have hfw : ∀ d, vt (Darts.Drop.fw E (fun d => lab (vt d) = z) d) = vt (E.nxt d) := fun d => by
    by_cases h : lab (vt (E.nxt (E.nxt d))) = z
    · rw [Darts.Drop.fw1 (Z := fun d => lab (vt d) = z) h, hrev]
    · rw [Darts.Drop.fw0 (Z := fun d => lab (vt d) = z) h]
  let G : Kp × Bool → V := fun x => if x.2 then ⟨vt (E.nxt x.1.1), x.1.2.2⟩ else ⟨vt x.1.1, x.1.2.1⟩
  have Gt : ∀ d, G (d, true) = ⟨vt (E.nxt d.1), d.2.2⟩ := fun d => rfl
  have Gf0 : ∀ d, G (d, false) = ⟨vt d.1, d.2.1⟩ := fun d => rfl
  have Ge : ∀ x, G (H.toMap.e x) = G x := by
    rintro ⟨d, b⟩
    have k : ∀ d : Kp, G (H.eP (d, true)) = G (d, true) := fun d => Subtype.ext (hfw d.1)
    cases b
    · have := k (H.eP (d, false)).1
      have e2 : ((H.eP (d, false)).1, true) = H.eP (d, false) := rfl
      rw [e2] at this
      have e3 : H.eP (H.eP (d, false)) = (d, false) := H.toMap.e_sq _
      rw [e3] at this
      exact this.symm
    · exact k d
  have Gf : ∀ x, G (H.toMap.f x) = G x := by
    rintro ⟨d, b⟩
    cases b
    · exact Subtype.ext (hrev d.1)
    · exact Subtype.ext (T.hv d.1)
  have start : ∀ d, ¬ lab (vt d) = z → ∃ d' : Kp, vt d'.1 = vt d := by
    intro d h
    by_cases h' : lab (vt (E.nxt d)) = z
    · have h2 : lab (vt (E.rev d)) = z := by rw [T.hv, h']
      exact ⟨⟨E.nxt (E.rev d), H.za _ h2, H.zb h2⟩, hrev d⟩
    · exact ⟨⟨d, h, h'⟩, rfl⟩
  have Gs : Surjective G := by
    rintro ⟨k, hk⟩
    obtain ⟨d, rfl⟩ := T.sur k
    obtain ⟨d', h⟩ := start d hk
    exact ⟨(d', false), Subtype.ext h⟩
  let ce : Kp → Bool → Cells H.toMap.e H.toMap.f := fun d b => cell H.toMap.e H.toMap.f (d, b)
  have c1 : ∀ d : Kp, ce d true = ce ⟨_, H.fw_mem d.2⟩ false := fun d =>
    (cell_left (a := H.toMap.e) (b := H.toMap.f) (d, true)).symm
  have c2 : ∀ d : Kp, ce ⟨_, H.rev_mem d.2⟩ false = ce d true := fun d =>
    cell_right (a := H.toMap.e) (b := H.toMap.f) (d, true)
  have key : ∀ d d' : Kp, vt d.1 = vt d'.1 → ce d false = ce d' false := by
    intro x y hxy
    let g : D → Prop := fun d => if k : ¬ lab (vt d) = z ∧ ¬ lab (vt (E.nxt d)) = z then ce ⟨d, k⟩ false = ce y false
      else if k : lab (vt (E.nxt d)) = z then
        ce ⟨E.nxt (E.rev d), H.za _ ((H.zv d).2 k), H.zb ((H.zv d).2 k)⟩ false = ce y false else False
    have g0 : ∀ d (k : ¬ lab (vt d) = z ∧ ¬ lab (vt (E.nxt d)) = z), g d = (ce ⟨d, k⟩ false = ce y false) :=
      fun d k => dite_eq_left k
    have g1 : ∀ d (k : lab (vt (E.nxt d)) = z), g d =
        (ce ⟨E.nxt (E.rev d), H.za _ ((H.zv d).2 k), H.zb ((H.zv d).2 k)⟩ false = ce y false) := fun d k => by
      simp only [g]; rw [dite_eq_right (fun q => q.2 k), dite_eq_left k]
    have g2 : ∀ d, lab (vt d) = z → g d = False := fun d k => by
      simp only [g]; rw [dite_eq_right (fun q => q.1 k), dite_eq_right (H.za d k)]
    have cc : ∀ {a b : D} (ha hb), a = b → (ce ⟨a, ha⟩ false = ce y false) = (ce ⟨b, hb⟩ false = ce y false) := by
      rintro a _ ha hb rfl; rfl
    have := T.sep g (fun d => ?_) x.1 y.1 hxy
    · rw [g0 _ x.2, g0 _ y.2] at this; exact this.mpr rfl
    · by_cases a : lab (vt (E.nxt d)) = z
      · rw [g2 _ a, g2 _ ((H.zv d).2 a)]
      have a' : ¬ lab (vt (E.rev d)) = z := fun q => a ((H.zv d).1 q)
      by_cases b : lab (vt d) = z
      · have b' : lab (vt (E.nxt (E.rev d))) = z := H.zn.2 b
        rw [g1 _ b', g0 _ ⟨a, H.zb b⟩]
        exact cc _ _ (by rw [E.rev_rev])
      have b' : ¬ lab (vt (E.nxt (E.rev d))) = z := fun q => b (H.zn.1 q)
      have h1 := (c2 ⟨d, b, a⟩).trans (c1 ⟨d, b, a⟩)
      rw [g0 _ ⟨a', b'⟩, h1]
      by_cases w : lab (vt (E.nxt (E.nxt d))) = z
      · rw [g1 _ w]
        exact cc _ _ (Darts.Drop.fw1 (Z := fun d => lab (vt d) = z) w)
      · rw [g0 _ ⟨a, w⟩]
        exact cc _ _ (Darts.Drop.fw0 (Z := fun d => lab (vt d) = z) w)
  have Gsep : ∀ x y, G x = G y → cell H.toMap.e H.toMap.f x = cell H.toMap.e H.toMap.f y := by
    have k : ∀ x : Kp × Bool, ∃ d : Kp, cell H.toMap.e H.toMap.f x = ce d false ∧ (G x).1 = vt d.1 := by
      rintro ⟨d, b⟩
      cases b
      · exact ⟨d, rfl, rfl⟩
      · exact ⟨_, c1 d, (hfw d.1).symm⟩
    intro x y h
    obtain ⟨a, a1, a2⟩ := k x
    obtain ⟨b, b1, b2⟩ := k y
    rw [a1, b1]; exact key _ _ (by rw [← a2, ← b2, h])
  let φ : H.toMap.Country ≃ V := cellEquiv G Ge Gf Gs Gsep
  have h1 : Nat.card H.toMap.Country = Nat.card V := Nat.card_congr φ
  have hV : Nat.card V + Nat.card {k : K // lab k = z} = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, add_comm, ← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl _)
  haveI : Fintype Kp := Fintype.ofFinite _
  have h2 := H.toMap.card_border
  have h3 := H.card_cn T (W := fun k => lab k = z) (fun d => Iff.rfl)
  have h4 := H.card_co
  have h5 := H.card_kp
  have h6 := E.toMap.card_corner E.toMap_tri
  rw [Fintype.card_prod, Fintype.card_bool] at h2 h6
  rw [Nat.card_eq_fintype_card (α := D)] at h5
  have h2' : Nat.card Kp * 2 = 4 * Nat.card (Cells H.toMap.v H.toMap.f) := by
    rw [Nat.card_eq_fintype_card]; exact h2
  refine ⟨H.toMap.euler, ?_, Kp × Bool, inferInstance, H.toMap, rfl, ?_, fun C => e ⟨lab (φ C).1, (φ C).2⟩,
    fun i => ?_, fun i j hij => ?_⟩
  · unfold SurfaceMap.euler
    rw [h1]
    change Nat.card (Cells H.toMap.v H.toMap.e) = _ at h3
    rw [h3]
    push_cast
    change Nat.card Kp + _ = _ at h5
    replace h6 : Fintype.card D * 2 = 6 * Nat.card (Darts.Drop.Co E) := h6
    omega
  · refine ⟨fun _ => rfl, fun _ => ⟨fun x => x.2, ?_⟩⟩
    rintro ⟨d, b⟩
    cases b
    · exact ⟨show true ≠ false by decide, show true ≠ false by decide, show true ≠ false by decide⟩
    · exact ⟨show false ≠ true by decide, show false ≠ true by decide, show false ≠ true by decide⟩
  · obtain ⟨⟨l, hl⟩, rfl⟩ := e.surjective i
    refine le_trans ?_ (hm l hl)
    refine Nat.card_le_card_of_injective (fun C => (⟨(φ C.1).1, congrArg Subtype.val (e.injective C.2)⟩ : {k // lab k = l})) ?_
    intro a b h
    have h' : (φ a.1).1 = (φ b.1).1 := congrArg (Subtype.val (p := fun k => lab k = l)) h
    exact Subtype.ext (φ.injective (Subtype.ext h'))
  · obtain ⟨⟨l, hl⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨l', hl'⟩, rfl⟩ := e.surjective j
    have hG : ∀ x, φ (H.toMap.country x) = G x := fun x => rfl
    simp only [hG]
    rcases hj l l' hl hl' (fun q => hij (by simp only [q])) with ⟨d, e1, e2⟩ | ⟨d, e1, e2⟩
    · refine ⟨(⟨d, fun q => hl (e1.symm.trans q), fun q => hl' (e2.symm.trans q)⟩, false), ?_, ?_⟩
      · exact congrArg e (Subtype.ext e1)
      · exact congrArg e (Subtype.ext e2)
    · refine ⟨(⟨d, fun q => hl' (e1.symm.trans q), fun q => hl (e2.symm.trans q)⟩, true), ?_, ?_⟩
      · exact congrArg e (Subtype.ext e2)
      · exact congrArg e (Subtype.ext e1)

end HeawoodEmpire
