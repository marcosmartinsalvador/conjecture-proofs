import conjectures.heawood_empire.CycDeg
import conjectures.heawood_empire.Small

/-! # The sphere for single sizes: a table of triangles, one strip that is cut, and flips -/

open Function

namespace HeawoodEmpire
open Num TubeTab StripTab Darts Patch
open Head (HS hnx hnx3)

/-- A named side: the side and the place where it starts. -/
abbrev Nn (k : ℕ) := HS k × ℤ

structure Stn (k M : ℕ) where
  nm : Fin M → Nn k
  dd : Fin 6 → Nn k
  oi : Fin 6 → Fin M
  nx0 : Fin M → Fin M
  fl : List (F6 (Fin M))
  /-- where the lost joins come back -/
  w1 : Fin 6 → Fin M × Fin M
  w2 : List (Fin M × Fin M)
  wt : List ℤ
  /-- the sides that start on one side of the cut -/
  al : List Bool

namespace Stn
variable {T : Num} {M : ℕ} (W : Stn T.k M)

/-- The same place. -/
def Em (_ : Stn T.k M) (x y : ℤ) : Prop := (x - y) % T.n = 0
instance (x y) : Decidable (W.Em x y) := inferInstanceAs (Decidable (_ = _))
def ρ (k : Fin 12) : Nn T.k :=
  ![W.nm (W.oi 3), W.dd 0, W.nm (W.oi 2), W.dd 1, W.dd 2, W.nm (W.oi 1), W.dd 3, W.nm (W.oi 4), W.dd 4,
    W.dd 5, W.nm (W.oi 5), W.nm (W.oi 0)] k
def w (s : HS T.k) : ℤ := W.wt.getD s.1 0
def aN (s : HS T.k) : Bool := W.al.getD s.1 false
def nx1 (x : Nn T.k) : Nn T.k := (hnx x.1, x.2 + T.cu x.1)
def rv1 (x : Nn T.k) : Nn T.k := (T.g x.1, x.2 + T.cu x.1)
def eq (x y : Nn T.k) : Prop := x.1 = y.1 ∧ W.Em x.2 y.2
instance (x y) : Decidable (W.eq x y) := inferInstanceAs (Decidable (_ ∧ _))
def rv (a b : Fin M) : Prop := W.eq (rv1 (W.nm a)) (W.nm b)
instance (a b) : Decidable (W.rv a b) := inferInstanceAs (Decidable (W.eq _ _))
def Ag (z : Fin M × Fin M) (x y : ℤ) : Prop :=
  W.rv z.1 z.2 ∧ ((W.Em (W.nm (orL W.fl z.1)).2 x ∧ W.Em (W.nm (orL W.fl z.2)).2 y) ∨
    (W.Em (W.nm (orL W.fl z.1)).2 y ∧ W.Em (W.nm (orL W.fl z.2)).2 x))
instance (z x y) : Decidable (W.Ag z x y) := by unfold Ag; infer_instance
def okL (nx0 : Fin M → Fin M) (rv : Fin M → Fin M → Prop) [∀ a b, Decidable (rv a b)] :
    ∀ l, Decidable (OkL nx0 rv l)
  | [] => isTrue trivial
  | _ :: l => @instDecidableAnd _ _ inferInstance (okL nx0 rv l)
instance (l) : Decidable (OkL W.nx0 W.rv l) := okL _ _ l
/-- At the empire `0` at least three borders meet after the flips. -/
def Two (a : Fin M) : Prop :=
  ¬ W.Em (W.nm (orL W.fl (nxL W.nx0 W.fl a))).2 0 ∨
  (∃ b, W.rv (nxL W.nx0 W.fl a) b ∧ ¬ W.eq (rv1 (W.nm a)) (W.nm (nxL W.nx0 W.fl b))) ∨
    ((∀ b, ¬ W.rv (nxL W.nx0 W.fl a) b) ∧
      ¬ W.eq (nx1 (rv1 (W.nm (nxL W.nx0 W.fl a)))) (rv1 (W.nm a)))
instance (a) : Decidable (W.Two a) := by unfold Two; infer_instance

structure Ok : Prop where
  tw : ∀ s, T.tw s = false
  c1 : T.n = 6 * T.m + 1
  c2 : T.k = 2 * T.m
  M1 : T.M = 1
  m2 : 2 ≤ T.m
  cov : ∀ x < T.n / 2, ∃ s, (T.cu s - (x + 1 : ℕ)) % T.n = 0 ∨ (T.cu s + (x + 1 : ℕ)) % T.n = 0
  d1 : ∀ a b : Fin M, a < b → ¬ W.eq (W.nm a) (W.nm b)
  d2 : ∀ a b : Fin 6, a < b → ¬ W.eq (W.dd a) (W.dd b)
  d3 : ∀ (a : Fin 6) (b : Fin M), ¬ W.eq (W.dd a) (W.nm b)
  oj : ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j
  rn : ∀ k, W.eq (nx1 (W.ρ k)) (W.ρ (n4 k))
  rr : ∀ i, W.eq (rv1 (W.dd i)) (W.dd (r6 i))
  z3 : W.Em (W.nm (W.oi 3)).2 0
  z0 : W.Em (W.nm (W.oi 0)).2 0
  zz : ∀ i, i ≠ 0 → i ≠ 3 → ¬ W.Em (W.nm (W.oi i)).2 0
  kk : T.ka (W.nm (W.oi 0)).1 = T.ka (W.nm (W.oi 3)).1
  a0 : W.aN (W.nm (W.oi 0)).1 = true
  a3 : W.aN (W.nm (W.oi 3)).1 = false
  a1 : ∀ s, s ≠ (W.nm (W.oi 2)).1 → s ≠ (W.nm (W.oi 5)).1 → W.aN (T.g s) = W.aN (hnx s)
  a2 : W.aN (T.g (W.nm (W.oi 2)).1) = true
  a5 : W.aN (T.g (W.nm (W.oi 5)).1) = false
  h0 : ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧ W.eq (nx1 (W.nm a)) (W.nm (W.nx0 a)))
  fl : OkL W.nx0 W.rv W.fl
  lost : ∀ i, W.Ag (W.w1 i) (W.dd i).2 (W.dd (r6 i)).2
  gl : W.w2.length = W.fl.length
  gone : ∀ z ∈ W.fl.zip W.w2, W.Em (W.nm z.1.d).2 0 ∨ W.Em (W.nm z.1.r).2 0 ∨
    W.Ag z.2 (W.nm z.1.d).2 (W.nm z.1.r).2
  fne : ∀ f ∈ W.fl, ¬ W.Em (W.nm (orL W.fl f.d)).2 (W.nm (orL W.fl f.r)).2
  two : ∀ a, W.Two a
  v1 : ∀ s, W.w (T.g s) = -W.w s
  v2 : ∀ s : HS T.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0
  v4 : W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0

theorem Em.eq {W : Stn T.k M} {x y : ℤ} (h : W.Em x y) : (x : ZMod T.n) = y := Num.cast_eq h
theorem Em.of {W : Stn T.k M} {x y : ℤ} (h : (x : ZMod T.n) = y) : W.Em x y := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.emod_eq_zero_of_dvd h

set_option maxHeartbeats 2000000 in
theorem Ok.poss {W : Stn T.k M} (O : W.Ok) (o1 : T.Ok1) (o2 : T.Ok2) (o3 : T.Ok3) :
    Possible true 2 T.m (6 * T.m) := by
  have k0 : 0 < T.k := by have := O.c2; have := O.m2; omega
  haveI : NeZero T.n := ⟨by have := O.c1; omega⟩
  let E := cyc k0 o1
  have htw : ∀ x, E.tw x = false := O.tw
  have hM : T.M ∣ T.n := by rw [O.M1]; exact one_dvd _
  let Q : E.Par T.M T.par := toPar k0 o1 o3 hM
  have ss : ∀ a b : ZMod T.M, a = b := by rw [O.M1]; decide
  have conn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root) := fun F hF d =>
    F_const k0 o1 o3 hM (F := F) ⟨fun x s _ => hF.1 x s, fun x s _ => hF.2 x s⟩ d (ss _ _)
  have cnt : Fintype.card (HS T.k) = 6 * T.m := by rw [Fintype.card_fin, O.c2]; ring
  have cov : ∀ x : ZMod T.n, x ≠ 0 → (∃ z, E.c z = x) ∨ (∃ z, E.c z = -x) := by
    have half : ∀ x : ℕ, x < T.n / 2 → (∃ z, E.c z = ((x + 1 : ℕ) : ZMod T.n)) ∨ ∃ z, E.c z = -((x + 1 : ℕ) : ZMod T.n) := by
      intro x hx
      obtain ⟨z, h | h⟩ := O.cov x hx
      · refine .inl ⟨z, ?_⟩
        have := Num.cast_eq h
        rw [Int.cast_natCast] at this; exact this
      · refine .inr ⟨z, ?_⟩
        rw [← sub_neg_eq_add] at h
        have := Num.cast_eq h
        rw [Int.cast_neg, Int.cast_natCast] at this; exact this
    intro x hx
    have hv : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).1 h)
    have hl := ZMod.val_lt x
    by_cases h : x.val ≤ T.n / 2
    · have := half (x.val - 1) (by omega)
      rwa [Nat.sub_add_cancel hv, ZMod.natCast_zmod_val] at this
    · have := half (T.n - x.val - 1) (by omega)
      have e : ((T.n - x.val - 1 + 1 : ℕ) : ZMod T.n) = -x := by
        rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hl.le]; simp
      rw [e, neg_neg] at this
      exact this.symm
  have st := E.steps cnt O.c1 htw cov
  let pl : Nn T.k → ZMod T.n × HS T.k := fun x => ((x.2 : ZMod T.n), x.1)
  have pnx : ∀ x : Nn T.k, E.Nx (pl x) = pl (nx1 x) := fun x =>
    Prod.ext (by simp only [Cyc.Nx, pl, nx1]; push_cast; rfl) rfl
  have prv : ∀ x : Nn T.k, E.Rv (pl x) = pl (rv1 x) := fun x =>
    Prod.ext (by simp only [Cyc.Rv, pl, rv1]; push_cast; rfl) rfl
  have ple : ∀ x y : Nn T.k, W.eq x y → pl x = pl y := fun x y h => Prod.ext h.2.eq h.1
  have dne : ∀ x y : Nn T.k, ¬ W.eq x y → pl x ≠ pl y := fun x y h e =>
    h ⟨congrArg Prod.snd e, .of (congrArg Prod.fst e)⟩
  have l0 : ((0 : ℤ) : ZMod T.n) = 0 := Int.cast_zero
  let ι : Fin M → ZMod T.n × HS T.k := fun a => pl (W.nm a)
  let ρ' : Fin 12 → ZMod T.n × HS T.k := fun k => pl (W.ρ k)
  have hi : Injective ι := by
    intro a b e
    rcases lt_trichotomy a b with h | h | h
    · exact (dne _ _ (O.d1 _ _ h) e).elim
    · exact h
    · exact (dne _ _ (O.d1 _ _ h) e.symm).elim
  have rold : ∀ i, W.ρ (o6 i) = W.nm (W.oi i) := fun i => by fin_cases i <;> rfl
  have rnew : ∀ k, W.ρ (g6 k) = W.dd k := fun k => by fin_cases k <;> rfl
  have oinj : Injective W.oi := by
    intro a b e
    rcases lt_trichotomy a b with h | h | h
    · exact (O.oj _ _ h e).elim
    · exact h
    · exact (O.oj _ _ h e.symm).elim
  have ri : Injective ρ' := by
    intro a b e
    rcases cases12 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases cases12 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [ρ', rold, rnew] at e
    · rw [oinj (hi e)]
    · exact (dne _ _ (O.d3 _ _) e.symm).elim
    · exact (dne _ _ (O.d3 _ _) e).elim
    · rcases lt_trichotomy i j with h | h | h
      · exact (dne _ _ (O.d2 _ _ h) e).elim
      · rw [h]
      · exact (dne _ _ (O.d2 _ _ h) e.symm).elim
  have hrv : ∀ a b, W.rv a b → E.Rv (ι a) = ι b := fun a b h => (prv _).trans (ple _ _ h)
  have ag : ∀ z x y, W.Ag z x y → Cyc.Again ι W.rv W.fl (x : ZMod T.n) (y : ZMod T.n) := by
    rintro z x y ⟨h1, h2⟩
    exact ⟨z.1, z.2, h1, h2.imp (fun h => ⟨h.1.eq, h.2.eq⟩) fun h => ⟨h.1.eq, h.2.eq⟩⟩
  have ro : ∀ i, ρ' (o6 i) = ι (W.oi i) := fun i => by simp only [ρ', rold]; rfl
  have hv : ∀ s, T.ka (T.g s) = T.ka (hnx s) := fun s => by
    have := (o2.2.1 (T.g s) true).1
    simp only [link, (o1.2 s).1, (o1.2 s).2.1, O.tw s, Bool.false_eq_true, if_false] at this
    exact this.symm
  refine E.strip (m := T.m) cnt O.c1 htw conn (fun s => ⟨T.ka s, o2.1 s⟩) (fun s => Fin.ext (hv s))
    (fun c => by
      obtain ⟨h, h', -⟩ := o2.2.2.2 c ⟨0, by rw [O.M1]; exact one_pos⟩
      exact ⟨⟨_, h⟩, Fin.ext h'⟩)
    (fun φ h1 x x' h => by
      refine sep o2 φ (link_inv o1 φ (fun s _ => h1 s) (fun s h => ?_) fun s h => ?_) (congrArg Fin.val h) ?_
      · exact absurd ((O.tw s).symm.trans h) (by decide)
      · exact absurd ((O.tw s).symm.trans h) (by decide)
      · rw [O.M1]; simp [Int.emod_one])
    st.1 (E.deg3 O.m2 cnt O.c1 htw conn cov)
    ρ' ri (fun k => (pnx _).trans (ple _ _ (O.rn k)))
    (fun i => by
      have := O.rr i
      simp only [ρ', rnew]
      exact (prv _).trans (ple _ _ this))
    (by rw [ro]; exact O.z3.eq.trans l0) (by rw [ro]; exact O.z0.eq.trans l0)
    (fun i h h' => by rw [ro]; exact fun e => O.zz i h h' (.of (e.trans l0.symm)))
    (by rw [ro, ro]; exact Fin.ext O.kk)
    (fun s => W.aN s = true) (by rw [ro]; exact O.a0)
    (by rw [ro]; exact fun e => by have := O.a3; exact absurd (e.symm.trans this) (by decide))
    (by
      rw [ro, ro]
      intro x _ h h'
      have := O.a1 x h h'
      exact iff_of_eq (congrArg (· = true) this))
    (by rw [ro]; exact O.a2)
    (by rw [ro]; exact fun e => absurd (e.symm.trans O.a5) (by decide))
    W.w O.v1 O.v2 (by rw [ro, ro, ro]; exact O.v4)
    ι hi (fun a k => by simp only [ρ', rnew]; exact dne _ _ (O.d3 k a))
    W.oi (fun i => (ro i).symm) W.nx0
    (fun a => (O.h0 a).imp id fun ⟨h1, h2⟩ => ⟨h1, (pnx _).trans (ple _ _ h2)⟩)
    W.rv hrv W.fl O.fl
    (fun k => by
      have := ag _ _ _ (O.lost k)
      simpa only [ρ', rnew, pl] using this)
    (fun f hf => by
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hf
      have h2 : i < W.w2.length := by rw [O.gl]; exact hi'
      have := O.gone (W.fl[i], W.w2[i]) (by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi', h2], by simp⟩)
      exact this.imp (fun h => h.eq.trans l0) fun h => h.imp (fun h => h.eq.trans l0) (ag _ _ _))
    (fun f hf e => O.fne f hf (.of e))
    (fun a ha => by
      rcases O.two a with h | ⟨b, hb, h2⟩ | ⟨h3, h4⟩
      · exact absurd (Em.of (ha.trans l0.symm)) h
      · exact .inl ⟨b, hb, by rw [prv]; exact dne _ _ h2⟩
      · refine .inr ⟨fun b => ?_, ?_⟩
        · rw [prv]; exact dne _ _ (h3 b)
        · rw [prv, prv, pnx]; exact dne _ _ h4)
    cov

end Stn

/-- What is checked about the triangles, the names and the sides of the cut. -/
def StnA (T : Num) {M : ℕ} (W : Stn T.k M) : Prop :=
  ((∀ s, T.tw s = false) ∧ T.n = 6 * T.m + 1 ∧ T.k = 2 * T.m ∧ T.M = 1 ∧ 2 ≤ T.m ∧
    ∀ x < T.n / 2, ∃ s, (T.cu s - (x + 1 : ℕ)) % T.n = 0 ∨ (T.cu s + (x + 1 : ℕ)) % T.n = 0) ∧
  ((∀ a b : Fin M, a < b → ¬ W.eq (W.nm a) (W.nm b)) ∧ (∀ a b : Fin 6, a < b → ¬ W.eq (W.dd a) (W.dd b)) ∧
    (∀ (a : Fin 6) (b : Fin M), ¬ W.eq (W.dd a) (W.nm b)) ∧ ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j) ∧
  (T.ka (W.nm (W.oi 0)).1 = T.ka (W.nm (W.oi 3)).1 ∧ W.aN (W.nm (W.oi 0)).1 = true ∧
    W.aN (W.nm (W.oi 3)).1 = false ∧
    (∀ s, s ≠ (W.nm (W.oi 2)).1 → s ≠ (W.nm (W.oi 5)).1 → W.aN (T.g s) = W.aN (hnx s)) ∧
    W.aN (T.g (W.nm (W.oi 2)).1) = true ∧ W.aN (T.g (W.nm (W.oi 5)).1) = false)
instance (T : Num) {M : ℕ} (W : Stn T.k M) : Decidable (StnA T W) := by unfold StnA; infer_instance

/-- What is checked about the cut and the flips. -/
def StnB (T : Num) {M : ℕ} (W : Stn T.k M) : Prop :=
  ((∀ k, W.eq (Stn.nx1 (W.ρ k)) (W.ρ (n4 k))) ∧ (∀ i, W.eq (Stn.rv1 (W.dd i)) (W.dd (r6 i))) ∧
    (W.Em (W.nm (W.oi 3)).2 0 ∧ W.Em (W.nm (W.oi 0)).2 0 ∧ ∀ i, i ≠ 0 → i ≠ 3 → ¬ W.Em (W.nm (W.oi i)).2 0) ∧
    ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨
      ((∀ i, a ≠ W.oi i) ∧ W.eq (Stn.nx1 (W.nm a)) (W.nm (W.nx0 a)))) ∧
  (OkL W.nx0 W.rv W.fl ∧ (∀ i, W.Ag (W.w1 i) (W.dd i).2 (W.dd (r6 i)).2) ∧ W.w2.length = W.fl.length ∧
    (∀ z ∈ W.fl.zip W.w2, W.Em (W.nm z.1.d).2 0 ∨ W.Em (W.nm z.1.r).2 0 ∨
      W.Ag z.2 (W.nm z.1.d).2 (W.nm z.1.r).2) ∧
    (∀ f ∈ W.fl, ¬ W.Em (W.nm (orL W.fl f.d)).2 (W.nm (orL W.fl f.r)).2) ∧ ∀ a, W.Two a) ∧
  ((∀ s, W.w (T.g s) = -W.w s) ∧ (∀ s : HS T.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0) ∧
    W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0)
instance (T : Num) {M : ℕ} (W : Stn T.k M) : Decidable (StnB T W) := by unfold StnB; infer_instance

/-- **A table that passes gives a map on the sphere.** -/
theorem Stn.poss {T : Num} {M : ℕ} {W : Stn T.k M} (h : T.Ok1 ∧ T.Ok2 ∧ T.Ok3) (hA : StnA T W) (hB : StnB T W) :
    Possible true 2 T.m (6 * T.m) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4, c5, c6⟩⟩ := hA
  obtain ⟨⟨d1, d2, ⟨d3, d4, d5⟩, d6⟩, ⟨e1, e2, e3, e4, e5, e6⟩, ⟨f1, f2, f3⟩⟩ := hB
  exact Stn.Ok.poss ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, d1, d2, d3, d4, d5, c1, c2, c3, c4, c5, c6, d6,
    e1, e2, e3, e4, e5, e6, f1, f2, f3⟩ h.1 h.2.1 h.2.2

end HeawoodEmpire
