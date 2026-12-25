import conjectures.heawood_empire.CycCut
import conjectures.heawood_empire.TabTwo

/-!
# Tables for the sphere: a head, one ring that is cut, and flips one after another

All places are in the head.  The size is `s = T t + τ`, and `n = 12 s + r`.
-/

open Function

namespace HeawoodEmpire
open Lin TubeTab Head Darts Patch

/-- A named side: the side of the head and the place. -/
abbrev Nm (k : ℕ) := HS k × P

structure Sph (k M : ℕ) where
  T : ℕ
  τ : ℕ
  t0 : ℕ
  B : ℕ
  /-- the names, and the twelve sides that are taken out -/
  nm : Fin M → Nm k
  dd : Fin 12 → Nm k
  q : Fin 3
  oi : Fin 6 → Fin M
  nx0 : Fin M → Fin M
  fl : List (F6 (Fin M))
  /-- where the lost joins come back -/
  w1 : Fin 12 → Fin M × Fin M
  w2 : List (Fin M × Fin M)
  /-- the weights: on the head and on the two rails -/
  wt : List ℤ
  p1 : ℤ
  p2 : ℤ

namespace Sph
variable {H : Head} {M : ℕ} (W : Sph H.k M)

def N : ℕ × ℕ := (12 * W.T, 12 * W.τ + H.r)
def C (s : HS H.k) : P := sb W.T W.τ (H.cu s)
def ρ (k : Fin 18) : Nm H.k := if h : k.1 < 6 then W.nm (W.oi ⟨k, h⟩) else W.dd ⟨k - 6, by omega⟩
def w (s : HS H.k) : ℤ := W.wt.getD s.1 0
def occ (x : Nm H.k) : Occ := ⟨x.1.1, x.2, 1, (0, 1)⟩
/-- The same place. -/
def Eqp (x y : P) : Prop := Eq0 (W.N (H := H)) (x - y)
instance (x y) : Decidable (W.Eqp x y) := by unfold Eqp; infer_instance
def rv (a b : Fin M) : Prop :=
  (H.hg (W.nm a).1).isLeft ∧ H.nb (W.nm a).1 = (W.nm b).1 ∧ W.Eqp ((W.nm a).2 + W.C (W.nm a).1) (W.nm b).2
instance (a b) : Decidable (W.rv a b) := by unfold rv; infer_instance
def Ag (z : Fin M × Fin M) (x y : P) : Prop :=
  W.rv z.1 z.2 ∧ ((W.Eqp (W.nm (orL W.fl z.1)).2 x ∧ W.Eqp (W.nm (orL W.fl z.2)).2 y) ∨
    (W.Eqp (W.nm (orL W.fl z.1)).2 y ∧ W.Eqp (W.nm (orL W.fl z.2)).2 x))
instance (z x y) : Decidable (W.Ag z x y) := by unfold Ag; infer_instance
def df (a b : Nm H.k) : Prop := Sep (W.N (H := H)) W.t0 W.B (occ a) (occ b)
instance (a b) : Decidable (W.df a b) := by unfold df; infer_instance

def okL (nx0 : Fin M → Fin M) (rv : Fin M → Fin M → Prop) [∀ a b, Decidable (rv a b)] :
    ∀ l, Decidable (OkL nx0 rv l)
  | [] => isTrue trivial
  | _ :: l => @instDecidableAnd _ _ inferInstance (okL nx0 rv l)
instance (l) : Decidable (OkL W.nx0 W.rv l) := okL _ _ l

structure Ok : Prop where
  T0 : 0 < W.T
  tw : ∀ s : HS H.k, H.tw s = false
  d1 : ∀ a b : Fin M, a < b → W.df (W.nm a) (W.nm b)
  d2 : ∀ a b : Fin 12, a < b → W.df (W.dd a) (W.dd b)
  d3 : ∀ (a : Fin 12) (b : Fin M), W.df (W.dd a) (W.nm b)
  oj : ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j
  rn : ∀ k, hnx (W.ρ k).1 = (W.ρ (nT W.q k)).1 ∧ W.Eqp ((W.ρ k).2 + W.C (W.ρ k).1) (W.ρ (nT W.q k)).2
  rr : ∀ k, (H.hg (W.dd k).1).isLeft ∧ H.nb (W.dd k).1 = (W.ρ (rT (new k))).1 ∧
    W.Eqp ((W.dd k).2 + W.C (W.dd k).1) (W.ρ (rT (new k))).2
  h0 : ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧
    hnx (W.nm a).1 = (W.nm (W.nx0 a)).1 ∧ W.Eqp ((W.nm a).2 + W.C (W.nm a).1) (W.nm (W.nx0 a)).2)
  fl : OkL W.nx0 W.rv W.fl
  lost : ∀ k, W.Ag (W.w1 k) (W.dd k).2 (W.ρ (rT (new k))).2
  gl : W.w2.length = W.fl.length
  gone : ∀ z ∈ W.fl.zip W.w2, W.Ag z.2 (W.nm z.1.d).2 (W.nm z.1.r).2
  v1 : ∀ s : HS H.k, (H.hg s).isLeft → W.w (H.nb s) = -W.w s
  v2 : ∀ s : HS H.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0
  v3 : ∀ (h : 0 < H.k) j, W.w (H.hl h j) = ![-W.p1, W.p1, W.p2, -W.p2] j
  v4 : W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0

/-- The weights on the ladder. -/
def wL {N : ℕ} : LS N → ℤ
  | (_, true, 0) => W.p1
  | (_, true, 1) => 0
  | (_, true, 2) => -W.p1
  | (_, false, 0) => -W.p2
  | (_, false, 1) => W.p2
  | (_, false, 2) => 0

theorem wL_g {N : ℕ} {x y : LS N} (h : lg x = .inl y) : W.wL y = -W.wL x :=
  lg_ind (P := fun x y => W.wL y = -W.wL x) (fun i => by simp [wL]) (fun i => by simp [wL])
    (fun i h => by simp [wL]) (fun i h => by simp [wL]) (fun i h => by simp [wL])
    (fun i h => by simp [wL]) h

theorem wL_ll {N : ℕ} (h0 : 0 < N) (j) : W.wL (ll h0 j) = -(![-W.p1, W.p1, W.p2, -W.p2] j) := by
  fin_cases j <;> simp [ll, wL]

theorem wL_nx {N J : ℕ} (x : LS N) : W.wL x + W.wL (lnx J x) + W.wL (lnx J (lnx J x)) = 0 := by
  obtain ⟨i, b, j⟩ := x
  rcases h : turned J i <;> cases b <;> fin_cases j <;> simp [lnx, h, wL]

set_option maxHeartbeats 2000000 in
theorem Ok.tp {W : Sph H.k M} (O : W.Ok) (G : H.Good) (K : H.Counted) (Wk : H.WalkedT W.T W.τ)
    (hD : H.Covered []) {t s N : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t)
    (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) :
    Tp ((12 * s + H.r) * (6 * N + 3 * H.k) - 12) (H.hc + (N - 1)) (12 * s + H.r) := by
  have hr := G.r0
  have hJ : 2 * 0 < N := by omega
  haveI : NeZero (12 * s + H.r) := ⟨by omega⟩
  have hn : 12 * s + H.r = ln t (W.N (H := H)) := by subst hs; simp only [ln, Sph.N]; ring
  have N0 : 0 < (W.N (H := H)).1 := by have := O.T0; simp only [Sph.N]; omega
  have I := knum_inv G K h0 hJ
  let E := cyc G 0 hN h0
  have htw : ∀ x, E.tw x = false := by
    rintro (x | x)
    · change ctw G (.inl x) = false
      simp only [ctw]
      rcases lg x with y | j
      · rfl
      · exact O.tw _
    · exact O.tw x
  have cv : ∀ x : P, val (12 * s + H.r) s x = ((lv t (sb W.T W.τ x) : ℤ) : ZMod (12 * s + H.r)) := fun x => by
    rw [lv_sb, ← hs]; rfl
  have ec : ∀ x : HS H.k, E.c (.inr x) = ((lv t (W.C x) : ℤ) : ZMod (12 * s + H.r)) := fun x => cv _
  have en : ∀ x : HS H.k, E.nx (.inr x) = .inr (hnx x) := fun x => rfl
  have eg : ∀ x : HS H.k, (H.hg x).isLeft → E.g (.inr x) = .inr (H.nb x) := fun x h => cg_nb G h0 h
  -- named sides
  let pl : Nm H.k → ZMod (12 * s + H.r) × Side H N := fun x => (((lv t x.2 : ℤ) : ZMod (12 * s + H.r)), .inr x.1)
  have peq : ∀ x y : P, W.Eqp (H := H) x y → ((lv t x : ℤ) : ZMod (12 * s + H.r)) = ((lv t y : ℤ) : ZMod (12 * s + H.r)) :=
    fun x y h => eq0_sub hn h N0
  have step : ∀ x y : Nm H.k, W.Eqp (H := H) (x.2 + W.C x.1) y.2 →
      (pl x).1 + E.c (pl x).2 = (pl y).1 := fun x y h => by
    have := peq _ _ h
    rw [lv_add] at this; push_cast at this
    simp only [pl, ec]; exact this
  have dne : ∀ x y : Nm H.k, W.df x y → pl x ≠ pl y := by
    intro x y h e
    have e1 : x.1 = y.1 := Sum.inr.inj (congrArg Prod.snd e)
    have e2 := congrArg Prod.fst e
    refine sep_no hn h ht (h := 0) (h' := 0) (by simp [occ, ln]) (by simp [occ, ln]) (by simp [occ, e1]) ?_
    simpa [occ, pl] using e2
  let ι : Fin M → ZMod (12 * s + H.r) × Side H N := fun a => pl (W.nm a)
  let ρ' : Fin 18 → ZMod (12 * s + H.r) × Side H N := fun k => pl (W.ρ k)
  have hi : Injective ι := by
    intro a b e
    rcases lt_trichotomy a b with h | h | h
    · exact (dne _ _ (O.d1 _ _ h) e).elim
    · exact h
    · exact (dne _ _ (O.d1 _ _ h) e.symm).elim
  have rold : ∀ i, W.ρ (old i) = W.nm (W.oi i) := fun i => by simp [Sph.ρ, old]
  have rnew : ∀ k, W.ρ (new k) = W.dd k := fun k => by simp [Sph.ρ, new]
  have oinj : Injective W.oi := by
    intro a b e
    rcases lt_trichotomy a b with h | h | h
    · exact (O.oj _ _ h e).elim
    · exact h
    · exact (O.oj _ _ h e.symm).elim
  have ri : Injective ρ' := by
    intro a b e
    rcases cases18 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases cases18 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [ρ', rold, rnew] at e
    · rw [oinj (hi e)]
    · exact (dne _ _ (O.d3 _ _) e.symm).elim
    · exact (dne _ _ (O.d3 _ _) e).elim
    · rcases lt_trichotomy i j with h | h | h
      · exact (dne _ _ (O.d2 _ _ h) e).elim
      · rw [h]
      · exact (dne _ _ (O.d2 _ _ h) e.symm).elim
  let w' : Side H N → ℤ := Sum.elim W.wL W.w
  have hrv : ∀ a b, W.rv a b → ((ι a).1 + E.c (ι a).2, E.g (ι a).2) = ι b := by
    intro a b ⟨h1, h2, h3⟩
    refine Prod.ext (step _ _ h3) ?_
    simp only [ι, pl]; rw [eg _ h1, h2]
  have ag : ∀ z x y, W.Ag z x y → Cyc.Again ι W.rv W.fl ((lv t x : ℤ) : ZMod (12 * s + H.r)) ((lv t y : ℤ) : ZMod (12 * s + H.r)) := by
    rintro z x y ⟨h1, h2⟩
    exact ⟨z.1, z.2, h1, h2.imp (fun h => ⟨peq _ _ h.1, peq _ _ h.2⟩) fun h => ⟨peq _ _ h.1, peq _ _ h.2⟩⟩
  have key := E.cutflip (m := H.hc + (N - 1 - 2 * 0)) htw
    (fun F hF => F_constT G hN h0 hJ hF hs Wk) (fun x => ⟨H.knum N 0 x, knum_lt K hJ x⟩)
    (fun x => Fin.ext (I.r0 x (htw x)))
    (fun c => by
      obtain ⟨x, h⟩ := knum_sur K h0 hJ c c.2
      exact ⟨x, Fin.ext h⟩)
    (fun φ h1 x x' h => Inv.sep G K h0 hJ (φ := φ) ⟨fun x _ => h1 x,
      fun x h => absurd ((htw x).symm.trans h) (by decide), fun x h => absurd ((htw x).symm.trans h) (by decide)⟩ x x' (congrArg Fin.val h))
    W.q ρ' ri
    (fun k => Prod.ext (step _ _ (O.rn k).2) (by simp only [ρ', pl, en, (O.rn k).1]))
    (fun k => by
      obtain ⟨h1, h2, h3⟩ := O.rr k
      refine Prod.ext (step _ _ (by rw [rnew]; exact h3)) ?_
      simp only [ρ', pl, rnew]; rw [eg _ h1, h2])
    w'
    (by
      intro x
      refine side_cases G h0 (P := fun x => w' (cg G h0 x) = -w' x) (fun x y h => ?_) (fun j => ?_)
        (fun x y h => ?_) (fun j => ?_) x
      · rw [cg_ll G h0 h]; exact W.wL_g h
      · rw [cg_lr G h0]
        simp only [w', Sum.elim_inl, Sum.elim_inr]
        rw [O.v3, wL_ll, neg_neg]
      · have h' : (H.hg x).isLeft := by rw [h]; rfl
        have : cg G h0 (.inr x : Side H N) = .inr (H.nb x) := eg x h'
        rw [this]; exact O.v1 x h'
      · rw [cg_rl G h0]
        simp only [w', Sum.elim_inl, Sum.elim_inr]
        rw [O.v3, wL_ll])
    (by
      rintro (x | x)
      · exact W.wL_nx (J := 0) x
      · exact O.v2 x)
    (by simp only [ρ', rold]; exact O.v4)
    ι hi (fun a k => by simp only [ρ', rnew]; exact dne _ _ (O.d3 k a))
    W.oi (fun i => by simp only [ρ', rold]; rfl) W.nx0
    (fun a => by
      rcases O.h0 a with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, Prod.ext (step _ _ h3) (by simp only [ι, pl, en, h2])⟩)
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
      exact ag _ _ _ this)
    (by
      intro x y hxy
      have hne : y - x ≠ 0 := fun h => hxy (sub_eq_zero.1 h).symm
      rcases cover (H := H) hN h0 hD hr (y - x) hne with ⟨z, h⟩ | ⟨z, h⟩ | ⟨δ, hδ, -⟩
      · exact .inl ⟨z, h⟩
      · exact .inr ⟨z, by rw [show E.c z = _ from h]; ring⟩
      · simp at hδ)
  have hs' : Fintype.card (Side H N) = 6 * N + 3 * H.k := by simp [Side]; ring
  rwa [hs'] at key

end Sph

/-- What is checked about the head. -/
def SphA (H : Head) {M : ℕ} (W : Sph H.k M) : Prop :=
  (∃ (_r0 : 0 < H.r) (k0 : 0 < H.k),
    (∀ s, eqv H.r (H.cu s + H.cu (hnx s) + H.cu (hnx (hnx s))) 0) ∧ (∀ s, H.Fit k0 s) ∧
    (∀ j, H.hg (H.hl k0 j) = .inr j ∧
      eqv H.r (H.cu (H.hl k0 j)) (if H.tw (H.hl k0 j) then H.lcs j else -H.lcs j)) ∧
    ∀ j, W.w (H.hl k0 j) = ![-W.p1, W.p1, W.p2, -W.p2] j) ∧
  ((∀ a, H.kapN a < H.hc) ∧ (∀ b c, H.kapN (H.link b c) = H.kapN (nd b)) ∧
    (∀ a, H.rkN a = 0 ∨ H.Down a) ∧ (∀ a, H.rkN a = 0 → H.roots.getD (H.kapN a) 0 = a.1) ∧
    ∀ c : Fin H.hc, ∃ h : H.roots.getD c 0 < 3 * H.k + 4, H.kapN ⟨_, h⟩ = c) ∧
  ((∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k, H.ent.getD c 0 / 3 = c ∧
    eqv H.r (H.hol ⟨_, h⟩) 0 ∧ H.Up ⟨_, h⟩) ∧
    H.combT W.T W.τ H.cmb + (12 * W.T * H.cmn.2, 12 * W.T * H.cmn.1 + (12 * W.τ + H.r) * H.cmn.2,
      (12 * W.τ + H.r) * H.cmn.1) = (0, 0, 1)) ∧
  H.Covered [] ∧
  (0 < W.T ∧ (∀ s : HS H.k, H.tw s = false))

/-- What is checked about the names, the cut and the flips. -/
def SphB (H : Head) {M : ℕ} (W : Sph H.k M) : Prop :=
  ((∀ a b : Fin M, a < b → W.df (W.nm a) (W.nm b)) ∧ (∀ a b : Fin 12, a < b → W.df (W.dd a) (W.dd b)) ∧
    (∀ (a : Fin 12) (b : Fin M), W.df (W.dd a) (W.nm b)) ∧ ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j) ∧
  ((∀ k, hnx (W.ρ k).1 = (W.ρ (nT W.q k)).1 ∧ W.Eqp ((W.ρ k).2 + W.C (W.ρ k).1) (W.ρ (nT W.q k)).2) ∧
    (∀ k, (H.hg (W.dd k).1).isLeft ∧ H.nb (W.dd k).1 = (W.ρ (rT (new k))).1 ∧
      W.Eqp ((W.dd k).2 + W.C (W.dd k).1) (W.ρ (rT (new k))).2) ∧
    ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧
      hnx (W.nm a).1 = (W.nm (W.nx0 a)).1 ∧ W.Eqp ((W.nm a).2 + W.C (W.nm a).1) (W.nm (W.nx0 a)).2)) ∧
  (OkL W.nx0 W.rv W.fl ∧ (∀ k, W.Ag (W.w1 k) (W.dd k).2 (W.ρ (rT (new k))).2) ∧
    W.w2.length = W.fl.length ∧ ∀ z ∈ W.fl.zip W.w2, W.Ag z.2 (W.nm z.1.d).2 (W.nm z.1.r).2) ∧
  ((∀ s : HS H.k, (H.hg s).isLeft → W.w (H.nb s) = -W.w s) ∧
    (∀ s : HS H.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0) ∧
    W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0)

instance (H : Head) {M : ℕ} (W : Sph H.k M) : Decidable (SphA H W) := by unfold SphA; infer_instance
instance (H : Head) {M : ℕ} (W : Sph H.k M) : Decidable (SphB H W) := by unfold SphB; infer_instance

/-- Everything to be checked. -/
def SphOk (H : Head) {M : ℕ} (W : Sph H.k M) : Prop := SphA H W ∧ SphB H W
instance (H : Head) {M : ℕ} (W : Sph H.k M) : Decidable (SphOk H W) := inferInstanceAs (Decidable (_ ∧ _))

theorem SphOk.tp {H : Head} {M : ℕ} {W : Sph H.k M} (h : SphOk H W) {t s N : ℕ} (hs : s = W.T * t + W.τ)
    (ht : W.t0 ≤ t) (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) :
    Tp ((12 * s + H.r) * (6 * N + 3 * H.k) - 12) (H.hc + (N - 1)) (12 * s + H.r) := by
  obtain ⟨⟨⟨r0, k0, a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d, ⟨e1, e2⟩⟩,
    ⟨f1, f2, f3, f4⟩, ⟨g1, g2, g3⟩, ⟨i1, i2, i3, i4⟩, ⟨j1, j2, j3⟩⟩ := h
  exact Sph.Ok.tp ⟨e1, e2, f1, f2, f3, f4, g1, g2, g3, i1, i2, i3, i4, j1, j2, fun _ => a4, j3⟩
    ⟨r0, k0, a1, a2, a3⟩ ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2⟩ d hs ht hN h0

end HeawoodEmpire
