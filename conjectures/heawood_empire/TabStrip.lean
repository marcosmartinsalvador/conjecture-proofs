import conjectures.heawood_empire.CycDeg
import conjectures.heawood_empire.TabSph

/-!
# Tables for the sphere: a head, one strip that is cut, and flips one after another

All places are in the head.  The size is `s = T t + τ`, and `n = 12 s + r = 6 m + 1`.
-/

open Function

namespace HeawoodEmpire
open Lin TubeTab StripTab Head Darts Patch

structure Str (k M : ℕ) where
  T : ℕ
  τ : ℕ
  t0 : ℕ
  B : ℕ
  /-- the names, and the six sides that are taken out -/
  nm : Fin M → Nm k
  dd : Fin 6 → Nm k
  oi : Fin 6 → Fin M
  nx0 : Fin M → Fin M
  fl : List (F6 (Fin M))
  /-- where the lost joins come back -/
  w1 : Fin 6 → Fin M × Fin M
  w2 : List (Fin M × Fin M)
  /-- the weights: on the head and on the two rails -/
  wt : List ℤ
  p1 : ℤ
  p2 : ℤ
  /-- the nodes on one side of the cut -/
  al : List Bool

namespace Str
variable {H : Head} {M : ℕ} (W : Str H.k M)

def N : ℕ × ℕ := (12 * W.T, 12 * W.τ + H.r)
def C (s : HS H.k) : P := sb W.T W.τ (H.cu s)
/-- The place of a side in the strip. -/
def ρ (k : Fin 12) : Nm H.k :=
  ![W.nm (W.oi 3), W.dd 0, W.nm (W.oi 2), W.dd 1, W.dd 2, W.nm (W.oi 1), W.dd 3, W.nm (W.oi 4), W.dd 4,
    W.dd 5, W.nm (W.oi 5), W.nm (W.oi 0)] k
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
/-- Never the same place. -/
def Ne (x y : P) : Prop := Sep (W.N (H := H)) W.t0 W.B ⟨0, x, 1, (0, 1)⟩ ⟨0, y, 1, (0, 1)⟩
instance (x y) : Decidable (W.Ne x y) := by unfold Ne; infer_instance
def nx1 (x : Nm H.k) : Nm H.k := (hnx x.1, x.2 + W.C x.1)
def rv1 (x : Nm H.k) : Nm H.k := (H.nb x.1, x.2 + W.C x.1)
instance (l) : Decidable (OkL W.nx0 W.rv l) := Sph.okL _ _ l
def aN (a : Node H.k) : Bool := W.al.getD a.1 false
/-- The node at the start of the other side. -/
def aft (s : HS H.k) : Node H.k := match H.hg s with | .inl s' => nd s' | .inr j => tl _ j
/-- At the empire `0` at least three borders meet after the flips. -/
def Two (a : Fin M) : Prop :=
  W.Ne (W.nm (orL W.fl (nxL W.nx0 W.fl a))).2 0 ∨
  (H.hg (W.nm a).1).isLeft ∧
  ((∃ b, W.rv (nxL W.nx0 W.fl a) b ∧ W.df (W.rv1 (W.nm a)) (W.nm (nxL W.nx0 W.fl b))) ∨
    ((H.hg (W.nm (nxL W.nx0 W.fl a)).1).isLeft ∧ (∀ b, W.df (W.rv1 (W.nm (nxL W.nx0 W.fl a))) (W.nm b)) ∧
      W.df (W.nx1 (W.rv1 (W.nm (nxL W.nx0 W.fl a)))) (W.rv1 (W.nm a))) ∨
    (H.hg (W.nm (nxL W.nx0 W.fl a)).1).isRight)
instance (a) : Decidable (W.Two a) := by unfold Two; infer_instance

structure Ok : Prop where
  T0 : 0 < W.T
  tw : ∀ s : HS H.k, H.tw s = false
  c1 : (H.r : ℤ) = 6 * H.hc + 6 * H.Na - 5
  c2 : H.k + 2 = 2 * H.hc
  d1 : ∀ a b : Fin M, a < b → W.df (W.nm a) (W.nm b)
  d2 : ∀ a b : Fin 6, a < b → W.df (W.dd a) (W.dd b)
  d3 : ∀ (a : Fin 6) (b : Fin M), W.df (W.dd a) (W.nm b)
  oj : ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j
  rn : ∀ k, hnx (W.ρ k).1 = (W.ρ (n4 k)).1 ∧ W.Eqp ((W.ρ k).2 + W.C (W.ρ k).1) (W.ρ (n4 k)).2
  rr : ∀ i, (H.hg (W.dd i).1).isLeft ∧ H.nb (W.dd i).1 = (W.dd (r6 i)).1 ∧
    W.Eqp ((W.dd i).2 + W.C (W.dd i).1) (W.dd (r6 i)).2
  z3 : W.Eqp (W.nm (W.oi 3)).2 0
  z0 : W.Eqp (W.nm (W.oi 0)).2 0
  zz : ∀ i, i ≠ 0 → i ≠ 3 → W.Ne (W.nm (W.oi i)).2 0
  kk : H.kapN (nd (W.nm (W.oi 0)).1) = H.kapN (nd (W.nm (W.oi 3)).1)
  a0 : W.aN (nd (W.nm (W.oi 0)).1) = true
  a3 : W.aN (nd (W.nm (W.oi 3)).1) = false
  a1 : ∀ s : HS H.k, s ≠ (W.nm (W.oi 2)).1 → s ≠ (W.nm (W.oi 5)).1 → W.aN (aft s) = W.aN (nd (hnx s))
  al : ∀ (h : 0 < H.k) j, W.aN (hd _ j) = W.aN (nd (H.hl h j))
  a2 : W.aN (aft (W.nm (W.oi 2)).1) = true
  a5 : W.aN (aft (W.nm (W.oi 5)).1) = false
  h0 : ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧
    hnx (W.nm a).1 = (W.nm (W.nx0 a)).1 ∧ W.Eqp ((W.nm a).2 + W.C (W.nm a).1) (W.nm (W.nx0 a)).2)
  fl : OkL W.nx0 W.rv W.fl
  lost : ∀ i, W.Ag (W.w1 i) (W.dd i).2 (W.dd (r6 i)).2
  gl : W.w2.length = W.fl.length
  gone : ∀ z ∈ W.fl.zip W.w2, W.Eqp (W.nm z.1.d).2 0 ∨ W.Eqp (W.nm z.1.r).2 0 ∨
    W.Ag z.2 (W.nm z.1.d).2 (W.nm z.1.r).2
  fne : ∀ f ∈ W.fl, W.Ne (W.nm (orL W.fl f.d)).2 (W.nm (orL W.fl f.r)).2
  two : ∀ a, W.Two a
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

/-- On which side of the cut a side starts. -/
def aS {N : ℕ} : Side H N → Prop
  | .inl x => Sum.elim (fun a => W.aN a) (fun _ => false) (place H.k 0 x) = true
  | .inr s => W.aN (nd s) = true

set_option maxHeartbeats 4000000 in
theorem Ok.poss {W : Str H.k M} (O : W.Ok) (G : H.Good) (K : H.Counted) (Wk : H.WalkedT W.T W.τ)
    (hD : H.Covered []) {t s N : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t)
    (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hm2 : 2 ≤ H.hc + (N - 1)) :
    Possible true 2 (H.hc + (N - 1)) (6 * (H.hc + (N - 1))) := by
  have hr := G.r0
  have hJ : 2 * 0 < N := by omega
  haveI : NeZero (12 * s + H.r) := ⟨by omega⟩
  have hn : 12 * s + H.r = ln t (W.N (H := H)) := by subst hs; simp only [ln, Str.N]; ring
  have N0 : 0 < (W.N (H := H)).1 := by have := O.T0; simp only [Str.N]; omega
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
  have cnt1 : 12 * s + H.r = 6 * (H.hc + (N - 1)) + 1 := by have := O.c1; omega
  have cnt2 : Fintype.card (Side H N) = 6 * (H.hc + (N - 1)) := by
    have := O.c2
    simp only [Side, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have cov : ∀ x : ZMod (12 * s + H.r), x ≠ 0 → (∃ z, E.c z = x) ∨ (∃ z, E.c z = -x) := by
    intro x hx
    rcases cover (H := H) hN h0 hD hr x hx with ⟨z, h⟩ | ⟨z, h⟩ | ⟨δ, hδ, -⟩
    · exact .inl ⟨z, h⟩
    · exact .inr ⟨z, h⟩
    · simp at hδ
  have conn := fun F hF => F_constT G hN h0 hJ (F := F) hF hs Wk
  have st := E.steps cnt2 cnt1 htw cov
  -- named sides
  let pl : Nm H.k → ZMod (12 * s + H.r) × Side H N := fun x => (((lv t x.2 : ℤ) : ZMod (12 * s + H.r)), .inr x.1)
  have peq : ∀ x y : P, W.Eqp (H := H) x y → ((lv t x : ℤ) : ZMod (12 * s + H.r)) = ((lv t y : ℤ) : ZMod (12 * s + H.r)) :=
    fun x y h => eq0_sub hn h N0
  have pne : ∀ x y : P, W.Ne (H := H) x y → ((lv t x : ℤ) : ZMod (12 * s + H.r)) ≠ ((lv t y : ℤ) : ZMod (12 * s + H.r)) := by
    intro x y h e
    refine sep_no hn h ht (h := 0) (h' := 0) (by simp [ln]) (by simp [ln]) rfl ?_
    simpa using e
  have l0 : ((lv t (0 : P) : ℤ) : ZMod (12 * s + H.r)) = 0 := by simp [lv]
  have pnx : ∀ x : Nm H.k, E.Nx (pl x) = pl (W.nx1 x) := fun x => by
    refine Prod.ext ?_ rfl
    simp only [Cyc.Nx, pl, nx1, ec, lv_add]; push_cast; rfl
  have prv : ∀ x : Nm H.k, (H.hg x.1).isLeft → E.Rv (pl x) = pl (W.rv1 x) := fun x h => by
    refine Prod.ext ?_ (eg _ h)
    simp only [Cyc.Rv, pl, rv1, ec, lv_add]; push_cast; rfl
  have ple : ∀ x y : Nm H.k, x.1 = y.1 → W.Eqp (H := H) x.2 y.2 → pl x = pl y := fun x y h h' =>
    Prod.ext (peq _ _ h') (congrArg Sum.inr h)
  have dne : ∀ x y : Nm H.k, W.df x y → pl x ≠ pl y := by
    intro x y h e
    have e1 : x.1 = y.1 := Sum.inr.inj (congrArg Prod.snd e)
    have e2 := congrArg Prod.fst e
    refine sep_no hn h ht (h := 0) (h' := 0) (by simp [occ, ln]) (by simp [occ, ln]) (by simp [occ, e1]) ?_
    simpa [occ, pl] using e2
  let ι : Fin M → ZMod (12 * s + H.r) × Side H N := fun a => pl (W.nm a)
  let ρ' : Fin 12 → ZMod (12 * s + H.r) × Side H N := fun k => pl (W.ρ k)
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
  let w' : Side H N → ℤ := Sum.elim W.wL W.w
  have hrv : ∀ a b, W.rv a b → E.Rv (ι a) = ι b := by
    intro a b ⟨h1, h2, h3⟩
    exact (prv _ h1).trans (ple _ _ h2 h3)
  have ag : ∀ z x y, W.Ag z x y → Cyc.Again ι W.rv W.fl ((lv t x : ℤ) : ZMod (12 * s + H.r)) ((lv t y : ℤ) : ZMod (12 * s + H.r)) := by
    rintro z x y ⟨h1, h2⟩
    exact ⟨z.1, z.2, h1, h2.imp (fun h => ⟨peq _ _ h.1, peq _ _ h.2⟩) fun h => ⟨peq _ _ h.1, peq _ _ h.2⟩⟩
  have ro : ∀ i, ρ' (o6 i) = ι (W.oi i) := fun i => by simp only [ρ', rold]; rfl
  have aft' : ∀ x : HS H.k, W.aS (E.g (.inr x)) ↔ W.aN (aft x) = true := by
    intro x
    rcases h : H.hg x with x' | j
    · have h' : (H.hg x).isLeft := by rw [h]; rfl
      have h1 : H.nb x = x' := by simp only [Head.nb, h]
      rw [eg x h', h1]; simp only [aS, aft, h]
    · obtain rfl : x = H.hl G.k0 j := by have := G.fit x; rwa [Fit, h] at this
      have h1 : E.g (.inr (H.hl G.k0 j)) = .inl (ll h0 j) := cg_rl G h0 j
      rw [h1]; simp only [aS, place_ll, aft, h, Sum.elim_inl]
  refine E.strip (m := H.hc + (N - 1)) cnt2 cnt1 htw conn
    (fun x => ⟨H.knum N 0 x, knum_lt K hJ x⟩)
    (fun x => Fin.ext (I.r0 x (htw x)))
    (fun c => by
      obtain ⟨x, h⟩ := knum_sur K h0 hJ c c.2
      exact ⟨x, Fin.ext h⟩)
    (fun φ h1 x x' h => Inv.sep G K h0 hJ (φ := φ) ⟨fun x _ => h1 x,
      fun x h => absurd ((htw x).symm.trans h) (by decide), fun x h => absurd ((htw x).symm.trans h) (by decide)⟩ x x' (congrArg Fin.val h))
    st.1 (E.deg3 hm2 cnt2 cnt1 htw conn cov)
    ρ' ri
    (fun k => (pnx _).trans (ple _ _ (O.rn k).1 (O.rn k).2))
    (fun i => by
      obtain ⟨h1, h2, h3⟩ := O.rr i
      simp only [ρ', rnew]
      exact (prv _ h1).trans (ple _ _ h2 h3))
    (by rw [ro]; exact (peq _ _ O.z3).trans l0) (by rw [ro]; exact (peq _ _ O.z0).trans l0)
    (fun i h h' => by rw [ro]; exact fun e => pne _ _ (O.zz i h h') (e.trans l0.symm))
    (by rw [ro, ro]; exact Fin.ext O.kk)
    W.aS (by rw [ro]; exact O.a0) (by rw [ro]; exact fun e => by have := O.a3; exact absurd (e.symm.trans this) (by decide))
    (by
      rw [ro, ro]
      intro x _ h h'
      revert h h'
      refine side_cases G h0 (P := fun x => x ≠ (ι (W.oi 2)).2 → x ≠ (ι (W.oi 5)).2 →
        (W.aS (E.g x) ↔ W.aS (E.nx x))) (fun x y h _ _ => ?_) (fun j _ _ => ?_) (fun x y h h1 h2 => ?_)
        (fun j h1 h2 => ?_) x
      · have h1 : E.g (.inl x) = .inl y := cg_ll G h0 h
        have h2 : E.nx (.inl x) = .inl (lnx 0 x) := rfl
        rw [h1, h2]; simp only [aS, place_nx H.k 0 hJ h]
      · have h1 : E.g (.inl (ll h0 j)) = .inr (H.hl G.k0 j) := cg_lr G h0 j
        have h2 : E.nx (.inl (ll h0 j)) = .inl (lnx 0 (ll h0 j)) := rfl
        rw [h1, h2]; simp only [aS, place_nx_ll H.k 0 h0 hJ, Sum.elim_inl, O.al G.k0 j]
      · rw [aft', O.a1 x (fun e => h1 (congrArg Sum.inr e)) (fun e => h2 (congrArg Sum.inr e))]; rfl
      · rw [aft', O.a1 _ (fun e => h1 (congrArg Sum.inr e)) (fun e => h2 (congrArg Sum.inr e))]; rfl)
    (by rw [ro]; exact (aft' _).2 O.a2)
    (by rw [ro]; exact fun e => absurd (((aft' _).1 e).symm.trans O.a5) (by decide))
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
    (by rw [ro, ro, ro]; exact O.v4)
    ι hi (fun a k => by simp only [ρ', rnew]; exact dne _ _ (O.d3 k a))
    W.oi (fun i => (ro i).symm) W.nx0
    (fun a => by
      rcases O.h0 a with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, (pnx _).trans (ple _ _ h2 h3)⟩)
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
      exact this.imp (fun h => (peq _ _ h).trans l0) fun h => h.imp (fun h => (peq _ _ h).trans l0) (ag _ _ _))
    (fun f hf => pne _ _ (O.fne f hf))
    (fun a ha => by
      rcases O.two a with h | ⟨h1, ⟨b, hb, h2⟩ | ⟨h2, h3, h4⟩ | h2⟩
      · exact absurd (ha.trans l0.symm) (pne _ _ h)
      · exact .inl ⟨b, hb, by rw [prv _ h1]; exact dne _ _ h2⟩
      · refine .inr ⟨fun b => ?_, ?_⟩
        · rw [prv _ h2]; exact dne _ _ (h3 b)
        · rw [prv _ h2, prv _ h1, pnx]; exact dne _ _ h4
      · obtain ⟨j, hj⟩ := Sum.isRight_iff.1 h2
        have h3 : (E.Rv (ι (nxL W.nx0 W.fl a))).2 = .inl (ll h0 j) := by
          have h4 : (W.nm (nxL W.nx0 W.fl a)).1 = H.hl G.k0 j := by
            have := G.fit (W.nm (nxL W.nx0 W.fl a)).1; rwa [Fit, hj] at this
          change cg G h0 (.inr (W.nm (nxL W.nx0 W.fl a)).1) = _
          rw [h4]; exact cg_rl G h0 j
        refine .inr ⟨fun b e => ?_, fun e => ?_⟩
        · have := h3.symm.trans (congrArg Prod.snd e); exact absurd this (by simp [ι, pl])
        · have e1 := congrArg Prod.snd e
          have e2 : (E.Nx (E.Rv (ι (nxL W.nx0 W.fl a)))).2 = .inl (lnx 0 (ll h0 j)) := by
            change E.nx (E.Rv (ι (nxL W.nx0 W.fl a))).2 = _
            rw [h3]; rfl
          rw [e2, prv _ h1] at e1
          exact absurd e1 (by simp [pl]))
    cov

end Str

/-- What is checked about the head. -/
def StrA (H : Head) {M : ℕ} (W : Str H.k M) : Prop :=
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
  (0 < W.T ∧ (∀ s : HS H.k, H.tw s = false) ∧ (H.r : ℤ) = 6 * H.hc + 6 * H.Na - 5 ∧ H.k + 2 = 2 * H.hc)

/-- What is checked about the two sides of the cut. -/
def StrS (H : Head) {M : ℕ} (W : Str H.k M) : Prop :=
  (H.kapN (nd (W.nm (W.oi 0)).1) = H.kapN (nd (W.nm (W.oi 3)).1) ∧
    W.aN (nd (W.nm (W.oi 0)).1) = true ∧ W.aN (nd (W.nm (W.oi 3)).1) = false ∧
    (∀ s : HS H.k, s ≠ (W.nm (W.oi 2)).1 → s ≠ (W.nm (W.oi 5)).1 → W.aN (Str.aft s) = W.aN (nd (hnx s))) ∧
    W.aN (Str.aft (W.nm (W.oi 2)).1) = true ∧ W.aN (Str.aft (W.nm (W.oi 5)).1) = false ∧
    ∀ (h : 0 < H.k) j, W.aN (hd _ j) = W.aN (nd (H.hl h j)))
instance (H : Head) {M : ℕ} (W : Str H.k M) : Decidable (StrS H W) := by unfold StrS; infer_instance

/-- What is checked about the names, the cut and the flips. -/
def StrB (H : Head) {M : ℕ} (W : Str H.k M) : Prop :=
  ((∀ a b : Fin M, a < b → W.df (W.nm a) (W.nm b)) ∧ (∀ a b : Fin 6, a < b → W.df (W.dd a) (W.dd b)) ∧
    (∀ (a : Fin 6) (b : Fin M), W.df (W.dd a) (W.nm b)) ∧ ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j) ∧
  ((∀ k, hnx (W.ρ k).1 = (W.ρ (n4 k)).1 ∧ W.Eqp ((W.ρ k).2 + W.C (W.ρ k).1) (W.ρ (n4 k)).2) ∧
    (∀ i, (H.hg (W.dd i).1).isLeft ∧ H.nb (W.dd i).1 = (W.dd (r6 i)).1 ∧
      W.Eqp ((W.dd i).2 + W.C (W.dd i).1) (W.dd (r6 i)).2) ∧
    (W.Eqp (W.nm (W.oi 3)).2 0 ∧ W.Eqp (W.nm (W.oi 0)).2 0 ∧ ∀ i, i ≠ 0 → i ≠ 3 → W.Ne (W.nm (W.oi i)).2 0) ∧
    ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧
      hnx (W.nm a).1 = (W.nm (W.nx0 a)).1 ∧ W.Eqp ((W.nm a).2 + W.C (W.nm a).1) (W.nm (W.nx0 a)).2)) ∧
  StrS H W ∧
  (OkL W.nx0 W.rv W.fl ∧ (∀ i, W.Ag (W.w1 i) (W.dd i).2 (W.dd (r6 i)).2) ∧ W.w2.length = W.fl.length ∧
    (∀ z ∈ W.fl.zip W.w2, W.Eqp (W.nm z.1.d).2 0 ∨ W.Eqp (W.nm z.1.r).2 0 ∨
      W.Ag z.2 (W.nm z.1.d).2 (W.nm z.1.r).2) ∧
    (∀ f ∈ W.fl, W.Ne (W.nm (orL W.fl f.d)).2 (W.nm (orL W.fl f.r)).2) ∧ ∀ a, W.Two a) ∧
  ((∀ s : HS H.k, (H.hg s).isLeft → W.w (H.nb s) = -W.w s) ∧
    (∀ s : HS H.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0) ∧
    W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0)

instance (H : Head) {M : ℕ} (W : Str H.k M) : Decidable (StrA H W) := by unfold StrA; infer_instance
instance (H : Head) {M : ℕ} (W : Str H.k M) : Decidable (StrB H W) := by unfold StrB; infer_instance

/-- **A table that passes gives a map on the sphere for every size `t` from `t0` on.** -/
theorem Str.poss {H : Head} {M : ℕ} {W : Str H.k M} (hA : StrA H W) (hB : StrB H W) {t s N : ℕ}
    (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t) (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N)
    (hm2 : 2 ≤ H.hc + (N - 1)) : Possible true 2 (H.hc + (N - 1)) (6 * (H.hc + (N - 1))) := by
  obtain ⟨⟨r0, k0, a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d, ⟨e1, e2, e3, e4⟩⟩ := hA
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨g1, g2, ⟨g3, g4, g5⟩, g6⟩, ⟨l1, l2, l3, l4, l5, l6, a5⟩,
    ⟨i1, i2, i3, i4, i5, i6⟩, ⟨j1, j2, j3⟩⟩ := hB
  exact Str.Ok.poss ⟨e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, g5, l1, l2, l3, l4, a5, l5, l6,
    g6, i1, i2, i3, i4, i5, i6, j1, j2, fun _ => a4, j3⟩
    ⟨r0, k0, a1, a2, a3⟩ ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2⟩ d hs ht hN h0 hm2

end HeawoodEmpire
