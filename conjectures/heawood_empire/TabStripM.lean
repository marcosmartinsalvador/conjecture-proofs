import conjectures.heawood_empire.CycOp
import conjectures.heawood_empire.TabStrip

/-!
# Tables for the sphere with the map turned over

The same as `TabStrip.lean`, but the strip and the flips are those of the map `Cyc.op`, where every
triangle is gone round the other way: a named side starts at its old end.
-/

open Function

namespace HeawoodEmpire
open Lin TubeTab StripTab Head Darts Patch

namespace Str
variable {H : Head} {M : ℕ} (W : Str H.k M)

/-- The next side of a triangle, and the step along a side. -/
def hmm (s : HS H.k) : HS H.k := hnx (hnx s)
def Cm (s : HS H.k) : P := -sb W.T W.τ (H.cu s)
def rvm (a b : Fin M) : Prop :=
  (H.hg (W.nm a).1).isLeft ∧ H.nb (W.nm a).1 = (W.nm b).1 ∧ W.Eqp ((W.nm a).2 + W.Cm (W.nm a).1) (W.nm b).2
instance (a b) : Decidable (W.rvm a b) := by unfold rvm; infer_instance
def Agm (z : Fin M × Fin M) (x y : P) : Prop :=
  W.rvm z.1 z.2 ∧ ((W.Eqp (W.nm (orL W.fl z.1)).2 x ∧ W.Eqp (W.nm (orL W.fl z.2)).2 y) ∨
    (W.Eqp (W.nm (orL W.fl z.1)).2 y ∧ W.Eqp (W.nm (orL W.fl z.2)).2 x))
instance (z x y) : Decidable (W.Agm z x y) := by unfold Agm; infer_instance
def nx1m (x : Nm H.k) : Nm H.k := (hmm x.1, x.2 + W.Cm x.1)
def rv1m (x : Nm H.k) : Nm H.k := (H.nb x.1, x.2 + W.Cm x.1)
instance (l) : Decidable (OkL W.nx0 W.rvm l) := Sph.okL _ _ l
/-- The node at the start of the other side. -/
def aftm (s : HS H.k) : Node H.k := match H.hg s with | .inl s' => nd (hnx s') | .inr j => hd _ j
/-- The node at the start of a side. -/
def st (s : HS H.k) : Node H.k := nd (hnx s)
/-- At the empire `0` at least three borders meet after the flips. -/
def Twom (a : Fin M) : Prop :=
  W.Ne (W.nm (orL W.fl (nxL W.nx0 W.fl a))).2 0 ∨
  (H.hg (W.nm a).1).isLeft ∧
  ((∃ b, W.rvm (nxL W.nx0 W.fl a) b ∧ W.df (W.rv1m (W.nm a)) (W.nm (nxL W.nx0 W.fl b))) ∨
    ((H.hg (W.nm (nxL W.nx0 W.fl a)).1).isLeft ∧ (∀ b, W.df (W.rv1m (W.nm (nxL W.nx0 W.fl a))) (W.nm b)) ∧
      W.df (W.nx1m (W.rv1m (W.nm (nxL W.nx0 W.fl a)))) (W.rv1m (W.nm a))) ∨
    (H.hg (W.nm (nxL W.nx0 W.fl a)).1).isRight)
instance (a) : Decidable (W.Twom a) := by unfold Twom; infer_instance

structure OkM : Prop where
  T0 : 0 < W.T
  tw : ∀ s : HS H.k, H.tw s = false
  c1 : (H.r : ℤ) = 6 * H.hc + 6 * H.Na - 5
  c2 : H.k + 2 = 2 * H.hc
  d1 : ∀ a b : Fin M, a < b → W.df (W.nm a) (W.nm b)
  d2 : ∀ a b : Fin 6, a < b → W.df (W.dd a) (W.dd b)
  d3 : ∀ (a : Fin 6) (b : Fin M), W.df (W.dd a) (W.nm b)
  oj : ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j
  rn : ∀ k, hmm (W.ρ k).1 = (W.ρ (n4 k)).1 ∧ W.Eqp ((W.ρ k).2 + W.Cm (W.ρ k).1) (W.ρ (n4 k)).2
  rr : ∀ i, (H.hg (W.dd i).1).isLeft ∧ H.nb (W.dd i).1 = (W.dd (r6 i)).1 ∧
    W.Eqp ((W.dd i).2 + W.Cm (W.dd i).1) (W.dd (r6 i)).2
  z3 : W.Eqp (W.nm (W.oi 3)).2 0
  z0 : W.Eqp (W.nm (W.oi 0)).2 0
  zz : ∀ i, i ≠ 0 → i ≠ 3 → W.Ne (W.nm (W.oi i)).2 0
  kk : H.kapN (st (W.nm (W.oi 0)).1) = H.kapN (st (W.nm (W.oi 3)).1)
  a0 : W.aN (st (W.nm (W.oi 0)).1) = true
  a3 : W.aN (st (W.nm (W.oi 3)).1) = false
  a1 : ∀ s : HS H.k, s ≠ (W.nm (W.oi 2)).1 → s ≠ (W.nm (W.oi 5)).1 → W.aN (aftm s) = W.aN (nd s)
  al : ∀ (h : 0 < H.k) j, W.aN (tl _ j) = W.aN (st (H.hl h j))
  a2 : W.aN (aftm (W.nm (W.oi 2)).1) = true
  a5 : W.aN (aftm (W.nm (W.oi 5)).1) = false
  h0 : ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧
    hmm (W.nm a).1 = (W.nm (W.nx0 a)).1 ∧ W.Eqp ((W.nm a).2 + W.Cm (W.nm a).1) (W.nm (W.nx0 a)).2)
  fl : OkL W.nx0 W.rvm W.fl
  lost : ∀ i, W.Agm (W.w1 i) (W.dd i).2 (W.dd (r6 i)).2
  gl : W.w2.length = W.fl.length
  gone : ∀ z ∈ W.fl.zip W.w2, W.Eqp (W.nm z.1.d).2 0 ∨ W.Eqp (W.nm z.1.r).2 0 ∨
    W.Agm z.2 (W.nm z.1.d).2 (W.nm z.1.r).2
  fne : ∀ f ∈ W.fl, W.Ne (W.nm (orL W.fl f.d)).2 (W.nm (orL W.fl f.r)).2
  two : ∀ a, W.Twom a
  v1 : ∀ s : HS H.k, (H.hg s).isLeft → W.w (H.nb s) = -W.w s
  v2 : ∀ s : HS H.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0
  v3 : ∀ (h : 0 < H.k) j, W.w (H.hl h j) = ![-W.p1, W.p1, W.p2, -W.p2] j
  v4 : W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0

set_option maxHeartbeats 4000000 in
theorem OkM.poss {W : Str H.k M} (O : W.OkM) (G : H.Good) (K : H.Counted) (Wk : H.WalkedT W.T W.τ)
    (hD : H.Covered []) {t s N : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t)
    (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hm2 : 2 ≤ H.hc + (N - 1)) :
    Possible true 2 (H.hc + (N - 1)) (6 * (H.hc + (N - 1))) := by
  have hr := G.r0
  have hJ : 2 * 0 < N := by omega
  haveI : NeZero (12 * s + H.r) := ⟨by omega⟩
  have hn : 12 * s + H.r = ln t (W.N (H := H)) := by subst hs; simp only [ln, Str.N]; ring
  have N0 : 0 < (W.N (H := H)).1 := by have := O.T0; simp only [Str.N]; omega
  have I := knum_inv G K h0 hJ
  let E0 := cyc G 0 hN h0
  let E := E0.op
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
  have ec : ∀ x : HS H.k, E.c (.inr x) = ((lv t (W.Cm x) : ℤ) : ZMod (12 * s + H.r)) := fun x => by
    rw [Cm, lv_neg, Int.cast_neg, ← cv]; rfl
  have en : ∀ x : HS H.k, E.nx (.inr x) = .inr (hmm x) := fun x => rfl
  have eg : ∀ x : HS H.k, (H.hg x).isLeft → E.g (.inr x) = .inr (H.nb x) := fun x h => cg_nb G h0 h
  have cnt1 : 12 * s + H.r = 6 * (H.hc + (N - 1)) + 1 := by have := O.c1; omega
  have cnt2 : Fintype.card (Side H N) = 6 * (H.hc + (N - 1)) := by
    have := O.c2
    simp only [Side, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have cov0 : ∀ x : ZMod (12 * s + H.r), x ≠ 0 → (∃ z, E0.c z = x) ∨ (∃ z, E0.c z = -x) := by
    intro x hx
    rcases cover (H := H) hN h0 hD hr x hx with ⟨z, h⟩ | ⟨z, h⟩ | ⟨δ, hδ, -⟩
    · exact .inl ⟨z, h⟩
    · exact .inr ⟨z, h⟩
    · simp at hδ
  have cov := E0.op_cov cov0
  have conn := E0.op_conn htw fun F hF => F_constT G hN h0 hJ (F := F) hF hs Wk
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
  have pnx : ∀ x : Nm H.k, E.Nx (pl x) = pl (W.nx1m x) := fun x => by
    refine Prod.ext ?_ rfl
    simp only [Cyc.Nx, pl, nx1m, ec, lv_add]; push_cast; rfl
  have prv : ∀ x : Nm H.k, (H.hg x.1).isLeft → E.Rv (pl x) = pl (W.rv1m x) := fun x h => by
    refine Prod.ext ?_ (eg _ h)
    simp only [Cyc.Rv, pl, rv1m, ec, lv_add]; push_cast; rfl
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
  have hrv : ∀ a b, W.rvm a b → E.Rv (ι a) = ι b := by
    intro a b ⟨h1, h2, h3⟩
    exact (prv _ h1).trans (ple _ _ h2 h3)
  have ag : ∀ z x y, W.Agm z x y → Cyc.Again ι W.rvm W.fl ((lv t x : ℤ) : ZMod (12 * s + H.r)) ((lv t y : ℤ) : ZMod (12 * s + H.r)) := by
    rintro z x y ⟨h1, h2⟩
    exact ⟨z.1, z.2, h1, h2.imp (fun h => ⟨peq _ _ h.1, peq _ _ h.2⟩) fun h => ⟨peq _ _ h.1, peq _ _ h.2⟩⟩
  have ro : ∀ i, ρ' (o6 i) = ι (W.oi i) := fun i => by simp only [ρ', rold]; rfl
  have aft' : ∀ x : HS H.k, W.aS (E0.nx (E.g (.inr x))) ↔ W.aN (aftm x) = true := by
    intro x
    rcases h : H.hg x with x' | j
    · have h' : (H.hg x).isLeft := by rw [h]; rfl
      have h1 : H.nb x = x' := by simp only [Head.nb, h]
      rw [eg x h', h1]; simp only [aftm, h]; rfl
    · obtain rfl : x = H.hl G.k0 j := by have := G.fit x; rwa [Fit, h] at this
      have h1 : E.g (.inr (H.hl G.k0 j)) = .inl (ll h0 j) := cg_rl G h0 j
      have h2 : E0.nx (.inl (ll h0 j)) = .inl (lnx 0 (ll h0 j)) := rfl
      rw [h1, h2]; simp only [aS, place_nx_ll H.k 0 h0 hJ, aftm, h, Sum.elim_inl]
  have hv0 : ∀ x, (⟨H.knum N 0 (E0.g x), knum_lt K hJ _⟩ : Fin (H.hc + (N - 1))) = ⟨H.knum N 0 (E0.nx x), knum_lt K hJ _⟩ :=
    fun x => Fin.ext (I.r0 x (htw x))
  refine E.strip (m := H.hc + (N - 1)) cnt2 cnt1 htw conn
    (fun x => ⟨H.knum N 0 (E0.nx x), knum_lt K hJ (E0.nx x)⟩)
    (Cyc.op_v (kap := fun x => (⟨H.knum N 0 x, knum_lt K hJ x⟩ : Fin (H.hc + (N - 1)))) hv0)
    (Cyc.op_sur (kap := fun x => (⟨H.knum N 0 x, knum_lt K hJ x⟩ : Fin (H.hc + (N - 1)))) fun c => by
      obtain ⟨x, h⟩ := knum_sur K h0 hJ c c.2
      exact ⟨x, Fin.ext h⟩)
    (Cyc.op_sep (kap := fun x => (⟨H.knum N 0 x, knum_lt K hJ x⟩ : Fin (H.hc + (N - 1)))) fun φ h1 x x' h =>
      Inv.sep G K h0 hJ (φ := φ) ⟨fun x _ => h1 x,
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
    (fun x => W.aS (E0.nx x)) (by rw [ro]; exact O.a0) (by rw [ro]; exact fun e => by have := O.a3; exact absurd (e.symm.trans this) (by decide))
    (by
      rw [ro, ro]
      intro x _ h h'
      revert h h'
      refine side_cases G h0 (P := fun x => x ≠ (ι (W.oi 2)).2 → x ≠ (ι (W.oi 5)).2 →
        (W.aS (E0.nx (E.g x)) ↔ W.aS (E0.nx (E.nx x)))) (fun x y h _ _ => ?_) (fun j _ _ => ?_)
        (fun x y h h1 h2 => ?_) (fun j h1 h2 => ?_) x <;> rw [show ∀ x, E0.nx (E.nx x) = x from E0.nx3]
      · have h1 : E.g (.inl x) = .inl y := cg_ll G h0 h
        have h2 : E0.nx (.inl y) = .inl (lnx 0 y) := rfl
        rw [h1, h2]; simp only [aS, ← place_nx H.k 0 hJ (lg_inl h)]
      · have h1 : E.g (.inl (ll h0 j)) = .inr (H.hl G.k0 j) := cg_lr G h0 j
        have h2 : E0.nx (.inr (H.hl G.k0 j)) = .inr (hnx (H.hl G.k0 j)) := rfl
        rw [h1, h2]; simp only [aS, place_ll H.k 0 h0, Sum.elim_inl, O.al G.k0 j]; rfl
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
      have h : ∀ x, w' x + w' (E0.nx x) + w' (E0.nx (E0.nx x)) = 0 := by
        rintro (x | x)
        · exact W.wL_nx (J := 0) x
        · exact O.v2 x
      intro x
      have := h x
      change w' x + w' (E0.nx (E0.nx x)) + w' (E0.nx (E0.nx (E0.nx (E0.nx x)))) = 0
      rw [E0.nx3]; linarith)
    (by rw [ro, ro, ro]; exact O.v4)
    ι hi (fun a k => by simp only [ρ', rnew]; exact dne _ _ (O.d3 k a))
    W.oi (fun i => (ro i).symm) W.nx0
    (fun a => by
      rcases O.h0 a with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, (pnx _).trans (ple _ _ h2 h3)⟩)
    W.rvm hrv W.fl O.fl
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
          have e2 : (E.Nx (E.Rv (ι (nxL W.nx0 W.fl a)))).2 = .inl (lnx 0 (lnx 0 (ll h0 j))) := by
            change E.nx (E.Rv (ι (nxL W.nx0 W.fl a))).2 = _
            rw [h3]; rfl
          rw [e2, prv _ h1] at e1
          exact absurd e1 (by simp [pl]))
    cov

end Str

/-- What is checked about the two sides of the cut. -/
def StrSM (H : Head) {M : ℕ} (W : Str H.k M) : Prop :=
  (H.kapN (Str.st (W.nm (W.oi 0)).1) = H.kapN (Str.st (W.nm (W.oi 3)).1) ∧
    W.aN (Str.st (W.nm (W.oi 0)).1) = true ∧ W.aN (Str.st (W.nm (W.oi 3)).1) = false ∧
    (∀ s : HS H.k, s ≠ (W.nm (W.oi 2)).1 → s ≠ (W.nm (W.oi 5)).1 → W.aN (Str.aftm s) = W.aN (nd s)) ∧
    W.aN (Str.aftm (W.nm (W.oi 2)).1) = true ∧ W.aN (Str.aftm (W.nm (W.oi 5)).1) = false ∧
    ∀ (h : 0 < H.k) j, W.aN (tl _ j) = W.aN (Str.st (H.hl h j)))
instance (H : Head) {M : ℕ} (W : Str H.k M) : Decidable (StrSM H W) := by unfold StrSM; infer_instance

/-- What is checked about the names, the cut and the flips. -/
def StrM (H : Head) {M : ℕ} (W : Str H.k M) : Prop :=
  ((∀ a b : Fin M, a < b → W.df (W.nm a) (W.nm b)) ∧ (∀ a b : Fin 6, a < b → W.df (W.dd a) (W.dd b)) ∧
    (∀ (a : Fin 6) (b : Fin M), W.df (W.dd a) (W.nm b)) ∧ ∀ i j : Fin 6, i < j → W.oi i ≠ W.oi j) ∧
  ((∀ k, hnx (hnx (W.ρ k).1) = (W.ρ (n4 k)).1 ∧ W.Eqp ((W.ρ k).2 + W.Cm (W.ρ k).1) (W.ρ (n4 k)).2) ∧
    (∀ i, (H.hg (W.dd i).1).isLeft ∧ H.nb (W.dd i).1 = (W.dd (r6 i)).1 ∧
      W.Eqp ((W.dd i).2 + W.Cm (W.dd i).1) (W.dd (r6 i)).2) ∧
    (W.Eqp (W.nm (W.oi 3)).2 0 ∧ W.Eqp (W.nm (W.oi 0)).2 0 ∧ ∀ i, i ≠ 0 → i ≠ 3 → W.Ne (W.nm (W.oi i)).2 0) ∧
    ∀ a, (∃ i, a = W.oi i ∧ W.nx0 a = W.oi (su i)) ∨ ((∀ i, a ≠ W.oi i) ∧
      hnx (hnx (W.nm a).1) = (W.nm (W.nx0 a)).1 ∧ W.Eqp ((W.nm a).2 + W.Cm (W.nm a).1) (W.nm (W.nx0 a)).2)) ∧
  StrSM H W ∧
  (OkL W.nx0 W.rvm W.fl ∧ (∀ i, W.Agm (W.w1 i) (W.dd i).2 (W.dd (r6 i)).2) ∧ W.w2.length = W.fl.length ∧
    (∀ z ∈ W.fl.zip W.w2, W.Eqp (W.nm z.1.d).2 0 ∨ W.Eqp (W.nm z.1.r).2 0 ∨
      W.Agm z.2 (W.nm z.1.d).2 (W.nm z.1.r).2) ∧
    (∀ f ∈ W.fl, W.Ne (W.nm (orL W.fl f.d)).2 (W.nm (orL W.fl f.r)).2) ∧ ∀ a, W.Twom a) ∧
  ((∀ s : HS H.k, (H.hg s).isLeft → W.w (H.nb s) = -W.w s) ∧
    (∀ s : HS H.k, W.w s + W.w (hnx s) + W.w (hnx (hnx s)) = 0) ∧
    W.w (W.nm (W.oi 0)).1 + W.w (W.nm (W.oi 1)).1 + W.w (W.nm (W.oi 2)).1 ≠ 0)

instance (H : Head) {M : ℕ} (W : Str H.k M) : Decidable (StrM H W) := by unfold StrM; infer_instance

/-- **A table that passes gives a map on the sphere for every size `t` from `t0` on.** -/
theorem Str.possM {H : Head} {M : ℕ} {W : Str H.k M} (hA : StrA H W) (hB : StrM H W) {t s N : ℕ}
    (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t) (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N)
    (hm2 : 2 ≤ H.hc + (N - 1)) : Possible true 2 (H.hc + (N - 1)) (6 * (H.hc + (N - 1))) := by
  obtain ⟨⟨r0, k0, a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d, ⟨e1, e2, e3, e4⟩⟩ := hA
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨g1, g2, ⟨g3, g4, g5⟩, g6⟩, ⟨l1, l2, l3, l4, l5, l6, a5⟩,
    ⟨i1, i2, i3, i4, i5, i6⟩, ⟨j1, j2, j3⟩⟩ := hB
  exact Str.OkM.poss ⟨e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, g5, l1, l2, l3, l4, a5, l5, l6,
    g6, i1, i2, i3, i4, i5, i6, j1, j2, fun _ => a4, j3⟩
    ⟨r0, k0, a1, a2, a3⟩ ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2⟩ d hs ht hN h0 hm2

end HeawoodEmpire
