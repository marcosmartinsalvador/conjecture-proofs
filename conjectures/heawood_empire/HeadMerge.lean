import conjectures.heawood_empire.HeadTwo
import conjectures.heawood_empire.CycMerge2

/-!
# Handles on a head, for every size, and one country less for every empire
-/

open Function

namespace HeawoodEmpire
open Lin TubeTab Head

/-- A row of glueings: `w` is flipped, glued crosswise to `e`, and `e` is flipped. -/
structure Mg (k : ℕ) where
  sW : HS k
  oW : P
  sE : HS k
  oE : P
  a : ℕ
  q : ℕ × ℕ
  j : ℕ
  p : ℕ × ℕ
  sw : Bool
  cv : Cv

structure TwoM (k : ℕ) extends Two k where
  M : Mg k

namespace TwoM
open Two
variable {H : Head} (WM : TwoM H.k)

def gvsM : List Gv :=
  WM.gvs ++ [⟨WM.M.oE - WM.C (hnx (hnx WM.M.sE)), WM.M.oW, WM.M.a, WM.M.q⟩]

/-- The join of `w` is made elsewhere. -/
def SrcM : Prop :=
  match WM.gvsM[WM.M.j]? with
  | none => False
  | some g => g.a = WM.M.a ∧ g.q = WM.M.q ∧
    (WM.M.p = (0, 0) ∨ (WM.M.a * WM.M.q.1 = (WM.N (H := H)).1 ∧ WM.M.a * WM.M.q.2 = (WM.N (H := H)).2)) ∧
    if WM.M.sw then Eq0 (WM.N (H := H)) (WM.M.oW - (g.y + smul WM.M.a (nat WM.M.p))) ∧
        Eq0 (WM.N (H := H)) (WM.M.oW + WM.C WM.M.sW - (g.x + smul WM.M.a (nat WM.M.p)))
    else Eq0 (WM.N (H := H)) (WM.M.oW - (g.x + smul WM.M.a (nat WM.M.p))) ∧
        Eq0 (WM.N (H := H)) (WM.M.oW + WM.C WM.M.sW - (g.y + smul WM.M.a (nat WM.M.p)))
instance : Decidable WM.SrcM := by unfold SrcM; split <;> infer_instance

/-- The triangles of a glueing. -/
def wo (l : Fin 3) : Occ :=
  ![⟨WM.M.sW.1 / 3, WM.M.oW - sb WM.T WM.τ (H.hpos WM.M.sW), WM.M.a, WM.M.q⟩,
    ⟨(H.nb WM.M.sW).1 / 3, WM.M.oW + WM.C WM.M.sW - sb WM.T WM.τ (H.hpos (H.nb WM.M.sW)), WM.M.a, WM.M.q⟩,
    ⟨WM.M.sE.1 / 3, WM.M.oE - sb WM.T WM.τ (H.hpos WM.M.sE), WM.M.a, WM.M.q⟩] l
/-- The countries of a glueing. -/
def vo (l : Fin 4) : Occ :=
  ![⟨H.kapN (nd WM.M.sE), WM.M.oE, WM.M.a, WM.M.q⟩,
    ⟨H.kapN (nd (hnx (hnx WM.M.sW))), WM.M.oW - WM.C (hnx (hnx WM.M.sW)), WM.M.a, WM.M.q⟩,
    ⟨H.kapN (nd (H.nb WM.M.sE)), WM.M.oE + WM.C WM.M.sE, WM.M.a, WM.M.q⟩,
    ⟨H.kapN (nd (hnx (hnx (H.nb WM.M.sW)))), WM.M.oW + WM.C WM.M.sW - WM.C (hnx (hnx (H.nb WM.M.sW))), WM.M.a, WM.M.q⟩] l

/-- Every empire has a country that goes. -/
def Cov : Prop :=
  WM.M.cv.Ok (WM.N (H := H)) ∧ WM.M.cv.a = WM.M.a ∧ ∀ c ∈ WM.M.cv.cs, ∀ R ∈ c.runs, R.q = WM.M.q ∧
    (Eq0 (WM.N (H := H)) (R.st - WM.M.oE) ∨ Eq0 (WM.N (H := H)) (R.st - (WM.M.oE + WM.C WM.M.sE)))
instance : Decidable WM.Cov := by unfold Cov; infer_instance

/-- Everything asked of a table. -/
structure Ok : Prop where
  T0 : 0 < WM.T
  tw : ∀ s : HS H.k, H.tw s = false
  lft : ∀ f ∈ WM.fs, (H.hg f.s).isLeft
  src : ∀ f ∈ WM.fs, WM.Src WM.gvsM f
  back : ∀ d ∈ WM.D, WM.Back WM.gvsM d.1 d.2
  ff : WM.fs.Pairwise fun x y => ∀ b b', Sep (WM.N (H := H)) WM.t0 WM.B (WM.fo b x) (WM.fo b' y)
  f1 : ∀ x ∈ WM.fs, (∀ b, Self (WM.N (H := H)) WM.t0 WM.B (WM.fo b x)) ∧
    Sep (WM.N (H := H)) WM.t0 WM.B (WM.fo false x) (WM.fo true x)
  tt : WM.ts.Pairwise fun x y => ∀ b b', Sep (WM.N (H := H)) WM.t0 WM.B (WM.uo b x) (WM.uo b' y)
  t1 : ∀ x ∈ WM.ts, (∀ b, Self (WM.N (H := H)) WM.t0 WM.B (WM.uo b x)) ∧
    Sep (WM.N (H := H)) WM.t0 WM.B (WM.uo false x) (WM.uo true x)
  ft : ∀ x ∈ WM.fs, ∀ y ∈ WM.ts, ∀ b b', Sep (WM.N (H := H)) WM.t0 WM.B (WM.fo b x) (WM.uo b' y)
  lW : (H.hg WM.M.sW).isLeft
  lE : (H.hg WM.M.sE).isLeft
  srw : WM.SrcM
  w1 : ∀ l, Self (WM.N (H := H)) WM.t0 WM.B (WM.wo l)
  ww : ∀ l l', l ≠ l' → Sep (WM.N (H := H)) WM.t0 WM.B (WM.wo l) (WM.wo l')
  wf : ∀ x ∈ WM.fs, ∀ l b, Sep (WM.N (H := H)) WM.t0 WM.B (WM.wo l) (WM.fo b x)
  wt : ∀ x ∈ WM.ts, ∀ l b, Sep (WM.N (H := H)) WM.t0 WM.B (WM.wo l) (WM.uo b x)
  v1 : ∀ l, Self (WM.N (H := H)) WM.t0 WM.B (WM.vo l)
  vv : ∀ l l', l ≠ l' → Sep (WM.N (H := H)) WM.t0 WM.B (WM.vo l) (WM.vo l')
  t0A : Eq0 (WM.N (H := H)) (WM.M.oE - (WM.M.oW - WM.C (hnx (hnx WM.M.sW))))
  t0B : Eq0 (WM.N (H := H)) (WM.M.oE + WM.C WM.M.sE - (WM.M.oW + WM.C WM.M.sW - WM.C (hnx (hnx (H.nb WM.M.sW)))))
  cov : WM.Cov

set_option maxHeartbeats 4000000 in
theorem Ok.tq {WM : TwoM H.k} (O : WM.Ok) (G : H.Good) (K : H.Counted) (Wk : H.WalkedT WM.T WM.τ)
    (hD : H.Covered (WM.D.map Prod.fst)) {t s N J m : ℕ} (hs : s = WM.T * t + WM.τ) (ht : WM.t0 ≤ t)
    (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hJ : 2 * J < N) (hm : H.hc + (N - 1 - 2 * J) = m + 1) :
    Tq ((12 * s + H.r) * (6 * N + 3 * H.k) + 12 * WM.cnt t) m (12 * s + H.r)
      ((12 * s + H.r) * (m + 1) - 2 * ln t WM.M.q) := by
  have hr := G.r0
  set W := WM.toTwo
  haveI : NeZero (12 * s + H.r) := ⟨by omega⟩
  have hn : 12 * s + H.r = ln t (W.N (H := H)) := by subst hs; simp only [ln, Two.N]; ring
  have N0 : 0 < (W.N (H := H)).1 := by have h : 0 < WM.T := O.T0; change 0 < 12 * WM.T; omega
  have N2 : 0 < (W.N (H := H)).2 := by simp only [Two.N]; omega
  have I := knum_inv G K h0 hJ
  let E := cyc G J hN h0
  have htw : ∀ x, E.tw x = false := by
    rintro (x | x)
    · change ctw G (.inl x) = false
      simp only [ctw]
      rcases lg x with y | j
      · rfl
      · exact O.tw _
    · exact O.tw x
  -- values
  have cv : ∀ x : P, val (12 * s + H.r) s x = ((lv t (sb W.T W.τ x) : ℤ) : ZMod (12 * s + H.r)) := fun x => by
    rw [lv_sb, ← hs]; rfl
  have ec : ∀ x : HS H.k, E.c (.inr x) = ((lv t (W.C x) : ℤ) : ZMod (12 * s + H.r)) := fun x => cv _
  have en : ∀ x : HS H.k, E.nx (.inr x) = .inr (hnx x) := fun x => rfl
  have ep : ∀ x : HS H.k, E.pos (.inr x) = ((lv t (sb W.T W.τ (H.hpos x)) : ℤ) : ZMod (12 * s + H.r)) :=
    fun x => cv _
  have eg : ∀ x : HS H.k, (H.hg x).isLeft → E.g (.inr x) = .inr (H.nb x) := fun x h => cg_nb G h0 h
  -- the rows
  let pl : P → ℕ → ℕ → ZMod (12 * s + H.r) := fun o a h => ((lv t o + a * h : ℤ) : ZMod (12 * s + H.r))
  let I1 := Σ i : Fin W.fs.length, Fin (ln t W.fs[i.1].q)
  let I2 := Σ i : Fin W.ts.length, Fin (ln t W.ts[i.1].q)
  let f : I1 → ZMod (12 * s + H.r) × Side H N := fun p => (pl W.fs[p.1.1].o W.fs[p.1.1].a p.2, .inr W.fs[p.1.1].s)
  let a : I2 → ZMod (12 * s + H.r) × Side H N := fun p => (pl W.ts[p.1.1].oA W.ts[p.1.1].a p.2, .inr W.ts[p.1.1].sA)
  let b : I2 → ZMod (12 * s + H.r) × Side H N := fun p => (pl W.ts[p.1.1].oB W.ts[p.1.1].a p.2, .inr W.ts[p.1.1].sB)
  let sh : I2 → Fin 3 := fun p => W.ts[p.1.1].sh
  let I3 := Fin (ln t WM.M.q)
  let w : I3 → ZMod (12 * s + H.r) × Side H N := fun i => (pl WM.M.oW WM.M.a i.1, .inr WM.M.sW)
  let e : I3 → ZMod (12 * s + H.r) × Side H N := fun i => (pl WM.M.oE WM.M.a i.1, .inr WM.M.sE)
  have lf : ∀ p : I1, (H.hg W.fs[p.1.1].s).isLeft := fun p => O.lft _ (List.getElem_mem _)
  have trif : ∀ (p : I1) (c : Bool), E.tri crn (if c then ((f p).1 + E.c (f p).2, E.g (f p).2) else f p) =
      (((lv t (W.fo c W.fs[p.1.1]).o + (W.fo c W.fs[p.1.1]).a * (p.2.1 : ℕ) : ℤ) : ZMod (12 * s + H.r)),
        .inr (W.fo c W.fs[p.1.1]).c) := by
    intro p c
    cases c
    · simp only [Bool.false_eq_true, if_false, Cyc.tri, f, ep, pl, fo, crn, Sum.map_inr, lv_sub]
      congr 1; push_cast; ring
    · simp only [if_true, Cyc.tri, f, eg _ (lf p), ep, ec, pl, fo, crn, Sum.map_inr, lv_sub, lv_add]
      congr 1; push_cast; ring
  have trit : ∀ (p : I2) (c : Bool), E.tri crn (if c then b p else a p) =
      (((lv t (W.uo c W.ts[p.1.1]).o + (W.uo c W.ts[p.1.1]).a * (p.2.1 : ℕ) : ℤ) : ZMod (12 * s + H.r)),
        .inr (W.uo c W.ts[p.1.1]).c) := by
    intro p c
    cases c
    · simp only [Bool.false_eq_true, if_false, Cyc.tri, a, ep, pl, uo, crn, Sum.map_inr, lv_sub]
      congr 1; push_cast; ring
    · simp only [if_true, Cyc.tri, b, ep, pl, uo, crn, Sum.map_inr, lv_sub]
      congr 1; push_cast; ring
  have inr2 : Injective fun p : ZMod (12 * s + H.r) × ℕ => (p.1, (Sum.inr p.2 : (Fin N × Bool) ⊕ ℕ)) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    simp [h]
  have hf := inr2.comp (rows_inj hn W.fs (fun f => f.q) (W.fo (H := H)) (fun b x => by cases b <;> rfl) O.ff O.f1 ht)
  have ht' := inr2.comp (rows_inj hn W.ts (fun f => f.q) (W.uo (H := H)) (fun b x => by cases b <;> rfl) O.tt O.t1 ht)
  have hd : ∀ (i : I1) (j : I2) (c c' : Bool),
      E.tri crn (if c then ((f i).1 + E.c (f i).2, E.g (f i).2) else f i) ≠ E.tri crn (if c' then b j else a j) := by
    intro i j c c' h
    rw [trif, trit] at h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    refine sep_no hn (O.ft _ (List.getElem_mem i.1.2) _ (List.getElem_mem j.1.2) c c') ht ?_ ?_ h.2 h.1
    · cases c <;> exact i.2.2
    · cases c' <;> exact j.2.2
  -- the joins that are made
  have tA : ∀ p : I1, E.tipA (f p) = pl (W.fA W.fs[p.1.1]) W.fs[p.1.1].a p.2 := fun p => by
    simp only [Cyc.tipA, f, en, ec, pl, fA, lv_sub]; push_cast; ring
  have tB : ∀ p : I1, E.tipB (f p) = pl (W.fB W.fs[p.1.1]) W.fs[p.1.1].a p.2 := fun p => by
    simp only [Cyc.tipB, f, eg _ (lf p), en, ec, pl, fB, lv_sub, lv_add]; push_cast; ring
  have tP : ∀ (p : I2) k, E.pt (a p) (b p) k = pl (W.pt W.ts[p.1.1] k) W.ts[p.1.1].a p.2 := fun p k => by
    fin_cases k <;> simp [Cyc.pt, Cyc.tipA, a, b, en, ec, pl, pt, lv_sub, lv_add] <;> ring
  have madeW : ∀ g ∈ W.gvs, ∀ h < ln t g.q, E.Made f a b sh (pl g.x g.a h) (pl g.y g.a h) := by
    intro g hg h hh
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨φ, h1, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      exact .inl ⟨⟨⟨i, hi⟩, ⟨h, hh⟩⟩, .inl ⟨tA _, tB _⟩⟩
    · obtain ⟨u, h1, h2⟩ := List.mem_flatMap.1 hg
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 h2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      exact .inr ⟨⟨⟨i, hi⟩, ⟨h, hh⟩⟩, k, .inl ⟨tP _ _, tP _ _⟩⟩
  have tE : ∀ i : I3, E.tipA (e i) = pl (WM.M.oE - W.C (hnx (hnx WM.M.sE))) WM.M.a i.1 := fun p => by
    simp only [Cyc.tipA, e, en, ec, pl, lv_sub]; push_cast; ring
  have tW : ∀ i : I3, E.tipA (w i) = pl (WM.M.oW - W.C (hnx (hnx WM.M.sW))) WM.M.a i.1 := fun p => by
    simp only [Cyc.tipA, w, en, ec, pl, lv_sub]; push_cast; ring
  have tW' : ∀ i : I3, E.tipB (w i) = pl (WM.M.oW + W.C WM.M.sW - W.C (hnx (hnx (H.nb WM.M.sW)))) WM.M.a i.1 := fun p => by
    simp only [Cyc.tipB, w, eg _ O.lW, en, ec, pl, lv_sub, lv_add]; push_cast; ring
  have eE : ∀ i : I3, (e i).1 + E.c (e i).2 = pl (WM.M.oE + W.C WM.M.sE) WM.M.a i.1 := fun p => by
    simp only [e, ec, pl, lv_add]; push_cast; ring
  have eW : ∀ i : I3, (w i).1 + E.c (w i).2 = pl (WM.M.oW + W.C WM.M.sW) WM.M.a i.1 := fun p => by
    simp only [w, ec, pl, lv_add]; push_cast; ring
  have made : ∀ g ∈ WM.gvsM, ∀ h < ln t g.q, E.MadeM f a b sh w e (pl g.x g.a h) (pl g.y g.a h) := by
    intro g hg h hh
    rcases List.mem_append.1 hg with hg | hg
    · exact .inl (madeW g hg h hh)
    · obtain rfl := List.mem_singleton.1 hg
      exact .inr ⟨⟨h, hh⟩, .inl ⟨tE _, rfl⟩⟩
  have src : ∀ i, E.MadeM f a b sh w e (f i).1 ((f i).1 + E.c (f i).2) := by
    intro i
    have h1 := O.src _ (List.getElem_mem i.1.2)
    unfold Src at h1
    rcases h2 : (WM.gvsM)[W.fs[i.1.1].j]? with _ | g <;> rw [h2] at h1
    · exact h1.elim
    obtain ⟨h3, h4, h5, h6⟩ := h1
    have hg : g ∈ WM.gvsM := List.mem_of_getElem? h2
    have hh : i.2.1 + W.fs[i.1.1].p < ln t g.q := by
      have h7 := i.2.2
      have h8 : W.fs[i.1.1].q.1 * t ≤ g.q.1 * t := Nat.mul_le_mul_right _ h4
      unfold ln at h7 ⊢; omega
    have h9 := made g hg _ hh
    have e2 : (f i).1 + E.c (f i).2 = pl (W.fs[i.1.1].o + W.C W.fs[i.1.1].s) W.fs[i.1.1].a i.2 := by
      simp only [f, ec, pl, lv_add]; push_cast; ring
    rw [e2]
    change E.MadeM f a b sh w e (pl W.fs[i.1.1].o W.fs[i.1.1].a i.2) _
    have shift : ∀ x y : P, Eq0 (W.N (H := H)) (x - (y + ((0, ((W.fs[i.1.1].a * W.fs[i.1.1].p : ℕ) : ℤ)) : P))) →
        pl x W.fs[i.1.1].a i.2 = pl y g.a (i.2 + W.fs[i.1.1].p) := by
      intro x y h
      have := eq0_sub hn h N0
      rw [lv_add, lv_const] at this
      simp only [pl, h3]
      push_cast at this ⊢
      rw [this]; ring
    split_ifs at h6 with h7
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact Cyc.MadeM.symm E h9
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact h9
  have srw : ∀ i, E.MadeM f a b sh w e (w i).1 ((w i).1 + E.c (w i).2) := by
    intro i
    have h1 := O.srw
    unfold SrcM at h1
    rcases h2 : (WM.gvsM)[WM.M.j]? with _ | g <;> rw [h2] at h1
    · exact h1.elim
    obtain ⟨h3, h4, h5, h6⟩ := h1
    have hg : g ∈ WM.gvsM := List.mem_of_getElem? h2
    obtain ⟨h', hh, hz⟩ : ∃ h' < ln t WM.M.q, ((WM.M.a * h' : ℤ) : ZMod (12 * s + H.r)) =
        ((WM.M.a * (ln t WM.M.p + i.1) : ℤ) : ZMod (12 * s + H.r)) := by
      rcases h5 with h5 | ⟨h5, h7⟩
      · exact ⟨i.1, i.2, by simp [h5, ln]⟩
      · refine ⟨(ln t WM.M.p + i.1) % ln t WM.M.q, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2), ?_⟩
        have e1 : WM.M.a * ln t WM.M.q = 12 * s + H.r := by rw [hn]; unfold ln; rw [← h5, ← h7]; ring
        have e2 := Nat.div_add_mod (ln t WM.M.p + i.1) (ln t WM.M.q)
        have e3 : ((WM.M.a * (ln t WM.M.p + i.1) : ℕ) : ZMod (12 * s + H.r)) =
            ((WM.M.a * ((ln t WM.M.p + i.1) % ln t WM.M.q) : ℕ) : ZMod (12 * s + H.r)) := by
          conv_lhs => rw [← e2, mul_add, ← mul_assoc, e1]
          rw [Nat.cast_add, Nat.cast_mul (12 * s + H.r), ZMod.natCast_self, zero_mul, zero_add]
        exact_mod_cast e3.symm
    have h9 := made g hg h' (by rw [h4]; exact hh)
    rw [eW]
    change E.MadeM f a b sh w e (pl WM.M.oW WM.M.a i.1) _
    have shift : ∀ x y : P, Eq0 (W.N (H := H)) (x - (y + smul WM.M.a (nat WM.M.p))) →
        pl x WM.M.a i.1 = pl y g.a h' := by
      intro x y h
      have := eq0_sub hn h N0
      rw [lv_add, lv_smul, lv_nat] at this
      simp only [pl, h3]
      push_cast at this hz ⊢
      rw [this, hz]; ring
    split_ifs at h6 with h7
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact Cyc.MadeM.symm E h9
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact h9
  have back : ∀ d ∈ W.D, ∀ x, E.MadeM f a b sh w e x (x + val (12 * s + H.r) s d.1) := by
    intro d hd' x
    obtain ⟨h1, h2⟩ := O.back d hd'
    obtain ⟨c, hc, R, hR, h, hh, rfl⟩ := cv_cover hn h1 N0 N2 x
    obtain ⟨g, hg, h3, h4, h5⟩ := h2 c hc R hR
    have h6 := made g hg h (by rw [h4]; exact hh)
    rw [cv]
    rcases h5 with ⟨h5, h7⟩ | ⟨h5, h7⟩
    · have e1 := eq0_sub hn h5 N0
      have e2 := eq0_sub hn h7 N0
      rw [lv_add] at e2
      convert h6 using 1
      · simp only [pl, h3]; push_cast; rw [e1]
      · simp only [pl, h3]; push_cast at e2 ⊢; rw [e2]; ring
    · have e1 := eq0_sub hn h5 N0
      have e2 := eq0_sub hn h7 N0
      rw [lv_add] at e2
      convert Cyc.MadeM.symm E h6 using 1
      · simp only [pl, h3]; push_cast; rw [e1]
      · simp only [pl, h3]; push_cast at e2 ⊢; rw [e2]; ring
  have triw : ∀ (i : I3) (l : Fin 3), E.tri crn (![w i, E.rv (w i), e i] l) =
      (((lv t (WM.wo l).o + (WM.wo l).a * (i.1 : ℕ) : ℤ) : ZMod (12 * s + H.r)), .inr (WM.wo l).c) := by
    intro i l
    fin_cases l
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Cyc.tri, w, ep, pl, wo, crn, Sum.map_inr, lv_sub]
      congr 1; push_cast; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Cyc.tri, Cyc.rv, w, eg _ O.lW, ep, ec, pl, wo, crn, Sum.map_inr, lv_sub, lv_add]
      congr 1; push_cast; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Cyc.tri, e, ep, pl, wo, crn, Sum.map_inr, lv_sub]
      congr 1; push_cast; ring
  have qw : ∀ l, (WM.wo (H := H) l).q = WM.M.q := fun l => by fin_cases l <;> rfl
  have qv : ∀ l, (WM.vo (H := H) l).q = WM.M.q := fun l => by fin_cases l <;> rfl
  have hw : Injective fun p : I3 × Fin 3 => E.tri crn (![w p.1, E.rv (w p.1), e p.1] p.2) := by
    rintro ⟨i, l⟩ ⟨j, l'⟩ h
    simp only [triw, Prod.mk.injEq, Sum.inr.injEq] at h
    by_cases hl : l = l'
    · subst hl
      rw [Fin.ext (self_inj hn (O.w1 l) ht (by rw [qw]; exact i.2) (by rw [qw]; exact j.2) h.1)]
    · exact (sep_no hn (O.ww l l' hl) ht (by rw [qw]; exact i.2) (by rw [qw]; exact j.2) h.2 h.1).elim
  have hwf : ∀ (i : I3) (j : I1) l (c : Bool), E.tri crn (![w i, E.rv (w i), e i] l) ≠
      E.tri crn (if c then ((f j).1 + E.c (f j).2, E.g (f j).2) else f j) := by
    intro i j l c h
    rw [triw, trif] at h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    refine sep_no hn (O.wf _ (List.getElem_mem j.1.2) l c) ht ?_ ?_ h.2 h.1
    · rw [qw]; exact i.2
    · cases c <;> exact j.2.2
  have hwt : ∀ (i : I3) (j : I2) l (c : Bool), E.tri crn (![w i, E.rv (w i), e i] l) ≠
      E.tri crn (if c then b j else a j) := by
    intro i j l c h
    rw [triw, trit] at h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    refine sep_no hn (O.wt _ (List.getElem_mem j.1.2) l c) ht ?_ ?_ h.2 h.1
    · rw [qw]; exact i.2
    · cases c <;> exact j.2.2
  let kap : Side H N → Fin (m + 1) := fun x => ⟨H.knum N J x, hm ▸ knum_lt K hJ x⟩
  have hiw : Injective fun p : I3 × Fin 4 => (![((e p.1).1, kap (e p.1).2), (E.tipA (w p.1), kap (E.nx (E.nx (w p.1).2))),
      ((e p.1).1 + E.c (e p.1).2, kap (E.g (e p.1).2)),
      (E.tipB (w p.1), kap (E.nx (E.nx (E.g (w p.1).2))))] p.2 : ZMod (12 * s + H.r) × Fin (m + 1)) := by
    have hv : ∀ (i : I3) (l : Fin 4), (![((e i).1, kap (e i).2), (E.tipA (w i), kap (E.nx (E.nx (w i).2))),
      ((e i).1 + E.c (e i).2, kap (E.g (e i).2)),
      (E.tipB (w i), kap (E.nx (E.nx (E.g (w i).2))))] l : ZMod (12 * s + H.r) × Fin (m + 1)).1 =
        ((lv t (WM.vo (H := H) l).o + (WM.vo (H := H) l).a * (i.1 : ℕ) : ℤ) : ZMod (12 * s + H.r)) ∧
        (![((e i).1, kap (e i).2), (E.tipA (w i), kap (E.nx (E.nx (w i).2))),
      ((e i).1 + E.c (e i).2, kap (E.g (e i).2)),
      (E.tipB (w i), kap (E.nx (E.nx (E.g (w i).2))))] l : ZMod (12 * s + H.r) × Fin (m + 1)).2.1 = (WM.vo (H := H) l).c := by
      intro i l
      fin_cases l
      · exact ⟨rfl, rfl⟩
      · exact ⟨tW i, rfl⟩
      · refine ⟨eE i, ?_⟩
        change H.knum N J (E.g (.inr WM.M.sE)) = _
        rw [eg _ O.lE]; rfl
      · refine ⟨tW' i, ?_⟩
        change H.knum N J (E.nx (E.nx (E.g (.inr WM.M.sW)))) = _
        rw [eg _ O.lW]; rfl
    rintro ⟨i, l⟩ ⟨j, l'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (Prod.snd x).1) h
    simp only at h1 h2
    rw [(hv i l).1, (hv j l').1] at h1
    rw [(hv i l).2, (hv j l').2] at h2
    by_cases hl : l = l'
    · subst hl
      rw [Fin.ext (self_inj hn (O.v1 l) ht (by rw [qv]; exact i.2) (by rw [qv]; exact j.2) h1)]
    · exact (sep_no hn (O.vv l l' hl) ht (by rw [qv]; exact i.2) (by rw [qv]; exact j.2) h2 h1).elim
  have key := E.twoMm (m := m) crn (fun x => crn_nx x) htw
    (fun F hF => F_constT G hN h0 hJ hF hs Wk) kap
    (fun x => Fin.ext (I.r0 x (htw x)))
    (fun c => by
      obtain ⟨x, h⟩ := knum_sur K h0 hJ c (by rw [hm]; exact c.2)
      exact ⟨x, Fin.ext h⟩)
    (fun φ h1 x x' h => Inv.sep G K h0 hJ (φ := φ) ⟨fun x _ => h1 x,
      fun x h => absurd ((htw x).symm.trans h) (by decide), fun x h => absurd ((htw x).symm.trans h) (by decide)⟩ x x' (congrArg Fin.val h))
    f a b sh w e
    (by
      convert hf using 1
      funext p; exact trif p.1 p.2)
    (by
      convert ht' using 1
      funext p; exact trit p.1 p.2)
    (fun i j => ⟨hd i j false false, hd i j false true, hd i j true false, hd i j true true⟩)
    hw (fun i j l => ⟨hwf i j l false, hwf i j l true⟩) (fun i j l => ⟨hwt i j l false, hwt i j l true⟩) hiw
    (fun i => by
      rw [eE, tW, tW']
      have e1 := eq0_sub hn O.t0A N0
      have e2 := eq0_sub hn O.t0B N0
      refine ⟨?_, ?_⟩
      · simp only [e, pl]; push_cast at e1 ⊢; rw [e1]
      · simp only [pl]; push_cast at e2 ⊢; rw [e2])
    (fun x => by
      obtain ⟨h1, h2, h3⟩ := O.cov
      obtain ⟨c, hc, R, hR, h, hh, rfl⟩ := cv_cover hn h1 N0 N2 x
      obtain ⟨h4, h5⟩ := h3 c hc R hR
      rw [h4] at hh
      refine ⟨⟨h, hh⟩, ?_⟩
      rw [eE]
      rcases h5 with h5 | h5
      · left
        have e1 := eq0_sub hn h5 N0
        simp only [e, pl]; push_cast at e1 ⊢; rw [e1, h2]
      · right
        have e1 := eq0_sub hn h5 N0
        simp only [pl]; push_cast at e1 ⊢; rw [e1, h2])
    src srw
    (by
      intro x y hxy
      have hne : y - x ≠ 0 := fun h => hxy (sub_eq_zero.1 h).symm
      rcases cover (H := H) hN h0 hD hr (y - x) hne with ⟨z, h⟩ | ⟨z, h⟩ | ⟨δ, hδ, h⟩
      · exact .inl ⟨z, h⟩
      · exact .inr (.inl ⟨z, by rw [show E.c z = _ from h]; ring⟩)
      · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hδ
        refine .inr (.inr ?_)
        rcases h with h | h
        · have := back d hd' x
          rwa [show val (12 * s + H.r) s d.1 = y - x from h, add_sub_cancel] at this
        · have := back d hd' y
          rw [show val (12 * s + H.r) s d.1 = x - y from h.trans (neg_sub _ _), add_sub_cancel] at this
          exact Cyc.MadeM.symm E this)
  have hs' : Fintype.card (Side H N) = 6 * N + 3 * H.k := by simp [Side]; ring
  have hc' : Fintype.card I2 = W.cnt t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_fun_getElem W.ts fun u => ln t u.q
  have hq' : Fintype.card I3 = ln t WM.M.q := Fintype.card_fin _
  rwa [hs', hc', hq'] at key

end TwoM
end HeawoodEmpire
