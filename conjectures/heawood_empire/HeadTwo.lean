import conjectures.heawood_empire.CycTwo
import conjectures.heawood_empire.Fams
import conjectures.heawood_empire.Lin
import conjectures.heawood_empire.WalkT

/-!
# Handles on a head, for every size

The size is `s = T t + τ`, so `n = 12 s + r = 12 T t + (12 τ + r)`.  A table lists rows of flips and rows of
tubes, all in the head.  `Two.Ok` is everything asked of it, and `decide` can check it.
-/

open Function

namespace HeawoodEmpire
open Lin TubeTab Head

/-! ### The certificates, for `n` equal to the size -/
section
variable {N : ℕ × ℕ} {n t t0 B : ℕ} (hn : n = ln t N)
include hn

theorem eq0_zmod {x : P} (h : Eq0 N x) (h0 : 0 < N.1) : ((lv t x : ℤ) : ZMod n) = 0 := by
  subst hn; exact h.zmod h0 t
theorem eq0_sub {x y : P} (h : Eq0 N (x - y)) (h0 : 0 < N.1) :
    ((lv t x : ℤ) : ZMod n) = ((lv t y : ℤ) : ZMod n) := by
  subst hn; exact h.sub h0 t
theorem sep_no {f g : Occ} (hs : Sep N t0 B f g) (ht : t0 ≤ t) {h h' : ℕ} (h1 : h < ln t f.q) (h2 : h' < ln t g.q)
    (hc : f.c = g.c) : ((lv t f.o + f.a * h : ℤ) : ZMod n) ≠ ((lv t g.o + g.a * h' : ℤ) : ZMod n) := by
  subst hn; exact hs.no ht h1 h2 hc
theorem self_inj {f : Occ} (hs : Self N t0 B f) (ht : t0 ≤ t) {h h' : ℕ} (h1 : h < ln t f.q) (h2 : h' < ln t f.q)
    (e : ((lv t f.o + f.a * h : ℤ) : ZMod n) = ((lv t f.o + f.a * h' : ℤ) : ZMod n)) : h = h' := by
  subst hn; exact hs.inj ht h1 h2 e
theorem cv_cover {C : Cv} (hC : C.Ok N) (h0 : 0 < N.1) (h2 : 0 < N.2) (y : ZMod n) :
    ∃ c ∈ C.cs, ∃ R ∈ c.runs, ∃ h < ln t R.q, y = ((lv t R.st + C.a * h : ℤ) : ZMod n) := by
  subst hn; exact hC.cover h0 h2 t y

/-- Rows of pairs of triangles, all different. -/
theorem rows_inj {α : Type} (l : List α) (q : α → ℕ × ℕ) (o : Bool → α → Occ) (hq : ∀ b x, (o b x).q = q x)
    (h1 : l.Pairwise fun x y => ∀ b b', Sep N t0 B (o b x) (o b' y))
    (h2 : ∀ x ∈ l, (∀ b, Self N t0 B (o b x)) ∧ Sep N t0 B (o false x) (o true x)) (ht : t0 ≤ t) :
    Injective fun p : (Σ i : Fin l.length, Fin (ln t (q l[i.1]))) × Bool =>
      (((lv t (o p.2 l[p.1.1.1]).o + (o p.2 l[p.1.1.1]).a * (p.1.2.1 : ℕ) : ℤ) : ZMod n), (o p.2 l[p.1.1.1]).c) := by
  rintro ⟨⟨i, h⟩, b⟩ ⟨⟨j, h'⟩, b'⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have hh : ∀ (i : Fin l.length) (h : Fin (ln t (q l[i.1]))) b, h.1 < ln t (o b l[i.1]).q := fun i h b => by
    rw [hq]; exact h.2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (sep_no hn (List.pairwise_iff_getElem.1 h1 i j i.2 j.2 hij b b') ht (hh i h b) (hh j h' b') e2 e1).elim
  · obtain ⟨s1, s2⟩ := h2 _ (List.getElem_mem i.2)
    rcases b with _ | _ <;> rcases b' with _ | _
    · rw [Fin.ext (self_inj hn (s1 false) ht (hh i h false) (hh i h' false) e1)]
    · exact (sep_no hn s2 ht (hh i h false) (hh i h' true) e2 e1).elim
    · exact (sep_no hn s2 ht (hh i h' false) (hh i h true) e2.symm e1.symm).elim
    · rw [Fin.ext (self_inj hn (s1 true) ht (hh i h true) (hh i h' true) e1)]
  · exact (sep_no hn (List.pairwise_iff_getElem.1 h1 j i j.2 i.2 hij b' b) ht (hh j h' b') (hh i h b) e2.symm e1.symm).elim
end

/-- The step `z s + c` as a step in `t`, where `s = T t + τ`. -/
def sb (T τ : ℕ) (x : P) : P := (x.1 * T, x.1 * τ + x.2)

theorem lv_sb (T τ t : ℕ) (x : P) : lv t (sb T τ x) = x.1 * (T * t + τ : ℕ) + x.2 := by
  simp only [lv, sb]; push_cast; ring

/-- A row of flips: the side, its place, and which made or tube join it frees the way for. -/
structure Fl (k : ℕ) where
  s : HS k
  o : P
  a : ℕ
  q : ℕ × ℕ
  j : ℕ
  p : ℕ
  sw : Bool

/-- A row of tubes. -/
structure Tu (k : ℕ) where
  sA : HS k
  oA : P
  sB : HS k
  oB : P
  sh : Fin 3
  a : ℕ
  q : ℕ × ℕ

/-- A row of joins that are made. -/
structure Gv where
  x : P
  y : P
  a : ℕ
  q : ℕ × ℕ

structure Two (k : ℕ) where
  T : ℕ
  τ : ℕ
  t0 : ℕ
  B : ℕ
  fs : List (Fl k)
  ts : List (Tu k)
  D : List (P × Cv)

namespace Two
variable {H : Head} (W : Two H.k)

def N : ℕ × ℕ := (12 * W.T, 12 * W.τ + H.r)
def C (s : HS H.k) : P := sb W.T W.τ (H.cu s)
def fA (f : Fl H.k) : P := f.o - W.C (hnx (hnx f.s))
def fB (f : Fl H.k) : P := f.o + W.C f.s - W.C (hnx (hnx (H.nb f.s)))
def pt (u : Tu H.k) : Fin 6 → P :=
  ![u.oA, u.oA + W.C u.sA, u.oA - W.C (hnx (hnx u.sA)), u.oB, u.oB + W.C u.sB, u.oB - W.C (hnx (hnx u.sB))]
def gvs : List Gv :=
  (W.fs.map fun f => ⟨W.fA f, W.fB f, f.a, f.q⟩) ++
    W.ts.flatMap fun u => (List.finRange 6).map fun k => ⟨W.pt u (cA u.sh k), W.pt u (cB u.sh k), u.a, u.q⟩

/-- The join that a flip takes away is made elsewhere. -/
def Src (G : List Gv) (f : Fl H.k) : Prop :=
  match G[f.j]? with
  | none => False
  | some g => g.a = f.a ∧ f.q.1 ≤ g.q.1 ∧ f.q.2 + f.p ≤ g.q.2 ∧
    if f.sw then Eq0 (W.N (H := H)) (f.o - (g.y + ((0, ((f.a * f.p : ℕ) : ℤ)) : P))) ∧
        Eq0 (W.N (H := H)) (f.o + W.C f.s - (g.x + ((0, ((f.a * f.p : ℕ) : ℤ)) : P)))
    else Eq0 (W.N (H := H)) (f.o - (g.x + ((0, ((f.a * f.p : ℕ) : ℤ)) : P))) ∧
        Eq0 (W.N (H := H)) (f.o + W.C f.s - (g.y + ((0, ((f.a * f.p : ℕ) : ℤ)) : P)))

instance (G f) : Decidable (W.Src G f) := by unfold Src; split <;> infer_instance

/-- The rows of triangles that are used. -/
def fo (b : Bool) (f : Fl H.k) : Occ :=
  if b then ⟨(H.nb f.s).1 / 3, f.o + W.C f.s - sb W.T W.τ (H.hpos (H.nb f.s)), f.a, f.q⟩
  else ⟨f.s.1 / 3, f.o - sb W.T W.τ (H.hpos f.s), f.a, f.q⟩
def uo (b : Bool) (u : Tu H.k) : Occ :=
  if b then ⟨u.sB.1 / 3, u.oB - sb W.T W.τ (H.hpos u.sB), u.a, u.q⟩
  else ⟨u.sA.1 / 3, u.oA - sb W.T W.τ (H.hpos u.sA), u.a, u.q⟩

def Back (G : List Gv) (δ : P) (K : Cv) : Prop :=
  K.Ok (W.N (H := H)) ∧ ∀ c ∈ K.cs, ∀ R ∈ c.runs, ∃ g ∈ G, g.a = K.a ∧ g.q = R.q ∧
    ((Eq0 (W.N (H := H)) (g.x - R.st) ∧ Eq0 (W.N (H := H)) (g.y - (R.st + sb W.T W.τ δ))) ∨
      (Eq0 (W.N (H := H)) (g.y - R.st) ∧ Eq0 (W.N (H := H)) (g.x - (R.st + sb W.T W.τ δ))))
instance (G δ K) : Decidable (W.Back G δ K) := by unfold Back; infer_instance

/-- Everything asked of a table. -/
structure Ok : Prop where
  T0 : 0 < W.T
  tw : ∀ s : HS H.k, H.tw s = false
  lft : ∀ f ∈ W.fs, (H.hg f.s).isLeft
  src : ∀ f ∈ W.fs, W.Src W.gvs f
  back : ∀ d ∈ W.D, W.Back W.gvs d.1 d.2
  ff : W.fs.Pairwise fun x y => ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' y)
  f1 : ∀ x ∈ W.fs, (∀ b, Self (W.N (H := H)) W.t0 W.B (W.fo b x)) ∧
    Sep (W.N (H := H)) W.t0 W.B (W.fo false x) (W.fo true x)
  tt : W.ts.Pairwise fun x y => ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.uo b x) (W.uo b' y)
  t1 : ∀ x ∈ W.ts, (∀ b, Self (W.N (H := H)) W.t0 W.B (W.uo b x)) ∧
    Sep (W.N (H := H)) W.t0 W.B (W.uo false x) (W.uo true x)
  ft : ∀ x ∈ W.fs, ∀ y ∈ W.ts, ∀ b b', Sep (W.N (H := H)) W.t0 W.B (W.fo b x) (W.uo b' y)

/-- Number of handles. -/
def cnt (t : ℕ) : ℕ := (W.ts.map fun u => ln t u.q).sum


set_option maxHeartbeats 2000000 in
theorem Ok.tp {W : Two H.k} (O : W.Ok) (G : H.Good) (K : H.Counted) (Wk : H.WalkedT W.T W.τ)
    (hD : H.Covered (W.D.map Prod.fst)) {t s N J : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t)
    (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hJ : 2 * J < N) :
    Tp ((12 * s + H.r) * (6 * N + 3 * H.k) + 12 * W.cnt t) (H.hc + (N - 1 - 2 * J)) (12 * s + H.r) := by
  have hr := G.r0
  haveI : NeZero (12 * s + H.r) := ⟨by omega⟩
  have hn : 12 * s + H.r = ln t (W.N (H := H)) := by subst hs; simp only [ln, Two.N]; ring
  have N0 : 0 < (W.N (H := H)).1 := by have := O.T0; simp only [Two.N]; omega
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
  have made : ∀ g ∈ W.gvs, ∀ h < ln t g.q, E.Made f a b sh (pl g.x g.a h) (pl g.y g.a h) := by
    intro g hg h hh
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨φ, h1, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      exact .inl ⟨⟨⟨i, hi⟩, ⟨h, hh⟩⟩, .inl ⟨tA _, tB _⟩⟩
    · obtain ⟨u, h1, h2⟩ := List.mem_flatMap.1 hg
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 h2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      exact .inr ⟨⟨⟨i, hi⟩, ⟨h, hh⟩⟩, k, .inl ⟨tP _ _, tP _ _⟩⟩
  have src : ∀ i, E.Made f a b sh (f i).1 ((f i).1 + E.c (f i).2) := by
    intro i
    have h1 := O.src _ (List.getElem_mem i.1.2)
    unfold Src at h1
    rcases h2 : (W.gvs)[W.fs[i.1.1].j]? with _ | g <;> rw [h2] at h1
    · exact h1.elim
    obtain ⟨h3, h4, h5, h6⟩ := h1
    have hg : g ∈ W.gvs := List.mem_of_getElem? h2
    have hh : i.2.1 + W.fs[i.1.1].p < ln t g.q := by
      have h7 := i.2.2
      have h8 : W.fs[i.1.1].q.1 * t ≤ g.q.1 * t := Nat.mul_le_mul_right _ h4
      unfold ln at h7 ⊢; omega
    have h9 := made g hg _ hh
    have e2 : (f i).1 + E.c (f i).2 = pl (W.fs[i.1.1].o + W.C W.fs[i.1.1].s) W.fs[i.1.1].a i.2 := by
      simp only [f, ec, pl, lv_add]; push_cast; ring
    rw [e2]
    change E.Made f a b sh (pl W.fs[i.1.1].o W.fs[i.1.1].a i.2) _
    have shift : ∀ x y : P, Eq0 (W.N (H := H)) (x - (y + ((0, ((W.fs[i.1.1].a * W.fs[i.1.1].p : ℕ) : ℤ)) : P))) →
        pl x W.fs[i.1.1].a i.2 = pl y g.a (i.2 + W.fs[i.1.1].p) := by
      intro x y h
      have := eq0_sub hn h N0
      rw [lv_add, lv_const] at this
      simp only [pl, h3]
      push_cast at this ⊢
      rw [this]; ring
    split_ifs at h6 with h7
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact Cyc.Made.symm E h9
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact h9
  have back : ∀ d ∈ W.D, ∀ x, E.Made f a b sh x (x + val (12 * s + H.r) s d.1) := by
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
      convert Cyc.Made.symm E h6 using 1
      · simp only [pl, h3]; push_cast; rw [e1]
      · simp only [pl, h3]; push_cast at e2 ⊢; rw [e2]; ring
  have key := E.two (m := H.hc + (N - 1 - 2 * J)) crn (fun x => crn_nx x) htw
    (fun F hF => F_constT G hN h0 hJ hF hs Wk) (fun x => ⟨H.knum N J x, knum_lt K hJ x⟩)
    (fun x => Fin.ext (I.r0 x (htw x)))
    (fun c => by
      obtain ⟨x, h⟩ := knum_sur K h0 hJ c c.2
      exact ⟨x, Fin.ext h⟩)
    (fun φ h1 x x' h => Inv.sep G K h0 hJ (φ := φ) ⟨fun x _ => h1 x,
      fun x h => absurd ((htw x).symm.trans h) (by decide), fun x h => absurd ((htw x).symm.trans h) (by decide)⟩ x x' (congrArg Fin.val h))
    f a b sh
    (by
      convert hf using 1
      funext p; exact trif p.1 p.2)
    (by
      convert ht' using 1
      funext p; exact trit p.1 p.2)
    (fun i j => ⟨hd i j false false, hd i j false true, hd i j true false, hd i j true true⟩)
    src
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
          exact Cyc.Made.symm E this)
  have hs' : Fintype.card (Side H N) = 6 * N + 3 * H.k := by simp [Side]; ring
  have hc' : Fintype.card I2 = W.cnt t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_fun_getElem W.ts fun u => ln t u.q
  rwa [hs', hc'] at key

end Two
end HeawoodEmpire
