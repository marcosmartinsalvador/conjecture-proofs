import conjectures.heawood_empire.HeadTwo
import conjectures.heawood_empire.SurgStar

/-!
# Stars and flips on a head, for every size

As in `HeadTwo.lean`, with stars (cross-caps) in place of tubes.  The base drawing may be one-sided.
-/

open Function

namespace HeawoodEmpire
open Lin Head

section
variable {N : ℕ × ℕ} {n t t0 B : ℕ} (hn : n = ln t N)
include hn

/-- Rows of groups of triangles, all different. -/
theorem rows_inj' {α β : Type} (l : List α) (q : α → ℕ × ℕ) (o : β → α → Occ) (hq : ∀ b x, (o b x).q = q x)
    (h1 : l.Pairwise fun x y => ∀ b b', Sep N t0 B (o b x) (o b' y))
    (h2 : ∀ x ∈ l, ∀ b, Self N t0 B (o b x) ∧ ∀ b', b ≠ b' → Sep N t0 B (o b x) (o b' x)) (ht : t0 ≤ t) :
    Injective fun p : (Σ i : Fin l.length, Fin (ln t (q l[i.1]))) × β =>
      (((lv t (o p.2 l[p.1.1.1]).o + (o p.2 l[p.1.1.1]).a * (p.1.2.1 : ℕ) : ℤ) : ZMod n), (o p.2 l[p.1.1.1]).c) := by
  rintro ⟨⟨i, h⟩, b⟩ ⟨⟨j, h'⟩, b'⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have hh : ∀ (i : Fin l.length) (h : Fin (ln t (q l[i.1]))) b, h.1 < ln t (o b l[i.1]).q := fun i h b => by
    rw [hq]; exact h.2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (sep_no hn (List.pairwise_iff_getElem.1 h1 i j i.2 j.2 hij b b') ht (hh i h b) (hh j h' b') e2 e1).elim
  · obtain ⟨s1, s2⟩ := h2 _ (List.getElem_mem i.2) b
    by_cases hb : b = b'
    · subst hb
      rw [Fin.ext (self_inj hn s1 ht (hh i h b) (hh i h' b) e1)]
    · exact (sep_no hn (s2 b' hb) ht (hh i h b) (hh i h' b') e2 e1).elim
  · exact (sep_no hn (List.pairwise_iff_getElem.1 h1 j i j.2 i.2 hij b' b) ht (hh j h' b') (hh i h b) e2.symm e1.symm).elim
end

/-- A row of stars: a side of the middle triangle, and its place. -/
structure Sta (k : ℕ) where
  s : HS k
  o : P
  a : ℕ
  q : ℕ × ℕ

/-- A table of flips and stars.  (`ts` stays empty.) -/
structure Sew (k : ℕ) extends Two k where
  ss : List (Sta k)

namespace Sew
variable {H : Head} (W : Sew H.k)

def Z (s : HS H.k) : P := sb W.T W.τ (H.shi s)
def hx (s : HS H.k) : Fin 3 → HS H.k := ![s, hnx s, hnx (hnx s)]
/-- Places of the three sides of the middle triangle. -/
def pl (u : Sta H.k) : Fin 3 → P := ![u.o, u.o + W.toTwo.C u.s, u.o + W.toTwo.C u.s + W.toTwo.C (hnx u.s)]
def gA (s : HS H.k) (o : P) : P := o - W.toTwo.C (hnx (hnx s))
def gB (s : HS H.k) (o : P) : P := o + W.Z s - W.toTwo.C (hnx (hnx (H.nb s)))
def gs : List Gv :=
  (W.fs.map fun f => ⟨W.gA f.s f.o, W.gB f.s f.o, f.a, f.q⟩) ++
    W.ss.flatMap fun u => (List.finRange 3).map fun l => ⟨W.gA (hx u.s l) (W.pl u l), W.gB (hx u.s l) (W.pl u l), u.a, u.q⟩

/-- The rows of triangles that are used. -/
def oc (s : HS H.k) (o : P) (a : ℕ) (q : ℕ × ℕ) : Occ := ⟨s.1 / 3, o - sb W.T W.τ (H.hpos s), a, q⟩
def fo (b : Bool) (f : Fl H.k) : Occ :=
  if b then W.oc (H.nb f.s) (f.o + W.Z f.s) f.a f.q else W.oc f.s f.o f.a f.q
def so (l : Fin 4) (u : Sta H.k) : Occ :=
  (![W.oc u.s u.o u.a u.q, W.oc (H.nb u.s) (u.o + W.Z u.s) u.a u.q,
    W.oc (H.nb (hnx (hnx u.s))) (W.pl u 2 + W.Z (hnx (hnx u.s))) u.a u.q,
    W.oc (H.nb (hnx u.s)) (W.pl u 1 + W.Z (hnx u.s)) u.a u.q] : Fin 4 → Occ) l

/-- Everything asked of a table. -/
structure Ok : Prop where
  T0 : 0 < W.T
  tw : ∀ f ∈ W.fs, H.tw f.s = false
  lft : ∀ f ∈ W.fs, (H.hg f.s).isLeft
  lfs : ∀ u ∈ W.ss, ∀ l, (H.hg (hx u.s l)).isLeft
  src : ∀ f ∈ W.fs, W.toTwo.Src W.gs f
  back : ∀ d ∈ W.D, W.toTwo.Back W.gs d.1 d.2
  ff : W.fs.Pairwise fun x y => ∀ b b', Sep (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' y)
  f1 : ∀ x ∈ W.fs, ∀ b, Self (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) ∧
    ∀ b', b ≠ b' → Sep (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) (W.fo b' x)
  st : W.ss.Pairwise fun x y => ∀ b b', Sep (W.toTwo.N (H := H)) W.t0 W.B (W.so b x) (W.so b' y)
  s1 : ∀ x ∈ W.ss, ∀ b, Self (W.toTwo.N (H := H)) W.t0 W.B (W.so b x) ∧
    ∀ b', b ≠ b' → Sep (W.toTwo.N (H := H)) W.t0 W.B (W.so b x) (W.so b' x)
  fs' : ∀ x ∈ W.fs, ∀ y ∈ W.ss, ∀ b b', Sep (W.toTwo.N (H := H)) W.t0 W.B (W.fo b x) (W.so b' y)
  pos : ∃ u ∈ W.ss, 0 < u.q.2

/-- Number of stars. -/
def cnt (t : ℕ) : ℕ := (W.ss.map fun u => ln t u.q).sum

set_option maxHeartbeats 2000000 in
theorem Ok.possible {W : Sew H.k} (O : W.Ok) (G : H.Good) (K : H.Counted) (Wk : H.Walked)
    (hD : H.Covered (W.D.map Prod.fst)) {t s N J : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t)
    (hN : (N : ℤ) = 2 * s + H.Na) (h0 : 0 < N) (hJ : 2 * J < N) :
    ∃ χ : ℤ, 12 * χ = 12 * ((H.hc + (N - 1 - 2 * J) : ℕ) * (12 * s + H.r : ℕ)) -
        (2 * ((12 * s + H.r : ℕ) * (6 * N + 3 * H.k)) + 12 * W.cnt t) ∧
      Possible false χ (H.hc + (N - 1 - 2 * J)) (12 * s + H.r) := by
  have hr := G.r0
  haveI : NeZero (12 * s + H.r) := ⟨by omega⟩
  have hn : 12 * s + H.r = ln t (W.toTwo.N (H := H)) := by subst hs; simp only [ln, Two.N]; ring
  have N0 : 0 < (W.toTwo.N (H := H)).1 := by have := O.T0; simp only [Two.N]; omega
  have N2 : 0 < (W.toTwo.N (H := H)).2 := by simp only [Two.N]; omega
  have I := knum_inv G K h0 hJ
  let E := cyc G J hN h0
  -- values
  have cv : ∀ x : P, val (12 * s + H.r) s x = ((lv t (sb W.T W.τ x) : ℤ) : ZMod (12 * s + H.r)) := fun x => by
    rw [lv_sb, ← hs]; rfl
  have ec : ∀ x : HS H.k, E.c (.inr x) = ((lv t (W.toTwo.C x) : ℤ) : ZMod (12 * s + H.r)) := fun x => cv _
  have en : ∀ x : HS H.k, E.nx (.inr x) = .inr (hnx x) := fun x => rfl
  have etw : ∀ x : HS H.k, E.tw (.inr x) = H.tw x := fun x => rfl
  have es : ∀ x : HS H.k, E.sh (.inr x) = ((lv t (W.Z x) : ℤ) : ZMod (12 * s + H.r)) := fun x => by
    rw [Z, ← cv]
    simp only [Cyc.sh, etw, shi]
    split_ifs
    · simp [val_zero]
    · rfl
  have ep : ∀ x : HS H.k, E.pos (.inr x) = ((lv t (sb W.T W.τ (H.hpos x)) : ℤ) : ZMod (12 * s + H.r)) :=
    fun x => cv _
  have eg : ∀ x : HS H.k, (H.hg x).isLeft → E.g (.inr x) = .inr (H.nb x) := fun x h => cg_nb G h0 h
  -- the rows
  let pp : P → ℕ → ℕ → ZMod (12 * s + H.r) := fun o a h => ((lv t o + a * h : ℤ) : ZMod (12 * s + H.r))
  have pc : ∀ o (x : HS H.k) a h, pp o a h + E.c (.inr x) = pp (o + W.toTwo.C x) a h := fun o x a h => by
    simp only [pp, ec, lv_add]; push_cast; ring
  have pcs : ∀ o (x : HS H.k) a h, pp o a h - E.c (.inr x) = pp (o - W.toTwo.C x) a h := fun o x a h => by
    simp only [pp, ec, lv_sub]; push_cast; ring
  have pz : ∀ o (x : HS H.k) a h, pp o a h + E.sh (.inr x) = pp (o + W.Z x) a h := fun o x a h => by
    simp only [pp, es, lv_add]; push_cast; ring
  have ot : ∀ o (x : HS H.k) a h, (H.hg x).isLeft → E.ot (pp o a h, .inr x) = (pp (o + W.Z x) a h, .inr (H.nb x)) :=
    fun o x a h hx => by simp only [Cyc.ot, pz, eg x hx]
  have tr : ∀ o (x : HS H.k) a h q, E.tr crn (pp o a h, .inr x) =
      (((lv t (W.oc x o a q).o + (W.oc x o a q).a * (h : ℕ) : ℤ) : ZMod (12 * s + H.r)), .inr (W.oc x o a q).c) := by
    intro o x a h q
    simp only [Cyc.tr, ep, pp, oc, crn, Sum.map_inr, lv_sub]
    congr 1; push_cast; ring
  let I1 := Σ i : Fin W.fs.length, Fin (ln t W.fs[i.1].q)
  let I2 := Σ i : Fin W.ss.length, Fin (ln t W.ss[i.1].q)
  let f : I1 → ZMod (12 * s + H.r) × Side H N := fun p => (pp W.fs[p.1.1].o W.fs[p.1.1].a p.2, .inr W.fs[p.1.1].s)
  let a : I2 → ZMod (12 * s + H.r) × Side H N := fun p => (pp W.ss[p.1.1].o W.ss[p.1.1].a p.2, .inr W.ss[p.1.1].s)
  haveI : Nonempty I2 := by
    obtain ⟨u, hu, h⟩ := O.pos
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ⟨⟨⟨i, hi⟩, ⟨0, Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)⟩⟩⟩
  have lf : ∀ p : I1, (H.hg W.fs[p.1.1].s).isLeft := fun p => O.lft _ (List.getElem_mem _)
  have ls : ∀ (p : I2) l, (H.hg (hx W.ss[p.1.1].s l)).isLeft := fun p l => O.lfs _ (List.getElem_mem _) l
  have ad : ∀ (p : I2) l, E.ad (a p) l = (pp (W.pl W.ss[p.1.1] l) W.ss[p.1.1].a p.2, .inr (hx W.ss[p.1.1].s l)) := by
    intro p l
    fin_cases l
    · rfl
    · simp only [Cyc.ad, a, en, pc]; rfl
    · simp only [Cyc.ad, a, en, pc]; rfl
  have trif : ∀ (p : I1) (c : Bool), E.tr crn (if c then E.ot (f p) else f p) =
      (((lv t (W.fo c W.fs[p.1.1]).o + (W.fo c W.fs[p.1.1]).a * (p.2.1 : ℕ) : ℤ) : ZMod (12 * s + H.r)),
        .inr (W.fo c W.fs[p.1.1]).c) := by
    intro p c
    cases c
    · exact tr _ _ _ _ _
    · simp only [if_true, f, ot _ _ _ _ (lf p)]
      exact tr _ _ _ _ _
  have tris : ∀ (p : I2) (c : Fin 4), E.tr crn (E.qu (a p) c) =
      (((lv t (W.so c W.ss[p.1.1]).o + (W.so c W.ss[p.1.1]).a * (p.2.1 : ℕ) : ℤ) : ZMod (12 * s + H.r)),
        .inr (W.so c W.ss[p.1.1]).c) := by
    intro p c
    fin_cases c
    · exact tr _ _ _ _ _
    · change E.tr crn (E.ot (a p)) = _
      simp only [a, ot _ _ _ _ (ls p 0)]
      rw [show E.ot (pp W.ss[p.1.1].o W.ss[p.1.1].a p.2, Sum.inr W.ss[p.1.1].s) = _ from ot _ _ _ _ (ls p 0)]
      exact tr _ _ _ _ _
    · change E.tr crn (E.ot (E.ad (a p) 2)) = _
      rw [ad, ot _ _ _ _ (ls p 2)]
      exact tr _ _ _ _ _
    · change E.tr crn (E.ot (E.ad (a p) 1)) = _
      rw [ad, ot _ _ _ _ (ls p 1)]
      exact tr _ _ _ _ _
  have inr2 : Injective fun p : ZMod (12 * s + H.r) × ℕ => (p.1, (Sum.inr p.2 : (Fin N × Bool) ⊕ ℕ)) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    simp [h]
  have hf := inr2.comp (rows_inj' hn W.fs (fun f => f.q) (W.fo (H := H)) (fun b x => by cases b <;> rfl) O.ff O.f1 ht)
  have ht' := inr2.comp (rows_inj' hn W.ss (fun f => f.q) (W.so (H := H)) (fun b x => by fin_cases b <;> rfl) O.st O.s1 ht)
  have hd : ∀ (i : I1) (j : I2) (c : Bool) (c' : Fin 4),
      E.tr crn (if c then E.ot (f i) else f i) ≠ E.tr crn (E.qu (a j) c') := by
    intro i j c c' h
    rw [trif, tris] at h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    refine sep_no hn (O.fs' _ (List.getElem_mem i.1.2) _ (List.getElem_mem j.1.2) c c') ht ?_ ?_ h.2 h.1
    · cases c <;> exact i.2.2
    · fin_cases c' <;> exact j.2.2
  -- the joins that are made
  have tA : ∀ o (x : HS H.k) a h, E.tA (pp o a h, .inr x) = pp (W.gA x o) a h := fun o x a h => by
    simp only [Cyc.tA, en, pcs, gA]
  have tB : ∀ o (x : HS H.k) a h, (H.hg x).isLeft → E.tB (pp o a h, .inr x) = pp (W.gB x o) a h := fun o x a h hx => by
    simp only [Cyc.tB, eg x hx, en, pcs, pz, gB]
  have made : ∀ g ∈ W.gs, ∀ h < ln t g.q, E.Mk f a (pp g.x g.a h) (pp g.y g.a h) := by
    intro g hg h hh
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨φ, h1, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      exact ⟨_, .inl ⟨⟨⟨i, hi⟩, ⟨h, hh⟩⟩, rfl⟩, .inl ⟨tA _ _ _ _, tB _ _ _ _ (O.lft _ h1)⟩⟩
    · obtain ⟨u, h1, h2⟩ := List.mem_flatMap.1 hg
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 h2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      refine ⟨_, .inr ⟨⟨⟨i, hi⟩, ⟨h, hh⟩⟩, l, rfl⟩, .inl ?_⟩
      rw [ad]
      exact ⟨tA _ _ _ _, tB _ _ _ _ (O.lfs _ h1 l)⟩
  have src : ∀ i, E.Mk f a (f i).1 ((f i).1 + E.c (f i).2) := by
    intro i
    have h1 := O.src _ (List.getElem_mem i.1.2)
    unfold Two.Src at h1
    rcases h2 : (W.gs)[W.fs[i.1.1].j]? with _ | g <;> rw [h2] at h1
    · exact h1.elim
    obtain ⟨h3, h4, h5, h6⟩ := h1
    have hg : g ∈ W.gs := List.mem_of_getElem? h2
    have hh : i.2.1 + W.fs[i.1.1].p < ln t g.q := by
      have h7 := i.2.2
      have h8 : W.fs[i.1.1].q.1 * t ≤ g.q.1 * t := Nat.mul_le_mul_right _ h4
      unfold ln at h7 ⊢; omega
    have h9 := made g hg _ hh
    rw [show (f i).1 + E.c (f i).2 = pp (W.fs[i.1.1].o + W.toTwo.C W.fs[i.1.1].s) W.fs[i.1.1].a i.2 from pc _ _ _ _]
    change E.Mk f a (pp W.fs[i.1.1].o W.fs[i.1.1].a i.2) _
    have shift : ∀ x y : P, Eq0 (W.toTwo.N (H := H)) (x - (y + ((0, ((W.fs[i.1.1].a * W.fs[i.1.1].p : ℕ) : ℤ)) : P))) →
        pp x W.fs[i.1.1].a i.2 = pp y g.a (i.2 + W.fs[i.1.1].p) := by
      intro x y h
      have := eq0_sub hn h N0
      rw [lv_add, lv_const] at this
      simp only [pp, h3]
      push_cast at this ⊢
      rw [this]; ring
    split_ifs at h6 with h7
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact Cyc.Mk.symm E h9
    · rw [shift _ _ h6.1, shift _ _ h6.2]; exact h9
  have back : ∀ d ∈ W.D, ∀ x, E.Mk f a x (x + val (12 * s + H.r) s d.1) := by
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
      · simp only [pp, h3]; push_cast; rw [e1]
      · simp only [pp, h3]; push_cast at e2 ⊢; rw [e2]; ring
    · have e1 := eq0_sub hn h5 N0
      have e2 := eq0_sub hn h7 N0
      rw [lv_add] at e2
      convert Cyc.Mk.symm E h6 using 1
      · simp only [pp, h3]; push_cast; rw [e1]
      · simp only [pp, h3]; push_cast at e2 ⊢; rw [e2]; ring
  obtain ⟨χ, key, key'⟩ := E.flipStar (m := H.hc + (N - 1 - 2 * J)) crn (fun x => crn_nx x)
    (fun F hF => F_const G hN h0 hJ hF Wk) (fun x => ⟨H.knum N J x, knum_lt K hJ x⟩)
    (fun x h => Fin.ext (I.r0 x h)) (fun x h => Fin.ext (I.r1 x h)) (fun x h => Fin.ext (I.r2 x h))
    (fun c => by
      obtain ⟨x, h⟩ := knum_sur K h0 hJ c c.2
      exact ⟨x, Fin.ext h⟩)
    (fun φ a b c x x' h => Inv.sep G K h0 hJ (φ := φ) ⟨a, b, c⟩ x x' (congrArg Fin.val h))
    f (fun i => O.tw _ (List.getElem_mem i.1.2)) a
    (by
      convert hf using 1
      funext p; exact trif p.1 p.2)
    (by
      convert ht' using 1
      funext p; exact tris p.1 p.2)
    (fun i j l => ⟨hd i j false l, hd i j true l⟩)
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
          exact Cyc.Mk.symm E this)
  have hs' : Fintype.card (Side H N) = 6 * N + 3 * H.k := by simp [Side]; ring
  have hc' : Fintype.card I2 = W.cnt t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_fun_getElem W.ss fun u => ln t u.q
  refine ⟨χ, ?_, key'⟩
  rw [key, hs', hc']; push_cast; ring

end Sew
end HeawoodEmpire
