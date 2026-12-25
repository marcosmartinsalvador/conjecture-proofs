import conjectures.infinite_chess_undecidable.Table

/-!
# Black is safe in the whole tower

A `Kit` is one kind of unit with its table. `entOk` checks one entry of the table: the window, the plan (from a
common list of plans) and every position that the plan can lead to. If all entries of all kits are right, then
Black is safe as long as the abstract game cannot be won (`Tower.black`).
-/

namespace InfiniteChess
open Relation

deriving instance DecidableEq for St

structure View where
  x : ℕ
  y : ℕ
  ls : TLines

/-- A position, the number of a window, the number of a plan, and the known positions of the plan, each with the
numbers of the positions that follow. -/
structure Ent where
  p : Pos
  v : ℕ
  c : ℕ
  T : List (Tgt × List ℕ)

/-- A position in which the king has just crossed the line between two units. The rows are counted from 32 rows
below the line. -/
structure Gate where
  k : ℕ × ℕ
  l : Dif
  p : Option Port

abbrev Plan := Lines × St × List St

/-- What all units have in common. `ups` and `dns` are the positions just after the king has crossed a line between
two units, upwards or downwards; the lines in the two towers are of two types. -/
structure Ctx where
  g : Geo
  D : ℕ
  lib : Tr Plan
  ups : Option Bool → List Gate
  dns : Option Bool → List Gate

structure Kit where
  u : UK
  len : ℕ
  E : Pic
  views : Tr View
  tab : Tr Ent
  zr : List (Bool × ℕ)

/-- The type of the line below a unit; `none`: nobody passes. -/
def UK.lo : UK → Option Bool
  | .mid => some false
  | .slab true _ => some true
  | .slab false k => if k = .last then none else some false

def UK.hi : UK → Option Bool
  | .mid => some true
  | .slab true k => if k = .last then none else some true
  | .slab false _ => some false

def UK.loL : UK → Port → Lab
  | .mid, p => .at false 0 p
  | .slab true _, p => .at true 0 p
  | .slab false _, p => .at false 1 p

def UK.hiL : UK → Port → Lab
  | .mid, p => .at true 0 p
  | .slab true _, p => .at true 1 p
  | .slab false _, p => .at false 0 p

def Dif.up (n : ℕ) (l : Dif) : Dif := l.map fun d => (d.1, d.2.1 + n, d.2.2)

def Gate.pos (q : Gate) (n : ℕ) (L : Port → Lab) : Pos :=
  ⟨(q.k.1, q.k.2 + n), q.l.up n, .home, .home, match q.p with | none => .broken | some p => L p⟩

/-- The positions in which the king has just left the unit. -/
def Kit.outs (C : Ctx) (K : Kit) : List Pos :=
  (C.dns K.u.lo).map (fun q => q.pos 0 K.u.loL) ++ (C.ups K.u.hi).map (fun q => q.pos K.len K.u.hiL)

/-- The positions in which the king has just entered the unit. -/
def Kit.ins (C : Ctx) (K : Kit) : List Pos :=
  (C.ups K.u.lo).map (fun q => q.pos 0 K.u.loL) ++ (C.dns K.u.hi).map (fun q => q.pos K.len K.u.hiL)

/-- The position number `j`; from 100000 on those outside. -/
def Kit.look (C : Ctx) (K : Kit) (j : ℕ) : Option Pos :=
  if j < 100000 then (K.tab.get j).map Ent.p else (K.outs C)[j - 100000]?

/-- The plan belongs to the entry. -/
def Ent.shown (C : Ctx) (K : Kit) (e : Ent) (v : View) (P : Plan) : Bool :=
  let a := num C.g v.x v.y v.ls true e.p.X
  let b := num C.g v.x v.y v.ls false e.p.Y
  ((placeOk C.g K.E v.x v.y e.p.k e.p.X ∧ placeOk C.g K.E v.x v.y e.p.k e.p.Y ∧
      Dif.Ok v.x v.y (qof v.x v.y a ++ (qof v.x v.y b ++ e.p.l)) e.p.k ∧ ∀ d ∈ e.p.l, d.2.2 ≠ 13 : Bool) &&
    ((P.1 = v.ls.raw : Bool) && ((P.2.1 = vw K.E v.x v.y e.p.k e.p.l a b 0 : Bool) &&
      (P.2.2 = e.T.map fun t => t.1.st K.E v.x v.y : Bool))))

/-- All positions after the plan are in the table. -/
def Ent.closed (C : Ctx) (K : Kit) (e : Ent) (v : View) : Bool :=
  e.T.all fun t => (t.1.Ok v.x v.y : Bool) && match goals C.g K.E v.x v.y v.ls e.p.X e.p.Y t.1 with
    | none => false
    | some G => G.all fun q => t.2.any fun j => match K.look C j with
      | none => false
      | some p => fit C.g K.E C.D K.zr K.u e.p.lab e.p.X e.p.Y t.1 q.1 q.2 p

def Ent.atMate (u : UK) (e : Ent) : Bool :=
  match u, e.p.lab with
  | .slab up .mate, .at up' 0 .s => up = up'
  | _, _ => false

def entOk (C : Ctx) (K : Kit) (e : Ent) : Bool :=
  e.atMate K.u || match K.views.get e.v, C.lib.get e.c with
    | some v, some P => e.shown C K v P && e.closed C K v
    | _, _ => false

/-- The position `q` can be used for `p`. -/
def Pos.le (p q : Pos) : Bool :=
  q.k = p.k ∧ q.l = p.l ∧ q.X = p.X ∧ q.Y = p.Y ∧ (q.lab = .broken ∨ q.lab = p.lab)

/-- The table of the kit is right. -/
structure Kit.Ok (C : Ctx) (K : Kit) : Prop where
  views : ∀ i v, K.views.get i = some v → Win C.g K.E v.x v.y v.ls
  tab : ∀ i e, K.tab.get i = some e → entOk C K e = true
  ins : ∀ p ∈ K.ins C, ∃ i e, K.tab.get i = some e ∧ p.le e.p = true
  zr : ∀ z ∈ K.zr, z.2 < K.E.length

/-- Every plan in the list is right. -/
structure Ctx.Ok (C : Ctx) : Prop where
  pos : 0 < C.D
  lib : ∀ i P, C.lib.get i = some P → ∃ c, check P.1 P.2.2 c (moves P.1 P.2.1) = true
  ups : C.ups none = []
  dns : C.dns none = []

variable {C : Ctx} {K : Kit} {H : Board} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ}
  {tw : Bool → List Slab} {i : ℕ} {b : Board}

theorem Site.hasBox {g : Geo} (S : Site H g r0 zs E h w) (x y : ℕ) : (Wd H g r0 zs).HasBox (corner h x y) g.c where
  val := S.box
  goal := fun h => h.2 (Or.inl rfl)
  away := by
    intro i _ q hq e
    rw [pos_corner] at e
    have h1 := congrArg Prod.snd e
    have h2 := S.low
    have h3 := (S.wide true).h0
    simp only [boxSq, Finset.mem_product, Finset.mem_Icc] at hq
    simp only [Prod.snd_add] at h1
    omega
  king := S.king

theorem Pos.At.le {p q : Pos} (hp : p.At tw H C.g r0 C.D zs h w i b) (hq : p.le q = true) :
    q.At tw H C.g r0 C.D zs h w i b := by
  unfold Pos.le at hq
  rw [decide_eq_true_eq] at hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  obtain ⟨v, h6, h7⟩ := hp
  refine ⟨v, ?_, by rw [h1, h2, h3, h4]; exact h7⟩
  rcases h5 with h5 | h5 <;> rw [h5]
  · intro y hy; simp [Lab.big] at hy
  · exact h6

/-- **One entry.** From a position of the table Black is safe until the next position of the table, or until the king
has left the unit. -/
theorem ent_safe (S : Site H C.g r0 zs K.E h w) (hC : C.Ok) (hK : K.Ok C) (hu : K.u.In tw i)
    (hN : ∀ z, H ((C.g.col z : ℤ) - sg z, sg z * (r0 z - 2 * C.D - 1)) ≠ none)
    (hz : ∀ z ∈ K.zr, (z.1, (z.2 : ℤ) + h) ∈ zs) {j : ℕ} {e : Ent} (he : K.tab.get j = some e)
    (hb : e.p.At tw H C.g r0 C.D zs h w i b) (hs : ¬ InCheck b false) :
    Safe (fun b => (∃ j p, K.look C j = some p ∧ p.At tw H C.g r0 C.D zs h w i b) ∧ ¬ InCheck b false) b := by
  have h1 := hK.tab j e he
  obtain ⟨v, hl, hR⟩ := hb
  unfold entOk at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exfalso
    unfold Ent.atMate at h1
    split at h1
    · rename_i up up' e1 e2
      rw [decide_eq_true_eq] at h1
      subst h1
      rw [e2] at hl
      rw [e1] at hu
      exact hl _ rfl ⟨_, ⟨up, i, v, rfl, hu⟩, .refl⟩
    · simp at h1
  split at h1
  swap
  · simp at h1
  rename_i V P e1 e2
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  have hW := hK.views _ _ e1
  unfold Ent.shown at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨h3, h4, h5, h6⟩, h7, h8, h9⟩ := h1
  have hSeen : Seen C.g K.E V.x V.y V.ls e.p.k e.p.l e.p.X e.p.Y := ⟨hW, h5, h6, h3, h4⟩
  obtain ⟨pa, pb, hX, hY, -, hr⟩ := hR.rel S hSeen fun z => dist_le _ _ _
  obtain ⟨c, hc⟩ := hC.lib _ _ e2
  rw [h7, h8] at hc
  refine Safe.mono ?_ (check_safe hW.good P.2.2 ((S.hasBox V.x V.y).quiet _) hc hr hs)
  rintro b' ⟨x, hx, pa', pb', hr', hs'⟩
  refine ⟨?_, hs'⟩
  rw [h9, List.mem_map] at hx
  obtain ⟨⟨t, js⟩, ht, rfl⟩ := hx
  unfold Ent.closed at h2
  rw [List.all_eq_true] at h2
  have h10 := h2 _ ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h10
  obtain ⟨h11, h12⟩ := h10
  split at h12
  · simp at h12
  rename_i G hG
  obtain ⟨X', Y', h13, h14, h15, h16⟩ := known_goal S hN hSeen (fun z => dist_le _ _ _) hX hY h11 hr' hG
  rw [List.all_eq_true] at h12
  have h17 := h12 _ h13
  rw [List.any_eq_true] at h17
  obtain ⟨j', -, h18⟩ := h17
  split at h18
  · simp at h18
  rename_i p hp
  refine ⟨j', p, hp, fit_sound S hC.pos hu (fun z hz' => ⟨hK.zr z hz', hz z hz'⟩) hl h14 h15 h16 h18⟩

end InfiniteChess
