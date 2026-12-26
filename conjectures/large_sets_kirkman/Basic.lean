import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! The two kinds of blocks, as relations "the triple x y z belongs to member m, class c". -/
namespace Kirk

abbrev Pt (ι : Type*) := ι × Fin 6
abbrev Q (ι : Type*) := Pt ι ⊕ Fin 3

/-- the group of a point, `none` for the three points of the stem -/
def grp {ι : Type*} : Q ι → Option ι
  | .inl p => some p.1
  | .inr _ => none

/-- first kind: large sets of Kirkman frames on the groups in `B` -/
structure OL {ι : Type*} (B : Set ι) (R : Pt ι → Pt ι → Pt ι → Pt ι → ι × Fin 3 → Prop) : Prop where
  sw1 : ∀ {x y z m c}, R x y z m c → R y x z m c
  sw2 : ∀ {x y z m c}, R x y z m c → R x z y m c
  mem : ∀ {x y z m c}, R x y z m c → x.1 ∈ B ∧ m.1 ∈ B ∧ c.1 ∈ B
  ne : ∀ {x y z m c}, R x y z m c → x.1 ≠ y.1 ∧ x.1 ≠ m.1 ∧ x.1 ≠ c.1 ∧ m.1 ≠ c.1
  ex : ∀ {x y z : Pt ι}, x.1 ∈ B → y.1 ∈ B → z.1 ∈ B → x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 → ∃ m c, R x y z m c
  un : ∀ {x y z m c m' c'}, R x y z m c → R x y z m' c' → m = m' ∧ c = c'
  pex : ∀ {x y m : Pt ι}, x.1 ∈ B → y.1 ∈ B → m.1 ∈ B → x.1 ≠ y.1 → x.1 ≠ m.1 → y.1 ≠ m.1 → ∃ z c, R x y z m c
  pun : ∀ {x y z z' m c c'}, R x y z m c → R x y z' m c' → z = z'
  cex : ∀ {x m : Pt ι} {c : ι × Fin 3}, x.1 ∈ B → m.1 ∈ B → c.1 ∈ B → x.1 ≠ m.1 → x.1 ≠ c.1 → m.1 ≠ c.1 → ∃ y z, R x y z m c
  cun : ∀ {x y z y' z' m c}, R x y z m c → R x y' z' m c → y' = y ∨ y' = z

/-- `x` is in the stem or in the layer of `a` -/
def Ho {ι κ : Type*} (part : ι → κ) (a : ι) (x : Q ι) : Prop := ∀ b, grp x = some b → part b = part a
/-- `x` and `y` are in different layers, none in the stem -/
def Sep {ι κ : Type*} (part : ι → κ) (x y : Q ι) : Prop := ∃ a b, grp x = some a ∧ grp y = some b ∧ part a ≠ part b
def In {ι : Type*} (B : Set ι) (x : Q ι) : Prop := ∀ b, grp x = some b → b ∈ B

abbrev Rel (ι : Type*) := Q ι → Q ι → Q ι → Option (Pt ι) → (ι × Fin 3) ⊕ Fin 4 → Prop

/-- second kind, with holes: every layer together with the stem is a hole.  For `part = id` these are the blocks RPCS(6^n:3).
Member `none` is the frame. -/
structure RP {ι κ : Type*} (B : Set ι) (part : ι → κ) (R : Rel ι) : Prop where
  sw1 : ∀ {x y z m c}, R x y z m c → R y x z m c
  sw2 : ∀ {x y z m c}, R x y z m c → R x z y m c
  inB : ∀ {x y z m c}, R x y z m c → In B x
  memB : ∀ {x y z p c}, R x y z (some p) c → p.1 ∈ B
  clB : ∀ {x y z m c}, R x y z m (.inl c) → c.1 ∈ B
  ne : ∀ {x y z m c}, R x y z m c → x ≠ y
  good : ∀ {x y z m c}, R x y z m c → Sep part x y ∨ Sep part x z ∨ Sep part y z
  hole : ∀ {x y z p c}, R x y z (some p) c → ¬ (Ho part p.1 x ∧ Ho part p.1 y)
  cl1 : ∀ {x y z p c}, R x y z (some p) (.inl c) → c.1 ≠ p.1
  cl1' : ∀ {x y z p c}, R x y z (some p) (.inl c) → part c.1 = part p.1 → ¬ Ho part p.1 x
  cl2 : ∀ {x y z p j}, R x y z (some p) (.inr j) → ¬ Ho part p.1 x
  fr : ∀ {x y z c}, R x y z none c → Sep part x y
  fr1 : ∀ {x y z c}, R x y z none (.inl c) → ¬ Ho part c.1 x
  fr2 : ∀ {x y z j}, ¬ R x y z none (.inr j)
  ex : ∀ {x y z}, In B x → In B y → In B z → x ≠ y → x ≠ z → y ≠ z → (Sep part x y ∨ Sep part x z ∨ Sep part y z) → ∃ m c, R x y z m c
  un : ∀ {x y z m c m' c'}, R x y z m c → R x y z m' c' → m = m' ∧ c = c'
  pex : ∀ {x y} {p : Pt ι}, In B x → In B y → p.1 ∈ B → x ≠ y → ¬ (Ho part p.1 x ∧ Ho part p.1 y) → ∃ z c, R x y z (some p) c
  pexF : ∀ {x y}, In B x → In B y → Sep part x y → ∃ z c, R x y z none c
  pun : ∀ {x y z z' m c c'}, R x y z m c → R x y z' m c' → z = z'
  cex1 : ∀ {x} {p : Pt ι} {c : ι × Fin 3}, In B x → p.1 ∈ B → c.1 ∈ B → part c.1 ≠ part p.1 → ∃ y z, R x y z (some p) (.inl c)
  cex2 : ∀ {x} {p : Pt ι} {c : ι × Fin 3}, In B x → p.1 ∈ B → c.1 ∈ B → c.1 ≠ p.1 → part c.1 = part p.1 → ¬ Ho part p.1 x → ∃ y z, R x y z (some p) (.inl c)
  cex3 : ∀ {x} {p : Pt ι} {j : Fin 4}, In B x → p.1 ∈ B → ¬ Ho part p.1 x → ∃ y z, R x y z (some p) (.inr j)
  cexF : ∀ {x} {c : ι × Fin 3}, In B x → c.1 ∈ B → ¬ Ho part c.1 x → ∃ y z, R x y z none (.inl c)
  cun : ∀ {x y z y' z' m c}, R x y z m c → R x y' z' m c → y' = y ∨ y' = z

/-- three points of the design in one layer and infinity -/
def Flat {ι κ : Type*} (part : ι → κ) (u v w : Option ι) : Prop :=
  ∃ a, ∀ b, (u = some b ∨ v = some b ∨ w = some b) → part b = part a

/-- a 3-design on `Option ι` (`none` is infinity) whose layers (with infinity) are left out -/
structure Des {ι κ : Type*} (part : ι → κ) (D : Set (Set (Option ι))) : Prop where
  un : ∀ {B B' u v w}, B ∈ D → B' ∈ D → u ≠ v → u ≠ w → v ≠ w → u ∈ B → v ∈ B → w ∈ B → u ∈ B' → v ∈ B' → w ∈ B' → B = B'
  ex : ∀ {u v w}, u ≠ v → u ≠ w → v ≠ w → ¬ Flat part u v w → ∃ B ∈ D, u ∈ B ∧ v ∈ B ∧ w ∈ B
  nf : ∀ {B u v w}, B ∈ D → u ≠ v → u ≠ w → v ≠ w → u ∈ B → v ∈ B → w ∈ B → ¬ Flat part u v w

end Kirk
