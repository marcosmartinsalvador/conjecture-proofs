import conjectures.evasiveness_general_bound.Bits
import conjectures.evasiveness_general_bound.Graphs

/-!
# The world: points, classes, world graphs

Points: `v`, the leftover points `R j` (`j < r`) and the four groups `V i x` (`i < 4`, `x ∈ ZMod p`).
The class of a pair is a number below 20 (see `Finite.lean`); `WG S` is the graph of all pairs whose
class is a bit of `S`. A property `P` of graphs on `Fin n` gives the property `Q E P` of graphs on
the points, through a bijection `E`.
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

/-- The points of the world. -/
inductive Pt (p r : ℕ) : Type
  | v : Pt p r
  | R : Fin r → Pt p r
  | V : Fin 4 → ZMod p → Pt p r
  deriving DecidableEq

variable {p r : ℕ}

/-- The points as a sum type. -/
def Pt.equivSum : Pt p r ≃ Unit ⊕ (Fin r ⊕ Fin 4 × ZMod p) where
  toFun
    | .v => .inl ()
    | .R j => .inr (.inl j)
    | .V i x => .inr (.inr (i, x))
  invFun
    | .inl _ => .v
    | .inr (.inl j) => .R j
    | .inr (.inr (i, x)) => .V i x
  left_inv a := by cases a <;> rfl
  right_inv b := by rcases b with _ | _ | ⟨_, _⟩ <;> rfl

instance [NeZero p] : Fintype (Pt p r) := Fintype.ofEquiv _ Pt.equivSum.symm

theorem card_Pt [NeZero p] : Fintype.card (Pt p r) = 4 * p + 1 + r := by
  rw [Fintype.card_congr Pt.equivSum]
  simp [Fintype.card_sum, ZMod.card]
  ring

/-- The class of a pair (20 for the pair `v, v`, which is not a pair). -/
def cls : Pt p r → Pt p r → ℕ
  | .v, .v => 20
  | .v, .R _ => 18
  | .v, .V i _ => i
  | .R _, .v => 18
  | .R _, .R _ => 19
  | .R _, .V i _ => 8 + i
  | .V i _, .v => i
  | .V i _, .R _ => 8 + i
  | .V i _, .V j _ => if i = j then 4 + i else bIdx i j

theorem bIdx_comm (i j : ℕ) : bIdx i j = bIdx j i := by
  simp [bIdx, min_comm, max_comm]

theorem cls_comm (a b : Pt p r) : cls a b = cls b a := by
  cases a <;> cases b <;> simp only [cls]
  rename_i i x j y
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), bIdx_comm]

theorem bIdx_lt : ∀ i j : Fin 4, i ≠ j → bIdx i j < 18 := by decide

theorem bIdx_ge : ∀ i j : Fin 4, i ≠ j → 12 ≤ bIdx i j := by decide

theorem cls_lt {a b : Pt p r} (h : a ≠ b) : cls a b < 20 := by
  cases a <;> cases b <;> simp only [cls] <;> try omega
  · exact absurd rfl h
  · rename_i i x j y
    split_ifs with hij
    · omega
    · have := bIdx_lt i j hij; omega

/-- The class of an unordered pair. -/
def cls2 (e : Sym2 (Pt p r)) : ℕ := Sym2.lift ⟨cls, cls_comm⟩ e

@[simp] theorem cls2_mk (a b : Pt p r) : cls2 s(a, b) = cls a b := rfl

/-- The world graph of a world state: all pairs whose class is in `S`. -/
def WG (S : ℕ) : SimpleGraph (Pt p r) := SimpleGraph.fromRel (fun a b => S.testBit (cls a b) = true)

theorem WG_adj (S : ℕ) (a b : Pt p r) : (WG S).Adj a b ↔ a ≠ b ∧ S.testBit (cls a b) = true := by
  simp only [WG, fromRel_adj, cls_comm b a, or_self]

/-- A graph on the points is the image of `G` under `π` if adjacency matches. -/
theorem map_eq_of {X : Type} (π : Equiv.Perm X) (G H : SimpleGraph X)
    (h : ∀ a b, H.Adj (π a) (π b) ↔ G.Adj a b) : G.map π.toEmbedding = H := by
  ext x y
  obtain ⟨a, rfl⟩ := π.surjective x
  obtain ⟨b, rfl⟩ := π.surjective y
  rw [show π a = π.toEmbedding a from rfl, show π b = π.toEmbedding b from rfl,
    SimpleGraph.map_adj_apply]
  exact (h a b).symm

/-! ## The property on world graphs -/

section Q

variable {n : ℕ} (E : Pt p r ≃ Fin n) (P : SimpleGraph (Fin n) → Prop)

/-- The property on graphs of the points. -/
def Q (G : SimpleGraph (Pt p r)) : Prop := P (G.map E.toEmbedding)

theorem Q_mono (hmono : ∀ G H : SimpleGraph (Fin n), G ≤ H → P G → P H)
    {G H : SimpleGraph (Pt p r)} (h : G ≤ H) (hG : Q E P G) : Q E P H :=
  hmono _ _ (SimpleGraph.map_monotone _ h) hG

theorem Q_perm (hinv : ∀ (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n),
      P (G.map σ.toEmbedding) ↔ P G)
    (G : SimpleGraph (Pt p r)) (π : Equiv.Perm (Pt p r)) :
    Q E P (G.map π.toEmbedding) ↔ Q E P G := by
  unfold Q
  have : (G.map π.toEmbedding).map E.toEmbedding =
      (G.map E.toEmbedding).map (E.symm.trans (π.trans E)).toEmbedding := by
    rw [SimpleGraph.map_map, SimpleGraph.map_map]
    congr 1
    ext a
    simp
  rw [this]
  exact hinv _ _

end Q

/-! ## Permuting the groups and acting on the coordinates -/

/-- The point map `V i x ↦ V (σ i) (α i x)`, fixing `v` and `R`. -/
def liftPt (σ : Equiv.Perm (Fin 4)) (α : Fin 4 → Equiv.Perm (ZMod p)) : Equiv.Perm (Pt p r) where
  toFun
    | .v => .v
    | .R j => .R j
    | .V i x => .V (σ i) (α i x)
  invFun
    | .v => .v
    | .R j => .R j
    | .V i y => .V (σ.symm i) ((α (σ.symm i)).symm y)
  left_inv a := by cases a <;> simp
  right_inv b := by cases b <;> simp

@[simp] theorem liftPt_v (σ : Equiv.Perm (Fin 4)) (α : Fin 4 → Equiv.Perm (ZMod p)) :
    liftPt (r := r) σ α .v = .v := rfl

@[simp] theorem liftPt_R (σ : Equiv.Perm (Fin 4)) (α : Fin 4 → Equiv.Perm (ZMod p)) (j : Fin r) :
    liftPt σ α (.R j) = .R j := rfl

@[simp] theorem liftPt_V (σ : Equiv.Perm (Fin 4)) (α : Fin 4 → Equiv.Perm (ZMod p)) (i : Fin 4)
    (x : ZMod p) : liftPt (r := r) σ α (.V i x) = .V (σ i) (α i x) := rfl

/-- The group permutation of a list in `syms`. -/
def gF (g : List ℕ) (i : Fin 4) : Fin 4 := ⟨g.getD i 0 % 4, Nat.mod_lt _ (by norm_num)⟩

theorem gF_bij : ∀ g ∈ syms, Function.Bijective (gF g) := by decide +kernel

/-- The permutation of `Fin 4` of `g ∈ syms`. -/
noncomputable def gPerm (g : List ℕ) (hg : g ∈ syms) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (gF g) (gF_bij g hg)

theorem gPerm_apply {g : List ℕ} (hg : g ∈ syms) (i : Fin 4) : gPerm g hg i = gF g i := rfl

theorem classImg_s : ∀ g ∈ syms, ∀ i : Fin 4, classImg g i = gF g i := by decide +kernel
theorem classImg_c : ∀ g ∈ syms, ∀ i : Fin 4, classImg g (4 + i) = 4 + gF g i := by decide +kernel
theorem classImg_t : ∀ g ∈ syms, ∀ i : Fin 4, classImg g (8 + i) = 8 + gF g i := by decide +kernel
theorem classImg_b : ∀ g ∈ syms, ∀ i j : Fin 4, i ≠ j →
    classImg g (bIdx i j) = bIdx (gF g i) (gF g j) := by decide +kernel

theorem cls_liftPt {g : List ℕ} (hg : g ∈ syms) (α : Fin 4 → Equiv.Perm (ZMod p))
    (a b : Pt p r) :
    cls (liftPt (gPerm g hg) α a) (liftPt (gPerm g hg) α b) = classImg g (cls a b) := by
  cases a <;> cases b <;> simp only [liftPt_v, liftPt_R, liftPt_V, cls, gPerm_apply]
  · rfl
  · rfl
  · rename_i i x; rw [classImg_s g hg]
  · rfl
  · rfl
  · rename_i j i x; rw [classImg_t g hg]
  · rename_i i x; rw [classImg_s g hg]
  · rename_i i x j; rw [classImg_t g hg]
  · rename_i i x j y
    by_cases h : i = j
    · subst h; simp [classImg_c g hg]
    · have h' : gF g i ≠ gF g j := fun e => h ((gF_bij g hg).1 e)
      rw [if_neg h, if_neg h', classImg_b g hg i j h]

theorem WG_act {g : List ℕ} (hg : g ∈ syms) (α : Fin 4 → Equiv.Perm (ZMod p)) (S : ℕ) :
    (WG (r := r) S).map (liftPt (gPerm g hg) α).toEmbedding = WG (act g S) := by
  apply map_eq_of
  intro a b
  rw [WG_adj, WG_adj, cls_liftPt hg]
  constructor
  · rintro ⟨hab, h⟩
    have hab' : a ≠ b := fun e => hab (by rw [e])
    exact ⟨hab', by rwa [act_testBit_img hg S (cls_lt hab')] at h⟩
  · rintro ⟨hab, h⟩
    exact ⟨fun e => hab ((liftPt _ _).injective e), by rwa [act_testBit_img hg S (cls_lt hab)]⟩

theorem WG_mono {S T : ℕ} (h : S &&& T = S) : WG (p := p) (r := r) S ≤ WG T := by
  intro a b hab
  rw [WG_adj] at hab ⊢
  refine ⟨hab.1, ?_⟩
  have := hab.2
  rw [← h, Nat.testBit_and] at this
  simp only [Bool.and_eq_true] at this
  exact this.2

end Evasive.W
