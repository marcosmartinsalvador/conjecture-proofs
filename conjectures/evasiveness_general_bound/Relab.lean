import conjectures.evasiveness_general_bound.World

/-!
# The four relabellings (E)

Each table of PROOF.md, section 2, is a bijection `πₘ` of the points; it sends a pair of class `j`
to a pair whose class is a bit of `relTab m j`. So `πₘ (G_S) ⊆ G_{rel m S}`.
The tables are typed here as maps that work for every `p`, `r` with `r < p` (and `2 ≤ r`,
`r + 3 ≤ p`, where every cell of a table is used as stated).
-/

namespace Evasive.W
open Evasive.Fin20 SimpleGraph
variable {p r : ℕ}
/-- The leftover points inside a group. -/
def emb (j : Fin r) : ZMod p := ((j : ℕ) : ZMod p)
/-- The element `r` of a group. -/
def rr (p r : ℕ) : ZMod p := ((r : ℕ) : ZMod p)

section
variable [NeZero p] [Fact (r < p)]
@[simp] theorem val_emb (j : Fin r) : (emb j : ZMod p).val = j := by
  have : (j : ℕ) < p := lt_trans j.isLt Fact.out
  rw [emb, ZMod.val_natCast, Nat.mod_eq_of_lt this]
@[simp] theorem val_rr : (rr p r).val = r := by
  rw [rr, ZMod.val_natCast, Nat.mod_eq_of_lt Fact.out]
theorem val_inj' {x y : ZMod p} : x.val = y.val ↔ x = y := ZMod.val_injective p |>.eq_iff
@[simp] theorem emb_eq_iff {j : Fin r} {y : ZMod p} : emb j = y ↔ (j : ℕ) = y.val := by
  rw [← val_inj', val_emb]
@[simp] theorem eq_emb_iff {j : Fin r} {y : ZMod p} : y = emb j ↔ y.val = j := by
  rw [← val_inj', val_emb]
@[simp] theorem rr_eq_iff {y : ZMod p} : rr p r = y ↔ r = y.val := by
  rw [← val_inj', val_rr]
@[simp] theorem eq_rr_iff {y : ZMod p} : y = rr p r ↔ y.val = r := by
  rw [← val_inj', val_rr]
@[simp] theorem zero_eq_iff' {y : ZMod p} : (0 : ZMod p) = y ↔ y.val = 0 := by
  rw [eq_comm, ZMod.val_eq_zero]
end

def π0 : Pt p r → Pt p r
  | .v => .v
  | .R j => .V 0 (emb j)
  | .V 0 x => .V 3 x
  | .V 1 x => .V 1 x
  | .V 2 x => .V 2 x
  | .V 3 x => if h : x.val < r then .R ⟨x.val, h⟩ else .V 0 x

def π1 : Pt p r → Pt p r
  | .v => .V 2 0
  | .R j => .V 3 (emb j)
  | .V 0 x => .V 1 x
  | .V 1 x => .V 0 x
  | .V 2 x => if h : x.val < r then .R ⟨x.val, h⟩ else .V 3 x
  | .V 3 x => if x = 0 then .v else .V 2 x

def π2 : Pt p r → Pt p r
  | .v => .V 0 0
  | .R j => .V 1 (emb j)
  | .V 0 x => .V 2 x
  | .V 1 x => if h : x.val < r then .R ⟨x.val, h⟩ else if x.val = r then .v else .V 1 x
  | .V 2 x => if x = 0 then .V 1 (rr p r) else .V 0 x
  | .V 3 x => .V 3 x

def π3 : Pt p r → Pt p r
  | .v => .V 1 (rr p r)
  | .R j => .V 1 (emb j)
  | .V 0 x => .V 3 x
  | .V 1 x => .V 0 x
  | .V 2 x => .V 2 x
  | .V 3 x => if h : x.val < r then .R ⟨x.val, h⟩ else if x.val = r then .v else .V 1 x

macro "inj_tac" π:ident : tactic => `(tactic| (
  intro a b h
  rcases a with _ | j | ⟨i, x⟩ <;> rcases b with _ | j' | ⟨i', y⟩ <;>
    (try fin_cases i) <;> (try fin_cases i') <;> simp [$π:ident] at h ⊢ <;> (try split_ifs at h) <;>
    (try split_ifs at h) <;> (try simp_all [Fin.ext_iff, val_inj']) <;>
    first | omega | exact ZMod.val_injective p (by omega)))

section Inj
variable [NeZero p] [Fact (r < p)]
theorem π0_inj : Function.Injective (π0 (p := p) (r := r)) := by inj_tac π0
theorem π1_inj : Function.Injective (π1 (p := p) (r := r)) := by inj_tac π1
theorem π2_inj : Function.Injective (π2 (p := p) (r := r)) := by inj_tac π2
theorem π3_inj : Function.Injective (π3 (p := p) (r := r)) := by inj_tac π3
end Inj

/-! ## Types of points and the check of the tables -/

/-- The type of a point: `0` for `v`, `1` for `R`, `2 + i` for `V i`. -/
def τ : Pt p r → ℕ
  | .v => 0
  | .R _ => 1
  | .V i _ => 2 + i

theorem τ_lt (a : Pt p r) : τ a < 6 := by
  cases a <;> simp [τ]; omega

theorem τ_eq_zero {a : Pt p r} : τ a = 0 ↔ a = .v := by
  cases a <;> simp [τ]

/-- The class of a pair of points of types `A` and `B` (distinct points). -/
def clsT (A B : ℕ) : ℕ :=
  if A = B then (if A = 0 then 20 else if A = 1 then 19 else 4 + (A - 2))
  else if A = 0 then (if B = 1 then 18 else B - 2)
  else if B = 0 then (if A = 1 then 18 else A - 2)
  else if A = 1 then 8 + (B - 2)
  else if B = 1 then 8 + (A - 2)
  else bIdx (A - 2) (B - 2)

theorem cls_eq_clsT (a b : Pt p r) : cls a b = clsT (τ a) (τ b) := by
  rcases a with _ | j | ⟨i, x⟩ <;> rcases b with _ | j' | ⟨i', y⟩ <;>
    (try fin_cases i) <;> (try fin_cases i') <;> rfl

/-- The cells of the four tables: `(A, A', 1)` if exactly one point of type `A` goes to type `A'`,
`(A, A', 2)` if at least two do. -/
def patData : List (List (ℕ × ℕ × ℕ)) :=
  [[(0, 0, 1), (1, 2, 2), (2, 5, 2), (3, 3, 2), (4, 4, 2), (5, 1, 2), (5, 2, 2)],
   [(0, 4, 1), (1, 5, 2), (2, 3, 2), (3, 2, 2), (4, 1, 2), (4, 5, 2), (5, 0, 1), (5, 4, 2)],
   [(0, 2, 1), (1, 3, 2), (2, 4, 2), (3, 0, 1), (3, 1, 2), (3, 3, 2), (4, 2, 2), (4, 3, 1),
    (5, 5, 2)],
   [(0, 3, 1), (1, 3, 2), (2, 5, 2), (3, 2, 2), (4, 4, 2), (5, 0, 1), (5, 1, 2), (5, 3, 2)]]

/-- The cell `(A, A')` of table `m`: `0` if empty. -/
def patT (m A A' : ℕ) : ℕ :=
  (((patData.getD m []).find? (fun e => e.1 == A && e.2.1 == A')).map (fun e => e.2.2)).getD 0

/-- The check of `relTab` against the tables, as a computation. -/
def relOKb : Bool :=
  (List.range 4).all fun m => (List.range 6).all fun A => (List.range 6).all fun B =>
  (List.range 6).all fun A' => (List.range 6).all fun B' =>
    (patT m A A' == 0) || (patT m B B' == 0) || (A == 0 && B == 0) || (A' == 0 && B' == 0) ||
    (A == B && A' == B' && patT m A A' == 1) ||
    ((relTab.getD m []).getD (clsT A B) 0).testBit (clsT A' B')

theorem relOKb_eq : relOKb = true := by decide +kernel

/-- `relTab` contains every class that the tables allow. -/
theorem relOK : ∀ m < 4, ∀ A < 6, ∀ B < 6, ∀ A' < 6, ∀ B' < 6,
    patT m A A' ≠ 0 → patT m B B' ≠ 0 → ¬ (A = 0 ∧ B = 0) → ¬ (A' = 0 ∧ B' = 0) →
    (A = B → A' = B' → patT m A A' ≠ 1) →
    ((relTab.getD m []).getD (clsT A B) 0).testBit (clsT A' B') = true := by
  intro m hm A hA B hB A' hA' B' hB' h1 h2 h3 h4 h5
  have h := relOKb_eq
  simp only [relOKb, List.all_eq_true, List.mem_range] at h
  have h := h m hm A hA B hB A' hA' B' hB'
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  tauto

/-- The check of the cells with one point, as a computation. -/
def patOneb : Bool :=
  (List.range 4).all fun m => (List.range 6).all fun A => (List.range 6).all fun A' =>
    !(patT m A A' == 1) || A == 0 || A' == 0 || (m == 2 && A == 4 && A' == 3)

theorem patOneb_eq : patOneb = true := by decide +kernel

/-- A cell with one point has the source type `v` or the target type `v`, except (4, 3) of table 2. -/
theorem pat_one : ∀ m < 4, ∀ A < 6, ∀ A' < 6, patT m A A' = 1 →
    A = 0 ∨ A' = 0 ∨ (m = 2 ∧ A = 4 ∧ A' = 3) := by
  intro m hm A hA A' hA' h1
  have h := patOneb_eq
  simp only [patOneb, List.all_eq_true, List.mem_range] at h
  have h := h m hm A hA A' hA'
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  tauto

/-- What a relabelling needs. -/
structure IsRelab (m : ℕ) (π : Pt p r → Pt p r) : Prop where
  inj : Function.Injective π
  cell : ∀ a, patT m (τ a) (τ (π a)) ≠ 0
  special : m = 2 → ∀ a b, τ a = 4 → τ b = 4 → τ (π a) = 3 → τ (π b) = 3 → a = b

theorem IsRelab.bit {m : ℕ} (hm : m < 4) {π : Pt p r → Pt p r} (h : IsRelab m π) {a b : Pt p r}
    (hab : a ≠ b) : ((relTab.getD m []).getD (cls a b) 0).testBit (cls (π a) (π b)) = true := by
  rw [cls_eq_clsT a b, cls_eq_clsT (π a) (π b)]
  apply relOK m hm _ (τ_lt a) _ (τ_lt b) _ (τ_lt _) _ (τ_lt _) (h.cell a) (h.cell b)
  · rintro ⟨h1, h2⟩
    exact hab ((τ_eq_zero.mp h1).trans (τ_eq_zero.mp h2).symm)
  · rintro ⟨h1, h2⟩
    exact hab (h.inj ((τ_eq_zero.mp h1).trans (τ_eq_zero.mp h2).symm))
  · intro h1 h2 h3
    rcases pat_one m hm _ (τ_lt a) _ (τ_lt _) h3 with h4 | h4 | ⟨hm2, h4, h5⟩
    · exact hab ((τ_eq_zero.mp h4).trans (τ_eq_zero.mp (h1 ▸ h4)).symm)
    · exact hab (h.inj ((τ_eq_zero.mp h4).trans (τ_eq_zero.mp (h2 ▸ h4)).symm))
    · exact hab (h.special hm2 a b h4 (h1 ▸ h4) h5 (h2 ▸ h5))

theorem WG_rel_le [NeZero p] {m : ℕ} (hm : m < 4) {π : Pt p r → Pt p r} (h : IsRelab m π)
    (S : ℕ) : (WG (p := p) (r := r) S).map
      (Equiv.ofBijective π (Finite.injective_iff_bijective.mp h.inj)).toEmbedding ≤
      WG (rel m S) := by
  rw [SimpleGraph.map_le_iff_le_comap]
  intro a b hab
  rw [WG_adj] at hab
  rw [comap_adj, WG_adj]
  simp only [Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
  refine ⟨fun e => hab.1 (h.inj e), ?_⟩
  rw [testBit_rel]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨cls a b, cls_lt hab.1, hab.2, h.bit hm hab.1⟩

macro "cell_tac" π:ident : tactic => `(tactic| (
  intro a
  rcases a with _ | j | ⟨i, x⟩ <;> (try fin_cases i) <;> simp [$π:ident, τ] <;>
    (try split_ifs) <;> (try simp only [τ]) <;> decide))

section Tables
variable [NeZero p] [Fact (r < p)]

theorem relab0 : IsRelab 0 (π0 (p := p) (r := r)) := ⟨π0_inj, by cell_tac π0, by simp⟩
theorem relab1 : IsRelab 1 (π1 (p := p) (r := r)) := ⟨π1_inj, by cell_tac π1, by simp⟩
theorem relab3 : IsRelab 3 (π3 (p := p) (r := r)) := ⟨π3_inj, by cell_tac π3, by simp⟩
theorem relab2 : IsRelab 2 (π2 (p := p) (r := r)) := by
  refine ⟨π2_inj, by cell_tac π2, fun _ a b ha hb ha' hb' => ?_⟩
  rcases a with _ | j | ⟨i, x⟩ <;> simp [τ] at ha
  rcases b with _ | j | ⟨i', y⟩ <;> simp [τ] at hb
  have hi : i = 2 := by omega
  have hi' : i' = 2 := by omega
  subst hi hi'
  simp only [π2] at ha' hb'
  split_ifs at ha' hb' with h1 h2 <;> simp_all [τ]

end Tables

end Evasive.W
