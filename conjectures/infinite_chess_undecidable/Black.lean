import conjectures.infinite_chess_undecidable.Maze

/-!
# The tower of units, and Black's side of it
-/

namespace InfiniteChess
open Relation

variable {C : Ctx} {H : Board} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {h w : ℤ} {tw : Bool → List Slab} {i : ℕ} {b : Board}

/-- The unit number `n` is of the kind `K n`; its picture starts in row `h n`, and it is number `i n` of its tower. -/
structure Tower (C : Ctx) (tw : Bool → List Slab) (H : Board) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (w : ℤ)
    (K : ℕ → Option Kit) (h : ℕ → ℤ) (i : ℕ → ℕ) : Prop where
  site : ∀ n κ, K n = some κ → Site H C.g r0 zs κ.E (h n) w
  ok : ∀ n κ, K n = some κ → κ.Ok C
  place : ∀ n κ, K n = some κ → κ.u.In tw (i n)
  low : ∀ z, H ((C.g.col z : ℤ) - sg z, sg z * (r0 z - 2 * C.D - 1)) ≠ none
  zero : ∀ n κ, K n = some κ → ∀ z ∈ κ.zr, (z.1, (z.2 : ℤ) + h n) ∈ zs
  up : ∀ n κ a, K n = some κ → κ.u.hi = some a → ∃ κ', K (n + 1) = some κ' ∧ κ'.u.lo = some a ∧
    h (n + 1) = h n + κ.len ∧ ∀ p v, (κ.u.hiL p).big (i n) v = (κ'.u.loL p).big (i (n + 1)) v
  dn : ∀ n κ a, K n = some κ → κ.u.lo = some a → ∃ m κ', n = m + 1 ∧ K m = some κ' ∧ κ'.u.hi = some a ∧
    h n = h m + κ'.len ∧ ∀ p v, (κ.u.loL p).big (i n) v = (κ'.u.hiL p).big (i m) v

theorem Dif.look_up {l : Dif} {n : ℕ} {q : Square} : (l.up n).look h q = l.look (h + n) q := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change (if q = _ then _ else (Dif.up n l).look h q) = _
    rw [ih]
    simp only [Dif.look]
    congr 1
    push_cast
    rw [show (d.2.1 : ℤ) + n + h = d.2.1 + (h + n) by ring]

/-- With both queens at home only the rows of the king and of the changes matter. -/
theorem Real.up {g : Geo} {r : Bool → ℤ} {k : ℕ × ℕ} {l : Dif} {n : ℕ} :
    Real H g r0 zs h w r (k.1, k.2 + n) (l.up n) .home .home b ↔ Real H g r0 zs (h + n) w r k l .home .home b := by
  have h1 : ∀ z p, Placed H g r0 zs h w z (r z) .home p ↔ Placed H g r0 zs (h + n) w z (r z) .home p := by
    intro z p
    constructor <;> rintro ⟨⟨l, h2, h4⟩, h3⟩ <;> refine ⟨⟨l, h2, ?_⟩, h3⟩ <;>
      (simp only [QK.line, Option.some.injEq] at h2; subst h2; exact h4)
  have h2 : ∀ pa pb, brd H h ((k.1, k.2 + n, 6) :: l.up n) pa pb = brd H (h + n) ((k.1, k.2, 6) :: l) pa pb := by
    intro pa pb
    funext q
    unfold brd
    have : ((k.1, k.2 + n, 6) :: l.up n : Dif) = Dif.up n ((k.1, k.2, 6) :: l) := rfl
    rw [this, Dif.look_up]
  unfold Real
  simp only [h1, h2]

theorem Gate.at_iff {q : Gate} {n : ℕ} {L L' : Port → Lab} {i i' : ℕ} (hL : ∀ p v, (L p).big i v = (L' p).big i' v) :
    (q.pos n L).At tw H C.g r0 C.D zs h w i b ↔ (q.pos 0 L').At tw H C.g r0 C.D zs (h + n) w i' b := by
  unfold Pos.At Gate.pos
  simp only
  have h1 : ∀ v, (match q.p with | none => Lab.broken | some p => L p).big i v =
      (match q.p with | none => Lab.broken | some p => L' p).big i' v := by
    intro v
    cases q.p with
    | none => rfl
    | some p => exact hL p v
  have h2 : ∀ r, Real H C.g r0 zs h w r (q.k.1, q.k.2 + n) (q.l.up n) .home .home b ↔
      Real H C.g r0 zs (h + n) w r (q.k.1, q.k.2 + 0) (q.l.up 0) .home .home b := by
    intro r
    rw [Real.up, Real.up (h := h + n)]
    simp
  refine exists_congr fun v => ?_
  rw [h2]
  exact and_congr_left fun _ => iff_of_eq (congrArg (Lost tw) (h1 v))

/-- Black's positions: somewhere in the tower, in a table, and not in check. -/
def Tower.S (C : Ctx) (tw : Bool → List Slab) (H : Board) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (w : ℤ)
    (K : ℕ → Option Kit) (h : ℕ → ℤ) (i : ℕ → ℕ) (b : Board) : Prop :=
  (∃ n κ j e, K n = some κ ∧ κ.tab.get j = some e ∧ e.p.At tw H C.g r0 C.D zs (h n) w (i n) b) ∧ ¬ InCheck b false

variable {K : ℕ → Option Kit} {h : ℕ → ℤ} {i : ℕ → ℕ}

theorem Tower.black (hC : C.Ok) (T : Tower C tw H r0 zs w K h i) :
    ∀ b, WhiteWins b → ¬ Tower.S C tw H r0 zs w K h i b := by
  refine not_wins_of_safe ?_
  rintro b ⟨⟨n, κ, j, e, h1, h2, h3⟩, h4⟩
  refine Safe.mono ?_ (ent_safe (T.site n κ h1) hC (T.ok n κ h1) (T.place n κ h1) T.low (T.zero n κ h1) h2 h3 h4)
  rintro b' ⟨⟨j', p, h5, h6⟩, h7⟩
  refine ⟨?_, h7⟩
  unfold Kit.look at h5
  split_ifs at h5 with h8
  · obtain ⟨e', h9, rfl⟩ := Option.map_eq_some_iff.1 h5
    exact ⟨n, κ, j', e', h1, h9, h6⟩
  · have h9 := List.mem_of_getElem? h5
    unfold Kit.outs at h9
    rw [List.mem_append, List.mem_map, List.mem_map] at h9
    rcases h9 with ⟨q, h9, rfl⟩ | ⟨q, h9, rfl⟩
    · cases e0 : κ.u.lo with
      | none => rw [e0, hC.dns] at h9; simp at h9
      | some a =>
        rw [e0] at h9
        obtain ⟨m, κ', rfl, h10, h11, h12, h13⟩ := T.dn n κ a h1 e0
        have h14 : (q.pos κ'.len κ'.u.hiL) ∈ κ'.ins C := by
          unfold Kit.ins
          rw [List.mem_append, List.mem_map, List.mem_map]
          exact Or.inr ⟨q, by rw [h11]; exact h9, rfl⟩
        obtain ⟨j'', e'', h15, h16⟩ := (T.ok m κ' h10).ins _ h14
        refine ⟨m, κ', j'', e'', h10, h15, Pos.At.le ?_ h16⟩
        rw [Gate.at_iff (fun p v => (h13 p v).symm), ← h12]
        exact h6
    · cases e0 : κ.u.hi with
      | none => rw [e0, hC.ups] at h9; simp at h9
      | some a =>
        rw [e0] at h9
        obtain ⟨κ', h10, h11, h12, h13⟩ := T.up n κ a h1 e0
        have h14 : (q.pos 0 κ'.u.loL) ∈ κ'.ins C := by
          unfold Kit.ins
          rw [List.mem_append, List.mem_map, List.mem_map]
          exact Or.inl ⟨q, by rw [h11]; exact h9, rfl⟩
        obtain ⟨j'', e'', h15, h16⟩ := (T.ok _ κ' h10).ins _ h14
        refine ⟨n + 1, κ', j'', e'', h10, h15, Pos.At.le ?_ h16⟩
        rw [h12, ← Gate.at_iff h13]
        exact h6

end InfiniteChess
