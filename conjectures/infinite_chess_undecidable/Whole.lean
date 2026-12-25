import conjectures.infinite_chess_undecidable.Build

/-!
# The tower of a program

The units of the two towers and the meeting place in between, from the lowest to the highest, make a tower in the sense
of `Tower` and `Road`. So White wins on the board exactly if the program stops (`Blue.wins_iff`).
-/

namespace InfiniteChess
open Relation

/-- All units, from below. -/
def units (tw : Bool → List Slab) : List UK :=
  (tw false).reverse.map (UK.slab false) ++ (.mid :: (tw true).map (UK.slab true))

/-- The number of the unit in its own tower. -/
def idx (tw : Bool → List Slab) (n : ℕ) : ℕ :=
  if n < (tw false).length then (tw false).length - 1 - n else n - (tw false).length - 1

variable {tw : Bool → List Slab}

theorem units_get {n : ℕ} {u : UK} : (units tw)[n]? = some u ↔
    (n < (tw false).length ∧ ∃ k, (tw false)[(tw false).length - 1 - n]? = some k ∧ u = .slab false k) ∨
    (n = (tw false).length ∧ u = .mid) ∨
    ((tw false).length < n ∧ ∃ k, (tw true)[n - (tw false).length - 1]? = some k ∧ u = .slab true k) := by
  unfold units
  rcases lt_trichotomy n (tw false).length with h | h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_reverse h, Option.map_eq_some_iff]
    constructor
    · rintro ⟨k, h1, rfl⟩; exact Or.inl ⟨h, k, h1, rfl⟩
    · rintro (⟨-, k, h1, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact ⟨k, h1, rfl⟩
      · omega
      · omega
  · subst h
    rw [List.getElem?_append_right (by simp)]
    simp [eq_comm]
  · rw [List.getElem?_append_right (by simp; omega)]
    obtain ⟨j, rfl⟩ : ∃ j, n = (tw false).length + 1 + j := ⟨n - (tw false).length - 1, by omega⟩
    have e1 : (tw false).length + 1 + j - (List.map (UK.slab false) (tw false).reverse).length = j + 1 := by simp; omega
    have e2 : (tw false).length + 1 + j - (tw false).length - 1 = j := by omega
    rw [e1, e2, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨k, h1, rfl⟩; exact Or.inr (Or.inr ⟨h, k, h1, rfl⟩)
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, k, h1, rfl⟩)
      · omega
      · omega
      · exact ⟨k, h1, rfl⟩

/-- Both towers end with `last`, which comes nowhere else. -/
def Ended (tw : Bool → List Slab) : Prop := ∀ up, 0 < (tw up).length ∧ ∀ i, (tw up)[i]? = some .last ↔ i + 1 = (tw up).length

theorem ended_towers (h : ℕ) (R : List Rule) : Ended (towers h R) := by
  intro up
  rw [towers_eq, List.length_append, List.length_singleton]
  refine ⟨by omega, fun i => ?_⟩
  constructor
  · intro h1; rw [last_only (good_prog h R up) h1]
  · intro h1
    obtain rfl : i = (prog h R up).code.length := by omega
    simp

theorem idx_in {n : ℕ} {u : UK} (hn : (units tw)[n]? = some u) : u.In tw (idx tw n) := by
  unfold idx
  rcases units_get.1 hn with ⟨h1, k, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, k, h2, rfl⟩
  · rw [ite_eq_left h1]; exact h2
  · rw [ite_eq_right (by omega)]; change _ = 0; omega
  · rw [ite_eq_right (by omega)]; exact h2

/-- Neighbours agree on the line between them. -/
theorem units_next (hE : Ended tw) {n : ℕ} {u : UK} {a : Bool} (hn : (units tw)[n]? = some u) (hu : u.hi = some a) :
    ∃ v, (units tw)[n + 1]? = some v ∧ v.lo = some a ∧
      ∀ p c, (u.hiL p).big (idx tw n) c = (v.loL p).big (idx tw (n + 1)) c := by
  rcases units_get.1 hn with ⟨h1, k, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, k, h2, rfl⟩
  · obtain rfl : false = a := Option.some.inj hu
    by_cases h3 : n + 1 < (tw false).length
    · have h4 := List.getElem?_eq_getElem (l := tw false) (i := (tw false).length - 1 - (n + 1)) (by omega)
      refine ⟨_, units_get.2 (Or.inl ⟨h3, _, h4, rfl⟩), ?_, fun p c => ?_⟩
      · simp only [UK.lo]
        rw [ite_eq_right]
        intro h5
        rw [h5] at h4
        have := ((hE false).2 _).1 h4; omega
      · unfold idx
        rw [ite_eq_left h1, ite_eq_left h3]
        simp only [UK.hiL, UK.loL, Lab.big]
        congr 3; omega
    · refine ⟨.mid, units_get.2 (Or.inr (Or.inl ⟨by omega, rfl⟩)), rfl, fun p c => ?_⟩
      unfold idx
      rw [ite_eq_left h1, ite_eq_right h3]
      simp only [UK.hiL, UK.loL, Lab.big]
      congr 3; omega
  · obtain rfl : true = a := Option.some.inj hu
    subst h1
    have h3 := (hE true).1
    have h4 := List.getElem?_eq_getElem h3
    refine ⟨_, units_get.2 (Or.inr (Or.inr ⟨by omega, _, by rw [show (tw false).length + 1 - (tw false).length - 1 = 0 by omega]; exact h4, rfl⟩)), rfl, fun p c => ?_⟩
    unfold idx
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [UK.hiL, UK.loL, Lab.big]
    congr 3; omega
  · have h5 : k ≠ .last := by rintro rfl; simp [UK.hi] at hu
    simp only [UK.hi, h5, ↓reduceIte, Option.some.injEq] at hu
    subst hu
    have h6 : n - (tw false).length - 1 + 1 < (tw true).length := by
      have h7 := (List.getElem?_eq_some_iff.1 h2).1
      rcases Nat.lt_or_ge (n - (tw false).length - 1 + 1) (tw true).length with h8 | h8
      · exact h8
      · exfalso
        have := ((hE true).2 (n - (tw false).length - 1)).2 (by omega)
        rw [h2] at this
        exact h5 (Option.some.inj this)
    have h4 := List.getElem?_eq_getElem (l := tw true) h6
    refine ⟨_, units_get.2 (Or.inr (Or.inr ⟨by omega, _, by rw [show n + 1 - (tw false).length - 1 = n - (tw false).length - 1 + 1 by omega]; exact h4, rfl⟩)), rfl, fun p c => ?_⟩
    unfold idx
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [UK.hiL, UK.loL, Lab.big]
    congr 3; omega

theorem units_chain (hE : Ended tw) : Blue.Chain (units tw) where
  first := by
    intro u hu
    have h0 := (hE false).1
    rcases units_get.1 hu with ⟨h1, k, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, k, h2, rfl⟩
    · obtain rfl : k = .last := Option.some.inj (h2.symm.trans (((hE false).2 _).2 (by omega)))
      rfl
    · omega
    · omega
  next := by
    intro n u v hu hv
    cases h1 : u.hi with
    | none =>
      exfalso
      rcases units_get.1 hu with ⟨h2, k, h3, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, k, h3, rfl⟩
      · simp [UK.hi] at h1
      · simp [UK.hi] at h1
      · have h4 : k = .last := by by_contra h4; simp [UK.hi, h4] at h1
        subst h4
        have h5 := ((hE true).2 _).1 h3
        rcases units_get.1 hv with ⟨h6, -⟩ | ⟨h6, -⟩ | ⟨h6, k', h7, -⟩
        · omega
        · omega
        · have := (List.getElem?_eq_some_iff.1 h7).1; omega
    | some a =>
      obtain ⟨v', h2, h3, -⟩ := units_next hE hu h1
      rw [hv] at h2
      obtain rfl := Option.some.inj h2
      exact ⟨h3.symm, by simp⟩
  last := by
    intro n u hu hv
    cases h1 : u.hi with
    | none => rfl
    | some a =>
      obtain ⟨v', h2, -⟩ := units_next hE hu h1
      rw [hv] at h2; simp at h2

/-- The kinds of units that the towers of programs use. -/
def allUnits : List UK := .mid :: [Slab.ym, .xp, .yz, .loopS, .loopE, .last].map (UK.slab true) ++
  [Slab.xm, .yp, .xz, .mate, .loopS, .loopE, .blockS, .blockE, .last].map (UK.slab false)

theorem line_mem {l : List Slab} {k : Slab} (h : k ∈ (line l).code) : k ∈ l ∨ k = .mate := by
  by_cases h1 : l = []
  · subst h1; right; simpa [line, Pr.code] using h
  · rw [line_code h1] at h; exact Or.inl h

theorem code_B (h : ℕ) (R : List Rule) : ∀ k ∈ (progB h R).code, k ∈ [Slab.xm, .yp, .xz, .mate, .loopS, .loopE, .blockS, .blockE, .last] := by
  have h1 : ∀ ρ, ∀ k ∈ (block ρ).code, k ∈ [Slab.xm, .yp, .xz, .mate, .loopS, .loopE, .blockS, .blockE, .last] := by
    intro ρ k hk
    have h2 : ∀ k ∈ (rest ρ).code, k ∈ [Slab.xm, .yp, .xz, .mate, .loopS, .loopE, .blockS, .blockE, .last] := by
      intro k hk
      simp only [rest, heart, Pr.code, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with (rfl | hk | rfl) | hk
      · decide
      · rcases line_mem hk with hk | rfl
        · rcases List.mem_append.1 hk with hk | hk <;> rw [(List.mem_replicate.1 hk).2] <;> decide
        · decide
      · decide
      · rcases line_mem hk with hk | rfl
        · rcases List.mem_cons.1 hk with rfl | hk
          · decide
          · rw [(List.mem_replicate.1 hk).2]; decide
        · decide
    unfold block at hk
    split_ifs at hk
    · exact h2 k hk
    · rw [Pr.code, List.mem_append] at hk
      rcases hk with hk | hk
      · rcases line_mem hk with hk | rfl
        · rw [(List.mem_replicate.1 hk).2]; decide
        · decide
      · exact h2 k hk
  induction R with
  | nil =>
    intro k hk
    simp only [progB, final, Pr.code, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | ((rfl | hk | rfl) | hk) | rfl <;> try decide
    · rcases line_mem hk with hk | rfl
      · rw [(List.mem_replicate.1 hk).2]; decide
      · decide
    · rcases line_mem hk with hk | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> decide
      · decide
  | cons ρ R ih =>
    intro k hk
    simp only [progB, Pr.code, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with (rfl | hk | rfl) | hk
    · decide
    · exact h1 ρ k hk
    · decide
    · exact ih k hk

theorem units_all (h : ℕ) (R : List Rule) : ∀ u ∈ units (towers h R), u ∈ allUnits := by
  intro u hu
  unfold units at hu
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hu
  have key : ∀ k ∈ towers h R false, UK.slab false k ∈ allUnits := by
    intro k hk
    have h1 : k ∈ [Slab.xm, .yp, .xz, .mate, .loopS, .loopE, .blockS, .blockE, .last] := by
      rcases List.mem_append.1 hk with hk | hk
      · exact code_B h R k hk
      · rw [List.mem_singleton.1 hk]; decide
    unfold allUnits
    exact List.mem_append_right _ (List.mem_map_of_mem h1)
  rcases hu with ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
  · exact key k hk
  · decide
  · have h1 : towers h R true = [.loopS, .ym, .xp, .loopE, .yz, .last] := rfl
    rw [h1] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### All that has to be checked -/

/-- The checks on one kind of unit: its pictures, Black's table, White's ways. -/
structure Blue.UGood (B : Blue) (u : UK) : Prop where
  own : (B.kit u).u = u
  E : (B.kit u).E = B.be u.lo ++ (B.body u ++ B.ab u.hi)
  len : (B.kit u).len = (B.body u).length
  pic : UOk B.C.g (B.kit u).E (B.body u).length (B.rows u) (B.kit u).zr
  ok : (B.kit u).Ok B.C
  way : ∃ views, (B.kit u).Way B.C B.P views (B.rows u)

/-- All checks on the plan. -/
structure Blue.Good (B : Blue) : Prop where
  ctx : B.C.Ok
  st : B.C.g.s + 1 < B.C.g.t
  tm : B.C.g.t < B.C.g.m
  c : B.C.g.c = (-20, -20)
  be : ∀ a, (B.be a).length = 32
  ab : ∀ a, (B.ab a).length = 32
  ends : ∀ a : Bool, ∀ r ∈ (if a then B.be none else B.ab none), ∀ x < B.C.g.m, cell r x ∈ [0, 1]
  unit : ∀ u ∈ allUnits, B.UGood u
  /-- the game starts at the meeting place, with the queens at home -/
  home : B.P.mid.X = .home ∧ B.P.mid.Y = .home
  start : ∃ i e, (B.kit .mid).tab.get i = some e ∧ e.p = ⟨B.P.mid.k, B.P.mid.l, .home, .home, .meet⟩
  quiet : ∃ i V, (B.kit .mid).views.get i = some V ∧ B.P.mid.Sh B.C.g (B.kit .mid).E V.x V.y ∧
    att V.ls.raw (B.P.mid.st B.C.g (B.kit .mid).E V.x V.y V.ls) true = false ∧
    Inner 3 (B.P.mid.st B.C.g (B.kit .mid).E V.x V.y V.ls).k

namespace Blue
variable {B : Blue} {h : ℕ} {R : List Rule}

theorem Good.pics (G : B.Good) (h : ℕ) (R : List Rule) : B.Pics (units (towers h R)) where
  fit := ⟨G.be, G.ab, fun u hu => (G.unit u (units_all h R u hu)).E, fun u hu => (G.unit u (units_all h R u hu)).len⟩
  chain := units_chain (ended_towers h R)
  ne := by simp [units]
  st := G.st
  tm := G.tm
  c := G.c
  unit := fun u hu => (G.unit u (units_all h R u hu)).pic
  ends := G.ends

/-- The kit of the unit number `n`. -/
def K (B : Blue) (L : List UK) (n : ℕ) : Option Kit := (L[n]?).map B.kit

theorem Good.tower (G : B.Good) (h : ℕ) (R : List Rule) : Tower B.C (towers h R) (B.H (units (towers h R)))
    (B.r0 (units (towers h R))) (B.zs (units (towers h R))) (B.w (units (towers h R))) (B.K (units (towers h R)))
    (fun n => (B.ht (units (towers h R)) n : ℤ)) (idx (towers h R)) := by
  have hP := G.pics h R
  have hE := ended_towers h R
  set L := units (towers h R) with hL
  have get : ∀ n κ, B.K L n = some κ → ∃ u, L[n]? = some u ∧ κ = B.kit u ∧ B.UGood u := by
    intro n κ hκ
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 hκ
    exact ⟨u, h1, rfl, G.unit u (units_all h R u (List.mem_of_getElem? h1))⟩
  have fwd : ∀ n u a, L[n]? = some u → u.hi = some a → ∃ v, L[n + 1]? = some v ∧ v.lo = some a ∧
      (B.ht L (n + 1) : ℤ) = B.ht L n + (B.kit u).len ∧
      ∀ p c, (u.hiL p).big (idx (towers h R) n) c = (v.loL p).big (idx (towers h R) (n + 1)) c := by
    intro n u a hn hu
    obtain ⟨v, h1, h2, h3⟩ := units_next hE hn hu
    refine ⟨v, h1, h2, ?_, h3⟩
    rw [ht_succ hn, hP.fit.len u (List.mem_of_getElem? hn)]; push_cast; rfl
  constructor
  · intro n κ hκ
    obtain ⟨u, h1, rfl, -⟩ := get n κ hκ
    exact site hP h1
  · intro n κ hκ
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    exact h2.ok
  · intro n κ hκ
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    rw [h2.own]; exact idx_in h1
  · intro z
    have hm : L[(towers h R false).length]? = some .mid := units_get.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [(field hP G.ctx.pos hm).low z]; simp
  · intro n κ hκ z hz
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    exact mem_zs.2 ⟨n, u, z.2, h1, hz, rfl⟩
  · intro n κ a hκ ha
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    rw [h2.own] at ha
    obtain ⟨v, h3, h4, h5, h6⟩ := fwd n u a h1 ha
    have h7 := (G.unit v (units_all h R v (List.mem_of_getElem? h3))).own
    refine ⟨B.kit v, by unfold K; rw [h3]; rfl, by rw [h7]; exact h4, h5, ?_⟩
    rw [h7, h2.own]; exact h6
  · intro n κ a hκ ha
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    rw [h2.own] at ha
    cases n with
    | zero => rw [hP.chain.first u h1] at ha; simp at ha
    | succ m =>
      obtain ⟨v, hv⟩ : ∃ v, L[m]? = some v := by
        have := (List.getElem?_eq_some_iff.1 h1).1
        exact ⟨L[m], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨h3, h4⟩ := hP.chain.next m v u hv h1
      obtain ⟨u', h5, h6, h7, h8⟩ := fwd m v a hv (h3.trans ha)
      rw [h1] at h5
      obtain rfl := Option.some.inj h5
      have h9 := (G.unit v (units_all h R v (List.mem_of_getElem? hv))).own
      refine ⟨m, B.kit v, rfl, by unfold K; rw [hv]; rfl, by rw [h9]; exact h3.trans ha, h7, ?_⟩
      rw [h9, h2.own]; exact fun p c => (h8 p c).symm

/-- The first row of the slab number `j` of a tower, seen from the meeting place. -/
def hts (B : Blue) (tw : Bool → List Slab) (up : Bool) (j : ℕ) : ℤ :=
  B.ht (units tw) (if up then (tw false).length + 1 + j else (tw false).length - j)

theorem Good.road (G : B.Good) (h : ℕ) (R : List Rule) : Road B.C B.P (towers h R) (B.H (units (towers h R)))
    (B.r0 (units (towers h R))) (B.zs (units (towers h R))) (B.w (units (towers h R))) (B.K (units (towers h R)))
    (fun n => (B.ht (units (towers h R)) n : ℤ)) (idx (towers h R)) (B.hts (towers h R))
    (B.ht (units (towers h R)) (towers h R false).length) := by
  have hP := G.pics h R
  set tw := towers h R with htw
  have get : ∀ n κ, B.K (units tw) n = some κ → ∃ u, (units tw)[n]? = some u ∧ κ = B.kit u ∧ B.UGood u := by
    intro n κ hκ
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 hκ
    exact ⟨u, h1, rfl, G.unit u (units_all h R u (List.mem_of_getElem? h1))⟩
  constructor
  · intro n κ hκ
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    obtain ⟨views, h3⟩ := h2.way
    exact ⟨views, _, h3, field hP G.ctx.pos h1⟩
  · intro u j hu
    have h1 : ∃ n, (units tw)[n]? = some u ∧ idx tw n = j := by
      cases u with
      | mid =>
        refine ⟨(tw false).length, units_get.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        unfold idx; rw [ite_eq_right (by omega)]; change j = 0 at hu; omega
      | slab up k =>
        change (tw up)[j]? = some k at hu
        have h2 := (List.getElem?_eq_some_iff.1 hu).1
        cases up
        · refine ⟨(tw false).length - 1 - j, units_get.2 (Or.inl ⟨by omega, k, ?_, rfl⟩), ?_⟩
          · rw [show (tw false).length - 1 - ((tw false).length - 1 - j) = j by omega]; exact hu
          · unfold idx; rw [ite_eq_left (by omega)]; omega
        · refine ⟨(tw false).length + 1 + j, units_get.2 (Or.inr (Or.inr ⟨by omega, k, ?_, rfl⟩)), ?_⟩
          · rw [show (tw false).length + 1 + j - (tw false).length - 1 = j by omega]; exact hu
          · unfold idx; rw [ite_eq_right (by omega)]; omega
    obtain ⟨n, h1, h2⟩ := h1
    exact ⟨n, B.kit u, by unfold K; rw [h1]; rfl, (G.unit u (units_all h R u (List.mem_of_getElem? h1))).own, h2⟩
  · intro n κ hκ
    obtain ⟨u, h1, rfl, h2⟩ := get n κ hκ
    have h3 : (B.ht (units tw) (n + 1) : ℤ) = B.ht (units tw) n + (B.kit u).len := by
      rw [ht_succ h1, hP.fit.len u (List.mem_of_getElem? h1)]; push_cast; rfl
    rw [h2.own]
    rcases units_get.1 h1 with ⟨h4, k, h5, rfl⟩ | ⟨h4, rfl⟩ | ⟨h4, k, h5, rfl⟩
    · refine ⟨?_, ?_⟩
      · unfold hts idx
        rw [ite_eq_left h4, ite_eq_right (by simp)]
        congr 2; omega
      · rw [← h3]
        unfold hts idx
        rw [ite_eq_left h4, ite_eq_right (by simp)]
        congr 2; omega
    · subst h4
      exact ⟨rfl, rfl, h3⟩
    · refine ⟨?_, ?_⟩
      · unfold hts idx
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
        congr 2; omega
      · rw [← h3]
        unfold hts idx
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
        congr 2; omega

/-- **White wins exactly if the program stops.** -/
theorem Good.wins_iff (G : B.Good) (hh : 0 < h) (hR : ∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) {n : ℕ} (hn : 0 < n) {b : Board}
    (hb : Real (B.H (units (towers h R))) B.C.g (B.r0 (units (towers h R))) (B.zs (units (towers h R)))
      (B.ht (units (towers h R)) (towers h R false).length) (B.w (units (towers h R)))
      (dist (B.r0 (units (towers h R))) B.C.D (n, 0)) B.P.mid.k B.P.mid.l .home .home b)
    (hq : ¬ InCheck b false) : WhiteWins b ↔ ∃ m, ReflTransGen (Step R) n m ∧ h ∣ m := by
  rw [← mate_iff hh hR hn]
  constructor
  · intro h1
    by_contra h2
    refine (G.tower h R).black G.ctx b h1 ⟨?_, hq⟩
    obtain ⟨i, e, h3, h4⟩ := G.start
    have hm : (units (towers h R))[(towers h R false).length]? = some .mid := units_get.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    refine ⟨(towers h R false).length, B.kit .mid, i, e, by unfold K; rw [hm]; rfl, h3, (n, 0), ?_, ?_⟩
    · rw [h4]
      intro y hy
      obtain rfl := Option.some.inj hy
      exact h2
    · rw [h4]; exact hb
  · rintro ⟨z, h1, h2⟩
    refine (G.road h R).white hR ⟨by rw [G.home.1]; rfl, by rw [G.home.2]; rfl⟩ h1 h2 (.refl) ?_
    change Real _ _ _ _ _ _ _ _ _ B.P.mid.X B.P.mid.Y b
    rw [G.home.1, G.home.2]
    exact hb

end Blue

end InfiniteChess
