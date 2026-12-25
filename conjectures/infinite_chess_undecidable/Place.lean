import conjectures.infinite_chess_undecidable.Pic

/-!
# A position seen in a window, and the same position on the whole board

`H` is the board at the start, without the queens and Black's king. A position is `H` with a short list of changes
and two queens; `view` is what a window shows of it. `Rel` says that the two belong together.
-/

namespace InfiniteChess

/-- The codes that may stand in pictures and lists, `6` for Black's king and `13` for a white queen. -/
def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 9, 10, 13]

/-- The board `H` shows the picture `E`, `m` squares wide, from row `h` on. -/
def Fits (H : Board) (E : Pic) (m : ℕ) (h : ℤ) : Prop :=
  ∀ x y : ℕ, x < m → y < E.length → H ((x : ℤ), (y : ℤ) + h) = dec (E.sq x y)

/-- Only pieces that may stand in pictures. -/
def Clean (E : Pic) : Prop := ∀ x y, E.sq x y ∈ codes

/-- The board at the start: White's king, knights and pawns, Black without his king. -/
structure Plain (H : Board) : Prop where
  king : ∀ q, H q ≠ some (false, .king)
  queen : ∀ q, H q ≠ some (true, .queen)
  kinds : ∀ q k, H q = some (true, k) → k = .king ∨ k = .queen ∨ k = .knight ∨ k = .pawn

/-- The world without queens; no queen may stand on the squares of `gap`. -/
def wld (H : Board) (gap : Square → Prop) : World := ⟨H, fun q => H q = none ∧ ¬ gap q, fun _ h => h.1⟩

/-- `H` with the changes `l` and queens on `A` and `B`. -/
def brd (H : Board) (h : ℤ) (l : Dif) (A B : Option Square) : Board := fun q =>
  if A = some q ∨ B = some q then some (true, .queen) else match l.look h q with
    | some c => dec c
    | none => H q

/-- The square of a queen that stands outside of the window. -/
def farOf (s : ℕ) (p : Square) : Option Square := if s ≠ 0 ∧ s < 100 then some p else none

/-- What the window shows. -/
def view (E : Pic) (x y : ℕ) (l : Dif) (k : ℕ × ℕ) (a b u : ℕ) : St :=
  ⟨Dif.puts x y (E.win x y) ((k.1, k.2, 6) :: l), (k.2 - y) * 32 + (k.1 - x), a, b, u⟩

/-- The list may be used in the window `(x, y)`. -/
def Dif.Ok (x y : ℕ) (l : Dif) (k : ℕ × ℕ) : Prop :=
  Dif.In x y ((k.1, k.2, 6) :: l) ∧ ∀ d ∈ l, d.2.2 ∈ codes ∧ d.2.2 ≠ 6

instance (x y : ℕ) (l : Dif) (k : ℕ × ℕ) : Decidable (l.Ok x y k) := by unfold Dif.Ok; infer_instance

variable {H : Board} {gap : Square → Prop} {E : Pic} {m x y : ℕ} {h : ℤ} {l : Dif} {k : ℕ × ℕ} {L : Lines}

theorem Dif.Ok.codes {l : Dif} (hl : l.Ok x y k) : ∀ d ∈ (k.1, k.2, 6) :: l, d.2.2 ∈ codes := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · simp [InfiniteChess.codes]
  · exact (hl.2 d hd).1

/-- A square that the list changes lies in the window, away from the border. -/
theorem Dif.In.square {l : Dif} (hl : l.In x y) {q : Square} {c : ℕ} (hq : l.look h q = some c) :
    ∃ i < 1024, Inner 1 i ∧ pos (corner h x y) i = q := by
  obtain ⟨d, hd, rfl, -⟩ := Dif.look_mem hq
  obtain ⟨h1, h2, h3, h4, -⟩ := hl d hd
  have hi : Inner 1 ((d.2.1 - y) * 32 + (d.1 - x)) := by unfold Inner; omega
  refine ⟨_, hi.lt, hi, ?_⟩
  rw [pos_corner, Prod.mk.injEq]
  constructor
  · congr 1; omega
  · congr 2; omega

section
variable (hF : Fits H E m h) (hm : x + 32 ≤ m) (hy : y + 32 ≤ E.length) (hE : Clean E)
  (hl : l.Ok x y k)
include hF hm hy hE hl

omit hE hl in
theorem Fits.at {i : ℕ} (hi : i < 1024) : H (pos (corner h x y) i) = dec (E.sq (x + i % 32) (y + i / 32)) := by
  rw [pos_corner]; exact hF _ _ (by omega) (by omega)

omit hF hm hy hE in
/-- The square `i` of the window. -/
theorem view_cell {a b u i : ℕ} (hi : i < 1024) : cell (view E x y l k a b u).w i =
    (Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i)).getD (if ¬ Inner 1 i ∧ E.sq (x + i % 32) (y + i / 32) = 0 then 8
      else E.sq (x + i % 32) (y + i / 32)) := by
  rw [view, Dif.cell_puts hl.1 hi, Pic.cell_win _ _ _ hi]

omit hE in
/-- The window and the list tell the same. -/
theorem view_dec {a b u i : ℕ} (hi : i < 1024) (h8 : cell (view E x y l k a b u).w i ≠ 8) :
    (match Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i) with
      | some c => dec c
      | none => H (pos (corner h x y) i)) = dec (cell (view E x y l k a b u).w i) := by
  rw [view_cell (h := h) hl hi] at h8 ⊢
  cases e : Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i) with
  | some c => rfl
  | none =>
    rw [e, Option.getD_none] at h8
    simp only [Option.getD_none]
    rw [hF.at hm hy hi]
    split_ifs at h8 ⊢ with h1
    · exact absurd rfl h8
    · rfl

omit hF hm hy hE in
theorem view_out {a b u : ℕ} {q : Square} (hq : ∀ i < 1024, cell (view E x y l k a b u).w i ≠ 8 → pos (corner h x y) i ≠ q) :
    Dif.look h ((k.1, k.2, 6) :: l) q = none := by
  cases e : Dif.look h ((k.1, k.2, 6) :: l) q with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨i, hi, h1, h2⟩ := hl.1.square e
    refine hq i hi ?_ h2
    rw [view_cell (h := h) hl hi, h2, e, Option.getD_some]
    obtain ⟨d, hd, -, h3⟩ := Dif.look_mem e
    have := hl.codes d hd
    rw [h3] at this
    rintro rfl
    revert this; decide

omit hE in
/-- **From the window to the board.** The window and the squares of the queens determine the board. -/
theorem board_eq {qa qb pa pb : Square} {a b u : ℕ} {β : Board}
    (hR : Rel (wld H gap) L (corner h x y) qa qb (view E x y l k a b u) β pa pb) :
    β = brd H h ((k.1, k.2, 6) :: l) (farOf a pa) (farOf b pb) := by
  have key : ∀ s p, farOf s p = none ∨ (s ≠ 0 ∧ s < 100 ∧ farOf s p = some p) := by
    intro s p; unfold farOf; split_ifs with h1
    · exact Or.inr ⟨h1.1, h1.2, rfl⟩
    · exact Or.inl rfl
  funext q
  by_cases hq : ∃ i < 1024, cell (view E x y l k a b u).w i ≠ 8 ∧ pos (corner h x y) i = q
  · obtain ⟨i, hi, h8, rfl⟩ := hq
    rw [hR.win i hi h8, ← view_dec hF hm hy hl hi h8, brd, ite_eq_right]
    rintro (h1 | h1)
    · rcases key a pa with h2 | ⟨h2, h3, h4⟩
      · rw [h2] at h1; simp at h1
      · rw [h4] at h1; exact (hR.sa h2).far h3 i hi h8 (Option.some.inj h1).symm
    · rcases key b pb with h2 | ⟨h2, h3, h4⟩
      · rw [h2] at h1; simp at h1
      · rw [h4] at h1; exact (hR.sb h2).far h3 i hi h8 (Option.some.inj h1).symm
  · have hq' : ∀ i < 1024, cell (view E x y l k a b u).w i ≠ 8 → pos (corner h x y) i ≠ q :=
      fun i hi h8 e => hq ⟨i, hi, h8, e⟩
    have h0 := view_out hl hq'
    have at_far : ∀ s p, Slot (wld H gap) L (corner h x y) (view E x y l k a b u).w β s p → s ≠ 0 → q = p →
        farOf s p = some q := by
      intro s p hs h1 e
      subst e
      unfold farOf
      rw [ite_eq_left]
      refine ⟨h1, ?_⟩
      by_contra h2
      obtain ⟨h3, h4, h5⟩ := hs.at_ (by omega)
      exact hq' _ h3.lt (by rw [h5]; norm_num) h4.symm
    unfold brd
    by_cases h1 : a ≠ 0 ∧ q = pa
    · rw [ite_eq_left (Or.inl (at_far a pa (hR.sa h1.1) h1.1 h1.2)), h1.2]; exact (hR.sa h1.1).queen
    by_cases h2 : b ≠ 0 ∧ q = pb
    · rw [ite_eq_left (Or.inr (at_far b pb (hR.sb h2.1) h2.1 h2.2)), h2.2]; exact (hR.sb h2.1).queen
    rw [hR.out q hq' h1 h2, h0, ite_eq_right]
    · rfl
    rintro (h3 | h3)
    · rcases key a pa with h4 | ⟨h4, -, h5⟩
      · rw [h4] at h3; simp at h3
      · rw [h5] at h3; exact h1 ⟨h4, (Option.some.inj h3).symm⟩
    · rcases key b pb with h4 | ⟨h4, -, h5⟩
      · rw [h4] at h3; simp at h3
      · rw [h5] at h3; exact h2 ⟨h4, (Option.some.inj h3).symm⟩

end

/-- The number `s` tells truly where the queen on `p` stands: 0 taken; `100 + i` in the window; else outside. -/
def Stands (W : World) (L : Lines) (o : Square) (h : ℤ) (l : Dif) (s : ℕ) (p : Square) : Prop :=
  s = 0 ∨ (100 ≤ s ∧ Inner 1 (s - 100) ∧ p = pos o (s - 100) ∧ l.look h p = some 13) ∨
    (s ≠ 0 ∧ s < 100 ∧ W.Z p ∧ (∀ i, Inner 1 i → pos o i ≠ p) ∧ (s = 1 → ∀ l ∈ L, ¬ onLine W o l p) ∧
      (2 ≤ s → ∃ l, L[s - 2]? = some l ∧ onLine W o l p))

/-- What the lines of a window must be. -/
structure Lined (W : World) (L : Lines) (o : Square) : Prop where
  good : Good L
  start : ∀ l ∈ L, W.Z (pos o l.1)
  ends : ∀ l ∈ L, Ends W o l

/-- **From the board to the window.** -/
theorem view_rel (hF : Fits H E m h) (hm : x + 32 ≤ m) (hy : y + 32 ≤ E.length) (hE : Clean E) (hH : Plain H)
    (hl : l.Ok x y k) (hL : Lined (wld H gap) L (corner h x y)) {pa pb : Square} {a b : ℕ}
    (ha : Stands (wld H gap) L (corner h x y) h ((k.1, k.2, 6) :: l) a pa)
    (hb : Stands (wld H gap) L (corner h x y) h ((k.1, k.2, 6) :: l) b pb)
    (hq : ∀ q, l.look h q = some 13 → (100 ≤ a ∧ q = pa) ∨ (100 ≤ b ∧ q = pb))
    (hne : a ≠ 0 → b ≠ 0 → pa ≠ pb) :
    Rel (wld H gap) L (corner h x y) pa pb (view E x y l k a b 0)
      (brd H h ((k.1, k.2, 6) :: l) (farOf a pa) (farOf b pb)) pa pb := by
  have key : ∀ s p q, farOf s p = some q → s ≠ 0 ∧ s < 100 ∧ q = p := by
    intro s p q; unfold farOf; split_ifs with h1
    · intro h2; exact ⟨h1.1, h1.2, (Option.some.inj h2).symm⟩
    · simp
  -- a queen outside stands neither in the window nor on its border
  have hfar : ∀ s p, Stands (wld H gap) L (corner h x y) h ((k.1, k.2, 6) :: l) s p → s ≠ 0 → s < 100 →
      ∀ i < 1024, cell (view E x y l k a b 0).w i ≠ 8 → pos (corner h x y) i ≠ p := by
    rintro s p (h1 | ⟨h1, -⟩ | ⟨-, -, hz, h3, -⟩) h0 h2 i hi h8 rfl
    · exact h0 h1
    · omega
    · by_cases h4 : Inner 1 i
      · exact h3 i h4 rfl
      · refine h8 ?_
        rw [view_cell (h := h) hl hi]
        have h5 : Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i) = none := by
          cases e : Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i) with
          | none => rfl
          | some c =>
            obtain ⟨j, hj, h6, h7⟩ := hl.1.square e
            rw [pos_inj h7] at h6; exact absurd h6 h4
        rw [h5, Option.getD_none, ite_eq_left]
        refine ⟨h4, ?_⟩
        have h6 : H (pos (corner h x y) i) = none := hz.1
        rw [hF.at hm hy hi] at h6
        rcases dec_none h6 with h7 | h7
        · exact h7
        · have := hE (x + i % 32) (y + i / 32)
          rw [h7] at this; exact absurd this (by decide)
  have hfarA := hfar a pa ha
  have hfarB := hfar b pb hb
  have hkin : Inner 1 ((k.2 - y) * 32 + (k.1 - x)) := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hl.1 (k.1, k.2, 6) (by simp)
    simp only at h1 h2 h3 h4
    unfold Inner; omega
  have hkpos : pos (corner h x y) ((k.2 - y) * 32 + (k.1 - x)) = ((k.1 : ℤ), (k.2 : ℤ) + h) := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hl.1 (k.1, k.2, 6) (by simp)
    simp only at h1 h2 h3 h4
    rw [pos_corner, Prod.mk.injEq]
    constructor
    · congr 1; omega
    · congr 2; omega
  have hkc : cell (view E x y l k a b 0).w ((k.2 - y) * 32 + (k.1 - x)) = 6 := by
    rw [view_cell (h := h) hl hkin.lt, hkpos]
    simp [Dif.look]
  -- the board in the window
  have hwin : ∀ i < 1024, cell (view E x y l k a b 0).w i ≠ 8 →
      brd H h ((k.1, k.2, 6) :: l) (farOf a pa) (farOf b pb) (pos (corner h x y) i) =
        dec (cell (view E x y l k a b 0).w i) := by
    intro i hi h8
    rw [← view_dec hF hm hy hl hi h8, brd, ite_eq_right]
    rintro (h1 | h1)
    · obtain ⟨h2, h3, h4⟩ := key _ _ _ h1; exact hfarA h2 h3 i hi h8 h4
    · obtain ⟨h2, h3, h4⟩ := key _ _ _ h1; exact hfarB h2 h3 i hi h8 h4
  have hinner : ∀ i < 1024, Inner 1 i → cell (view E x y l k a b 0).w i ≠ 8 := by
    intro i hi h1
    rw [view_cell (h := h) hl hi]
    cases e : Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i) with
    | none =>
      rw [Option.getD_none, ite_eq_right (by tauto)]
      intro h2
      have := hE (x + i % 32) (y + i / 32)
      rw [h2] at this; exact absurd this (by decide)
    | some c =>
      rw [Option.getD_some]
      obtain ⟨d, hd, -, h3⟩ := Dif.look_mem e
      have := hl.codes d hd
      rw [h3] at this
      rintro rfl; revert this; decide
  have hlk : ∀ q l', l' ∈ L → onLine (wld H gap) (corner h x y) l' q → Dif.look h ((k.1, k.2, 6) :: l) q = none := by
    intro q l' hl' h1
    cases e : Dif.look h ((k.1, k.2, 6) :: l) q with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨j, hj, h6, rfl⟩ := hl.1.square e
      have h7 := ext_window (hL.good.leaves l' hl') hj h1
      exact h7.2 h6
  have hslot : ∀ s p, Stands (wld H gap) L (corner h x y) h ((k.1, k.2, 6) :: l) s p → s ≠ 0 →
      (farOf s p = some p → brd H h ((k.1, k.2, 6) :: l) (farOf a pa) (farOf b pb) p = some (true, .queen)) →
      Slot (wld H gap) L (corner h x y) (view E x y l k a b 0).w
        (brd H h ((k.1, k.2, 6) :: l) (farOf a pa) (farOf b pb)) s p := by
    intro s p hs h0 hA
    have h100 : 100 ≤ s → Inner 1 (s - 100) ∧ p = pos (corner h x y) (s - 100) ∧
        cell (view E x y l k a b 0).w (s - 100) = 13 := by
      intro h1
      rcases hs with h2 | ⟨-, h2, h3, h4⟩ | ⟨-, h2, -⟩
      · exact absurd h2 h0
      · refine ⟨h2, h3, ?_⟩
        rw [view_cell (h := h) hl h2.lt, ← h3, h4]; rfl
      · omega
    refine ⟨?_, fun h1 => hfar s p hs h0 h1, ?_, ?_, h100⟩
    · rcases Nat.lt_or_ge s 100 with h1 | h1
      · exact hA (by unfold farOf; rw [ite_eq_left ⟨h0, h1⟩])
      · obtain ⟨h2, h3, h4⟩ := h100 h1
        rw [h3, hwin _ h2.lt (by rw [h4]; norm_num), h4]; rfl
    · rcases hs with h2 | ⟨h2, -⟩ | ⟨-, -, -, -, h2, -⟩
      · exact absurd h2 h0
      · intro h1; omega
      · exact h2
    · rcases hs with h2 | ⟨h2, -⟩ | ⟨-, -, -, -, -, h2⟩
      · exact absurd h2 h0
      · intro h1 h3; omega
      · exact fun h1 _ => h2 h1
  have hzz : ∀ s p, Stands (wld H gap) L (corner h x y) h ((k.1, k.2, 6) :: l) s p → s ≠ 0 → s < 100 →
      (wld H gap).Z p := by
    rintro s p (h1 | ⟨h1, -⟩ | ⟨-, -, hz, -⟩) h0 h2
    · exact absurd h1 h0
    · omega
    · exact hz
  have hZ : ∀ q, (wld H gap).Z q → H q = none := fun q h => h.1
  refine
    { win := hwin
      border := ?_
      inner := hinner
      start := ?_
      ext := ?_
      king := ?_
      kinds := ?_
      queens := ?_
      sa := fun h0 => hslot a pa ha h0 fun h1 => by unfold brd; rw [ite_eq_left (Or.inl h1)]
      sb := fun h0 => hslot b pb hb h0 fun h1 => by unfold brd; rw [ite_eq_left (Or.inr h1)]
      ne := hne
      out := ?_
      ends := hL.ends
      za := hzz a pa ha
      zb := hzz b pb hb
      t0 := fun _ => ⟨rfl, rfl⟩
      t1 := fun h => by simp [view] at h
      t2 := fun h => by simp [view] at h }
  · intro i hi h1
    rw [view_cell (h := h) hl hi]
    cases e : Dif.look h ((k.1, k.2, 6) :: l) (pos (corner h x y) i) with
    | none =>
      rw [Option.getD_none]
      split_ifs with h2
      · norm_num
      · tauto
    | some c =>
      obtain ⟨j, hj, h6, h7⟩ := hl.1.square e
      rw [pos_inj h7] at h6; exact absurd h6 h1
  · intro l' hl'
    obtain ⟨h1, -, h2, -⟩ := hL.good.leaves l' hl'
    have h3 := hL.start l' hl'
    rw [view_cell (h := h) hl h1, hlk _ l' hl' ⟨0, by simp, fun m hm => by
      obtain rfl : m = 0 := by omega
      simpa using h3⟩, Option.getD_none, ite_eq_left]
    refine ⟨h2, ?_⟩
    have h6 := hZ _ h3
    rw [hF.at hm hy h1] at h6
    rcases dec_none h6 with h7 | h7
    · exact h7
    · have := hE (x + l'.1 % 32) (y + l'.1 / 32)
      rw [h7] at this; exact absurd this (by decide)
  · intro l' hl' q h1
    unfold brd
    split_ifs with h2
    · exact Or.inr rfl
    · left; rw [hlk q l' hl' h1]; exact hZ q h1.z
  · intro q
    constructor
    · intro h1
      unfold brd at h1
      split_ifs at h1 with h2
      · simp at h1
      cases e : Dif.look h ((k.1, k.2, 6) :: l) q with
      | none => rw [e] at h1; exact absurd h1 (hH.king q)
      | some c =>
        rw [e] at h1
        obtain ⟨d, hd, h3, h4⟩ := Dif.look_mem e
        have h5 : c = 6 := by
          have h6 := hl.codes d hd
          rw [h4] at h6
          simp only at h1
          simp only [codes, List.mem_cons, List.not_mem_nil, or_false] at h6
          rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dec] at h1 ⊢
        rcases List.mem_cons.1 hd with rfl | hd
        · rw [h3]; exact hkpos.symm
        · exact absurd (h4.trans h5) (hl.2 d hd).2
    · rintro rfl
      change brd _ _ _ _ _ (pos (corner h x y) ((k.2 - y) * 32 + (k.1 - x))) = _
      rw [hwin _ hkin.lt (by rw [hkc]; norm_num), hkc]; rfl
  · intro q kd h1
    unfold brd at h1
    split_ifs at h1 with h2
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h1; exact Or.inr (Or.inl h1.symm)
    · cases e : Dif.look h ((k.1, k.2, 6) :: l) q with
      | none => rw [e] at h1; exact hH.kinds q kd h1
      | some c =>
        rw [e] at h1
        obtain ⟨d, hd, -, h4⟩ := Dif.look_mem e
        have h6 := hl.codes d hd
        rw [h4] at h6
        simp only at h1
        simp only [codes, List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dec] at h1 <;> simp [← h1]
  · intro q h1
    unfold brd at h1
    split_ifs at h1 with h2
    · rcases h2 with h2 | h2
      · obtain ⟨h3, -, h4⟩ := key _ _ _ h2; exact Or.inl ⟨h3, h4⟩
      · obtain ⟨h3, -, h4⟩ := key _ _ _ h2; exact Or.inr ⟨h3, h4⟩
    · cases e : Dif.look h ((k.1, k.2, 6) :: l) q with
      | none => rw [e] at h1; exact absurd h1 (hH.queen q)
      | some c =>
        rw [e] at h1
        have h5 : c = 13 := dec_queen h1
        subst h5
        have h6 : l.look h q = some 13 := by
          simp only [Dif.look] at e
          split_ifs at e with h7
          · simp at e
          · exact e
        rcases hq q h6 with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · exact Or.inl ⟨by change a ≠ 0; omega, h8⟩
        · exact Or.inr ⟨by change b ≠ 0; omega, h8⟩
  · intro q h1 h2 h3
    unfold brd
    rw [view_out hl h1, ite_eq_right]
    · rfl
    rintro (h4 | h4)
    · obtain ⟨h5, -, h6⟩ := key _ _ _ h4; exact h2 ⟨h5, h6⟩
    · obtain ⟨h5, -, h6⟩ := key _ _ _ h4; exact h3 ⟨h5, h6⟩

end InfiniteChess
