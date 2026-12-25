import conjectures.infinite_chess_undecidable.Floor

/-!
# The test of a picture in parts

`picOk` needs too much memory for a big floor when the kernel does it in one piece. Here the rows are tested in
parts (`tameP`, one theorem for some fifty rows) and put together (`tameP_app`, `picF_spec`).
-/

namespace InfiniteChess

theorem tameR_app {g : Geo} {f : ℕ → ℕ} {h M : ℕ} {rows : List (Bool × ℕ × ℕ)} {H2 : List (List ℕ)} :
    ∀ (H1 : List (List ℕ)) (y : ℕ) (R : List ℕ), tameR g f h M rows y R H1 = true →
    tameR g f h M rows (y + H1.length) (R.drop H1.length) H2 = true → tameR g f h M rows y R (H1 ++ H2) = true := by
  intro H1
  induction H1 with
  | nil => intro y R _ h2; simpa using h2
  | cons a H1 ih =>
    intro y R h1 h2
    cases R with
    | nil => simp [tameR]
    | cons r R =>
      rw [List.cons_append]
      unfold tameR at h1 ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, h1.2.1, ih (y + 1) R h1.2.2 ?_⟩
      rw [List.length_cons, List.drop_succ_cons] at h2
      rwa [show y + 1 + H1.length = y + (H1.length + 1) by omega]

/-- The rows from number `y` on, as many as `H` has. -/
def tameP (g : Geo) (E : Pic) (T : Tr ℕ) (rows : List (Bool × ℕ × ℕ)) (y : ℕ) (H : List (List ℕ)) : Bool :=
  tameR g (fun y => (T.get y).getD 0) E.length (ones g.m) rows y (E.drop y) H

theorem tameP_app {g : Geo} {E : Pic} {T : Tr ℕ} {rows : List (Bool × ℕ × ℕ)} {y : ℕ} (n : ℕ) {H1 H2 : List (List ℕ)}
    (hn : H1.length = n) (h1 : tameP g E T rows y H1 = true) (h2 : tameP g E T rows (y + n) H2 = true) :
    tameP g E T rows y (H1 ++ H2) = true := by
  subst hn
  refine tameR_app H1 y _ h1 ?_
  rw [List.drop_drop]
  exact h2

/-- The checks on the picture without the black pieces. -/
def picF (g : Geo) (E : Pic) (T : Tr ℕ) (len : ℕ) (rows : List (Bool × ℕ × ℕ)) (zr : List (Bool × ℕ))
    (H : List (List ℕ)) : Bool :=
  (E.all fun r => r < 16 ^ g.m && (badC (ones g.m) r == 0 && (cell r g.s == 0 && cell r g.t == 0))) &&
  (T.same 0 E && ((len ≤ H.length ∧ len + 32 ≤ E.length : Bool) &&
  ((rows.all fun r => (64 ≤ r.2.1 ∧ r.2.1 < len : Bool) && (List.range g.m).all fun a =>
    !(if r.1 then a ≤ r.2.2 else r.2.2 ≤ a : Bool) || (E.sq a r.2.1 == 0 && E.sq a (r.2.1 + 1) != 1)) &&
  zr.all fun z => (64 ≤ z.2 ∧ z.2 < len : Bool))))

theorem picF_spec {g : Geo} {E : Pic} {T : Tr ℕ} {len : ℕ} {rows : List (Bool × ℕ × ℕ)} {zr : List (Bool × ℕ)}
    {H : List (List ℕ)} (h : picF g E T len rows zr H = true) (h' : tameP g E T rows 32 H = true) :
    UOk g E len rows zr := by
  refine picOk_spec (T := T) (H := H) ?_
  unfold picF at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  unfold picOk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨h.1, h.2.1, h.2.2.1, h', h.2.2.2⟩

end InfiniteChess
