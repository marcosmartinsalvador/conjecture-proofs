import conjectures.white_genus.TabStage

/-!
# Tables as numbers, and local checks

`TD` is a table packed into two numbers: `nx t x` (the code after `x` in a row of the type `t`)
and `dn t x` (the shift of the row at the code `x`, plus 16), 5 bits each. The rows of the
system on `ZMod m` get types `ty r`. A *view* says that around every row the types look like a
piece of a fixed pattern `nm : ℕ → ℕ`, of which only the first `L` places matter; so the local
conditions of `IntData` follow from finitely many checks on the pattern (`td_int`). Two
patterns are used: `nmC` (every row has a type of its own; one table for one `m`) and `nmL`
(`N` special rows, all other rows repeat with period 4; one table for all large `m` in one
residue class mod 4).
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

/-- A packed table, with the starts of its long faces and the positions for `OpTab`. -/
structure TD where
  w : ℕ
  k : ℕ
  N : ℕ
  A : ℕ
  B : ℕ
  δ : ℕ
  st : List (ℕ × ℕ)
  Ks : List (List ℕ)

namespace TD

variable (T : TD)

/-- The number of codes. -/
def W : ℕ := T.w + 1 + T.k

/-- The code after `x` in a row of the type `t`. -/
def nx (t x : ℕ) : ℕ := (T.A >>> (5 * (T.W * t + x))) % 32

/-- The shift of the row at the code `x` in a row of the type `t`, plus 16. -/
def dn (t x : ℕ) : ℕ := (T.B >>> (5 * (T.W * t + x))) % 32

end TD

/-- Walk from `x` with `g`; `true` if `target` is met before a step from `stop`. -/
def walk (g : ℕ → ℕ) (stop target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => x == target || (x != stop && walk g stop target f (g x))

theorem walk_spec (g : ℕ → ℕ) (stop target : ℕ) : ∀ f x, walk g stop target f x = true →
    ∃ i : ℕ, g^[i] x = target ∧ ∀ j, j < i → g^[j] x ≠ stop := by
  intro f
  induction f with
  | zero => intro x h; exact absurd h (by simp [walk])
  | succ f ih =>
    intro x h
    unfold walk at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨0, by simpa using h, fun j hj => by omega⟩
    · obtain ⟨i, h3, h4⟩ := ih _ h2
      refine ⟨i + 1, by rw [iterate_succ_apply]; exact h3, fun j hj => ?_⟩
      rcases j with _ | j
      · simpa using h1
      · rw [iterate_succ_apply]; exact h4 j (by omega)

namespace TD

variable (T : TD)

/-- Checks for the types `t < Ty`, each row on its own. -/
def CkRow (Ty : ℕ) : Prop := ∀ t, t < Ty → ∀ x, x < T.W →
  (x = T.w ∨ T.nx t x < T.W) ∧ walk (T.nx t) T.w x (T.W + 1) (T.w - 1) = true ∧
  (T.w < x ∨ x = T.w - 1 ∨ (T.dn t x ≤ x + 16 ∧ x + 16 ≤ T.w + T.dn t x))

/-- The checks around the residues. -/
def CkCol (nm : ℕ → ℕ) (L : ℕ) : Prop := ∀ u, u < L →
  ∀ o, o < T.w + 1 → walk (fun o => o + 16 - T.dn (nm (u + T.w - o)) o) (T.w - 1) o
    (T.w + 2) T.w = true

/-- The check for the pairs residue, mark. -/
def CkDia (nm : ℕ → ℕ) (L : ℕ) : Prop := ∀ u, u < L →
  ∀ c, c < T.k → ∃ o, o < T.w ∧ T.nx (nm (u + T.w - o)) o = T.w + 1 + c

/-- The quadrangle rule between a row of the type `t` and the next row, of the type `t'`,
shifted by `d - 16`, at the code `x`. -/
def QRule (t t' d x : ℕ) : Prop :=
  d ≤ 16 + T.w ∧ 16 ≤ d + T.w ∧
  (x ≤ T.w → d ≤ x + 16 ∧ x + 16 - d ≤ T.w) ∧
  (if x ≤ T.w then x + 16 - d else x) ≠ T.w ∧
  T.nx t' (if x ≤ T.w then x + 16 - d else x) < T.W ∧
  T.nx t' (if x ≤ T.w then x + 16 - d else x) ≠ T.w - 1 ∧
  (T.nx t' (if x ≤ T.w then x + 16 - d else x) ≤ T.w →
    16 ≤ T.nx t' (if x ≤ T.w then x + 16 - d else x) + d ∧
    T.nx t' (if x ≤ T.w then x + 16 - d else x) + d - 16 < T.w) ∧
  T.nx t (if T.nx t' (if x ≤ T.w then x + 16 - d else x) ≤ T.w then
      T.nx t' (if x ≤ T.w then x + 16 - d else x) + d - 16
    else T.nx t' (if x ≤ T.w then x + 16 - d else x)) = x ∧
  T.dn t' (T.nx t' (if x ≤ T.w then x + 16 - d else x)) + d = 32

/-- The check of the quadrangle rule; `ex t x` are the exceptions. -/
def CkQuad (nm : ℕ → ℕ) (L : ℕ) (ex : ℕ → ℕ → Prop) : Prop := ∀ u, u < L → ∀ x, x < T.W →
  x = T.w - 1 ∨ T.QRule (nm (u + T.w)) (nm (u + T.dn (nm (u + T.w)) x + T.w - 16))
    (T.dn (nm (u + T.w)) x) x ∨ ex (nm (u + T.w)) x

instance (Ty : ℕ) : Decidable (T.CkRow Ty) := by unfold CkRow; infer_instance
instance (nm : ℕ → ℕ) (L : ℕ) : Decidable (T.CkCol nm L) := by unfold CkCol; infer_instance
instance (nm : ℕ → ℕ) (L : ℕ) : Decidable (T.CkDia nm L) := by unfold CkDia; infer_instance
instance (t t' d x : ℕ) : Decidable (T.QRule t t' d x) := by unfold QRule; infer_instance
instance (nm : ℕ → ℕ) (L : ℕ) (ex : ℕ → ℕ → Prop) [∀ t x, Decidable (ex t x)] :
    Decidable (T.CkQuad nm L ex) := by unfold CkQuad; infer_instance

end TD

/-- Around every row the types look like a piece of the pattern `nm`. -/
def View {m : ℕ} (ty : ZMod m → ℕ) (nm : ℕ → ℕ) (w L : ℕ) : Prop :=
  ∀ r : ZMod m, ∃ u, u < L ∧ ∀ d, d ≤ 2 * w →
    ty (r + ((d : ℕ) : ZMod m) - ((w : ℕ) : ZMod m)) = nm (u + d)

section

variable {m : ℕ} [NeZero m] {T : TD} {ty : ZMod m → ℕ} {nm : ℕ → ℕ} {L Ty : ℕ}
  {ex : ℕ → ℕ → Prop} {exc : ZMod m → ℕ → Prop}

/-- The step table of the system on `ZMod m`. -/
def TD.nxZ (T : TD) (ty : ZMod m → ℕ) (r : ZMod m) (x : ℕ) : ℕ := T.nx (ty r) x

/-- The shift table of the system on `ZMod m`. -/
def TD.dlZ (T : TD) (ty : ZMod m → ℕ) (r : ZMod m) (x : ℕ) : ℤ := (T.dn (ty r) x : ℤ) - 16

theorem View.at (V : View ty nm T.w L) (r : ZMod m) : ∃ u, u < L ∧ ty r = nm (u + T.w) ∧
    (∀ o, o ≤ T.w → ty (r - ((o : ℕ) : ZMod m)) = nm (u + T.w - o)) ∧
    (∀ d, d ≤ 16 + T.w → 16 ≤ d + T.w →
      ty (r + (((d : ℤ) - 16 : ℤ) : ZMod m)) = nm (u + d + T.w - 16)) := by
  obtain ⟨u, hu, h⟩ := V r
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · have := h T.w (by omega)
    rwa [add_sub_cancel_right] at this
  · intro o ho
    have := h (T.w - o) (by omega)
    rw [show u + T.w - o = u + (T.w - o) by omega, ← this, Nat.cast_sub ho]
    congr 1; ring
  · intro d h1 h2
    have := h (d + T.w - 16) (by omega)
    rw [show u + d + T.w - 16 = u + (d + T.w - 16) by omega, ← this, Nat.cast_sub h2]
    congr 1; push_cast; ring

theorem td_int (hw : 1 ≤ T.w) (hTy : ∀ r, ty r < Ty) (V : View ty nm T.w L)
    (h1 : T.CkRow Ty) (h2 : T.CkCol nm L) (h3 : T.CkQuad nm L ex)
    (hex : ∀ r x, ex (ty r) x → exc r x)
    (hmrk : ∀ c, c < T.k → ∀ r t : ZMod m, ∃ i : ℕ,
      (fun x => x + ((T.dlZ ty x (T.w + 1 + c) : ℤ) : ZMod m))^[i] r = t) :
    IntData T.w T.k (T.nxZ ty) (T.dlZ ty) exc := by
  refine ⟨?_, ?_, ?_, ?_, hmrk, ?_⟩
  · intro r x hx hx2; exact ((h1 _ (hTy r) x hx).1).resolve_left hx2
  · intro r x hx; exact walk_spec _ _ _ _ _ (h1 _ (hTy r) x hx).2.1
  · intro b o ho ho2
    have := (h1 _ (hTy (b - (o : ℕ))) o (by unfold TD.W; omega)).2.2
    unfold TD.dlZ; omega
  · intro b o ho
    obtain ⟨u, hu, -, h5, -⟩ := V.at b
    obtain ⟨i, h6, h7⟩ := walk_spec _ _ _ _ _ (h2 u hu o (by omega))
    -- the two walks agree
    have key : ∀ j, j ≤ i →
        (tCs T.w (T.dlZ ty) b)^[j] T.w =
          (fun o => o + 16 - T.dn (nm (u + T.w - o)) o)^[j] T.w ∧
        (tCs T.w (T.dlZ ty) b)^[j] T.w ≤ T.w := by
      intro j
      induction j with
      | zero => intro _; exact ⟨rfl, le_rfl⟩
      | succ j ih =>
        intro hj
        obtain ⟨h8, h9⟩ := ih (by omega)
        have h10 := h7 j (by omega)
        rw [← h8] at h10
        rw [iterate_succ_apply', iterate_succ_apply', ← h8]
        generalize (tCs T.w (T.dlZ ty) b)^[j] T.w = z at *
        have h11 := (h1 _ (hTy (b - (z : ℕ))) z (by unfold TD.W; omega)).2.2
        have h12 : tCs T.w (T.dlZ ty) b z = z + 16 - T.dn (nm (u + T.w - z)) z := by
          unfold tCs TD.dlZ
          rw [← h5 z h9]; omega
        refine ⟨h12, ?_⟩
        rw [h12, ← h5 z h9]; omega
    refine ⟨i, by rw [(key i le_rfl).1, h6], fun j hj => ?_⟩
    rw [(key j (by omega)).1]; exact h7 j hj
  · intro r x hx hx2 hne
    obtain ⟨u, hu, h4, -, h5⟩ := V.at r
    rcases h3 u hu x hx with h6 | h6 | h6
    · exact absurd h6 hx2
    · rw [← h4] at h6
      set d := T.dn (ty r) x with hd
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h6
      rw [← h5 d g1 g2] at g5 g6 g7 g8 g9
      have hdl : T.dlZ ty r x = (d : ℤ) - 16 := rfl
      set t' := r + (((d : ℤ) - 16 : ℤ) : ZMod m) with ht'
      set x' := if x ≤ T.w then x + 16 - d else x with hx'
      set u' := T.nx (ty t') x' with hu'
      have hW : T.W = T.w + 1 + T.k := rfl
      have a1 : (x ≤ T.w ∧ x' ≤ T.w ∧ (x : ℤ) = x' + ((d : ℤ) - 16)) ∨ (T.w < x ∧ x' = x) := by
        by_cases h : x ≤ T.w
        · left; obtain ⟨g, g'⟩ := g3 h
          rw [hx', ite_eq_left h]; exact ⟨h, g', by omega⟩
        · right; rw [hx', ite_eq_right h]; exact ⟨by omega, rfl⟩
      refine ⟨x', u', if u' ≤ T.w then u' + d - 16 else u', ?_, g4, ?_, ?_, ?_, g6, ?_, ?_, ?_,
        g8, ?_⟩
      · rcases a1 with ⟨_, g, _⟩ | ⟨_, g⟩
        · omega
        · rw [g]; exact hx
      · split_ifs with h
        · have := (g7 h).2; omega
        · rw [hW] at g5; exact g5
      · split_ifs with h
        · have := (g7 h).2; omega
        · omega
      · rw [hW] at g5; exact g5
      · rw [hdl]; exact a1
      · rw [hdl]; rfl
      · rw [hdl]
        by_cases h : u' ≤ T.w
        · left; rw [ite_eq_left h]; have := g7 h; exact ⟨by omega, h, by omega⟩
        · right; rw [ite_eq_right h]; exact ⟨by omega, rfl⟩
      · rw [hdl]; show (T.dn (ty t') u' : ℤ) - 16 = _; omega
    · rw [← h4] at h6; exact absurd (hex r x h6) hne

/-- Every residue is followed by every inside mark. -/
theorem td_dia (V : View ty nm T.w L) (h2 : T.CkDia nm L) (b : ZMod m) (c : ℕ) (hc : c < T.k) :
    ∃ o : ℕ, o < T.w ∧ T.nxZ ty (b - (o : ℕ)) o = T.w + 1 + c := by
  obtain ⟨u, hu, -, h5, -⟩ := V.at b
  obtain ⟨o, h6, h7⟩ := h2 u hu c hc
  refine ⟨o, h6, ?_⟩
  show T.nx (ty (b - (o : ℕ))) o = _
  rw [h5 o (by omega)]; exact h7

/-! ### The two patterns -/

/-- Every row has its own type. -/
def nmC (m : ℕ) (u : ℕ) : ℕ := u % m

theorem viewC (w : ℕ) : View (fun r : ZMod m => r.val) (nmC m) w m := by
  intro r
  refine ⟨(r - ((w : ℕ) : ZMod m)).val, ZMod.val_lt _, fun d _ => ?_⟩
  show (r + ((d : ℕ) : ZMod m) - ((w : ℕ) : ZMod m)).val = _
  unfold nmC
  rw [show r + ((d : ℕ) : ZMod m) - ((w : ℕ) : ZMod m) = (r - ((w : ℕ) : ZMod m)) + (d : ℕ) by ring,
    ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

/-- `N` special rows, then period 4. -/
def tyL (N : ℕ) {m : ℕ} (r : ZMod m) : ℕ := if r.val < N then r.val else N + (r.val - N) % 4

/-- The line with the special rows at the places `S, …, S + N - 1`. -/
def nmL (S N : ℕ) (u : ℕ) : ℕ :=
  if u < S then N + u % 4 else if u < S + N then u - S else N + (u - S - N) % 4

omit [NeZero m] in
theorem tyL_lt (N : ℕ) (r : ZMod m) : tyL N r < N + 4 := by
  unfold tyL; split_ifs <;> omega

/-- The place `u` of the line is the row `u - S`. -/
theorem tyL_line {S N : ℕ} (hS : S % 4 = 0) (hN : m % 4 = N % 4) (hm : N + S ≤ m) {u : ℕ}
    (hu : u < S + m) : tyL N (((u : ℕ) : ZMod m) - ((S : ℕ) : ZMod m)) = nmL S N u := by
  by_cases h : u < S
  · have h1 : ((u : ℕ) : ZMod m) - ((S : ℕ) : ZMod m) = ((u + m - S : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    rw [h1]
    unfold tyL nmL
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_left h]
    omega
  · have h1 : ((u : ℕ) : ZMod m) - ((S : ℕ) : ZMod m) = ((u - S : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (by omega)]
    rw [h1]
    unfold tyL nmL
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ite_eq_right h]
    split_ifs <;> omega

theorem viewL {w S N : ℕ} (hS : S % 4 = 0) (hN : m % 4 = N % 4) (hSw : 2 * w ≤ S)
    (hm : N + S ≤ m) : View (tyL N (m := m)) (nmL S N) w (S + N + 4) := by
  intro r
  have hv := ZMod.val_lt r
  have hr := ZMod.natCast_zmod_val r
  -- it is enough to find a place `u` such that the types agree
  have key : ∀ u, u + 2 * w < S + m → ((u + w : ℕ) : ZMod m) - ((S : ℕ) : ZMod m) = r →
      ∀ d, d ≤ 2 * w → tyL N (r + ((d : ℕ) : ZMod m) - ((w : ℕ) : ZMod m)) = nmL S N (u + d) := by
    intro u hu hur d hd
    rw [← tyL_line hS hN hm (u := u + d) (by omega), ← hur]
    congr 1; push_cast; ring
  by_cases h1 : r.val + w < m
  · by_cases h2 : r.val < N + w + 4
    · refine ⟨r.val + S - w, by omega, key _ (by omega) ?_⟩
      rw [show r.val + S - w + w = r.val + S by omega]; push_cast; rw [hr]; ring
    · -- everything is periodic here
      have h3 : ∀ d, d ≤ 2 * w → r + ((d : ℕ) : ZMod m) - ((w : ℕ) : ZMod m) =
          ((r.val + d - w : ℕ) : ZMod m) := by
        intro d hd
        rw [Nat.cast_sub (by omega)]; push_cast; rw [hr]
      refine ⟨S + N + (r.val - N - w) % 4, by omega, fun d hd => ?_⟩
      rw [h3 d hd]
      unfold tyL nmL
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · refine ⟨r.val + S - w - m, by omega, key _ (by omega) ?_⟩
    rw [show r.val + S - w - m + w = r.val + S - m by omega, Nat.cast_sub (by omega)]
    push_cast; rw [hr, ZMod.natCast_self]; ring

end

end WhiteGenus
