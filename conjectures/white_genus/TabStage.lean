import conjectures.white_genus.Colour
import conjectures.white_genus.Stage

/-!
# From tables with long faces to stages

`FaceTab`: the faces `f < F` of a table system, each with `δ + 2` corners, written with rows
`r f j` and codes `c f j` (the face goes through the symbol with the code `c f j` in the row
`r f j`, takes the step of that row to the next symbol, and changes to the row `r f (j + 1)`).
`OpTab`: what is needed to use up these faces with new rows, in terms of codes.
`tab_stage`, `tab_ready`: these give `Stage` and `OpReady` for `tabSys`.
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

/-- The symbol with the code `x` in the row `r`, marks as numbers. -/
def tSym {m : ℕ} (w : ℕ) (r : ZMod m) (x : ℕ) : ZMod m ⊕ ℕ :=
  if x ≤ w then .inl (r + (x : ℕ)) else .inr (x - (w + 1))

/-- The long faces of a table system. -/
structure FaceTab {m : ℕ} (w k δ F : ℕ) (nx : ZMod m → ℕ → ℕ) (dl : ZMod m → ℕ → ℤ)
    (r : ℕ → ℕ → ZMod m) (c : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ f, f < F → ∀ j, j < δ + 2 → c f j < w + 1 + k ∧ c f j ≠ w
  per : ∀ f, f < F → r f (δ + 2) = r f 0 ∧ c f (δ + 2) = c f 0
  lnk : ∀ f, f < F → ∀ j, j < δ + 2 → nx (r f j) (c f j) ≠ w - 1 ∧
    r f (j + 1) = r f j + ((dl (r f j) (nx (r f j) (c f j)) : ℤ) : ZMod m) ∧
    ((nx (r f j) (c f j) ≤ w ∧ c f (j + 1) ≤ w ∧
        (nx (r f j) (c f j) : ℤ) = c f (j + 1) + dl (r f j) (nx (r f j) (c f j))) ∨
      (w < c f (j + 1) ∧ nx (r f j) (c f j) = c f (j + 1)))

/-- The corners of the long faces. -/
def fExc {m : ℕ} (δ F : ℕ) (nx : ZMod m → ℕ → ℕ) (r : ℕ → ℕ → ZMod m) (c : ℕ → ℕ → ℕ)
    (t : ZMod m) (x : ℕ) : Prop :=
  ∃ f, f < F ∧ ∃ j, j < δ + 2 ∧ t = r f j ∧ x = nx (r f j) (c f j)

/-- What is needed to use up the long faces; `K f j` is the position of the `j`-th symbol of
the face `f` in the row `r f 0`, counted from the symbol number `0`. -/
structure OpTab {m : ℕ} (w k δ F : ℕ) (nx : ZMod m → ℕ → ℕ)
    (r : ℕ → ℕ → ZMod m) (c : ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) : Prop where
  inj : ∀ f, f < F → ∀ i j, i < δ + 2 → j < δ + 2 →
    tSym w (r f i) (c f i) = tSym w (r f j) (c f j) → i = j
  own : ∀ f, f < F → ∀ f', f' < F → ∀ j, j < δ + 2 → r f' j = r f 0 → f' = f ∧ j = 0
  disj : ∀ f, f < F → ∀ f', f' < F → ∀ j, j < δ + 2 → ∀ j', j' < δ + 2 →
    r f j = r f' j' →
    tSym w (r f (j + 1)) (c f (j + 1)) = tSym w (r f' (j' + 1)) (c f' (j' + 1)) → f = f'
  bare : ∀ f, f < F → ¬ (c f 0 ≤ w ∧ w < c f 1)
  pos : ∀ f, f < F → ∀ j, 2 ≤ j → j ≤ δ + 1 → 0 < K f j ∧ K f j < w + 1 + k ∧
    (∀ i, i < K f j → (nx (r f 0))^[i] (c f 0) ≠ w) ∧
    tSym w (r f 0) ((nx (r f 0))^[K f j] (c f 0)) = tSym w (r f j) (c f j)
  par : ∀ f, f < F → ∀ j, 2 ≤ j → j ≤ δ + 1 → (K f j + dcnt δ (K f) (K f j)) % 2 = 0
  sep : ∀ f, f < F → ∀ j, 2 ≤ j → j ≤ δ + 1 → ∀ i, 2 ≤ i → i ≤ δ + 1 → K f i ≠ K f j + 1
  dst : ∀ f, f < F → ∀ j, 2 ≤ j → j ≤ δ + 1 → ∀ i, 2 ≤ i → i ≤ δ + 1 → K f i = K f j → i = j

section

variable {m n w k h e δ F : ℕ} [NeZero m] {nx : ZMod m → ℕ → ℕ} {dl : ZMod m → ℕ → ℤ}
  {r : ℕ → ℕ → ZMod m} {c : ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ}

theorem tDec_of_tSym (t t' : ZMod m) (x x' : ℕ) (h : tSym w t x = tSym w t' x') :
    tDec n w t x = tDec n w t' x' := by
  have key : ∀ (t : ZMod m) x, tDec n w t x =
      Sum.elim (fun b => .inl b) (fun c => tMk m n c) (tSym w t x) := by
    intro t x
    unfold tDec tSym
    split_ifs <;> rfl
  rw [key, key, h]

theorem tSym_of_tDec (hk : k ≤ n) (t t' : ZMod m) {x x' : ℕ} (hx : x < w + 1 + k)
    (hx' : x' < w + 1 + k) (h : tDec n w t x = tDec n w t' x') : tSym w t x = tSym w t' x' := by
  unfold tDec at h
  unfold tSym
  by_cases h1 : x ≤ w
  · rw [ite_eq_left h1] at h ⊢
    by_cases h2 : x' ≤ w
    · rw [ite_eq_left h2] at h ⊢; rw [Sum.inl.inj h]
    · rw [ite_eq_right h2, t_mk_lt (by omega)] at h; exact absurd h (by simp)
  · rw [ite_eq_right h1, t_mk_lt (by omega)] at h
    rw [ite_eq_right h1]
    by_cases h2 : x' ≤ w
    · rw [ite_eq_left h2] at h; exact absurd h (by simp)
    · rw [ite_eq_right h2, t_mk_lt (by omega)] at h
      rw [ite_eq_right h2]
      have := congrArg Fin.val (Sum.inr.inj h)
      exact congrArg Sum.inr this

theorem FaceTab.next (hh : FaceTab w k δ F nx dl r c) {f j : ℕ} (hf : f < F) (hj : j < δ + 2) :
    tDec n w (r f j) (nx (r f j) (c f j)) = tDec n w (r f (j + 1)) (c f (j + 1)) := by
  obtain ⟨-, h2, h3⟩ := hh.lnk f hf j hj
  rw [h2]; exact t_dec_eq (r f j) h3

variable (hm : m = w + 1 + 2 * h) (hn : n = k + 1 + 2 * (h - e)) (hw : 1 ≤ w) (heh : e ≤ h)
include hm hn hw heh

/-- All pairs residue, mark appear in the table. -/
theorem tab_strict (hC : ∀ (b : ZMod m) c', c' < k →
      ∃ o : ℕ, o < w ∧ nx (b - (o : ℕ)) o = w + 1 + c') : Dia (tabSys n w k h e nx dl) :=
  fun b c' => tab_dia hm hn hw heh b c' (hC b c'.val)

theorem tab_stage (hmo : m % 2 = 1) (he : e % 2 = 0)
    (I : IntData w k nx dl (fExc δ F nx r c)) (hh : FaceTab w k δ F nx dl r c)
    (hC : ∀ (b : ZMod m) c', c' < k → (∃ o : ℕ, o < w ∧ nx (b - (o : ℕ)) o = w + 1 + c') ∨
      ∃ f, f < F ∧ ChainPair δ (fun j => tSym w (r f j) (c f j)) (.inl b) (.inr c')) :
    Stage (tabSys n w k h e nx dl) δ F r (fun f j => tDec n w (r f j) (c f j)) := by
  refine ⟨tab_acyc hm hn hw heh I, ?_, fun f hf => (hh.per f hf).1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (b | c)
    · exact tab_mcyc_inl hm hn hw heh he I b
    · exact tab_mcyc_inr hm hn hw heh hmo I c
  · intro f hf
    show tDec n w (r f (δ + 2)) (c f (δ + 2)) = tDec n w (r f 0) (c f 0)
    rw [(hh.per f hf).1, (hh.per f hf).2]
  · intro f hf j hj
    show (tabSys n w k h e nx dl).a (r f j) (tDec n w (r f j) (c f j)) = tDec n w _ _
    obtain ⟨h1, h2⟩ := hh.lt f hf j hj
    rw [tA_int hm hn hw heh _ h1 h2, hh.next hf hj]
  · intro f hf j hj
    show (tabSys n w k h e nx dl).mate (r f j) (tDec n w (r f (j + 1)) (c f (j + 1))) = _
    obtain ⟨h1, h2⟩ := hh.lt f hf j hj
    obtain ⟨h3, h4, -⟩ := hh.lnk f hf j hj
    rw [← hh.next hf hj, tM_int hm hn hw heh _ (I.nx_lt _ _ h1 h2) h3, h4]
  · intro t v hq
    refine tab_quad hm hn hw heh he I t v ?_
    rintro x hx hx2 rfl ⟨f, hf, j, hj, rfl, rfl⟩
    exact hq f hf j hj ⟨rfl, hh.next hf hj⟩
  · rintro b ⟨c', hc'⟩
    by_cases h1 : c' < k
    · have e1 : ∀ (t : ZMod m) x, tSym w t x = .inl b → tDec n w t x = .inl b := by
        intro t x h2
        unfold tSym at h2; unfold tDec
        split_ifs at h2 ⊢
        rw [Sum.inl.inj h2]
      have e2 : ∀ (t : ZMod m) x, tSym w t x = .inr c' → tDec n w t x = .inr ⟨c', hc'⟩ := by
        intro t x h2
        unfold tSym at h2; unfold tDec
        split_ifs at h2 ⊢
        rw [Sum.inr.inj h2, t_mk_lt hc']
      rcases hC b c' h1 with h2 | ⟨f, hf, h2⟩
      · exact Or.inl (tab_dia hm hn hw heh b ⟨c', hc'⟩ (fun _ => h2))
      · refine Or.inr ⟨f, hf, ?_⟩
        rcases h2 with ⟨g1, g2⟩ | ⟨j, g1, g2, g3, g4⟩
        · exact Or.inl ⟨e1 _ _ g1, e2 _ _ g2⟩
        · exact Or.inr ⟨j, g1, g2, e1 _ _ g3, e2 _ _ g4⟩
    · exact Or.inl (tab_dia hm hn hw heh b ⟨c', hc'⟩ (fun h2 => absurd h2 h1))

theorem tab_ready (hmo : m % 2 = 1) (he : e % 2 = 0) (hδ : (m + n + δ) % 2 = 0) (hwm : 1 ≤ δ)
    (I : IntData w k nx dl (fExc δ F nx r c)) (hh : FaceTab w k δ F nx dl r c)
    (O : OpTab w k δ F nx r c K) :
    OpReady (tabSys n w k h e nx dl) δ F r (fun f j => tDec n w (r f j) (c f j)) := by
  have hkn : k ≤ n := by omega
  have hlt : ∀ f, f < F → ∀ j, j ≤ δ + 2 → c f j < w + 1 + k := by
    intro f hf j hj
    rcases Nat.lt_or_ge j (δ + 2) with h1 | h1
    · exact (hh.lt f hf j h1).1
    · rw [show j = δ + 2 by omega, (hh.per f hf).2]; exact (hh.lt f hf 0 (by omega)).1
  refine ⟨?_, O.own, ?_, ?_, ?_⟩
  · intro f hf i j hi hj hq
    exact O.inj f hf i j hi hj
      (tSym_of_tDec hkn _ _ (hlt f hf i (by omega)) (hlt f hf j (by omega)) hq)
  · intro f hf f' hf' j hj j' hj' h1 h2
    exact O.disj f hf f' hf' j hj j' hj' h1
      (tSym_of_tDec hkn _ _ (hlt f hf _ (by omega)) (hlt f' hf' _ (by omega)) h2)
  · rintro f hf ⟨b, c', h1, h2⟩
    refine O.bare f hf ⟨?_, ?_⟩
    · by_contra h3
      have h4 : tDec n w (r f 0) (c f 0) = tMk m n (c f 0 - (w + 1)) := ite_eq_right h3
      have h5 := hlt f hf 0 (by omega)
      have h1' : tDec n w (r f 0) (c f 0) = .inl b := h1
      rw [h4, t_mk_lt (by omega)] at h1'
      exact absurd h1' (by simp)
    · by_contra h3
      have h4 : tDec n w (r f 1) (c f 1) = .inl (r f 1 + (c f 1 : ℕ)) := ite_eq_left (by omega)
      have h2' : tDec n w (r f 1) (c f 1) = .inr c' := h2
      rw [h4] at h2'
      exact absurd h2' (by simp)
  · intro f hf
    refine row_colour ((tabSys n w k h e nx dl).a (r f 0)) (tab_acyc hm hn hw heh I (r f 0)) δ
      (by simpa [ZMod.card] using hδ) (fun j => tDec n w (r f j) (c f j)) (K f) ?_ (O.par f hf)
      (O.sep f hf) (O.dst f hf)
    intro j hj hj'
    obtain ⟨h1, h2, h3, h4⟩ := O.pos f hf j hj hj'
    refine ⟨h1, by simp [ZMod.card]; omega, ?_⟩
    have hit : ∀ i, i ≤ K f j → (nx (r f 0))^[i] (c f 0) < w + 1 + k ∧
        ((tabSys n w k h e nx dl).a (r f 0))^[i] (tDec n w (r f 0) (c f 0)) =
          tDec n w (r f 0) ((nx (r f 0))^[i] (c f 0)) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨hlt f hf 0 (by omega), rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨h5, h6⟩ := ih (by omega)
        have h7 := h3 i (by omega)
        rw [iterate_succ_apply', iterate_succ_apply', h6]
        exact ⟨I.nx_lt _ _ h5 h7, tA_int hm hn hw heh _ h5 h7⟩
    show ((tabSys n w k h e nx dl).a (r f 0))^[K f j] (tDec n w (r f 0) (c f 0)) = _
    rw [(hit _ le_rfl).2]
    exact tDec_of_tSym _ _ _ _ h4

end

end WhiteGenus
