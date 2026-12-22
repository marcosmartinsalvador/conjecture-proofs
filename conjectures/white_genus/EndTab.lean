import conjectures.white_genus.TabE
import conjectures.white_genus.TabGood

/-!
# Packed tables for one mark and an even number of residues

The analogue of `TabStage.lean`, `Fold.lean`, `FoldFace.lean` and `TabGood.lean` for the systems
of `TabE.lean`. The packed tables `TD` are the same (with `k = 1`), and so are the checks for
the long faces, for the marks and for the pairs residue, mark; the checks of the rows, of the
columns and of the quadrangles know the two strands outside.
`good_oneE` (a table for one `m`) and `good_largeE` (one table for all large `m`): the table gives
`Good m m 1 d`, or, with `F` new rows that use up the long faces, `Good (m + F) m 1 0`.
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

/-! ### Stages -/

section

variable {m w h δ F : ℕ} [NeZero m] {nx : ZMod m → ℕ → ℕ} {dl : ZMod m → ℕ → ℤ}
  {r : ℕ → ℕ → ZMod m} {c : ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ}

variable (hm : m + 1 = w + 2 * h) (hw : 3 ≤ w) (hh : 2 ≤ h) (h2 : h % 2 = 0)
include hm hw hh h2

theorem end_strict (hC : ∀ b : ZMod m, ∃ o : ℕ, o < w ∧ o ≠ 0 ∧ nx (b - (o : ℕ)) o = w + 1) :
    Dia (endSys w nx dl) := fun b c' => endSys_dia hm hw hh h2 b c' (hC b)

theorem end_stage (I : IntE w nx dl (fExc δ F nx r c)) (H : FaceTab w 1 δ F nx dl r c)
    (hz : ∀ f, f < F → ∀ j, j < δ + 2 → c f j ≠ 0 ∧ nx (r f j) (c f j) ≠ 1)
    (hC : ∀ b : ZMod m, (∃ o : ℕ, o < w ∧ o ≠ 0 ∧ nx (b - (o : ℕ)) o = w + 1) ∨
      ∃ f, f < F ∧ ChainPair δ (fun j => tSym w (r f j) (c f j)) (.inl b) (.inr 0)) :
    Stage (endSys w nx dl) δ F r (fun f j => tDec 1 w (r f j) (c f j)) := by
  refine ⟨endSys_acyc hm hw hh h2 I, endSys_mcyc hm hw hh h2 I, fun f hf => (H.per f hf).1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    show tDec 1 w (r f (δ + 2)) (c f (δ + 2)) = tDec 1 w (r f 0) (c f 0)
    rw [(H.per f hf).1, (H.per f hf).2]
  · intro f hf j hj
    show (endSys w nx dl).a (r f j) (tDec 1 w (r f j) (c f j)) = tDec 1 w _ _
    obtain ⟨h1, h3⟩ := H.lt f hf j hj
    rw [eA_int hm hw hh h2 _ (by omega) (hz f hf j hj).1 h3, H.next hf hj]
  · intro f hf j hj
    show (endSys w nx dl).mate (r f j) (tDec 1 w (r f (j + 1)) (c f (j + 1))) = _
    obtain ⟨h1, h3⟩ := H.lt f hf j hj
    obtain ⟨h4, h5, -⟩ := H.lnk f hf j hj
    rw [← H.next hf hj, eM_int hm hw hh h2 _ (I.nx_lt _ _ (by omega) (hz f hf j hj).1)
      (hz f hf j hj).2 h4, h5]
  · intro t v hq
    refine endSys_quad hm hw hh h2 I t v ?_
    rintro x hx hx2 hx1 rfl ⟨f, hf, j, hj, rfl, rfl⟩
    exact hq f hf j hj ⟨rfl, H.next hf hj⟩
  · intro b c'
    have e1 : ∀ (t : ZMod m) x, tSym w t x = .inl b → tDec 1 w t x = .inl b := by
      intro t x h3
      unfold tSym at h3; unfold tDec
      split_ifs at h3 ⊢
      rw [Sum.inl.inj h3]
    have e2 : ∀ (t : ZMod m) x, tSym w t x = .inr 0 → tDec 1 w t x = .inr c' := by
      intro t x h3
      unfold tSym at h3; unfold tDec
      split_ifs at h3 ⊢
      rw [Sum.inr.inj h3, t_mk_lt (by omega)]
      congr 1; exact Subsingleton.elim _ _
    rcases hC b with h3 | ⟨f, hf, h3⟩
    · exact Or.inl (endSys_dia hm hw hh h2 b c' h3)
    · refine Or.inr ⟨f, hf, ?_⟩
      rcases h3 with ⟨g1, g2⟩ | ⟨j, g1, g2, g3, g4⟩
      · exact Or.inl ⟨e1 _ _ g1, e2 _ _ g2⟩
      · exact Or.inr ⟨j, g1, g2, e1 _ _ g3, e2 _ _ g4⟩

theorem end_ready (hδ : (m + 1 + δ) % 2 = 0)
    (I : IntE w nx dl (fExc δ F nx r c)) (H : FaceTab w 1 δ F nx dl r c)
    (hz : ∀ f, f < F → ∀ j, 2 ≤ j → j ≤ δ + 1 → ∀ i, i < K f j → (nx (r f 0))^[i] (c f 0) ≠ 0)
    (O : OpTab w 1 δ F nx r c K) :
    OpReady (endSys w nx dl) δ F r (fun f j => tDec 1 w (r f j) (c f j)) := by
  have hlt : ∀ f, f < F → ∀ j, j ≤ δ + 2 → c f j < w + 1 + 1 := by
    intro f hf j hj
    rcases Nat.lt_or_ge j (δ + 2) with h1 | h1
    · exact (H.lt f hf j h1).1
    · rw [show j = δ + 2 by omega, (H.per f hf).2]; exact (H.lt f hf 0 (by omega)).1
  refine ⟨?_, O.own, ?_, ?_, ?_⟩
  · intro f hf i j hi hj hq
    exact O.inj f hf i j hi hj
      (tSym_of_tDec le_rfl _ _ (hlt f hf i (by omega)) (hlt f hf j (by omega)) hq)
  · intro f hf f' hf' j hj j' hj' h1 h3
    exact O.disj f hf f' hf' j hj j' hj' h1
      (tSym_of_tDec le_rfl _ _ (hlt f hf _ (by omega)) (hlt f' hf' _ (by omega)) h3)
  · rintro f hf ⟨b, c', h1, h3⟩
    refine O.bare f hf ⟨?_, ?_⟩
    · by_contra h4
      have h5 : tDec 1 w (r f 0) (c f 0) = tMk m 1 (c f 0 - (w + 1)) := ite_eq_right h4
      have h6 := hlt f hf 0 (by omega)
      have h1' : tDec 1 w (r f 0) (c f 0) = .inl b := h1
      rw [h5, t_mk_lt (by omega)] at h1'
      exact absurd h1' (by simp)
    · by_contra h4
      have h5 : tDec 1 w (r f 1) (c f 1) = .inl (r f 1 + (c f 1 : ℕ)) := ite_eq_left (by omega)
      have h3' : tDec 1 w (r f 1) (c f 1) = .inr c' := h3
      rw [h5] at h3'
      exact absurd h3' (by simp)
  · intro f hf
    refine row_colour ((endSys w nx dl).a (r f 0)) (endSys_acyc hm hw hh h2 I (r f 0)) δ
      (by simpa [ZMod.card] using hδ) (fun j => tDec 1 w (r f j) (c f j)) (K f) ?_ (O.par f hf)
      (O.sep f hf) (O.dst f hf)
    intro j hj hj'
    obtain ⟨h1, h3, h4, h5⟩ := O.pos f hf j hj hj'
    refine ⟨h1, by simp [ZMod.card]; omega, ?_⟩
    have hit : ∀ i, i ≤ K f j → (nx (r f 0))^[i] (c f 0) < w + 2 ∧
        ((endSys w nx dl).a (r f 0))^[i] (tDec 1 w (r f 0) (c f 0)) =
          tDec 1 w (r f 0) ((nx (r f 0))^[i] (c f 0)) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨hlt f hf 0 (by omega), rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨h6, h7⟩ := ih (by omega)
        have h8 := h4 i (by omega)
        have h9 := hz f hf j hj hj' i (by omega)
        rw [iterate_succ_apply', iterate_succ_apply', h7]
        exact ⟨I.nx_lt _ _ h6 h9, eA_int hm hw hh h2 _ h6 h9 h8⟩
    show ((endSys w nx dl).a (r f 0))^[K f j] (tDec 1 w (r f 0) (c f 0)) = _
    rw [(hit _ le_rfl).2]
    exact tDec_of_tSym _ _ _ _ h5

end

/-! ### The checks -/

namespace TD

variable (T : TD)

/-- Checks for the types `t < Ty`, each row on its own. -/
def CkRowE (Ty : ℕ) : Prop := ∀ t, t < Ty →
  (T.nx t T.w = 1 ∧ T.nx t 0 ≠ T.w + 1 ∧ T.dn t (T.w - 1) = T.w + 15) ∧ ∀ x, x < T.w + 2 →
  (x = 0 ∨ T.nx t x < T.w + 2) ∧ walk (T.nx t) 0 x (T.w + 3) (T.w - 1) = true ∧
  (T.w < x ∨ x = 1 ∨ (T.dn t x ≤ x + 16 ∧ x + 16 ≤ T.w + T.dn t x))

/-- The checks around the residues. -/
def CkColE (nm : ℕ → ℕ) (L : ℕ) : Prop := ∀ u, u < L →
  ∀ o, o < T.w + 1 → walk (fun o => o + 16 - T.dn (nm (u + T.w - o)) o) 1 o
    (T.w + 2) T.w = true

/-- The quadrangle rule together with what the two strands ask for. -/
def QRuleE (t t' d x : ℕ) : Prop :=
  T.QRule t t' d x ∧ (if x ≤ T.w then x + 16 - d else x) ≠ 0 ∧
  T.nx t' (if x ≤ T.w then x + 16 - d else x) ≠ 1 ∧
  (if T.nx t' (if x ≤ T.w then x + 16 - d else x) ≤ T.w then
      T.nx t' (if x ≤ T.w then x + 16 - d else x) + d - 16
    else T.nx t' (if x ≤ T.w then x + 16 - d else x)) ≠ 0

/-- The check of the quadrangle rule; `ex t x` are the exceptions. -/
def CkQuadE (nm : ℕ → ℕ) (L : ℕ) (ex : ℕ → ℕ → Prop) : Prop := ∀ u, u < L → ∀ x, x < T.w + 2 →
  x = T.w - 1 ∨ x = 1 ∨
  T.QRuleE (nm (u + T.w)) (nm (u + T.dn (nm (u + T.w)) x + T.w - 16))
    (T.dn (nm (u + T.w)) x) x ∨ ex (nm (u + T.w)) x

/-- The long faces stay inside. -/
def CkFE (M : ℕ) : Prop := ∀ f, f < T.F → ∀ j, j < T.δ + 2 →
  (T.rc M f j).2 ≠ 0 ∧ T.nx (T.rc M f j).1 (T.rc M f j).2 ≠ 1

/-- The ways along the first rows of the long faces stay inside. -/
def CkOE (M : ℕ) : Prop := ∀ f, f < T.F → ∀ j, j < T.δ + 2 → j < 2 ∨
  ∀ i, i < T.K f j → (T.nx (T.rc M f 0).1)^[i] (T.rc M f 0).2 ≠ 0

instance (Ty : ℕ) : Decidable (T.CkRowE Ty) := by unfold CkRowE; infer_instance
instance (nm : ℕ → ℕ) (L : ℕ) : Decidable (T.CkColE nm L) := by unfold CkColE; infer_instance
instance (t t' d x : ℕ) : Decidable (T.QRuleE t t' d x) := by unfold QRuleE; infer_instance
instance (nm : ℕ → ℕ) (L : ℕ) (ex : ℕ → ℕ → Prop) [∀ t x, Decidable (ex t x)] :
    Decidable (T.CkQuadE nm L ex) := by unfold CkQuadE; infer_instance
instance (M : ℕ) : Decidable (T.CkFE M) := by unfold CkFE; infer_instance
instance (M : ℕ) : Decidable (T.CkOE M) := by unfold CkOE; infer_instance

/-- All checks for a table made for one `m`, except those for the pairs residue, mark. -/
def CkOneE (m : ℕ) : Prop :=
  (T.k = 1 ∧ 3 ≤ T.w) ∧ T.N = m ∧ T.CkRowE m ∧ T.CkColE (nmC m) m ∧ T.CkQuadE (nmC m) m (T.ex m) ∧
  T.CkMarkC m ∧ T.CkF m ∧ T.CkFE m

/-- All checks for a table for all large `m`, except those for the pairs residue, mark. -/
def CkAllE (C fuel : ℕ) : Prop :=
  (T.k = 1 ∧ 3 ≤ T.w) ∧ T.w ≤ 10 ∧ T.CkRowE (T.N + 4) ∧ T.CkColE (nmL 20 T.N) (20 + T.N + 4) ∧
  T.CkQuadE (nmL 20 T.N) (20 + T.N + 4) (T.ex (T.N + 20)) ∧
  T.CkMark C 20 (20 + T.N + 4) 8 8 fuel ∧ T.CkF (T.N + 20) ∧ T.CkFE (T.N + 20)

instance (m : ℕ) : Decidable (T.CkOneE m) := by unfold CkOneE; infer_instance
instance (C fuel : ℕ) : Decidable (T.CkAllE C fuel) := by unfold CkAllE; infer_instance

end TD

section

variable {m : ℕ} [NeZero m] {T : TD} {ty : ZMod m → ℕ} {nm : ℕ → ℕ} {L Ty : ℕ}
  {ex : ℕ → ℕ → Prop} {exc : ZMod m → ℕ → Prop}

theorem td_intE (hk : T.k = 1) (hw : 3 ≤ T.w) (hTy : ∀ r, ty r < Ty) (V : View ty nm T.w L)
    (h1 : T.CkRowE Ty) (h2 : T.CkColE nm L) (h3 : T.CkQuadE nm L ex)
    (hex : ∀ r x, ex (ty r) x → exc r x)
    (hmrk : ∀ c, c < T.k → ∀ r t : ZMod m, ∃ i : ℕ,
      (fun x => x + ((T.dlZ ty x (T.w + 1 + c) : ℤ) : ZMod m))^[i] r = t) :
    IntE T.w (T.nxZ ty) (T.dlZ ty) exc := by
  refine ⟨?_, fun r => (h1 _ (hTy r)).1.1, ?_, ?_, ?_, ?_, hmrk 0 (by omega), ?_⟩
  · intro r x hx hx2; exact (((h1 _ (hTy r)).2 x hx).1).resolve_left hx2
  · intro r x hx; exact walk_spec _ _ _ _ _ ((h1 _ (hTy r)).2 x hx).2.1
  · intro r
    have := (h1 _ (hTy r)).1.2.2
    unfold TD.dlZ; omega
  · intro b o ho ho2
    have := ((h1 _ (hTy (b - (o : ℕ)))).2 o (by omega)).2.2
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
        have h11 := ((h1 _ (hTy (b - (z : ℕ)))).2 z (by omega)).2.2
        have h12 : tCs T.w (T.dlZ ty) b z = z + 16 - T.dn (nm (u + T.w - z)) z := by
          unfold tCs TD.dlZ
          rw [← h5 z h9]; omega
        refine ⟨h12, ?_⟩
        rw [h12, ← h5 z h9]; omega
    refine ⟨i, by rw [(key i le_rfl).1, h6], fun j hj => ?_⟩
    rw [(key j (by omega)).1]; exact h7 j hj
  · intro r x hx hx2 hx1 hne
    obtain ⟨u, hu, h4, -, h5⟩ := V.at r
    rcases h3 u hu x hx with h6 | h6 | h6 | h6
    · exact absurd h6 hx2
    · exact absurd h6 hx1
    · rw [← h4] at h6
      set d := T.dn (ty r) x with hd
      obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, g10, g11, g12⟩ := h6
      rw [← h5 d g1 g2] at g5 g6 g7 g8 g9 g11 g12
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
      refine ⟨x', u', if u' ≤ T.w then u' + d - 16 else u', ⟨?_, g4, g10⟩, ⟨?_, ?_, g12⟩,
        ⟨?_, g6, g11⟩, ?_, ?_, ?_, g8, ?_⟩
      · rcases a1 with ⟨_, g, _⟩ | ⟨_, g⟩
        · omega
        · rw [g]; exact hx
      · split_ifs with h
        · have := (g7 h).2; omega
        · rw [hW] at g5; omega
      · split_ifs with h
        · have := (g7 h).2; omega
        · omega
      · rw [hW] at g5; omega
      · rw [hdl]; exact a1
      · rw [hdl]; rfl
      · rw [hdl]
        by_cases h : u' ≤ T.w
        · left; rw [ite_eq_left h]; have := g7 h; exact ⟨by omega, h, by omega⟩
        · right; rw [ite_eq_right h]; exact ⟨by omega, rfl⟩
      · rw [hdl]; show (T.dn (ty t') u' : ℤ) - 16 = _; omega
    · rw [← h4] at h6; exact absurd (hex r x h6) hne

/-- The sizes for which a table with the parameter `w` can be used. -/
def FitsE (w m : ℕ) : Prop := w + 3 ≤ m ∧ (m + 1 + 3 * w) % 4 = 0

theorem FitsE.split {w m : ℕ} (H : FitsE w m) : ∃ h, m + 1 = w + 2 * h ∧ 2 ≤ h ∧ h % 2 = 0 := by
  obtain ⟨h1, h2⟩ := H
  exact ⟨(m + 1 - w) / 2, by omega, by omega, by omega⟩

/-- From the finite checks to `Good`. -/
theorem end_good {M : ℕ} (H : FitsE T.w m) (hk : T.k = 1) (hw : 3 ≤ T.w)
    (hty0 : ∀ r, T.nx (ty r) 0 ≠ T.w + 1)
    (hty : ∀ t, t < T.N → ty ((t : ℕ) : ZMod m) = t)
    (hty2 : ∀ r : ZMod m, ty r < T.N → r = ((ty r : ℕ) : ZMod m))
    (V : View ty nm T.w L) (hNm : T.N ≤ m) (hM : M = m ∨ (T.N + T.w < M ∧ M ≤ m))
    (I : IntE T.w (T.nxZ ty) (T.dlZ ty) (fExc T.δ T.F (T.nxZ ty) (T.fr m M) (T.fc M)))
    (h5 : T.CkF M) (h6 : T.CkFE M) :
    (T.CkDia nm L → Good m m 1 (T.F * T.δ)) ∧
    (T.CkCov M nm L → T.CkO M → T.CkOE M → 1 ≤ T.δ → (m + 1) % 4 = (T.δ + 2) % 4 →
      Good (m + T.F) m 1 0) := by
  obtain ⟨g, a1, a2, a3⟩ := H.split
  have hh := td_faceTab (T := T) hty hM h5
  rw [hk] at hh
  have e0 : ∀ f, f < T.F → ∀ j, j ≤ T.δ + 2 → ty (T.fr m M f j) = (T.rc M f j).1 :=
    fun f hf j hj => hty _ (rc_lt h5 hf hj)
  have hz : ∀ f, f < T.F → ∀ j, j < T.δ + 2 →
      T.fc M f j ≠ 0 ∧ T.nxZ ty (T.fr m M f j) (T.fc M f j) ≠ 1 := by
    intro f hf j hj
    refine ⟨(h6 f hf j hj).1, ?_⟩
    unfold TD.nxZ
    rw [e0 f hf j (by omega)]; exact (h6 f hf j hj).2
  have hne : ∀ (b : ZMod m) (o : ℕ), T.nxZ ty (b - (o : ℕ)) o = T.w + 1 → o ≠ 0 := by
    rintro b o h1 rfl
    exact hty0 _ h1
  constructor
  · intro hd
    have hD : ∀ b : ZMod m, ∃ o : ℕ, o < T.w ∧ o ≠ 0 ∧ T.nxZ ty (b - (o : ℕ)) o = T.w + 1 := by
      intro b
      obtain ⟨o, h7, h8⟩ := td_dia V hd b 0 (by omega)
      exact ⟨o, h7, hne b o h8, h8⟩
    exact (end_stage a1 hw a2 a3 I hh hz (fun b => Or.inl (hD b))).faces (ZMod.card m)
      (end_strict a1 hw a2 a3 hD)
  · intro hc hO hOE hδ hs
    have hC : ∀ b : ZMod m, (∃ o : ℕ, o < T.w ∧ o ≠ 0 ∧ T.nxZ ty (b - (o : ℕ)) o = T.w + 1) ∨
        ∃ f, f < T.F ∧ ChainPair T.δ (fun j => tSym T.w (T.fr m M f j) (T.fc M f j)) (.inl b)
          (.inr 0) := by
      intro b
      rcases td_cov (T := T) V hNm hM h5 hty2 hc b 0 (by omega) with ⟨o, h7, h8⟩ | h7
      · exact Or.inl ⟨o, h7, hne b o h8, h8⟩
      · exact Or.inr h7
    have ho := td_opTab (T := T) hty hM hNm h5 hO
    rw [hk] at ho
    have hz2 : ∀ f, f < T.F → ∀ j, 2 ≤ j → j ≤ T.δ + 1 → ∀ i, i < T.K f j →
        (T.nxZ ty (T.fr m M f 0))^[i] (T.fc M f 0) ≠ 0 := by
      intro f hf j hj hj' i hi
      have e1 : T.nxZ ty (T.fr m M f 0) = T.nx (T.rc M f 0).1 := by
        funext x; unfold TD.nxZ; rw [e0 f hf 0 (by omega)]
      rw [e1]
      exact (hOE f hf j (by omega)).resolve_left (by omega) i hi
    obtain ⟨R, hR⟩ := (end_stage a1 hw a2 a3 I hh hz hC).ops (ZMod.card m) hδ hs
      (end_ready a1 hw a2 a3 (by omega) I hh hz2 ho) T.F le_rfl (Or.inl rfl)
    exact ⟨R, by rw [Nat.sub_self, Nat.zero_mul] at hR; exact hR⟩

/-- One table, one `m`. -/
theorem good_oneE (H : FitsE T.w m) (h : T.CkOneE m) :
    (T.CkDia (nmC m) m → Good m m 1 (T.F * T.δ)) ∧
    (T.CkCov m (nmC m) m → T.CkO m → T.CkOE m → 1 ≤ T.δ → (m + 1) % 4 = (T.δ + 2) % 4 →
      Good (m + T.F) m 1 0) := by
  obtain ⟨⟨hk, hw⟩, h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hty : ∀ t, t < T.N → (fun r : ZMod m => r.val) ((t : ℕ) : ZMod m) = t :=
    fun t ht => ty_one t (by omega)
  have hty2 : ∀ r : ZMod m, (fun r : ZMod m => r.val) r < T.N →
      r = (((fun r : ZMod m => r.val) r : ℕ) : ZMod m) := fun r _ => (ZMod.natCast_zmod_val r).symm
  exact end_good H hk hw (fun r => (h1 _ (ZMod.val_lt r)).1.2.1) hty hty2 (viewC T.w)
    (le_of_eq h0) (Or.inl rfl)
    (td_intE hk hw (fun r => ZMod.val_lt r) (viewC T.w) h1 h2 h3 (td_exc h5 hty hty2)
      (tc_marks h4)) h5 h6

/-- One table for all large `m`. -/
theorem good_largeE {C fuel : ℕ} (H : FitsE T.w m) (h : T.CkAllE C fuel)
    (hN : m % 4 = T.N % 4) (hm : T.N + 36 ≤ m) :
    (T.CkDia (nmL 20 T.N) (20 + T.N + 4) → Good m m 1 (T.F * T.δ)) ∧
    (T.CkCov (T.N + 20) (nmL 20 T.N) (20 + T.N + 4) → T.CkO (T.N + 20) → T.CkOE (T.N + 20) →
      1 ≤ T.δ → (m + 1) % 4 = (T.δ + 2) % 4 → Good (m + T.F) m 1 0) := by
  obtain ⟨⟨hk, hw⟩, a1, h1, h2, h3, h4, h5, h6⟩ := h
  have hty := ty_large (m := m) (N := T.N) (by omega)
  have V := viewL (m := m) (w := T.w) (S := 20) (N := T.N) (by norm_num) hN (by omega) (by omega)
  exact end_good H hk hw (fun r => (h1 _ (tyL_lt T.N r)).1.2.1) hty ty_large2 V
    (by omega) (Or.inr ⟨by omega, by omega⟩)
    (td_intE hk hw (tyL_lt T.N) V h1 h2 h3 (td_exc h5 hty ty_large2)
      (tm_marks (sizes_large hN hm) (by omega) h4)) h5 h6

end

end WhiteGenus
