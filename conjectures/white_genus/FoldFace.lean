import conjectures.white_genus.Strand

/-!
# The long faces of a packed table, and the result for a table

A long face of the packed table `T` starts at the pair (row, code) `T.st f`; `T.nxt` goes from
corner to corner. `TD.CkF`, `TD.CkO` are the finite checks behind `FaceTab` and `OpTab`.
`td_ops_large`, `td_faces_large`: one table gives rotation systems for all large `m` in a
residue class mod 4 and all `n` allowed by the outside. `td_ops_one`, `td_faces_one`: the same
for a table made for one `m`.
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

namespace TD

variable (T : TD)

/-- The number of long faces. -/
def F : ℕ := T.st.length

/-- From one corner of a face to the next; rows are counted mod `M`. -/
def nxt (M : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1 + T.dn p.1 (T.nx p.1 p.2) + (16 * M - 16)) % M,
    if T.nx p.1 p.2 ≤ T.w then T.nx p.1 p.2 + 16 - T.dn p.1 (T.nx p.1 p.2) else T.nx p.1 p.2)

/-- The corner number `j` of the face `f`. -/
def rc (M f j : ℕ) : ℕ × ℕ := (T.nxt M)^[j] (T.st.getD f (0, 0))

/-- The position of the symbol `j` of the face `f` in the row of its first corner. -/
def K (f j : ℕ) : ℕ := (T.Ks.getD f []).getD j 0

/-- Symbols as numbers. -/
def sy (M : ℕ) (p : ℕ × ℕ) : ℕ := if p.2 ≤ T.w then (p.1 + p.2) % M else M + (p.2 - (T.w + 1))

/-- The faces close up, in the special rows. -/
def CkF (M : ℕ) : Prop := ∀ f, f < T.F → T.rc M f (T.δ + 2) = T.rc M f 0 ∧
  ∀ j, j < T.δ + 2 → (T.rc M f j).1 < T.N ∧ (T.rc M f j).2 < T.W ∧ (T.rc M f j).2 ≠ T.w ∧
    T.nx (T.rc M f j).1 (T.rc M f j).2 ≠ T.w - 1 ∧
    T.dn (T.rc M f j).1 (T.nx (T.rc M f j).1 (T.rc M f j).2) ≤ 16 + T.w ∧
    16 ≤ T.dn (T.rc M f j).1 (T.nx (T.rc M f j).1 (T.rc M f j).2) + T.w ∧
    (T.w < T.nx (T.rc M f j).1 (T.rc M f j).2 ∨
      (T.dn (T.rc M f j).1 (T.nx (T.rc M f j).1 (T.rc M f j).2) ≤
        T.nx (T.rc M f j).1 (T.rc M f j).2 + 16 ∧
      T.nx (T.rc M f j).1 (T.rc M f j).2 + 16 ≤
        T.w + T.dn (T.rc M f j).1 (T.nx (T.rc M f j).1 (T.rc M f j).2)))

/-- The corners of the long faces. -/
def ex (M t x : ℕ) : Prop := ∃ f, f < T.F ∧ ∃ j, j < T.δ + 2 ∧
  t = (T.rc M f j).1 ∧ x = T.nx (T.rc M f j).1 (T.rc M f j).2

/-- What `OpTab` asks for: the positions. -/
def CkPos (M f : ℕ) : Prop :=
  ∀ j, j < T.δ + 2 → j < 2 ∨ (0 < T.K f j ∧ T.K f j < T.W ∧
    (∀ i, i < T.K f j → (T.nx (T.rc M f 0).1)^[i] (T.rc M f 0).2 ≠ T.w) ∧
    T.sy M ((T.rc M f 0).1, (T.nx (T.rc M f 0).1)^[T.K f j] (T.rc M f 0).2) =
      T.sy M (T.rc M f j) ∧
    (T.K f j + dcnt T.δ (T.K f) (T.K f j)) % 2 = 0 ∧
    ∀ i, i < T.δ + 2 → i < 2 ∨ (T.K f i ≠ T.K f j + 1 ∧ (i = j ∨ T.K f i ≠ T.K f j)))

instance (M f : ℕ) : Decidable (T.CkPos M f) := by unfold CkPos; infer_instance

/-- What `OpTab` asks for: different corners. -/
def CkInj (M f : ℕ) : Prop :=
  ∀ i, i < T.δ + 2 → ∀ j, j < T.δ + 2 → i = j ∨ T.sy M (T.rc M f i) ≠ T.sy M (T.rc M f j)

/-- What `OpTab` asks for: the first row of a face appears only there. -/
def CkOwn (M f : ℕ) : Prop :=
  ∀ f', f' < T.F → ∀ j, j < T.δ + 2 → (f' = f ∧ j = 0) ∨ (T.rc M f' j).1 ≠ (T.rc M f 0).1

/-- What `OpTab` asks for: different faces. -/
def CkDisj (M f : ℕ) : Prop :=
  ∀ f', f' < T.F → ∀ j, j < T.δ + 2 → ∀ j', j' < T.δ + 2 → f = f' ∨
    (T.rc M f j).1 ≠ (T.rc M f' j').1 ∨ T.sy M (T.rc M f (j + 1)) ≠ T.sy M (T.rc M f' (j' + 1))

instance (M f : ℕ) : Decidable (T.CkInj M f) := by unfold CkInj; infer_instance
instance (M f : ℕ) : Decidable (T.CkOwn M f) := by unfold CkOwn; infer_instance
instance (M f : ℕ) : Decidable (T.CkDisj M f) := by unfold CkDisj; infer_instance

/-- What `OpTab` asks for. -/
def CkO (M : ℕ) : Prop := ∀ f, f < T.F → T.CkInj M f ∧ T.CkOwn M f ∧ T.CkDisj M f ∧
  (T.w < (T.rc M f 0).2 ∨ (T.rc M f 1).2 ≤ T.w) ∧ T.CkPos M f

/-- The pair residue `t`, mark `c` is a step of the chain of some long face. -/
def Chain (M t c : ℕ) : Prop := ∃ f, f < T.F ∧
  ((T.sy M (T.rc M f 0) = t ∧ T.sy M (T.rc M f (T.δ + 1)) = M + c) ∨
    ∃ j, j < T.δ ∧ T.sy M (T.rc M f (j + 2)) = t ∧ T.sy M (T.rc M f (j + 1)) = M + c)

instance (M t c : ℕ) : Decidable (T.Chain M t c) := by unfold Chain; infer_instance

/-- The check for the pairs residue, mark, if the chains of the long faces help. -/
def CkCov (M : ℕ) (nm : ℕ → ℕ) (L : ℕ) : Prop := ∀ u, u < L → ∀ c, c < T.k →
  (∃ o, o < T.w ∧ T.nx (nm (u + T.w - o)) o = T.w + 1 + c) ∨
    (nm (u + T.w) < T.N ∧ T.Chain M (nm (u + T.w)) c)

instance (M : ℕ) (nm : ℕ → ℕ) (L : ℕ) : Decidable (T.CkCov M nm L) := by
  unfold CkCov; infer_instance

theorem CkDia.cov {T : TD} {nm : ℕ → ℕ} {L : ℕ} (h : T.CkDia nm L) (M : ℕ) : T.CkCov M nm L :=
  fun u hu c hc => Or.inl (h u hu c hc)

instance (M t x : ℕ) : Decidable (T.ex M t x) := by unfold ex; infer_instance
instance (M : ℕ) : Decidable (T.CkF M) := by unfold CkF; infer_instance
instance (M : ℕ) : Decidable (T.CkO M) := by unfold CkO; infer_instance

end TD

section

variable {m n : ℕ} [NeZero m] {T : TD} {ty : ZMod m → ℕ} {M : ℕ}

/-- Rows of the faces. -/
def TD.fr (T : TD) (m M : ℕ) (f j : ℕ) : ZMod m := (((T.rc M f j).1 : ℕ) : ZMod m)

/-- Codes of the faces. -/
def TD.fc (T : TD) (M : ℕ) (f j : ℕ) : ℕ := (T.rc M f j).2

theorem TD.rc_succ (T : TD) (M f j : ℕ) : T.rc M f (j + 1) = T.nxt M (T.rc M f j) := by
  unfold TD.rc; rw [iterate_succ_apply']

theorem rc_lt (h : T.CkF M) {f j : ℕ} (hf : f < T.F) (hj : j ≤ T.δ + 2) : (T.rc M f j).1 < T.N := by
  rcases Nat.lt_or_ge j (T.δ + 2) with h1 | h1
  · exact ((h f hf).2 j h1).1
  · rw [show j = T.δ + 2 by omega, (h f hf).1]; exact ((h f hf).2 0 (by omega)).1

theorem td_faceTab (hty : ∀ t, t < T.N → ty ((t : ℕ) : ZMod m) = t)
    (hM : M = m ∨ (T.N + T.w < M ∧ M ≤ m)) (h : T.CkF M) :
    FaceTab T.w T.k T.δ T.F (T.nxZ ty) (T.dlZ ty) (T.fr m M) (T.fc M) := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hW : T.W = T.w + 1 + T.k := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro f hf j hj
    obtain ⟨-, h2, h3, -⟩ := (h f hf).2 j hj
    exact ⟨h2, h3⟩
  · intro f hf
    unfold TD.fr TD.fc; rw [(h f hf).1]; exact ⟨rfl, rfl⟩
  · intro f hf j hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (h f hf).2 j hj
    have h8 := rc_lt h hf (j := j + 1) (by omega)
    have e1 : T.nxZ ty (T.fr m M f j) (T.fc M f j) = T.nx (T.rc M f j).1 (T.rc M f j).2 := by
      unfold TD.nxZ TD.fr TD.fc; rw [hty _ h1]
    rw [e1]
    have e2 : ∀ a, T.dlZ ty (T.fr m M f j) a = (T.dn (T.rc M f j).1 a : ℤ) - 16 := by
      intro a; unfold TD.dlZ TD.fr; rw [hty _ h1]
    rw [e2]
    have e3 := T.rc_succ M f j
    have e4 : (T.rc M f (j + 1)).1 = ((T.rc M f j).1 +
        T.dn (T.rc M f j).1 (T.nx (T.rc M f j).1 (T.rc M f j).2) + (16 * M - 16)) % M := by
      rw [e3]; rfl
    have e5 : (T.rc M f (j + 1)).2 = if T.nx (T.rc M f j).1 (T.rc M f j).2 ≤ T.w then
        T.nx (T.rc M f j).1 (T.rc M f j).2 + 16 -
          T.dn (T.rc M f j).1 (T.nx (T.rc M f j).1 (T.rc M f j).2)
        else T.nx (T.rc M f j).1 (T.rc M f j).2 := by
      rw [e3]; rfl
    unfold TD.fr TD.fc
    generalize T.nx (T.rc M f j).1 (T.rc M f j).2 = a at *
    generalize T.dn (T.rc M f j).1 a = d at *
    generalize (T.rc M f j).1 = p at *
    generalize (T.rc M f (j + 1)).1 = p' at *
    refine ⟨h4, ?_, ?_⟩
    · rcases hM with hM | ⟨hM1, hM2⟩
      · subst hM
        rw [e4, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omega)]
        push_cast; rw [ZMod.natCast_self]; ring
      · have e6 : (p' : ℤ) = (p : ℤ) + ((d : ℤ) - 16) := by
          by_cases h9 : 16 ≤ p + d
          · have : p + d + (16 * M - 16) = (p + d - 16) + 16 * M := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at e4
            omega
          · exfalso
            have : p + d + (16 * M - 16) = (M + p + d - 16) + 15 * M := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at e4
            omega
        have := congrArg (Int.cast : ℤ → ZMod m) e6
        push_cast at this ⊢
        exact this
    · by_cases h9 : a ≤ T.w
      · rw [ite_eq_left h9] at e5
        left; rcases h7 with h7 | ⟨h7, h7'⟩
        · omega
        · exact ⟨h9, by omega, by omega⟩
      · rw [ite_eq_right h9] at e5
        right; exact ⟨by omega, e5.symm⟩

theorem tSym_iff (hM : M = m ∨ (T.N + T.w < M ∧ M ≤ m)) {t t' x x' : ℕ} (ht : t < T.N)
    (ht' : t' < T.N) : tSym T.w ((t : ℕ) : ZMod m) x = tSym T.w ((t' : ℕ) : ZMod m) x' ↔
      T.sy M (t, x) = T.sy M (t', x') := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hMp : 0 < M := by omega
  unfold tSym TD.sy
  by_cases h1 : x ≤ T.w
  · by_cases h2 : x' ≤ T.w
    · simp only [h1, h2, ite_true]
      have e1 : (Sum.inl (((t : ℕ) : ZMod m) + ((x : ℕ) : ZMod m)) : ZMod m ⊕ ℕ) =
          Sum.inl (((t' : ℕ) : ZMod m) + ((x' : ℕ) : ZMod m)) ↔ (t + x) % m = (t' + x') % m := by
        rw [Sum.inl.injEq, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
      rw [e1]
      rcases hM with hM | ⟨hM1, hM2⟩
      · rw [hM]
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    · simp only [h1, h2, ite_true, ite_false]
      have := Nat.mod_lt (t + x) hMp
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; omega
  · by_cases h2 : x' ≤ T.w
    · simp only [h1, h2, ite_true, ite_false]
      have := Nat.mod_lt (t' + x') hMp
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; omega
    · simp only [h1, h2, ite_false, Sum.inr.injEq]
      omega

theorem td_opTab (hty : ∀ t, t < T.N → ty ((t : ℕ) : ZMod m) = t)
    (hM : M = m ∨ (T.N + T.w < M ∧ M ≤ m)) (hNm : T.N ≤ m) (h : T.CkF M) (hO : T.CkO M) :
    OpTab T.w T.k T.δ T.F (T.nxZ ty) (T.fr m M) (T.fc M) T.K := by
  have hcast : ∀ {t t' : ℕ}, t < T.N → t' < T.N → ((t : ℕ) : ZMod m) = ((t' : ℕ) : ZMod m) →
      t = t' := by
    intro t t' h1 h2 h3
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact h3
  have hsy : ∀ f, f < T.F → ∀ j, j ≤ T.δ + 2 → ∀ f', f' < T.F → ∀ j', j' ≤ T.δ + 2 →
      (tSym T.w (T.fr m M f j) (T.fc M f j) = tSym T.w (T.fr m M f' j') (T.fc M f' j') ↔
        T.sy M (T.rc M f j) = T.sy M (T.rc M f' j')) := by
    intro f hf j hj f' hf' j' hj'
    exact tSym_iff hM (rc_lt h hf hj) (rc_lt h hf' hj')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf i j hi hj h1
    rw [hsy f hf i (by omega) f hf j (by omega)] at h1
    exact ((hO f hf).1 i hi j hj).resolve_right (fun h2 => h2 h1)
  · intro f hf f' hf' j hj h1
    exact ((hO f hf).2.1 f' hf' j hj).resolve_right
      (fun h2 => h2 (hcast (rc_lt h hf' (by omega)) (rc_lt h hf (by omega)) h1))
  · intro f hf f' hf' j hj j' hj' h1 h2
    rw [hsy f hf (j + 1) (by omega) f' hf' (j' + 1) (by omega)] at h2
    rcases (hO f hf).2.2.1 f' hf' j hj j' hj' with h3 | h3 | h3
    · exact h3
    · exact absurd (hcast (rc_lt h hf (by omega)) (rc_lt h hf' (by omega)) h1) h3
    · exact absurd h2 h3
  · rintro f hf ⟨h1, h2⟩
    have h1' : (T.rc M f 0).2 ≤ T.w := h1
    have h2' : T.w < (T.rc M f 1).2 := h2
    rcases (hO f hf).2.2.2.1 with h3 | h3 <;> omega
  · intro f hf j hj hj'
    obtain ⟨h1, h2, h3, h4, -⟩ := ((hO f hf).2.2.2.2 j (by omega)).resolve_left (by omega)
    have h0 := rc_lt h hf (j := 0) (by omega)
    have e1 : T.nxZ ty (T.fr m M f 0) = T.nx (T.rc M f 0).1 := by
      funext x; unfold TD.nxZ TD.fr; rw [hty _ h0]
    refine ⟨h1, h2, ?_, ?_⟩
    · intro i hi; rw [e1]; exact h3 i hi
    · rw [e1]
      exact (tSym_iff hM h0 (rc_lt h hf (by omega))).2 h4
  · intro f hf j hj hj'
    exact (((hO f hf).2.2.2.2 j (by omega)).resolve_left (by omega)).2.2.2.2.1
  · intro f hf j hj hj' i hi hi'
    exact (((((hO f hf).2.2.2.2 j (by omega)).resolve_left (by omega)).2.2.2.2.2 i
      (by omega)).resolve_left (by omega)).1
  · intro f hf j hj hj' i hi hi' h1
    exact (((((hO f hf).2.2.2.2 j (by omega)).resolve_left (by omega)).2.2.2.2.2 i
      (by omega)).resolve_left (by omega)).2.resolve_right (fun h2 => h2 h1)

theorem td_exc (h : T.CkF M) (hty : ∀ t, t < T.N → ty ((t : ℕ) : ZMod m) = t)
    (hty2 : ∀ r : ZMod m, ty r < T.N → r = ((ty r : ℕ) : ZMod m)) (r : ZMod m) (x : ℕ)
    (hx : T.ex M (ty r) x) : fExc T.δ T.F (T.nxZ ty) (T.fr m M) (T.fc M) r x := by
  obtain ⟨f, hf, j, hj, h1, h2⟩ := hx
  have h3 := rc_lt h hf (j := j) (by omega)
  have h4 := hty2 r (by rw [h1]; exact h3)
  refine ⟨f, hf, j, hj, ?_, ?_⟩
  · rw [h4, h1]; rfl
  · rw [h2]; unfold TD.nxZ TD.fr TD.fc; rw [hty _ h3]

theorem td_sym (hNm : T.N ≤ m) (hM : M = m ∨ (T.N + T.w < M ∧ M ≤ m)) {t x : ℕ} (ht : t < T.N) :
    (∀ b, b < T.N → T.sy M (t, x) = b → tSym T.w ((t : ℕ) : ZMod m) x = .inl ((b : ℕ) : ZMod m)) ∧
    (∀ c, T.sy M (t, x) = M + c → tSym T.w ((t : ℕ) : ZMod m) x = .inr c) := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hMp : 0 < M := by omega
  have h0 := Nat.mod_lt (t + x) hMp
  unfold tSym TD.sy
  by_cases h1 : x ≤ T.w
  · simp only [h1, ite_true]
    refine ⟨fun b hb h2 => ?_, fun c h2 => by omega⟩
    rw [← Nat.cast_add]
    congr 1
    rcases hM with hM | ⟨hM1, hM2⟩
    · rw [← h2, hM, ZMod.natCast_mod]
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; rw [h2]
  · simp only [h1, ite_false]
    refine ⟨fun b hb h2 => ?_, fun c h2 => ?_⟩
    · exfalso
      omega
    · congr 1; omega

/-- The pairs residue, mark: in the table or in a chain. -/
theorem td_cov {L : ℕ} (V : View ty nm T.w L) (hNm : T.N ≤ m)
    (hM : M = m ∨ (T.N + T.w < M ∧ M ≤ m)) (h : T.CkF M)
    (hty2 : ∀ r : ZMod m, ty r < T.N → r = ((ty r : ℕ) : ZMod m)) (h2 : T.CkCov M nm L)
    (b : ZMod m) (c : ℕ) (hc : c < T.k) :
    (∃ o : ℕ, o < T.w ∧ T.nxZ ty (b - (o : ℕ)) o = T.w + 1 + c) ∨
      ∃ f, f < T.F ∧ ChainPair T.δ (fun j => tSym T.w (T.fr m M f j) (T.fc M f j)) (.inl b)
        (.inr c) := by
  obtain ⟨u, hu, h4, h5, -⟩ := V.at b
  rcases h2 u hu c hc with ⟨o, h6, h7⟩ | ⟨h6, f, hf, h7⟩
  · refine Or.inl ⟨o, h6, ?_⟩
    show T.nx (ty (b - (o : ℕ))) o = _
    rw [h5 o (by omega)]; exact h7
  · right
    rw [← h4] at h6 h7
    have hb := hty2 b h6
    have key := fun j (hj : j ≤ T.δ + 2) => td_sym (T := T) (m := m) (x := (T.rc M f j).2) hNm hM
      (rc_lt h hf hj)
    refine ⟨f, hf, ?_⟩
    rcases h7 with ⟨g1, g2⟩ | ⟨j, g0, g1, g2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hb]; exact (key 0 (by omega)).1 _ h6 g1
      · exact (key (T.δ + 1) (by omega)).2 _ g2
    · refine Or.inr ⟨j + 1, by omega, by omega, ?_, ?_⟩
      · rw [hb]; exact (key (j + 2) (by omega)).1 _ h6 g1
      · exact (key (j + 1) (by omega)).2 _ g2

/-- The sizes for which a table with the parameters `w`, `k` can be used. -/
def Fits (w k m n : ℕ) : Prop :=
  1 ≤ w ∧ m % 2 = 1 ∧ w % 2 = 0 ∧ k < n ∧ n + w ≤ m + k ∧ (m + k + 3 * (n + w)) % 4 = 0

theorem Fits.split {w k m n : ℕ} (H : Fits w k m n) : ∃ h e, m = w + 1 + 2 * h ∧
    n = k + 1 + 2 * (h - e) ∧ e ≤ h ∧ e % 2 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨(m - w - 1) / 2, (m + k - w - n) / 2, by omega, by omega, by omega, by omega⟩

/-- All checks for a table made for one `m`, except those for the pairs residue, mark. -/
def TD.CkOne (T : TD) (m : ℕ) : Prop :=
  T.N = m ∧ T.CkRow m ∧ T.CkCol (nmC m) m ∧ T.CkQuad (nmC m) m (T.ex m) ∧ T.CkMarkC m ∧ T.CkF m

/-- All checks for a table for all large `m`, except those for the pairs residue, mark; the
sizes are `S = 20`, `e = 8`, `D = 8`. -/
def TD.CkAll (T : TD) (C fuel : ℕ) : Prop :=
  T.w ≤ 10 ∧ T.CkRow (T.N + 4) ∧ T.CkCol (nmL 20 T.N) (20 + T.N + 4) ∧
  T.CkQuad (nmL 20 T.N) (20 + T.N + 4) (T.ex (T.N + 20)) ∧
  T.CkMark C 20 (20 + T.N + 4) 8 8 fuel ∧ T.CkF (T.N + 20)

instance (T : TD) (m : ℕ) : Decidable (T.CkOne m) := by unfold TD.CkOne; infer_instance
instance (T : TD) (C fuel : ℕ) : Decidable (T.CkAll C fuel) := by
  unfold TD.CkAll; infer_instance

theorem ty_one (t : ℕ) (ht : t < m) : ((t : ℕ) : ZMod m).val = t := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]

theorem ty_large {N : ℕ} (hNm : N ≤ m) (t : ℕ) (ht : t < N) : tyL N ((t : ℕ) : ZMod m) = t := by
  unfold tyL; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ite_eq_left ht]

theorem ty_large2 {N : ℕ} (r : ZMod m) (h : tyL N r < N) : r = ((tyL N r : ℕ) : ZMod m) := by
  unfold tyL at h ⊢
  by_cases h1 : r.val < N
  · rw [ite_eq_left h1, ZMod.natCast_zmod_val]
  · rw [ite_eq_right h1] at h; omega

theorem td_int_one (H : Fits T.w T.k m n) (h : T.CkOne m) :
    IntData T.w T.k (T.nxZ (fun r : ZMod m => r.val)) (T.dlZ (fun r : ZMod m => r.val))
      (fExc T.δ T.F (T.nxZ (fun r : ZMod m => r.val)) (T.fr m m) (T.fc m)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact td_int H.1 (fun r => ZMod.val_lt r) (viewC T.w) h1 h2 h3
    (td_exc h5 (fun t ht => ty_one t (by omega))
      (fun r _ => (ZMod.natCast_zmod_val r).symm)) (tc_marks h4)

theorem sizes_large (hN : m % 4 = T.N % 4) (hm : T.N + 36 ≤ m) : Sizes 20 T.N 8 8 m := by
  unfold Sizes; omega

theorem td_int_large {C fuel : ℕ} (H : Fits T.w T.k m n) (h : T.CkAll C fuel)
    (hN : m % 4 = T.N % 4) (hm : T.N + 36 ≤ m) :
    IntData T.w T.k (T.nxZ (tyL T.N (m := m))) (T.dlZ (tyL T.N))
      (fExc T.δ T.F (T.nxZ (tyL T.N)) (T.fr m (T.N + 20)) (T.fc (T.N + 20))) := by
  obtain ⟨a1, h1, h2, h3, h4, h5⟩ := h
  exact td_int H.1 (tyL_lt T.N) (viewL (by norm_num) hN (by omega) (by omega)) h1 h2 h3
    (td_exc h5 (ty_large (by omega)) (ty_large2))
    (tm_marks (sizes_large hN hm) (by omega) h4)

/-- **One table, one `m`**, without new rows. -/
theorem td_faces_one (H : Fits T.w T.k m n) (h : T.CkOne m) (hd : T.CkDia (nmC m) m) :
    ∃ R : Rot m m n, m * (m + n) + 2 * (m * n) ≤ 2 * R.faces + T.F * T.δ := by
  obtain ⟨g, e, h1, h2, h3, h4⟩ := H.split
  have I := td_int_one H h
  have hh := td_faceTab (T := T) (ty := fun r : ZMod m => r.val)
    (fun t ht => ty_one t (by have := h.1; omega)) (Or.inl rfl) h.2.2.2.2.2
  have hD := td_dia (viewC T.w) hd
  exact (tab_stage h1 h2 H.1 h3 H.2.1 h4 I hh (fun b c hc => Or.inl (hD b c hc))).faces
    (ZMod.card m) (tab_strict h1 h2 H.1 h3 hD)

/-- **One table, one `m`**, with up to `F` new rows. -/
theorem td_ops_one (H : Fits T.w T.k m n) (h : T.CkOne m) (hO : T.CkO m) (hδ : 1 ≤ T.δ)
    (hs : (m + n) % 4 = (T.δ + 2) % 4) (hc : T.CkCov m (nmC m) m) (j : ℕ) (hj : j ≤ T.F)
    (hd : j = T.F ∨ T.CkDia (nmC m) m) :
    ∃ R : Rot (m + j) m n, (m + j) * (m + n) + 2 * (m * n) ≤ 2 * R.faces + (T.F - j) * T.δ := by
  obtain ⟨g, e, h1, h2, h3, h4⟩ := H.split
  have I := td_int_one H h
  have hty : ∀ t, t < T.N → (fun r : ZMod m => r.val) ((t : ℕ) : ZMod m) = t :=
    fun t ht => ty_one t (by have := h.1; omega)
  have hh := td_faceTab (T := T) hty (Or.inl rfl) h.2.2.2.2.2
  have ho := td_opTab (T := T) hty (Or.inl rfl) (le_of_eq h.1) h.2.2.2.2.2 hO
  have hC := td_cov (T := T) (ty := fun r : ZMod m => r.val) (viewC T.w) (le_of_eq h.1)
    (Or.inl rfl) h.2.2.2.2.2 (fun r _ => (ZMod.natCast_zmod_val r).symm) hc
  exact (tab_stage h1 h2 H.1 h3 H.2.1 h4 I hh hC).ops (ZMod.card m) hδ hs
    (tab_ready h1 h2 H.1 h3 H.2.1 h4 (by omega) hδ I hh ho) j hj
    (hd.imp_right fun hd => tab_strict h1 h2 H.1 h3 (td_dia (viewC T.w) hd))

/-- **One table for all large `m`**, without new rows. -/
theorem td_faces_large {C fuel : ℕ} (H : Fits T.w T.k m n)
    (h : T.CkAll C fuel) (hd : T.CkDia (nmL 20 T.N) (20 + T.N + 4)) (hN : m % 4 = T.N % 4)
    (hm : T.N + 36 ≤ m) :
    ∃ R : Rot m m n, m * (m + n) + 2 * (m * n) ≤ 2 * R.faces + T.F * T.δ := by
  obtain ⟨g, e, h1, h2, h3, h4⟩ := H.split
  have I := td_int_large H h hN hm
  obtain ⟨a1, -, -, -, -, h5⟩ := h
  have hh := td_faceTab (T := T) (ty := tyL T.N (m := m)) (ty_large (by omega))
    (Or.inr ⟨by omega, by omega⟩) h5
  have hD := td_dia (viewL (m := m) (w := T.w) (by norm_num) hN (by omega) (by omega)) hd
  exact (tab_stage h1 h2 H.1 h3 H.2.1 h4 I hh (fun b c hc => Or.inl (hD b c hc))).faces
    (ZMod.card m) (tab_strict h1 h2 H.1 h3 hD)

/-- **One table for all large `m`**, with up to `F` new rows. -/
theorem td_ops_large {C fuel : ℕ} (H : Fits T.w T.k m n)
    (h : T.CkAll C fuel) (hO : T.CkO (T.N + 20)) (hδ : 1 ≤ T.δ)
    (hc : T.CkCov (T.N + 20) (nmL 20 T.N) (20 + T.N + 4)) (hN : m % 4 = T.N % 4)
    (hm : T.N + 36 ≤ m) (hs : (m + n) % 4 = (T.δ + 2) % 4) (j : ℕ) (hj : j ≤ T.F)
    (hd : j = T.F ∨ T.CkDia (nmL 20 T.N) (20 + T.N + 4)) :
    ∃ R : Rot (m + j) m n, (m + j) * (m + n) + 2 * (m * n) ≤ 2 * R.faces + (T.F - j) * T.δ := by
  obtain ⟨g, e, h1, h2, h3, h4⟩ := H.split
  have I := td_int_large H h hN hm
  obtain ⟨a1, -, -, -, -, h5⟩ := h
  have hty := ty_large (m := m) (N := T.N) (by omega)
  have hMM : T.N + 20 = m ∨ (T.N + T.w < T.N + 20 ∧ T.N + 20 ≤ m) := Or.inr ⟨by omega, by omega⟩
  have V := viewL (m := m) (w := T.w) (S := 20) (N := T.N) (by norm_num) hN (by omega) (by omega)
  have hh := td_faceTab (T := T) (ty := tyL T.N (m := m)) hty hMM h5
  have ho := td_opTab (T := T) (ty := tyL T.N (m := m)) hty hMM (by omega) h5 hO
  have hC := td_cov (T := T) V (by omega) hMM h5 ty_large2 hc
  exact (tab_stage h1 h2 H.1 h3 H.2.1 h4 I hh hC).ops (ZMod.card m) hδ hs
    (tab_ready h1 h2 H.1 h3 H.2.1 h4 (by omega) hδ I hh ho) j hj
    (hd.imp_right fun hd => tab_strict h1 h2 H.1 h3 (td_dia V hd))

end

end WhiteGenus
