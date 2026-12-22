import conjectures.white_genus.Fold

/-!
# The marks of a table for all large `m`

At a mark the row `r` is followed by the row `r + inc (type of r) - 16`. In the periodic part
every row is joined to the row four places further (`CkP`), so there are at most four classes of
rows there, and going around `ZMod m` the classes on the left of the special rows are the
classes on the right. From everywhere near the special rows one gets into the periodic part
(`CkX`), and the four classes are joined through the special rows (`CkE`). `strand_all`: these
finitely many checks on the line `nmL` show that everything is one cycle, for all large `m` in
one residue class mod 4.
-/

set_option linter.unusedSectionVars false

namespace WhiteGenus

open Function

/-- For an injective map of a finite type reaching is symmetric. -/
theorem Rch.symm_inj {α : Type} [Finite α] {f : α → α} (hf : Injective f) {x y : α}
    (h : Rch f x y) : Rch f y x := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨p, hp, hv⟩ := exists_period hf x
  obtain ⟨i, rfl⟩ := h
  refine ⟨p * i + p - i, ?_⟩
  have hle : i ≤ p * i := Nat.le_mul_of_pos_left i hp
  rw [← iterate_add_apply, show p * i + p - i + i = p * (i + 1) by
    rw [Nat.sub_add_cancel (by omega)]; ring, iterate_mul]
  exact iterate_fixed hv _

/-- One step on the line. -/
def lG (S N : ℕ) (inc : ℕ → ℕ) (u : ℕ) : ℕ := u + inc (nmL S N u) - 16

/-- One step in the periodic part. -/
def pG (N : ℕ) (inc : ℕ → ℕ) (z : ℕ) : ℕ := z + inc (N + z % 4) - 16

/-- Walk on the line until a place at least `a` or below `e` is met; the answer is the class of
this place plus 1, and `0` if this fails. -/
def exitc (S N : ℕ) (inc : ℕ → ℕ) (e a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, u => if a ≤ u then (u - S - N) % 4 + 1 else if u < e then u % 4 + 1 else
      if 16 ≤ u + inc (nmL S N u) then exitc S N inc e a f (lG S N inc u) else 0

/-- `t` is reached from `i` in at most `n` steps with `h1` and `h2`. -/
def reach0 (h1 h2 : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Bool
  | 0, i => i == t
  | n + 1, i => i == t || reach0 h1 h2 t n (h1 i) || reach0 h1 h2 t n (h2 i)

/-- In the periodic part a row is joined to the row four places to the right or to the left. -/
def CkP (N D : ℕ) (inc : ℕ → ℕ) : Prop := ∀ p, p < 4 → ∃ j, j < 5 ∧
  ((pG N inc)^[j] (64 + p) = 68 + p ∨ (pG N inc)^[j] (64 + p) = 60 + p) ∧
  ∀ i, i < j → 64 + p ≤ (pG N inc)^[i] (64 + p) + D ∧ (pG N inc)^[i] (64 + p) ≤ 64 + p + D

/-- From everywhere in and near the special rows one gets out. -/
def CkX (S N e D fuel : ℕ) (inc : ℕ → ℕ) : Prop := ∀ u, u < S + N + D + 4 →
  u < e ∨ exitc S N inc e (S + N + D + 4) fuel u ≠ 0

/-- The four classes are joined. -/
def CkE (S N e D fuel : ℕ) (inc : ℕ → ℕ) : Prop := ∃ t, t < 4 ∧ ∀ i, i < 4 →
  reach0 (fun i => exitc S N inc e (S + N + D + 4) fuel (e + i) - 1)
    (fun i => exitc S N inc e (S + N + D + 4) fuel (S + N + D + i) - 1) t 3 i = true

instance (N D : ℕ) (inc : ℕ → ℕ) : Decidable (CkP N D inc) := by unfold CkP; infer_instance
instance (S N e D fuel : ℕ) (inc : ℕ → ℕ) : Decidable (CkX S N e D fuel inc) := by
  unfold CkX; infer_instance
instance (S N e D fuel : ℕ) (inc : ℕ → ℕ) : Decidable (CkE S N e D fuel inc) := by
  unfold CkE; infer_instance

/-- The sizes in the checks for the marks. -/
def Sizes (S N e D m : ℕ) : Prop :=
  S % 4 = 0 ∧ e % 4 = 0 ∧ D % 4 = 0 ∧ e + 4 + D ≤ S ∧ D ≤ 48 ∧ 4 ≤ D ∧ 16 ≤ S ∧ m % 4 = N % 4 ∧
  N + S + D ≤ m ∧ N + 2 * D + 20 ≤ m

section

variable {m : ℕ} [NeZero m] {S N e D fuel : ℕ} {φ : ZMod m → ZMod m} {inc : ℕ → ℕ}

theorem strand_all (hφ : ∀ r, φ r = r + (((inc (tyL N r) : ℤ) - 16 : ℤ) : ZMod m))
    (hinj : Injective φ) (hinc : ∀ t, inc t < 32) (hs : Sizes S N e D m)
    (c1 : CkP N D inc) (c2 : CkX S N e D fuel inc) (c3 : CkE S N e D fuel inc) (r t : ZMod m) :
    ∃ i : ℕ, φ^[i] r = t := by
  obtain ⟨hS, he4, hD4, heS, hD48, hD, hS16, hN, hm1, hm2⟩ := hs
  obtain ⟨t₀, ht₀, c3⟩ := c3
  set ρ : ℕ → ZMod m := fun u => ((u : ℕ) : ZMod m) - ((S : ℕ) : ZMod m) with hρ
  have hsy : ∀ {x y}, Rch φ x y → Rch φ y x := fun h => h.symm_inj hinj
  have hρm : ∀ u, ρ (u + m) = ρ u := by
    intro u; simp only [hρ]; push_cast; rw [ZMod.natCast_self, add_zero]
  have hstep : ∀ u, u < S + m → 16 ≤ u + inc (nmL S N u) → φ (ρ u) = ρ (lG S N inc u) := by
    intro u h1 h2
    rw [hφ]
    have h3 : tyL N (ρ u) = nmL S N u := tyL_line hS hN (by omega) h1
    rw [h3]
    simp only [hρ, lG]
    rw [Nat.cast_sub h2]; push_cast; ring
  -- a path in the periodic part
  have hpath : ∀ v p j, S + N + D ≤ v → v + D < S + m → p = (v - S - N) % 4 →
      (∀ i, i < j → 64 + p ≤ (pG N inc)^[i] (64 + p) + D ∧
        (pG N inc)^[i] (64 + p) ≤ 64 + p + D) →
      ∀ i, i ≤ j → φ^[i] (ρ v) = ρ (v + (pG N inc)^[i] (64 + p) - (64 + p)) := by
    intro v p j h1 h2 hp h4 i
    induction i with
    | zero => intro _; show ρ v = ρ (v + (64 + p) - (64 + p)); rw [Nat.add_sub_cancel]
    | succ i ih =>
      intro hi
      obtain ⟨h5, h6⟩ := h4 i (by omega)
      rw [iterate_succ_apply', ih (by omega), iterate_succ_apply']
      generalize (pG N inc)^[i] (64 + p) = z at h5 h6 ⊢
      have h7 : nmL S N (v + z - (64 + p)) = N + z % 4 := by
        unfold nmL
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
      rw [hstep _ (by omega) (by omega)]
      unfold lG pG
      rw [h7]
      congr 1; omega
  have hfour : ∀ u, S + N + D ≤ u → u + 4 + D < S + m → Rch φ (ρ u) (ρ (u + 4)) := by
    intro u h1 h2
    obtain ⟨p, hp⟩ : ∃ p, p = (u - S - N) % 4 := ⟨_, rfl⟩
    obtain ⟨j, -, h3 | h3, h4⟩ := c1 p (by omega)
    · refine ⟨j, ?_⟩
      rw [hpath u p j h1 (by omega) hp h4 j le_rfl, h3]
      congr 1; omega
    · refine hsy ⟨j, ?_⟩
      rw [hpath (u + 4) p j (by omega) (by omega) (by omega) h4 j le_rfl, h3]
      congr 1; omega
  -- the four classes
  have hclass : ∀ k i, i < 4 → S + N + D + i + 4 * k + D < S + m →
      Rch φ (ρ (S + N + D + i + 4 * k)) (ρ (S + N + D + i)) := by
    intro k
    induction k with
    | zero => intro i _ _; exact Rch.refl _
    | succ k ih =>
      intro i hi h1
      exact (hsy (hfour (S + N + D + i + 4 * k) (by omega) (by omega))).trans
        (ih i hi (by omega))
  have hcl : ∀ u i, S + N + D ≤ u → u + D < S + m → i = (u - S - N) % 4 →
      Rch φ (ρ u) (ρ (S + N + D + i)) := by
    intro u i h1 h2 h3
    have := hclass ((u - S - N - D) / 4) i (by omega) (by omega)
    rwa [show S + N + D + i + 4 * ((u - S - N - D) / 4) = u by omega] at this
  have hleft : ∀ u i, u + D < S → i = u % 4 → Rch φ (ρ u) (ρ (S + N + D + i)) := by
    intro u i h1 h2
    rw [← hρm u]
    exact hcl (u + m) i (by omega) (by omega) (by omega)
  have hexit : ∀ f u, u < S + N + D + 4 + 16 → exitc S N inc e (S + N + D + 4) f u ≠ 0 →
      Rch φ (ρ u) (ρ (S + N + D + (exitc S N inc e (S + N + D + 4) f u - 1))) := by
    intro f
    induction f with
    | zero => intro u _ h; exact absurd rfl h
    | succ f ih =>
      intro u hu h
      unfold exitc at h ⊢
      by_cases h1 : S + N + D + 4 ≤ u
      · rw [ite_eq_left h1, Nat.add_sub_cancel]
        exact hcl u _ (by omega) (by omega) rfl
      · rw [ite_eq_right h1] at h ⊢
        by_cases h2 : u < e
        · rw [ite_eq_left h2, Nat.add_sub_cancel]
          exact hleft u _ (by omega) rfl
        · rw [ite_eq_right h2] at h ⊢
          by_cases h3 : 16 ≤ u + inc (nmL S N u)
          · rw [ite_eq_left h3] at h ⊢
            have h4 := hinc (nmL S N u)
            exact (Rch.one (hstep u (by omega) h3)).trans
              (ih _ (by unfold lG; omega) h)
          · rw [ite_eq_right h3] at h; exact absurd rfl h
  have hex' : ∀ u, e ≤ u → u < S + N + D + 4 →
      Rch φ (ρ u) (ρ (S + N + D + (exitc S N inc e (S + N + D + 4) fuel u - 1))) :=
    fun u h1 h2 => hexit fuel u (by omega) ((c2 u h2).resolve_left (by omega))
  have hlt : ∀ f u, exitc S N inc e (S + N + D + 4) f u - 1 < 4 := by
    intro f
    induction f with
    | zero => intro u; show 0 - 1 < 4; omega
    | succ f ih =>
      intro u; unfold exitc
      split_ifs
      · omega
      · omega
      · exact ih _
      · omega
  have hent : ∀ n i, i < 4 → reach0 (fun i => exitc S N inc e (S + N + D + 4) fuel (e + i) - 1)
      (fun i => exitc S N inc e (S + N + D + 4) fuel (S + N + D + i) - 1) t₀ n i = true →
      Rch φ (ρ (S + N + D + i)) (ρ (S + N + D + t₀)) := by
    intro n
    induction n with
    | zero =>
      intro i _ h
      have h' : i = t₀ := by simpa [reach0] using h
      rw [h']; exact Rch.refl _
    | succ n ih =>
      intro i hi h
      unfold reach0 at h
      rw [Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · have h' : i = t₀ := by simpa using h
        rw [h']; exact Rch.refl _
      · exact ((hsy (hleft (e + i) i (by omega) (by omega))).trans
          (hex' (e + i) (by omega) (by omega))).trans (ih _ (hlt _ _) h)
      · exact (hex' (S + N + D + i) (by omega) (by omega)).trans (ih _ (hlt _ _) h)
  have hall : ∀ v, Rch φ v (ρ (S + N + D + t₀)) := by
    intro v
    obtain ⟨u, h1, h2, h3⟩ : ∃ u, e ≤ u ∧ u < e + m ∧ ρ u = v := by
      refine ⟨e + (v + ((S : ℕ) : ZMod m) - ((e : ℕ) : ZMod m)).val, by omega, ?_, ?_⟩
      · have := ZMod.val_lt (v + ((S : ℕ) : ZMod m) - ((e : ℕ) : ZMod m)); omega
      · simp only [hρ]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [← h3]
    by_cases h4 : u < S + N + D + 4
    · exact (hex' u h1 h4).trans (hent 3 _ (hlt _ _) (c3 _ (hlt _ _)))
    · exact (hcl u _ (by omega) (by omega) rfl).trans (hent 3 _ (by omega) (c3 _ (by omega)))
  exact (hall r).trans (hsy (hall t))

end

/-! ### The marks of a packed table -/

/-- The shift of the inverse map, plus 16; `C` holds these shifts, 5 bits each. -/
def TMdi (C k t c : ℕ) : ℕ := (C >>> (5 * (k * t + c))) % 32

/-- All checks for the marks of a table for all large `m`. -/
def TD.CkMark (T : TD) (C S L e D fuel : ℕ) : Prop := ∀ c, c < T.k →
  (∀ u, u < L → TMdi C T.k (nmL S T.N (u + T.w)) c ≤ 16 + T.w ∧
    16 ≤ TMdi C T.k (nmL S T.N (u + T.w)) c + T.w ∧
    T.dn (nmL S T.N (u + TMdi C T.k (nmL S T.N (u + T.w)) c + T.w - 16)) (T.w + 1 + c) +
      TMdi C T.k (nmL S T.N (u + T.w)) c = 32) ∧
  CkP T.N D (fun t => T.dn t (T.w + 1 + c)) ∧
  CkX S T.N e D fuel (fun t => T.dn t (T.w + 1 + c)) ∧
  CkE S T.N e D fuel (fun t => T.dn t (T.w + 1 + c))

instance (T : TD) (C S L e D fuel : ℕ) : Decidable (T.CkMark C S L e D fuel) := by
  unfold TD.CkMark; infer_instance

theorem tm_marks {m : ℕ} [NeZero m] {T : TD} {C S e D fuel : ℕ} (hs : Sizes S T.N e D m)
    (hw : 2 * T.w ≤ S) (h : T.CkMark C S (S + T.N + 4) e D fuel) (c : ℕ) (hc : c < T.k)
    (r t : ZMod m) :
    ∃ i : ℕ, (fun x => x + ((T.dlZ (tyL T.N) x (T.w + 1 + c) : ℤ) : ZMod m))^[i] r = t := by
  obtain ⟨h1, h2, h3, h4⟩ := h c hc
  have V := viewL (m := m) (w := T.w) hs.1 hs.2.2.2.2.2.2.2.1 hw
    (by have := hs.2.2.2.2.2.2.2.2.1; omega)
  set f : ZMod m → ZMod m :=
    fun x => x + ((T.dlZ (tyL T.N) x (T.w + 1 + c) : ℤ) : ZMod m) with hf
  set g : ZMod m → ZMod m :=
    fun x => x + (((TMdi C T.k (tyL T.N x) c : ℤ) - 16 : ℤ) : ZMod m) with hg
  have hfg : ∀ x, f (g x) = x := by
    intro x
    obtain ⟨u, hu, h5, -, h6⟩ := V.at x
    obtain ⟨h7, h8, h9⟩ := h1 u hu
    rw [← h5] at h7 h8 h9
    rw [← h6 _ h7 h8] at h9
    show g x + (((T.dn (tyL T.N (g x)) (T.w + 1 + c) : ℤ) - 16 : ℤ) : ZMod m) = x
    have h10 : (T.dn (tyL T.N (g x)) (T.w + 1 + c) : ℤ) - 16 =
        16 - (TMdi C T.k (tyL T.N x) c : ℤ) := by
      have : T.dn (tyL T.N (g x)) (T.w + 1 + c) + TMdi C T.k (tyL T.N x) c = 32 := h9
      omega
    rw [h10, hg]; push_cast; ring
  have hsurj : Surjective f := fun x => ⟨g x, hfg x⟩
  have hinjf : Injective f := Finite.injective_iff_surjective.mpr hsurj
  exact strand_all (φ := f) (inc := fun t => T.dn t (T.w + 1 + c)) (fun x => rfl) hinjf
    (fun t => Nat.mod_lt _ (by norm_num)) hs h2 h3 h4 r t

/-! ### The marks of a table for one `m` -/

/-- The check for the marks if every row has its own type. -/
def TD.CkMarkC (T : TD) (m : ℕ) : Prop := ∀ c, c < T.k →
  (∃ v, v < m ∧ (v + T.dn v (T.w + 1 + c) + (16 * m - 16)) % m = 0) ∧
  ∀ t, t < m → walk (fun r => (r + T.dn r (T.w + 1 + c) + (16 * m - 16)) % m) m t (m + 1) 0 = true

instance (T : TD) (m : ℕ) : Decidable (T.CkMarkC m) := by unfold TD.CkMarkC; infer_instance

theorem tc_marks {m : ℕ} [NeZero m] {T : TD} (h : T.CkMarkC m) (c : ℕ) (hc : c < T.k)
    (r t : ZMod m) :
    ∃ i : ℕ, (fun x => x + ((T.dlZ (fun r : ZMod m => r.val) x (T.w + 1 + c) : ℤ) : ZMod m))^[i] r
      = t := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨⟨v₀, h1, h2⟩, h3⟩ := h c hc
  set f : ZMod m → ZMod m :=
    fun x => x + ((T.dlZ (fun r : ZMod m => r.val) x (T.w + 1 + c) : ℤ) : ZMod m) with hf
  set g : ℕ → ℕ := fun r => (r + T.dn r (T.w + 1 + c) + (16 * m - 16)) % m with hg
  have hfg : ∀ x, x < m → f ((x : ℕ) : ZMod m) = ((g x : ℕ) : ZMod m) := by
    intro x hx
    show ((x : ℕ) : ZMod m) +
      (((T.dn (((x : ℕ) : ZMod m).val) (T.w + 1 + c) : ℤ) - 16 : ℤ) : ZMod m) = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx, hg]
    simp only [ZMod.natCast_mod]
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
  have hglt : ∀ x, g x < m := fun x => Nat.mod_lt _ hpos
  have hit : ∀ i, ((g^[i] 0 : ℕ) : ZMod m) = f^[i] 0 ∧ g^[i] 0 < m := by
    intro i
    induction i with
    | zero => exact ⟨by simp, hpos⟩
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih.1, hfg _ ih.2]; exact ⟨rfl, hglt _⟩
  refine Rch.cyc (x₀ := (0 : ZMod m)) (fun v => ?_) ⟨((v₀ : ℕ) : ZMod m), ?_⟩ r t
  · obtain ⟨i, h4, -⟩ := walk_spec _ _ _ _ _ (h3 v.val (ZMod.val_lt v))
    refine ⟨i, ?_⟩
    rw [← (hit i).1]
    have h4' : g^[i] 0 = v.val := h4
    rw [h4', ZMod.natCast_zmod_val]
  · rw [hfg _ h1]
    have : g v₀ = 0 := h2
    rw [this]; simp

end WhiteGenus
