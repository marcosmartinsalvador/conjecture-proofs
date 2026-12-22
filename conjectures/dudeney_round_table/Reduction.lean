import conjectures.dudeney_round_table.Cycle

/-! The reduction: colour classes of one graph on `2r + 2` points give all the round tables. -/

namespace DudeneyRoundTable

/-- The points: the residues mod `2r + 1`, and one point `none` at infinity. -/
abbrev Pt (r : ℕ) : Type := Option (ZMod (2 * r + 1))

variable {r : ℕ}

/-- The fixed matching: `x` with `-x`, and `0` with infinity. -/
def F (v : Pt r) : Pt r := match v with
  | none => some 0
  | some x => if x = 0 then none else some (-x)

/-- One half of 2 mod `2r + 1`. -/
def hf (r : ℕ) : ZMod (2 * r + 1) := (r : ZMod (2 * r + 1)) + 1

theorem two_hf : 2 * hf r = 1 := by
  have h : ((2 * r + 1 : ℕ) : ZMod (2 * r + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  unfold hf
  linear_combination h

/-- The chain: `x` with `1 - x`, and one half with infinity. -/
def A (v : Pt r) : Pt r := match v with
  | none => some (hf r)
  | some x => if x = hf r then none else some (1 - x)

/-- The graph that has to be split into matchings. -/
def U (v w : Pt r) : Prop := match v, w with
  | some x, some y => Odd (x + y).val
  | none, some x => Odd (2 * x).val
  | some x, none => Odd (2 * x).val
  | none, none => False

/-- Move everything by `t`. -/
def T (t : ZMod (2 * r + 1)) : Pt r ≃ Pt r := Equiv.optionCongr (Equiv.addRight t)

@[simp] theorem T_none (t : ZMod (2 * r + 1)) : T t (none : Pt r) = none := rfl
@[simp] theorem T_some (t x : ZMod (2 * r + 1)) : T t (some x) = some (x + t) := rfl

theorem half_eq {x y : ZMod (2 * r + 1)} (h : 2 * x = 2 * y) : x = y := by
  linear_combination hf r * h - (x - y) * two_hf (r := r)

theorem F_F (v : Pt r) : F (F v) = v := by
  match v with
  | none => simp [F]
  | some x => by_cases h : x = 0 <;> simp [F, h]

theorem F_ne (v : Pt r) : F v ≠ v := by
  match v with
  | none => simp [F]
  | some x =>
    by_cases h : x = 0
    · simp [F, h]
    · simp only [F, h, ite_false, ne_eq, Option.some.injEq]
      intro h2
      exact h (half_eq (by linear_combination -h2))

theorem A_A (v : Pt r) : A (A v) = v := by
  match v with
  | none => simp [A]
  | some x =>
    by_cases h : x = hf r
    · simp [A, h]
    · have : 1 - x ≠ hf r := fun h2 => h (by linear_combination -h2 - two_hf (r := r))
      simp [A, h, this]

theorem A_ne (v : Pt r) : A v ≠ v := by
  match v with
  | none => simp [A]
  | some x =>
    by_cases h : x = hf r
    · simp [A, h]
    · simp only [A, h, ite_false, ne_eq, Option.some.injEq]
      intro h2
      exact h (half_eq (by linear_combination -h2 - two_hf (r := r)))

theorem conn_A : Conn (F (r := r)) A := by
  intro R hR hF hA
  have step : ∀ x : ZMod (2 * r + 1), R (some x) (some (x + 1)) := by
    intro x
    by_cases h : x + hf r = 0
    · have h1 := hF (some x)
      have : x ≠ 0 ∨ x = 0 := by tauto
      rcases this with h0 | h0
      · have e : (-x : ZMod (2 * r + 1)) = x + 1 := by linear_combination -2 * h + two_hf (r := r)
        simpa [F, h0, e] using h1
      · have h2 := hA (some x)
        subst h0
        by_cases h3 : (0 : ZMod (2 * r + 1)) = hf r
        · -- only when `2r + 1 = 1`
          have h4 : (0 : ZMod (2 * r + 1)) = 1 := by
            have := two_hf (r := r); rw [← h3] at this; simpa using this
          rw [zero_add, ← h4]
          exact hR.refl _
        · simpa [A, h3] using h2
    · by_cases h0 : x = 0
      · subst h0
        have h3 : (0 : ZMod (2 * r + 1)) ≠ hf r := fun h3 => h (by rw [← h3]; ring)
        simpa [A, h3] using hA (some 0)
      · have h1 := hF (some x)
        have h2 := hA (some (-x))
        have h3 : -x ≠ hf r := fun h3 => h (by linear_combination -h3)
        simp only [F, h0, ite_false] at h1
        simp only [A, h3, ite_false] at h2
        have := hR.trans h1 h2
        rwa [show (1 : ZMod (2 * r + 1)) - -x = x + 1 by ring] at this
  have all : ∀ k : ℕ, R (some 0) (some (k : ZMod (2 * r + 1))) := by
    intro k
    induction k with
    | zero => simpa using hR.refl _
    | succ k ih => push_cast; exact hR.trans ih (step _)
  have all' : ∀ v : Pt r, R (some 0) v := by
    intro v
    match v with
    | none => simpa [F] using hF (some 0)
    | some x =>
      have := all x.val
      rwa [ZMod.natCast_zmod_val] at this
  exact fun v w => hR.trans (hR.symm (all' v)) (all' w)

theorem odd_or {s : ZMod (2 * r + 1)} (h : s ≠ 0) : Odd s.val ∨ Odd (-s).val := by
  have : NeZero s := ⟨h⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt s
  rcases Nat.even_or_odd s.val with h1 | h1
  · right
    rw [Nat.odd_sub (by omega)]
    simp [h1]
  · exact Or.inl h1

theorem U_symm {v w : Pt r} (h : U v w) : U w v := by
  match v, w, h with
  | some x, some y, h => simpa [U, add_comm] using h
  | none, some x, h => simpa [U] using h
  | some x, none, h => simpa [U] using h

/-- Two different points are a pair of the fixed matching after a move. -/
theorem end_pair {y z : Pt r} (h : z ≠ y) : ∃ t v, z = T t (F v) ∧ y = T t v := by
  match y, z, h with
  | none, none, h => exact absurd rfl h
  | none, some c, _ => exact ⟨c, none, by simp [F], rfl⟩
  | some b, none, _ => exact ⟨b, some 0, by simp [F], by simp⟩
  | some b, some c, h =>
    have hv : hf r * (b - c) ≠ 0 := fun h0 => h (by
      congr 1
      linear_combination 2 * (-h0) + (b - c) * two_hf (r := r))
    refine ⟨hf r * (b + c), some (hf r * (b - c)), ?_, ?_⟩
    · simp only [F, hv, ite_false, T_some, Option.some.injEq]
      linear_combination -c * two_hf (r := r)
    · simp only [T_some, Option.some.injEq]
      linear_combination -b * two_hf (r := r)

/-- Two different points are a pair of the chain after a move. -/
theorem chain_pair {x z : Pt r} (h : x ≠ z) : ∃ t v, x = T t v ∧ z = T t (A v) := by
  match x, z, h with
  | none, none, h => exact absurd rfl h
  | none, some c, _ => exact ⟨c - hf r, none, rfl, by simp [A]⟩
  | some b, none, _ => exact ⟨b - hf r, some (hf r), by simp, by simp [A]⟩
  | some b, some c, h =>
    have h2 := two_hf (r := r)
    have hv : b - hf r * (b + c - 1) ≠ hf r := fun h0 => h (by
      congr 1
      linear_combination 2 * h0 + (b + c) * h2)
    refine ⟨hf r * (b + c - 1), some (b - hf r * (b + c - 1)), by simp, ?_⟩
    simp only [A, hv, ite_false, T_some, Option.some.injEq]
    linear_combination -(b + c - 1) * h2

/-- Every three points, one of them in the middle, are a pair of the fixed matching followed by an edge of
`U`, after a move. -/
theorem triple' {x y z : Pt r} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ t v w, U v w ∧ ((x = T t (F v) ∧ y = T t v ∧ z = T t w) ∨ (z = T t (F v) ∧ y = T t v ∧ x = T t w)) := by
  have h2 := two_hf (r := r)
  have half : ∀ b c : ZMod (2 * r + 1), b ≠ c → hf r * (b - c) ≠ 0 := fun b c h h0 => h (by
    linear_combination 2 * h0 - (b - c) * h2)
  match x, y, z with
  | some a, some b, some c =>
    have hac : c - a ≠ 0 := fun h => hxz (by rw [sub_eq_zero.1 h])
    have hab : b ≠ a := fun h => hxy (by rw [h])
    have hbc : b ≠ c := fun h => hyz (by rw [h])
    rcases odd_or hac with h | h
    · refine ⟨hf r * (b + a), some (hf r * (b - a)), some (c - hf r * (b + a)), ?_, Or.inl ⟨?_, ?_, by simp⟩⟩
      · simp only [U]
        rwa [show hf r * (b - a) + (c - hf r * (b + a)) = c - a by linear_combination -a * h2]
      · simp only [F, half b a hab, ite_false, T_some, Option.some.injEq]
        linear_combination -a * h2
      · simp only [T_some, Option.some.injEq]
        linear_combination -b * h2
    · refine ⟨hf r * (b + c), some (hf r * (b - c)), some (a - hf r * (b + c)), ?_, Or.inr ⟨?_, ?_, by simp⟩⟩
      · simp only [U]
        rwa [show hf r * (b - c) + (a - hf r * (b + c)) = -(c - a) by linear_combination -c * h2]
      · simp only [F, half b c hbc, ite_false, T_some, Option.some.injEq]
        linear_combination -c * h2
      · simp only [T_some, Option.some.injEq]
        linear_combination -b * h2
  | some a, none, some c =>
    have hac : 2 * (c - a) ≠ 0 := fun h => hxz (by
      rw [half_eq (r := r) (x := c) (y := a) (by linear_combination h)])
    rcases odd_or hac with h | h
    · exact ⟨a, none, some (c - a), h, Or.inl ⟨by simp [F], rfl, by simp⟩⟩
    · refine ⟨c, none, some (a - c), ?_, Or.inr ⟨by simp [F], rfl, by simp⟩⟩
      simp only [U]
      rwa [show 2 * (a - c) = -(2 * (c - a)) by ring]
  | none, some b, some c =>
    have hbc : c - b ≠ 0 := fun h => hyz (by rw [sub_eq_zero.1 h])
    have hbc' : b ≠ c := fun h => hyz (by rw [h])
    rcases odd_or hbc with h | h
    · refine ⟨b, some 0, some (c - b), ?_, Or.inl ⟨by simp [F], by simp, by simp⟩⟩
      simpa [U] using h
    · refine ⟨hf r * (b + c), some (hf r * (b - c)), none, ?_, Or.inr ⟨?_, ?_, rfl⟩⟩
      · simp only [U]
        rwa [show 2 * (hf r * (b - c)) = -(c - b) by linear_combination (b - c) * h2]
      · simp only [F, half b c hbc', ite_false, T_some, Option.some.injEq]
        linear_combination -c * h2
      · simp only [T_some, Option.some.injEq]
        linear_combination -b * h2
  | some c, some b, none =>
    have hbc : c - b ≠ 0 := fun h => hxy (by rw [sub_eq_zero.1 h])
    have hbc' : b ≠ c := fun h => hxy (by rw [h])
    rcases odd_or hbc with h | h
    · refine ⟨b, some 0, some (c - b), ?_, Or.inr ⟨by simp [F], by simp, by simp⟩⟩
      simpa [U] using h
    · refine ⟨hf r * (b + c), some (hf r * (b - c)), none, ?_, Or.inl ⟨?_, ?_, rfl⟩⟩
      · simp only [U]
        rwa [show 2 * (hf r * (b - c)) = -(c - b) by linear_combination (b - c) * h2]
      · simp only [F, half b c hbc', ite_false, T_some, Option.some.injEq]
        linear_combination -c * h2
      · simp only [T_some, Option.some.injEq]
        linear_combination -b * h2
  | none, none, _ => exact absurd rfl hxy
  | _, none, none => exact absurd rfl hyz
  | none, some _, none => exact absurd rfl hxz

theorem triple {x y z : Pt r} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ t v w, v ≠ w ∧ U v w ∧
      ((x = T t (F v) ∧ y = T t v ∧ z = T t w) ∨ (z = T t (F v) ∧ y = T t v ∧ x = T t w)) := by
  obtain ⟨t, v, w, hU, h⟩ := triple' hxy hyz hxz
  refine ⟨t, v, w, ?_, hU, h⟩
  rintro rfl
  rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact hyz (h1.trans h2.symm)
  · exact hxy (h2.trans h1.symm)

/-- A split of `U` into `r` matchings, each of which makes one round with the fixed matching. -/
structure Split (r : ℕ) (J : Type) where
  C : J → Pt r → Pt r
  inv : ∀ j v, C j (C j v) = v
  ne : ∀ j v, C j v ≠ v
  conn : ∀ j, Conn F (C j)
  cov : ∀ v w, v ≠ w → U v w → ∃ j, C j v = w

theorem SitsBetween.map {n : ℕ} {X Y : Type} {s : ZMod n ≃ X} {x y z : X} (h : SitsBetween s x y z)
    (g : X ≃ Y) : SitsBetween (s.trans g) (g x) (g y) (g z) := by
  obtain ⟨i, hi, h | h⟩ := h
  · exact ⟨i, by simp [hi], Or.inl ⟨by simp [h.1], by simp [h.2]⟩⟩
  · exact ⟨i, by simp [hi], Or.inr ⟨by simp [h.1], by simp [h.2]⟩⟩

theorem card_Pt : Fintype.card (Pt r) = 2 * (r + 1) := by
  rw [Fintype.card_option, ZMod.card]; ring

/-- An even number of people. -/
theorem Split.even {J : Type} [Fintype J] (hJ : Fintype.card J = r) (S : Split r J) : Covers (2 * r + 2) := by
  have h := fun j => table_plain (k := r + 1) (by omega) F_F (S.inv j) F_ne (S.ne j) (S.conn j) card_Pt
  choose s hs using h
  refine ⟨Pt r, ZMod (2 * r + 1) × J, inferInstance, inferInstance, fun p => (s p.2).trans (T p.1), ?_, ?_, ?_⟩
  · rw [card_Pt]; ring
  · rw [Fintype.card_prod, ZMod.card, hJ, show 2 * r + 2 - 1 = 2 * r + 1 by omega, show 2 * r + 2 - 2 = 2 * r by omega]
    ring
  · intro x y z hxy hyz hxz
    obtain ⟨t, v, w, hvw, hU, h⟩ := triple hxy hyz hxz
    obtain ⟨j, rfl⟩ := S.cov v w hvw hU
    have := (hs j v).map (T t)
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨(t, j), this⟩
    · exact ⟨(t, j), this.symm⟩

/-- An odd number of people: every matching has to contain a pair of the chain. -/
theorem Split.odd {J : Type} [Fintype J] (hJ : Fintype.card J = r) (S : Split r J)
    (disj : ∀ i j v, S.C i v = S.C j v → i = j) (hit : ∀ j, ∃ v, S.C j v = A v) : Covers (2 * r + 3) := by
  classical
  choose e he using hit
  -- the points used by the chosen pairs, and the pair that is left
  let g : J × Bool → Pt r := fun p => if p.2 then e p.1 else A (e p.1)
  have hg : ∀ p, S.C p.1 (g p) = A (g p) := by
    rintro ⟨j, b⟩
    cases b
    · simp only [g, Bool.false_eq_true, ite_false]
      rw [← he, S.inv, he, A_A]
    · simp [g, he]
  have ginj : Function.Injective g := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h1 := hg (i, b)
    have h2 := hg (j, c)
    rw [← h] at h2
    have h3 : i = j := disj _ _ _ (h1.trans h2.symm)
    subst h3
    cases b <;> cases c <;> simp [g] at h ⊢
    · exact A_ne _ h
    · exact A_ne _ h.symm
  have hcard : (Finset.univ.image g).card = 2 * r := by
    rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_prod, hJ, Fintype.card_bool]
    ring
  have hcompl : (Finset.univ.image g)ᶜ.card = 2 := by
    rw [Finset.card_compl, hcard, card_Pt]; omega
  obtain ⟨v₀, hv₀⟩ : ((Finset.univ.image g)ᶜ).Nonempty := Finset.card_pos.1 (by omega)
  have nin : ∀ p, g p ≠ v₀ := fun p h => by
    rw [Finset.mem_compl] at hv₀
    exact hv₀ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, h⟩)
  have gA : ∀ p : J × Bool, A (g p) = g (p.1, !p.2) := by
    rintro ⟨j, b⟩
    cases b <;> simp [g, A_A]
  have nin' : ∀ p, g p ≠ A v₀ := fun p h => nin (p.1, !p.2) (by rw [← gA, h, A_A])
  have rest : ∀ v, (∃ p, g p = v) ∨ v = v₀ ∨ v = A v₀ := by
    intro v
    by_cases hv : ∃ p, g p = v
    · exact Or.inl hv
    · right
      have hsub : ({v₀, A v₀} : Finset (Pt r)) ⊆ (Finset.univ.image g)ᶜ := by
        intro w hw
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨p, _, hp⟩
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact nin p hp
        · exact nin' p (hp.trans (Finset.mem_singleton.1 hw))
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [hcompl, Finset.card_pair (A_ne v₀).symm])
      have : v ∈ ({v₀, A v₀} : Finset (Pt r)) := by
        rw [heq, Finset.mem_compl, Finset.mem_image]
        rintro ⟨p, _, hp⟩
        exact hv ⟨p, hp⟩
      simpa using this
  -- the matchings together with the chain itself
  let M : Option J → Pt r → Pt r := fun j => match j with
    | none => A
    | some j => S.C j
  let e' : Option J → Pt r := fun j => match j with
    | none => v₀
    | some j => e j
  have hM : ∀ j v, M j (M j v) = v := by
    intro j v; cases j
    · exact A_A v
    · exact S.inv _ v
  have fM : ∀ j v, M j v ≠ v := by
    intro j v; cases j
    · exact A_ne v
    · exact S.ne _ v
  have cM : ∀ j, Conn F (M j) := by
    intro j; cases j
    · exact conn_A
    · exact S.conn _
  have Me : ∀ j, M j (e' j) = A (e' j) := by
    intro j; cases j
    · rfl
    · exact he _
  have cov : ∀ v, ∃ j, v = e' j ∨ v = M j (e' j) := by
    intro v
    rcases rest v with ⟨⟨j, b⟩, rfl⟩ | h
    · refine ⟨some j, ?_⟩
      cases b
      · right; simp [M, e', g, he]
      · left; simp [e', g]
    · exact ⟨none, h⟩
  have covU : ∀ v w, v ≠ w → U v w → ∃ j, M j v = w ∧ v ≠ e' j ∧ v ≠ M j (e' j) := by
    intro v w hvw hU
    obtain ⟨j, hj⟩ := S.cov v w hvw hU
    by_cases h : v = e' (some j) ∨ v = M (some j) (e' (some j))
    · have hv : ∃ p, g p = v ∧ p.1 = j := by
        rcases h with rfl | rfl
        · exact ⟨(j, true), by simp [g, e']⟩
        · exact ⟨(j, false), by simp [g, e', M, he]⟩
      obtain ⟨p, rfl, rfl⟩ := hv
      refine ⟨none, ?_, nin p, ?_⟩
      · show A (g p) = w
        rw [← hg p]; exact hj
      · exact nin' p
    · push Not at h
      exact ⟨some j, hj, h.1, h.2⟩
  have hh := fun j => table_insert (k := r + 1) (by omega) F_F (hM j) F_ne (fM j) (cM j) card_Pt (e' j)
  choose s hs1 hs2 hs3 hs4 using hh
  refine ⟨Option (Pt r), ZMod (2 * r + 1) × Option J, inferInstance, inferInstance,
    fun p => (s p.2).trans (Equiv.optionCongr (T p.1)), ?_, ?_, ?_⟩
  · rw [Fintype.card_option, card_Pt]; ring
  · rw [Fintype.card_prod, ZMod.card, Fintype.card_option, hJ, show 2 * r + 3 - 1 = 2 * r + 2 by omega,
      show 2 * r + 3 - 2 = 2 * r + 1 by omega]
    ring
  · -- the new person at one end
    have ends : ∀ y z : Pt r, z ≠ y → ∃ d : ZMod (2 * r + 1) × Option J,
        SitsBetween ((s d.2).trans (Equiv.optionCongr (T d.1))) (some z) (some y) none := by
      intro y z h
      obtain ⟨t, v, rfl, rfl⟩ := end_pair h
      obtain ⟨j, rfl | rfl⟩ := cov v
      · exact ⟨(t, j), by simpa using (hs2 j).map (Equiv.optionCongr (T t))⟩
      · exact ⟨(t, j), by simpa using (hs3 j).map (Equiv.optionCongr (T t))⟩
    intro x y z hxy hyz hxz
    match x, y, z with
    | none, none, _ => exact absurd rfl hxy
    | _, none, none => exact absurd rfl hyz
    | none, some _, none => exact absurd rfl hxz
    | some x, some y, none => exact ends y x (fun h => hxy (by rw [h]))
    | none, some y, some z =>
      obtain ⟨d, hd⟩ := ends y z (fun h => hyz (by rw [h]))
      exact ⟨d, hd.symm⟩
    | some x, none, some z =>
      obtain ⟨t, v, rfl, rfl⟩ := chain_pair (x := x) (z := z) (fun h => hxz (by rw [h]))
      obtain ⟨j, rfl | rfl⟩ := cov v
      · refine ⟨(t, j), ?_⟩
        have := (hs4 j).map (Equiv.optionCongr (T t))
        rw [Me] at this
        simpa using this
      · refine ⟨(t, j), ?_⟩
        have := ((hs4 j).map (Equiv.optionCongr (T t))).symm
        rw [Me, A_A]
        rw [Me] at this
        simpa using this
    | some x, some y, some z =>
      obtain ⟨t, v, w, hvw, hU, h⟩ := triple (x := x) (y := y) (z := z) (fun h => hxy (by rw [h]))
        (fun h => hyz (by rw [h])) (fun h => hxz (by rw [h]))
      obtain ⟨j, rfl, h1, h2⟩ := covU v w hvw hU
      have := (hs1 j v h1 h2).map (Equiv.optionCongr (T t))
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨(t, j), by simpa using this⟩
      · exact ⟨(t, j), by simpa using this.symm⟩

/-- Exchange two matchings on a part `W` that both of them keep. -/
def swap {J : Type} [DecidableEq J] (C : J → Pt r → Pt r) (P Q : J) (W : Set (Pt r)) [DecidablePred (· ∈ W)]
    (j : J) (v : Pt r) : Pt r :=
  if j = P then (if v ∈ W then C Q v else C P v)
  else if j = Q then (if v ∈ W then C P v else C Q v)
  else C j v

/-- The repair: all matchings but `Q` contain a pair of the chain, `P` contains two of them, and `W`
contains exactly one of these two. -/
theorem Split.repair {J : Type} [Fintype J] [DecidableEq J] (hJ : Fintype.card J = r) (S : Split r J)
    (disj : ∀ i j v, S.C i v = S.C j v → i = j) (P Q : J) (hPQ : P ≠ Q)
    (hit : ∀ j, j ≠ Q → ∃ v, S.C j v = A v) (W : Set (Pt r)) [DecidablePred (· ∈ W)]
    (WP : ∀ v, v ∈ W → S.C P v ∈ W) (WQ : ∀ v, v ∈ W → S.C Q v ∈ W)
    (h1 : ∃ v ∈ W, S.C P v = A v) (h2 : ∃ v, v ∉ W ∧ S.C P v = A v)
    (cP : Conn F (swap S.C P Q W P)) (cQ : Conn F (swap S.C P Q W Q)) : Covers (2 * r + 3) := by
  have WP' : ∀ v, v ∉ W → S.C P v ∉ W := fun v hv h => hv (by simpa [S.inv] using WP _ h)
  have WQ' : ∀ v, v ∉ W → S.C Q v ∉ W := fun v hv h => hv (by simpa [S.inv] using WQ _ h)
  have hQP := hPQ.symm
  let S' : Split r J :=
    { C := swap S.C P Q W
      inv := by
        intro j v
        by_cases hv : v ∈ W <;> by_cases h : j = P <;> by_cases h' : j = Q <;>
          simp [swap, h, h', hv, hPQ, hQP, WP v, WQ v, WP' v, WQ' v, S.inv]
      ne := by
        intro j v
        by_cases hv : v ∈ W <;> by_cases h : j = P <;> by_cases h' : j = Q <;>
          simp [swap, h, h', hv, hPQ, hQP, S.ne]
      conn := by
        intro j
        by_cases h : j = P
        · rw [h]; exact cP
        · by_cases h' : j = Q
          · rw [h']; exact cQ
          · have : swap S.C P Q W j = S.C j := by funext v; simp [swap, h, h']
            rw [this]; exact S.conn j
      cov := by
        intro v w hvw hU
        obtain ⟨j, hj⟩ := S.cov v w hvw hU
        by_cases hv : v ∈ W
        · by_cases h : j = P
          · rw [h] at hj; exact ⟨Q, by simp [swap, hQP, hv, hj]⟩
          · by_cases h' : j = Q
            · rw [h'] at hj; exact ⟨P, by simp [swap, hv, hj]⟩
            · exact ⟨j, by simp [swap, h, h', hj]⟩
        · refine ⟨j, ?_⟩
          by_cases h : j = P <;> by_cases h' : j = Q <;> simp [swap, h, h', hv, hQP, ← hj] }
  refine S'.odd hJ ?_ ?_
  · intro i j v h
    by_cases hv : v ∈ W
    · by_cases i1 : i = P <;> by_cases i2 : i = Q <;> by_cases j1 : j = P <;> by_cases j2 : j = Q <;>
        simp only [S', swap, i1, i2, j1, j2, hv, hPQ, hQP, ite_true, ite_false] at h ⊢ <;>
        first
        | exact absurd (i1.symm.trans i2) hPQ
        | exact absurd (j1.symm.trans j2) hPQ
        | exact absurd (disj _ _ _ h) (by first | exact hPQ | exact hQP | exact fun h => i1 h | exact fun h => i2 h | exact fun h => j1 h.symm | exact fun h => j2 h.symm)
        | exact disj _ _ _ h
        | skip
    · have : ∀ i, S'.C i v = S.C i v := by
        intro i
        by_cases i1 : i = P <;> by_cases i2 : i = Q <;> simp [S', swap, i1, i2, hv, hQP]
      rw [this, this] at h
      exact disj _ _ _ h
  · intro j
    by_cases h : j = P
    · obtain ⟨v, hv, h2⟩ := h2
      exact ⟨v, by simp [S', swap, h, hv, h2]⟩
    · by_cases h' : j = Q
      · obtain ⟨v, hv, h1⟩ := h1
        exact ⟨v, by simp [S', swap, h', hQP, hv, h1]⟩
      · obtain ⟨v, hv⟩ := hit j h'
        exact ⟨v, by simp [S', swap, h, h', hv]⟩

end DudeneyRoundTable
