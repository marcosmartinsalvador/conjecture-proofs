import conjectures.dudeney_round_table.Statement

/-! Counting: if every triple is covered, it is covered once. -/

namespace DudeneyRoundTable

/-- The right number of seatings, and every triple covered. -/
def Covers (n : ℕ) : Prop :=
  ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D) (s : D → (ZMod n ≃ X)),
    Fintype.card X = n ∧ 2 * Fintype.card D = (n - 1) * (n - 2) ∧
      ∀ x y z : X, x ≠ y → y ≠ z → x ≠ z → ∃ d, SitsBetween (s d) x y z

/-- Three different things, in order. -/
def three {X : Type} (a b c : X) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : Fin 3 ↪ X :=
  ⟨![a, b, c], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

theorem two_ne_zero_zmod {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 := by
  constructor
  · intro h
    have := (ZMod.natCast_eq_zero_iff 1 n).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos this
    omega
  · intro h
    have := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega

theorem Covers.exact {n : ℕ} (hn : 3 ≤ n) (h : Covers n) :
    ∃ seating : Fin ((n - 1) * (n - 2) / 2) → (ZMod n ≃ Fin n),
      ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → ∃! day, SitsBetween (seating day) x y z := by
  classical
  obtain ⟨X, D, _, _, s, hX, hD, hs⟩ := h
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := two_ne_zero_zmod hn
  -- all triples of different people
  have n1 : ∀ i : ZMod n, i - 1 ≠ i := fun i h => h1 (by linear_combination -h)
  have n2 : ∀ i : ZMod n, i ≠ i + 1 := fun i h => h1 (by linear_combination -h)
  have n3 : ∀ i : ZMod n, i - 1 ≠ i + 1 := fun i h => h2 (by linear_combination -h)
  let f : D × ZMod n × Bool → (Fin 3 ↪ X) := fun p =>
    if p.2.2 then
      three (s p.1 (p.2.1 - 1)) (s p.1 p.2.1) (s p.1 (p.2.1 + 1)) ((s p.1).injective.ne (n1 _))
        ((s p.1).injective.ne (n2 _)) ((s p.1).injective.ne (n3 _))
    else
      three (s p.1 (p.2.1 + 1)) (s p.1 p.2.1) (s p.1 (p.2.1 - 1)) ((s p.1).injective.ne (n2 _).symm)
        ((s p.1).injective.ne (n1 _).symm) ((s p.1).injective.ne (n3 _).symm)
  have hsurj : Function.Surjective f := by
    intro e
    obtain ⟨d, i, hi, h | h⟩ := hs (e 0) (e 1) (e 2) (by simp) (by simp) (by simp)
    · refine ⟨(d, i, true), ?_⟩
      ext a
      fin_cases a <;> simp [f, three, h.1, h.2, hi]
    · refine ⟨(d, i, false), ?_⟩
      ext a
      fin_cases a <;> simp [f, three, h.1, h.2, hi]
  have hcard : Fintype.card (D × ZMod n × Bool) = Fintype.card (Fin 3 ↪ X) := by
    rw [Fintype.card_embedding_eq, hX, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool,
      Fintype.card_fin]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp only [Nat.descFactorial] at hD ⊢
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 3 - 2 = k + 1 := by omega
    rw [e1, e2] at hD
    rw [e1, e2]
    calc Fintype.card D * ((k + 3) * 2) = (2 * Fintype.card D) * (k + 3) := by ring
      _ = _ := by rw [hD]; simp; ring
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard⟩).1
  have key : ∀ x y z : X, x ≠ y → y ≠ z → x ≠ z → ∃! d, SitsBetween (s d) x y z := by
    intro x y z hxy hyz hxz
    obtain ⟨d, hd⟩ := hs x y z hxy hyz hxz
    refine ⟨d, hd, fun d' hd' => ?_⟩
    have get : ∀ d, SitsBetween (s d) x y z → ∃ i b, ∀ a, f (d, i, b) a = ![x, y, z] a := by
      rintro d ⟨i, hi, h | h⟩
      · exact ⟨i, true, fun a => by fin_cases a <;> simp [f, three, h.1, h.2, hi]⟩
      · exact ⟨i, false, fun a => by fin_cases a <;> simp [f, three, h.1, h.2, hi]⟩
    obtain ⟨i, b, h⟩ := get d hd
    obtain ⟨i', b', h'⟩ := get d' hd'
    have : f (d', i', b') = f (d, i, b) := by
      ext a
      rw [h, h']
    exact congrArg Prod.fst (hinj this)
  have cD : Fintype.card D = (n - 1) * (n - 2) / 2 := by omega
  let eD : Fin ((n - 1) * (n - 2) / 2) ≃ D := (Fintype.equivFinOfCardEq cD).symm
  let eX : X ≃ Fin n := Fintype.equivFinOfCardEq hX
  refine ⟨fun d => (s (eD d)).trans eX, fun x y z hxy hyz hxz => ?_⟩
  obtain ⟨d, hd, hu⟩ := key (eX.symm x) (eX.symm y) (eX.symm z) (by simpa) (by simpa) (by simpa)
  have tr : ∀ d, SitsBetween ((s d).trans eX) x y z ↔ SitsBetween (s d) (eX.symm x) (eX.symm y) (eX.symm z) := by
    intro d
    simp only [SitsBetween, Equiv.trans_apply, Equiv.eq_symm_apply]
  refine ⟨eD.symm d, ?_, fun d' hd' => ?_⟩
  · simpa [tr] using hd
  · rw [Equiv.eq_symm_apply]
    exact hu _ ((tr _).1 hd')

end DudeneyRoundTable
