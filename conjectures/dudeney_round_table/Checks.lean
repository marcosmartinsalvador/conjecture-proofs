import conjectures.dudeney_round_table.Count

/-! The statement and Dudeney's own words. He asks that nobody has the same two neighbours twice;
`Claim` says that every two people are the neighbours of a third on exactly one day. With his number of days
these are the same (`dudeneys_words`), and no plan without a repeat can be longer (`no_longer`). -/

namespace DudeneyRoundTable

/-- Nobody has the same two neighbours on two different days. -/
def NoRepeat {n : ℕ} {D : Type} (s : D → (ZMod n ≃ Fin n)) : Prop :=
  ∀ x y z : Fin n, ∀ d d', SitsBetween (s d) x y z → SitsBetween (s d') x y z → d = d'

theorem three_0 {X : Type} {a b c : X} {h1 : a ≠ b} {h2 : b ≠ c} {h3 : a ≠ c} : three a b c h1 h2 h3 0 = a := rfl
theorem three_1 {X : Type} {a b c : X} {h1 : a ≠ b} {h2 : b ≠ c} {h3 : a ≠ c} : three a b c h1 h2 h3 1 = b := rfl
theorem three_2 {X : Type} {a b c : X} {h1 : a ≠ b} {h2 : b ≠ c} {h3 : a ≠ c} : three a b c h1 h2 h3 2 = c := rfl

/-- All ordered triples `left, middle, right` that are read off a plan. -/
theorem exists_triples {n : ℕ} (hn : 3 ≤ n) {D : Type} (s : D → (ZMod n ≃ Fin n)) :
    ∃ f : D × ZMod n × Bool → (Fin 3 ↪ Fin n), (∀ p, SitsBetween (s p.1) (f p 0) (f p 1) (f p 2)) ∧
      (NoRepeat s → Function.Injective f) := by
  obtain ⟨h1, h2⟩ := two_ne_zero_zmod hn
  have n1 : ∀ i : ZMod n, i - 1 ≠ i := fun i h => h1 (by linear_combination -h)
  have n2 : ∀ i : ZMod n, i ≠ i + 1 := fun i h => h1 (by linear_combination -h)
  have n3 : ∀ i : ZMod n, i - 1 ≠ i + 1 := fun i h => h2 (by linear_combination -h)
  let f : D × ZMod n × Bool → (Fin 3 ↪ Fin n) := fun p =>
    if p.2.2 then
      three (s p.1 (p.2.1 - 1)) (s p.1 p.2.1) (s p.1 (p.2.1 + 1)) ((s p.1).injective.ne (n1 _))
        ((s p.1).injective.ne (n2 _)) ((s p.1).injective.ne (n3 _))
    else
      three (s p.1 (p.2.1 + 1)) (s p.1 p.2.1) (s p.1 (p.2.1 - 1)) ((s p.1).injective.ne (n2 _).symm)
        ((s p.1).injective.ne (n1 _).symm) ((s p.1).injective.ne (n3 _).symm)
  have hf : ∀ p, SitsBetween (s p.1) (f p 0) (f p 1) (f p 2) := by
    rintro ⟨d, i, b⟩
    cases b
    · exact ⟨i, by simp [f, three_0, three_1, three_2], Or.inr ⟨by simp [f, three_0, three_1, three_2], by simp [f, three_0, three_1, three_2]⟩⟩
    · exact ⟨i, by simp [f, three_0, three_1, three_2], Or.inl ⟨by simp [f, three_0, three_1, three_2], by simp [f, three_0, three_1, three_2]⟩⟩
  refine ⟨f, hf, ?_⟩
  rintro hs ⟨d, i, b⟩ ⟨d', i', b'⟩ h
  have hd : d = d' := hs _ _ _ d d' (hf (d, i, b)) (by have := hf (d', i', b'); rwa [← h] at this)
  subst hd
  have e1 : i = i' := by
    have := congrArg (fun e : Fin 3 ↪ Fin n => e 1) h
    cases b <;> cases b' <;> simpa [f, three_0, three_1, three_2] using this
  subst e1
  have e0 := congrArg (fun e : Fin 3 ↪ Fin n => e 0) h
  cases b <;> cases b'
  · rfl
  · exact absurd ((s d).injective (by simpa [f, three_0, three_1, three_2] using e0)) (n3 i).symm
  · exact absurd ((s d).injective (by simpa [f, three_0, three_1, three_2] using e0)) (n3 i)
  · rfl

theorem card_triples {n : ℕ} (hn : 3 ≤ n) : Fintype.card (Fin 3 ↪ Fin n) = (n - 1) * (n - 2) * (2 * n) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, show (k + 3 - 1) * (k + 3 - 2) * (2 * (k + 3)) =
    2 * ((k + 2) * (k + 1) * (k + 3)) by rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]; ring]
  simp [Nat.descFactorial]; ring

/-- A plan without a repeat has at most `(n - 1)(n - 2)/2` days. -/
theorem no_longer {n : ℕ} (hn : 3 ≤ n) {D : Type} [Fintype D] (s : D → (ZMod n ≃ Fin n)) (hs : NoRepeat s) :
    Fintype.card D ≤ (n - 1) * (n - 2) / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, -, hinj⟩ := exists_triples hn s
  have h := Fintype.card_le_of_injective f (hinj hs)
  rw [card_triples hn, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    show (n - 1) * (n - 2) * (2 * n) / 2 = (n - 1) * (n - 2) * n by
      rw [show (n - 1) * (n - 2) * (2 * n) = 2 * ((n - 1) * (n - 2) * n) by ring]; omega] at h
  have h' : Fintype.card D * 2 ≤ (n - 1) * (n - 2) := Nat.le_of_mul_le_mul_right (c := n) (by linarith) (by omega)
  omega

/-- Dudeney's own words are the same as "exactly one day". -/
theorem dudeneys_words {n : ℕ} (hn : 3 ≤ n) (s : Fin ((n - 1) * (n - 2) / 2) → (ZMod n ≃ Fin n)) :
    NoRepeat s ↔ ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → ∃! day, SitsBetween (s day) x y z := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := two_ne_zero_zmod hn
  constructor
  · intro hs x y z hxy hyz hxz
    obtain ⟨f, hf, hinj⟩ := exists_triples hn s
    have hcard : Fintype.card (Fin ((n - 1) * (n - 2) / 2) × ZMod n × Bool) = Fintype.card (Fin 3 ↪ Fin n) := by
      rw [card_triples hn, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin]
      have h2 : 2 ∣ (n - 1) * (n - 2) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        rw [show k + 3 - 1 = (k + 1) + 1 by omega, show k + 3 - 2 = k + 1 by omega, mul_comm]
        exact (Nat.even_mul_succ_self (k + 1)).two_dvd
      obtain ⟨c, hc⟩ := h2
      rw [hc, show 2 * c / 2 = c by omega, show 2 * c * (2 * n) = 2 * (c * (n * 2)) by ring]
      omega
    have hsurj := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj hs, hcard⟩).2
    obtain ⟨p, hp⟩ := hsurj (three x y z hxy hyz hxz)
    have := hf p
    rw [hp] at this
    exact ⟨p.1, by simpa [three_0, three_1, three_2] using this, fun d' hd' => hs x y z d' p.1 hd' (by simpa [three_0, three_1, three_2] using this)⟩
  · intro h x y z d d' hd hd'
    have hne : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
      have n1 : ∀ i : ZMod n, i - 1 ≠ i := fun i h => h1 (by linear_combination -h)
      have n2 : ∀ i : ZMod n, i ≠ i + 1 := fun i h => h1 (by linear_combination -h)
      have n3 : ∀ i : ZMod n, i - 1 ≠ i + 1 := fun i h => h2 (by linear_combination -h)
      obtain ⟨i, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hd
      · exact ⟨(s d).injective.ne (n1 i), (s d).injective.ne (n2 i), (s d).injective.ne (n3 i)⟩
      · exact ⟨(s d).injective.ne (n2 i).symm, (s d).injective.ne (n1 i).symm, (s d).injective.ne (n3 i).symm⟩
    exact (h x y z hne.1 hne.2.1 hne.2.2).unique hd hd'

end DudeneyRoundTable
