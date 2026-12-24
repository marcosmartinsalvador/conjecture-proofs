import conjectures.kotzig_cubes.Orbit

/-! Numbers of classes, disjoint bases, and complete graphs on `2 ^ d * t` vertices for the least
`t` with `2 ^ d * t = 1 (mod d)`. -/

namespace Kotzig

/-! ### Arithmetic -/

theorem two_mul_le_two_pow : ∀ j, 1 ≤ j → 2 * j ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

theorem sq_le {d : ℕ} (hd : 3 ≤ d) (ho : d % 2 = 1) : (d - 1) * (d - 1) ≤ 2 ^ (d - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, d - 1 = 2 * j := ⟨(d - 1) / 2, by omega⟩
  rw [hj]
  have h := two_mul_le_two_pow j (by omega)
  calc 2 * j * (2 * j) ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul h h
    _ = 2 ^ (2 * j) := by rw [← pow_add]; congr 1; omega

theorem cube_le {d : ℕ} (hd : 7 ≤ d) (ho : d % 2 = 1) :
    (d - 1) * (d - 1) * (d - 1) ≤ 2 ^ (d - 1) * (d - 2) + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, d = 2 * j + 1 := ⟨d / 2, by omega⟩
  have h5 : ∀ j, 3 ≤ j → 5 * (j * j) ≤ 2 ^ (2 * j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by rw [mul_add, pow_add]; ring
      rw [this]; nlinarith
  have h := h5 j (by omega)
  have e1 : d - 1 = 2 * j := by omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  have e2 : d - 2 = 2 * i + 5 := by omega
  rw [e1, e2]
  have h2 : 5 * (j * j) * (2 * i + 5) ≤ 2 ^ (2 * j) * (2 * i + 5) := Nat.mul_le_mul_right _ h
  subst hi
  nlinarith

/-- Enough classes are left after `u` of them are used. -/
theorem exists_large {d u : ℕ} (hd : 2 ≤ d) (hdvd : (d : ℤ) ∣ 2 ^ d - u)
    (hb : u * (d - 1) ≤ 2 ^ (d - 1) * (d - 2) + d) :
    ∃ k, Large d k ∧ u + k * d = 2 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2] at hb
  have e3 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have h2 : m + 2 ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1); omega
  have hle : u ≤ 2 ^ (m + 2) := by
    rw [e3]
    by_contra h
    push Not at h
    have : (2 * 2 ^ (m + 1)) * (m + 1) ≤ u * (m + 1) := Nat.mul_le_mul_right _ h.le
    nlinarith
  have h3 : (m + 2) ∣ 2 ^ (m + 2) - u := by
    rw [← Int.natCast_dvd_natCast]
    push_cast [Nat.cast_sub hle]
    exact_mod_cast hdvd
  obtain ⟨k, hk⟩ := h3
  have hk' : u + k * (m + 2) = 2 ^ (m + 2) := by rw [mul_comm k]; omega
  refine ⟨k, ⟨by omega, ?_⟩, hk'⟩
  rw [e1]
  rw [e3] at hk'
  by_contra h
  push Not at h
  nlinarith

theorem bound_seven {d u : ℕ} (hd : 7 ≤ d) (ho : d % 2 = 1) (hu : u ≤ (d - 1) * (d - 1) + 1) :
    u * (d - 1) ≤ 2 ^ (d - 1) * (d - 2) + d := by
  have h := cube_le hd ho
  calc u * (d - 1) ≤ ((d - 1) * (d - 1) + 1) * (d - 1) := Nat.mul_le_mul_right _ hu
    _ = (d - 1) * (d - 1) * (d - 1) + (d - 1) := by ring
    _ ≤ _ := by omega

theorem bound_small {d u : ℕ} (hd : 3 ≤ d) (ho : d % 2 = 1) (hu : u ≤ (d - 2) * (d - 1) + 1) :
    u * (d - 1) ≤ 2 ^ (d - 1) * (d - 2) + d := by
  have h := sq_le hd ho
  calc u * (d - 1) ≤ ((d - 2) * (d - 1) + 1) * (d - 1) := Nat.mul_le_mul_right _ hu
    _ = (d - 1) * (d - 1) * (d - 2) + (d - 1) := by ring
    _ ≤ 2 ^ (d - 1) * (d - 2) + (d - 1) := by gcongr
    _ ≤ _ := by omega

/-! ### Disjoint bases -/

theorem exists_bases {d k : ℕ} (hk : Large d k) (hle : k * d + 1 ≤ 2 ^ d) (C : Type) [Fintype C]
    (hC : Fintype.card C ≤ k) : ∃ D : C × Fin d → W d, Function.Injective D ∧ (∀ x, D x ≠ 0) ∧
      ∀ y, LinearIndependent (ZMod 2) (fun a => D (y, a)) := by
  classical
  obtain ⟨S, hS, hcS⟩ := Finset.exists_subset_card_eq (s := ({0}ᶜ : Finset (W d))) (n := k * d) (by
    rw [Finset.card_compl]; simp; omega)
  have h0 : (0 : W d) ∉ S := fun h => by simpa using hS h
  obtain ⟨D, h1, h2, h3⟩ := split_large hk S h0 hcS
  obtain ⟨f⟩ : Nonempty (C ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using hC)
  refine ⟨fun x => D (f x.1) x.2, ?_, ?_, ?_⟩
  · rintro ⟨y, a⟩ ⟨y', a'⟩ h
    simp only at h
    have e1 := (h3 _ (h2 (f y) a)).unique ⟨a, rfl⟩ ⟨a', h.symm⟩
    have e2 := f.injective e1
    subst e2
    rw [(h1 (f y)).injective h]
  · rintro ⟨y, a⟩ h
    simp only at h
    have h4 := h2 (f y) a
    rw [h] at h4
    exact h0 h4
  · intro y; exact h1 (f y)

/-! ### Initial segments of `Fin d` -/

theorem card_lt {d n : ℕ} (hn : n ≤ d) :
    (Finset.univ.filter fun a : Fin d => a.val < n).card = n := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun a : Fin d => a.val < n).map Fin.valEmbedding = Finset.range n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩
  rw [this, Finset.card_range]

theorem card_ge {d n : ℕ} (hn : n ≤ d) :
    (Finset.univ.filter fun a : Fin d => ¬ a.val < n).card = d - n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (fun a : Fin d => a.val < n)
  rw [card_lt hn, Finset.card_univ, Fintype.card_fin] at h
  omega

/-! ### The parameters -/

/-- `r = 2 ^ d mod d` and `t` is its inverse mod `d`. -/
structure Par (d r t : ℕ) : Prop where
  hd : 3 ≤ d
  odd : d % 2 = 1
  r0 : 0 < r
  rd : r < d
  t0 : 0 < t
  td : t < d
  hr : (d : ℤ) ∣ 2 ^ d - r
  ht : (d : ℤ) ∣ t * r - 1

theorem Par.colours {d r t : ℕ} (h : Par d r t) : ∃ k, Large d k ∧ k * d + 1 ≤ 2 ^ d ∧ t ≤ k ∧
    (5 ≤ d → d ≤ k) := by
  obtain ⟨hd, odd, r0, rd, t0, td, hr, ht⟩ := h
  obtain ⟨k, hk, hk'⟩ := exists_large (u := r) (by omega) hr (bound_small hd odd (by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
    have : m + 3 - 1 = m + 2 := by omega
    have : m + 3 - 2 = m + 1 := by omega
    simp only [*]; nlinarith))
  have h1 := sq_le hd odd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
  rw [e1] at h1
  refine ⟨k, hk, by omega, ?_, fun h5 => ?_⟩
  · by_contra hc
    push Not at hc
    have : k * (m + 3) ≤ (m + 1) * (m + 3) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · by_contra hc
    push Not at hc
    have : k * (m + 3) ≤ (m + 2) * (m + 3) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    nlinarith

/-- Two different elements of `ZMod t` in the order of their values. -/
theorem exists_ordered {t : ℕ} [NeZero t] {p q : ZMod t} (h : p ≠ q) :
    ∃ j : {j : ZMod t × ZMod t // j.1.val < j.2.val},
      (j.1.1 = p ∧ j.1.2 = q) ∨ (j.1.1 = q ∧ j.1.2 = p) := by
  rcases lt_trichotomy p.val q.val with h1 | h1 | h1
  · exact ⟨⟨(p, q), h1⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd (ZMod.val_injective t h1) h
  · exact ⟨⟨(q, p), h1⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem ordered_unique {t : ℕ} {j j' : {j : ZMod t × ZMod t // j.1.val < j.2.val}}
    (h : (j.1.1 = j'.1.1 ∧ j.1.2 = j'.1.2) ∨ (j.1.1 = j'.1.2 ∧ j.1.2 = j'.1.1)) : j = j' := by
  obtain ⟨⟨a, b⟩, hj⟩ := j
  obtain ⟨⟨a', b'⟩, hj'⟩ := j'
  simp only at h hj hj'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

/-- **The base case**: the complete graph on `2 ^ d * t` vertices. -/
theorem dec_base {d r t : ℕ} [NeZero t] (h : Par d r t) :
    Dec d (⊤ : SimpleGraph (W d × ZMod t)) := by
  classical
  obtain ⟨k, hk, hk1, htk, -⟩ := h.colours
  obtain ⟨hd, odd, r0, rd, t0, td, hr, ht⟩ := h
  obtain ⟨D, hD, hD0, hDi⟩ := exists_bases hk hk1 (ZMod t) (by rwa [ZMod.card])
  let J := {j : ZMod t × ZMod t // j.1.val < j.2.val}
  let I : J → ZMod t → ZMod t → ZMod t × Fin d → Prop := fun j p q x =>
    x.1 = j.1.1 + j.1.2 ∧ ((x.2.val < d - r ∧ p = q ∧ (p = j.1.1 ∨ p = j.1.2)) ∨
      (¬ x.2.val < d - r ∧ ((p = j.1.1 ∧ q = j.1.2) ∨ (p = j.1.2 ∧ q = j.1.1))))
  let U : ZMod t → ZMod t → Finset (ZMod t × Fin d) := fun p q =>
    if p = q then (Finset.univ.erase (p + p)) ×ˢ (Finset.univ.filter fun a => a.val < d - r)
    else {p + q} ×ˢ (Finset.univ.filter fun a => ¬ a.val < d - r)
  have key := complete (d := d) (H := fun _ _ : ZMod t => True) (fun _ _ _ => trivial) hD hD0 I
    ?_ ?_ (fun _ _ _ _ _ => trivial) ?_ U ?_ ?_ ?_
  · refine key.congr fun a b => ?_
    rw [SimpleGraph.top_adj]
    constructor
    · exact fun h => h.1
    · intro h
      have h0 : a.2 = b.2 → a.1 + b.1 ≠ 0 := by
        intro h1 h2
        have := eq_add_iff.1 h2
        rw [add_zero] at this
        exact h (Prod.ext this.symm h1)
      exact ⟨h, ⟨trivial, h0⟩, ⟨trivial, fun h1 => h0 h1.symm⟩⟩
  · intro j
    have hne : j.1.1 ≠ j.1.2 := fun h => by
      have := j.2; rw [h] at this; omega
    refine dec_two hne (hDi (j.1.1 + j.1.2)) (fun a => a.val < d - r) ?_
    intro p q u
    constructor
    · rintro ⟨⟨y, a⟩, rfl, h1, h2⟩
      simp only at h1 h2
      subst h1
      exact ⟨a, rfl, h2⟩
    · rintro ⟨a, rfl, h2⟩
      exact ⟨(j.1.1 + j.1.2, a), rfl, rfl, h2⟩
  · rintro j p q x ⟨h1, ⟨h2, rfl, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨h1, Or.inl ⟨h2, rfl, h3⟩⟩
    · exact ⟨h1, Or.inr ⟨h2, h3.symm.imp And.symm And.symm⟩⟩
  · rintro p q x j j' ⟨h1, h2⟩ ⟨h1', h2'⟩
    apply ordered_unique
    rw [h1] at h1'
    rcases h2 with ⟨a1, rfl, a2⟩ | ⟨a1, a2⟩ <;> rcases h2' with ⟨b1, b0, b2⟩ | ⟨b1, b2⟩
    · rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> rw [← a2, ← b2] at h1' ⊢
      · exact Or.inl ⟨rfl, add_left_cancel h1'⟩
      · exact Or.inr ⟨rfl, by rw [add_comm j'.1.1] at h1'; exact add_left_cancel h1'⟩
      · exact Or.inr ⟨by rw [add_comm] at h1'; exact add_left_cancel h1', rfl⟩
      · exact Or.inl ⟨add_right_cancel h1', rfl⟩
    · exact absurd a1 b1
    · exact absurd b1 a1
    · rcases a2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rintro p q ⟨y, a⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [U, ite_true, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨j, hj⟩ := exists_ordered (p := p) (q := y - p) (fun h => h1 (by rw [← sub_eq_iff_eq_add]; exact h.symm))
        refine ⟨j, ?_, Or.inl ⟨h2, rfl, ?_⟩⟩
        · rcases hj with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> ring
        · rcases hj with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> tauto
      · rintro ⟨j, h1, ⟨h2, -, h3⟩ | ⟨h2, h3⟩⟩
        · refine ⟨?_, h2⟩
          simp only at h1
          rintro rfl
          have hne : j.1.1 ≠ j.1.2 := fun h => by
            have := j.2; rw [h] at this; omega
          rcases h3 with rfl | rfl
          · exact hne (add_left_cancel h1)
          · exact hne (add_right_cancel h1).symm
        · exfalso
          have := j.2
          rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b] at this <;> omega
    · simp only [U, hpq, ite_false, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, h2⟩
        obtain ⟨j, hj⟩ := exists_ordered hpq
        refine ⟨j, ?_, Or.inr ⟨h2, ?_⟩⟩
        · rcases hj with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] ; ring
        · rcases hj with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> tauto
      · rintro ⟨j, h1, ⟨h2, h, h3⟩ | ⟨h2, h3⟩⟩
        · exact absurd h hpq
        · refine ⟨?_, h2⟩
          simp only at h1
          rw [h1]
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · ring
  · intro p _
    have hc : (U p p).card = (t - 1) * (d - r) := by
      simp only [U, ite_true]
      rw [Finset.card_product, card_lt (by omega), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    rw [hc]
    refine exists_large (by omega) ?_ (bound_small hd odd ?_)
    · obtain ⟨a, ha⟩ := hr
      obtain ⟨b, hb⟩ := ht
      refine ⟨a - (t - 1) + b, ?_⟩
      push_cast [Nat.cast_sub rd.le, Nat.cast_sub (show 1 ≤ t from t0)]
      linear_combination ha + hb
    · have : (t - 1) * (d - r) ≤ (d - 2) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
  · intro p q hpq _
    have hc : (U p q).card = r := by
      simp only [U, hpq, ite_false]
      rw [Finset.card_product, card_ge (by omega), Finset.card_singleton]
      omega
    rw [hc]
    obtain ⟨k, h1, h2⟩ := exists_large (u := r) (by omega) hr (bound_small hd odd (by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
      have : m + 3 - 1 = m + 2 := by omega
      have : m + 3 - 2 = m + 1 := by omega
      simp only [*]; nlinarith))
    exact ⟨k, h1, r0, h2⟩

end Kotzig
