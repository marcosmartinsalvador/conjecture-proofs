import conjectures.polyhedra_simple_grid.Arith

/-! Vectors with three coordinates over a commutative ring, and section 5 of `PROOF.md`: `exists_normal`, the choice of one
new vector in three steps. -/

namespace PolyhedraGrid

open Finset

section vec

variable {R : Type*} [CommRing R]

def ip (u v : Fin 3 → R) : R := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- cross product -/
def cr (u v : Fin 3 → R) : Fin 3 → R := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- determinant -/
def d3 (x y z : Fin 3 → R) : R := ip (cr x y) z

/-- a matrix applied to a vector -/
def ap (A : Fin 3 → Fin 3 → R) (v : Fin 3 → R) : Fin 3 → R := fun i => ip (A i) v

@[simp] theorem cr_0 (u v : Fin 3 → R) : cr u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] theorem cr_1 (u v : Fin 3 → R) : cr u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] theorem cr_2 (u v : Fin 3 → R) : cr u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

theorem forall3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption

/-- the curve `(r, r^2, r^3)` -/
def cu (r : R) : Fin 3 → R := ![r, r ^ 2, r ^ 3]

/-- the cubic polynomial `r ↦ a + ip w (cu r)` -/
def po (a : R) (w : Fin 3 → R) : Fin 4 → R := ![a, w 0, w 1, w 2]

theorem ev_po (a : R) (w : Fin 3 → R) (r : R) : ev (po a w) r = a + ip w (cu r) := by
  unfold ev po ip cu; simp; ring

end vec

theorem ip_le {u v : Fin 3 → ℤ} {a b : ℤ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) : |ip u v| ≤ 3 * (a * b) := by
  have h : ∀ i, |u i * v i| ≤ a * b := fun i => by
    rw [abs_mul]; exact mul_le_mul (hu i) (hv i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
  unfold ip
  refine (abs_add_three _ _ _).trans ?_
  linarith [h 0, h 1, h 2]

theorem cr_le {u v : Fin 3 → ℤ} {a b : ℤ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) (i : Fin 3) : |cr u v i| ≤ 2 * (a * b) := by
  have h : ∀ i j, |u i * v j| ≤ a * b := fun i j => by
    rw [abs_mul]; exact mul_le_mul (hu i) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
  have h' : ∀ i j k l, |u i * v j - u k * v l| ≤ 2 * (a * b) := fun i j k l =>
    (abs_sub _ _).trans (by linarith [h i j, h k l])
  revert i; rw [forall3]; simp only [cr_0, cr_1, cr_2]
  exact ⟨h' _ _ _ _, h' _ _ _ _, h' _ _ _ _⟩

theorem cu_le {r B : ℕ} (h : r < B) (i : Fin 3) : |cu (r : ℤ) i| ≤ (B : ℤ) ^ 3 := by
  have h1 : (1 : ℤ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have h2 : (r : ℤ) ≤ B := by exact_mod_cast h.le
  have h0 : (0 : ℤ) ≤ r := by positivity
  have key : ∀ m, m ≤ 3 → |(r : ℤ) ^ m| ≤ (B : ℤ) ^ 3 := fun m hm => by
    rw [abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ h0 h2 m).trans (pow_le_pow_right₀ h1 hm)
  revert i; rw [forall3]
  refine ⟨?_, key 2 (by norm_num), key 3 (by norm_num)⟩
  have := key 1 (by norm_num); simpa [cu] using this

theorem fun3_ne {w : Fin 3 → ℤ} (h : w ≠ 0) : ∃ i, w i ≠ 0 := by
  by_contra hcon; push Not at hcon; exact h (funext hcon)

/-- Section 5: a vector `n = β + P m`, with `m` below a bound that does not depend on the sizes of the matrices, such that no
matrix sends `n` to zero modulo a prime above `Y`. -/
theorem exists_normal {Y B k H N : ℕ} (hY : 0 < Y) (hk : 36 * H ^ 4 < Y ^ (k + 1)) {P : ℤ} (hP0 : 0 < P)
    (hPB : P * (B : ℤ) ^ 3 ≤ H) (hP : ∀ p : ℕ, p.Prime → Y < p → ¬(p : ℤ) ∣ P)
    (𝒜 : Finset (Fin 3 → Fin 3 → ℤ)) (h𝒜 : #𝒜 ≤ 43) (W : Finset (Fin 3 → ℤ)) (hW : #W ≤ N)
    (hB : 3 * (43 + N) + 3 * (43 * k) * (B / Y + 1) < B) {β : Fin 3 → ℤ} (hβ : ∀ i, |β i| ≤ H)
    (hA : ∀ A ∈ 𝒜, ∀ i j, |A i j| ≤ H)
    (h1 : ∀ A ∈ 𝒜, ∀ p : ℕ, p.Prime → Y < p → ∃ i j, ¬(p : ℤ) ∣ A i j)
    (h2 : ∀ A ∈ 𝒜, ∀ v, ap A v ≠ 0 → ∃ u, cr (ap A v) (ap A u) ≠ 0) (hW0 : ∀ w ∈ W, w ≠ 0) :
    ∃ m : Fin 3 → ℤ, (∀ i, |m i| ≤ 2 * (B : ℤ) ^ 4) ∧
      (∀ A ∈ 𝒜, ∀ p : ℕ, p.Prime → Y < p → ∃ i, ¬(p : ℤ) ∣ ap A (fun i => β i + P * m i) i) ∧
      ∀ w ∈ W, ip w (fun i => β i + P * m i) ≠ 0 := by
  classical
  have hB1 : 1 ≤ B := by omega
  have hB1' : (1 : ℤ) ≤ B := by exact_mod_cast hB1
  -- step 1
  have hA0 : ∀ A ∈ 𝒜, ∃ i j, A i j ≠ 0 := by
    intro A hA'
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Y + 1)
    obtain ⟨i, j, h⟩ := h1 A hA' p hp' (by omega)
    exact ⟨i, j, fun h0 => h (by rw [h0]; exact dvd_zero _)⟩
  choose! iA jA hiA using hA0
  obtain ⟨r1, hr1, h3, -⟩ := avoid (Y := Y) (B := B) hY (𝒜.disjSum W)
    (Sum.elim (fun A => po (ip (A (iA A)) β) (fun l => P * A (iA A) l)) (fun w => po (ip w β) (fun l => P * w l)))
    (by
      intro i hi
      rcases i with A | w
      · rw [inl_mem_disjSum] at hi
        have := mul_ne_zero hP0.ne' (hiA A hi)
        revert this; generalize jA A = j; intro this
        fin_cases j
        exacts [⟨1, this⟩, ⟨2, this⟩, ⟨3, this⟩]
      · rw [inr_mem_disjSum] at hi
        obtain ⟨j, hj⟩ := fun3_ne (hW0 w hi)
        have := mul_ne_zero hP0.ne' hj
        fin_cases j
        exacts [⟨1, this⟩, ⟨2, this⟩, ⟨3, this⟩])
    (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (by simp)
    (by rw [card_disjSum, card_empty]; have : 0 ≤ 3 * (43 * k) * (B / Y + 1) := Nat.zero_le _; omega)
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin 3 → ℤ, β' = fun i => β i + P * cu (r1 : ℤ) i := ⟨_, rfl⟩
  have e1 : ∀ w, ev (po (ip w β) (fun l => P * w l)) (r1 : ℤ) = ip w β' := fun w => by
    rw [ev_po, hβ']; unfold ip; ring
  have h4 : ∀ A ∈ 𝒜, ap A β' (iA A) ≠ 0 := fun A hA' => by
    have := h3 (Sum.inl A) (inl_mem_disjSum.2 hA'); rw [Sum.elim_inl, e1] at this; exact this
  have h5 : ∀ w ∈ W, ip w β' ≠ 0 := fun w hw => by
    have := h3 (Sum.inr w) (inr_mem_disjSum.2 hw); rw [Sum.elim_inr, e1] at this; exact this
  have s1 : ∀ i, |β' i| ≤ 2 * H := fun i => by
    rw [hβ']; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hP0]
    have := mul_le_mul_of_nonneg_left (cu_le hr1 i) hP0.le
    linarith [hβ i]
  have s2 : ∀ A ∈ 𝒜, ∀ i, |ap A β' i| ≤ 6 * H ^ 2 := fun A hA' i => by
    have := ip_le (hA A hA' i) s1
    calc _ ≤ _ := this
      _ = _ := by ring
  have hH1 : (1 : ℤ) ≤ H := le_trans (by nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 3]) hPB
  have hH4 : (H : ℤ) ^ 2 ≤ H ^ 4 := pow_le_pow_right₀ hH1 (by norm_num)
  have few : ∀ z : ℤ, z ≠ 0 → |z| ≤ 36 * H ^ 4 → #{p ∈ z.natAbs.primeFactors | Y < p} ≤ k := fun z hz hz' =>
    few_primes hY hk hz (by push_cast; exact hz')
  have mem : ∀ {z : ℤ} {p : ℕ}, z ≠ 0 → p.Prime → Y < p → (p : ℤ) ∣ z → p ∈ {p ∈ z.natAbs.primeFactors | Y < p} := by
    intro z p hz hp hp' hd
    rw [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, Int.natCast_dvd.1 hd, Int.natAbs_ne_zero.2 hz⟩, hp'⟩
  -- step 2
  have h6 : ∀ A ∈ 𝒜, ∃ j l, cr (ap A β') (fun i => A i l) j ≠ 0 := by
    intro A hA'
    obtain ⟨u, hu⟩ := h2 A hA' β' (fun h => h4 A hA' (by rw [h]; rfl))
    obtain ⟨j, hj⟩ := fun3_ne hu
    by_contra hcon
    push Not at hcon
    apply hj
    have e : ∀ j, cr (ap A β') (ap A u) j = ∑ l, u l * cr (ap A β') (fun i => A i l) j := by
      intro j; rw [Fin.sum_univ_three]
      revert j; rw [forall3]; simp only [cr_0, cr_1, cr_2]
      generalize ap A β' = y
      unfold ap ip
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [e]; simp only [hcon, mul_zero, sum_const_zero]
  choose! jA' lA hjA using h6
  have h7 : ∀ A : Fin 3 → Fin 3 → ℤ, ∀ p : ℕ, ∃ i, (A ∈ 𝒜 → p.Prime → Y < p → ∃ j, ¬(p : ℤ) ∣ A i j) := by
    intro A p
    by_cases h : A ∈ 𝒜 ∧ p.Prime ∧ Y < p
    · obtain ⟨i, j, hij⟩ := h1 A h.1 p h.2.1 h.2.2; exact ⟨i, fun _ _ _ => ⟨j, hij⟩⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose iq hiq using h7
  let Q2 : Finset (Σ _ : Fin 3 → Fin 3 → ℤ, ℕ) := 𝒜.sigma fun A => {p ∈ (ap A β' (iA A)).natAbs.primeFactors | Y < p}
  have hQ2 : #Q2 ≤ 43 * k := by
    rw [card_sigma]
    calc _ ≤ ∑ _A ∈ 𝒜, k := sum_le_sum fun A hA' => few _ (h4 A hA') ((s2 A hA' _).trans (by linarith [pow_nonneg (by linarith : (0 : ℤ) ≤ H) 4]))
      _ ≤ 43 * k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h𝒜
  have hcount : ∀ {a b : ℕ}, a ≤ 43 + N → b ≤ 43 * k → 3 * a + 3 * b * (B / Y + 1) < B := fun {a b} ha hb =>
    lt_of_le_of_lt (add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))) hB
  obtain ⟨r2, hr2, h8, h9⟩ := avoid (Y := Y) (B := B) hY 𝒜
    (fun A => po 0 (fun l => cr (ap A β') (fun i => A i l) (jA' A)))
    (by
      intro A hA'
      have := hjA A hA'
      revert this; generalize lA A = l; intro this
      fin_cases l
      exacts [⟨1, this⟩, ⟨2, this⟩, ⟨3, this⟩])
    Q2 (fun q => q.2) (fun q => po (0 : ℤ) (q.1 (iq q.1 q.2)))
    (by
      rintro ⟨A, p⟩ hq
      simp only [Q2, mem_sigma, mem_filter, Nat.mem_primeFactors] at hq
      obtain ⟨hA', ⟨hp, -, -⟩, hp'⟩ := hq
      refine ⟨hp, hp', ?_⟩
      obtain ⟨j, hj⟩ := hiq A p hA' hp hp'
      fin_cases j
      exacts [⟨1, hj⟩, ⟨2, hj⟩, ⟨3, hj⟩])
    (hcount (by omega) hQ2)
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℤ, u = cu (r2 : ℤ) := ⟨_, rfl⟩
  have h10 : ∀ A ∈ 𝒜, cr (ap A β') (ap A u) (jA' A) ≠ 0 := by
    intro A hA'
    have := h8 A hA'
    rw [ev_po, zero_add, ← hu] at this
    convert this using 1
    generalize jA' A = j
    revert j; rw [forall3]
    generalize ap A β' = y
    unfold ip; simp only [cr_0, cr_1, cr_2]
    unfold ap ip
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have h11 : ∀ A ∈ 𝒜, ∀ p : ℕ, p.Prime → Y < p → (∀ i, (p : ℤ) ∣ ap A β' i) → ∃ i, ¬(p : ℤ) ∣ ap A u i := by
    intro A hA' p hp hp' hd
    refine ⟨iq A p, ?_⟩
    have := h9 ⟨A, p⟩ (mem_sigma.2 ⟨hA', mem (h4 A hA') hp hp' (hd _)⟩)
    simp only [] at this
    rw [ev_po, zero_add, ← hu] at this
    exact this
  have s3 : ∀ i, |u i| ≤ (B : ℤ) ^ 3 := fun i => by rw [hu]; exact cu_le hr2 i
  have s3' : ∀ i, |u i| ≤ (H : ℤ) := fun i => (s3 i).trans (le_trans (by nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 3]) hPB)
  have s4 : ∀ A ∈ 𝒜, |cr (ap A β') (ap A u) (jA' A)| ≤ 36 * H ^ 4 := fun A hA' => by
    have := cr_le (s2 A hA') (fun i => ip_le (hA A hA' i) s3') (jA' A)
    calc _ ≤ _ := this
      _ = _ := by ring
  -- step 3
  have h12 : ∀ A : Fin 3 → Fin 3 → ℤ, ∀ p : ℕ, ∃ i, (A ∈ 𝒜 → p.Prime → Y < p → ¬(p : ℤ) ∣ ap A β' i ∨ ¬(p : ℤ) ∣ P * ap A u i) := by
    intro A p
    by_cases h : A ∈ 𝒜 ∧ p.Prime ∧ Y < p
    · by_cases h' : ∀ i, (p : ℤ) ∣ ap A β' i
      · obtain ⟨i, hi⟩ := h11 A h.1 p h.2.1 h.2.2 h'
        refine ⟨i, fun _ _ _ => Or.inr fun hd => ?_⟩
        exact ((Nat.prime_iff_prime_int.1 h.2.1).dvd_or_dvd hd).elim (hP p h.2.1 h.2.2) hi
      · push Not at h'; obtain ⟨i, hi⟩ := h'; exact ⟨i, fun _ _ _ => Or.inl hi⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose is his using h12
  let Q3 : Finset (Σ _ : Fin 3 → Fin 3 → ℤ, ℕ) :=
    𝒜.sigma fun A => {p ∈ (cr (ap A β') (ap A u) (jA' A)).natAbs.primeFactors | Y < p}
  have hQ3 : #Q3 ≤ 43 * k := by
    rw [card_sigma]
    calc _ ≤ ∑ _A ∈ 𝒜, k := sum_le_sum fun A hA' => few _ (h10 A hA') (s4 A hA')
      _ ≤ 43 * k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h𝒜
  obtain ⟨r3, hr3, h13, h14⟩ := avoid (Y := Y) (B := B) hY W
    (fun w => ![ip w β', P * ip w u, 0, 0]) (fun w hw => ⟨0, h5 w hw⟩)
    Q3 (fun q => q.2) (fun q => ![ap q.1 β' (is q.1 q.2), P * ap q.1 u (is q.1 q.2), 0, 0])
    (by
      rintro ⟨A, p⟩ hq
      simp only [Q3, mem_sigma, mem_filter, Nat.mem_primeFactors] at hq
      obtain ⟨hA', ⟨hp, -, -⟩, hp'⟩ := hq
      refine ⟨hp, hp', ?_⟩
      rcases his A p hA' hp hp' with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩])
    (hcount (by omega) hQ3)
  have hn : ∀ (w : Fin 3 → ℤ), ip w (fun i => β i + P * (cu (r1 : ℤ) i + r3 * u i)) = ip w β' + P * ip w u * r3 := by
    intro w; rw [hβ']; unfold ip; ring
  have hev : ∀ a b : ℤ, ev ![a, b, 0, 0] (r3 : ℤ) = a + b * r3 := fun a b => by unfold ev; simp
  refine ⟨fun i => cu (r1 : ℤ) i + r3 * u i, fun i => ?_, fun A hA' p hp hp' => ?_, fun w hw => ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a1 := cu_le hr1 i
    have a2 : |(r3 : ℤ)| ≤ B := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hr3.le
    have a3 := mul_le_mul a2 (s3 i) (abs_nonneg _) (by positivity)
    have a4 : (B : ℤ) ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1' (by norm_num)
    calc _ ≤ (B : ℤ) ^ 3 + B * B ^ 3 := add_le_add a1 a3
      _ ≤ _ := by rw [← pow_succ']; norm_num; linarith
  · by_contra hcon
    push Not at hcon
    have e2 : ∀ i, (p : ℤ) ∣ ap A β' i + P * ap A u i * r3 := fun i => by
      have := hcon i; unfold ap at this ⊢; rwa [hn] at this
    have e3 : (p : ℤ) ∣ cr (ap A β') (ap A u) (jA' A) := by
      generalize jA' A = j
      have a0 := e2 0; have a1 := e2 1; have a2 := e2 2
      generalize ap A β' = y at *
      generalize ap A u = z at *
      revert j; rw [forall3]; simp only [cr_0, cr_1, cr_2]
      refine ⟨?_, ?_, ?_⟩
      · convert (a1.mul_right (z 2)).sub (a2.mul_right (z 1)) using 1; ring
      · convert (a2.mul_right (z 0)).sub (a0.mul_right (z 2)) using 1; ring
      · convert (a0.mul_right (z 1)).sub (a1.mul_right (z 0)) using 1; ring
    have := h14 ⟨A, p⟩ (mem_sigma.2 ⟨hA', mem (h10 A hA') hp hp' e3⟩)
    simp only [] at this
    rw [hev] at this
    exact this (e2 _)
  · rw [hn]
    have := h13 w hw
    rwa [hev] at this

end PolyhedraGrid
