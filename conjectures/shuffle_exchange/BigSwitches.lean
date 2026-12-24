import conjectures.shuffle_exchange.CoreK
import conjectures.shuffle_exchange.Columns

/-!
Three or more letters: an order of the words of length `m + 3` over `j + 3` letters that `2n - 1` stages cannot route.
With `b, c` the last two letters, the word `u b c` goes to `c b u` if `b ≠ 0` and to `π(c) b u` if `b = 0`, where `π` is
the cycle `0 → 1 → 2 → 0`. Then the words `0…000` and `0…012` exchange their images.
-/

open scoped Pointwise

namespace ShuffleExchange

section
variable {j m : ℕ}

def cyc (j : ℕ) : Equiv.Perm (Fin (j + 3)) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

lemma f01 : (0 : Fin (j + 3)) ≠ 1 := by simp
lemma f02 : (0 : Fin (j + 3)) ≠ 2 := by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < j + 3 by omega)]
lemma f12 : (1 : Fin (j + 3)) ≠ 2 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < j + 3 by omega), Nat.mod_eq_of_lt (show 1 < j + 3 by omega)]

lemma cyc0 : cyc j 0 = 1 := by
  simp [cyc, Equiv.swap_apply_of_ne_of_ne f01 f02]
lemma cyc1 : cyc j 1 = 2 := by
  simp [cyc, Equiv.swap_apply_of_ne_of_ne f02.symm f12.symm]
lemma cyc2 : cyc j 2 = 0 := by simp [cyc]

def kb (v : Word (j + 3) (m + 3)) : Fin (j + 3) := v ⟨m + 1, by omega⟩
def kc (v : Word (j + 3) (m + 3)) : Fin (j + 3) := v ⟨m + 2, by omega⟩

def preK (v : Word (j + 3) (m + 3)) : Word (j + 3) (m + 3) := fun p =>
  if h : 2 ≤ p.val then v ⟨p.val - 2, by omega⟩
  else if p.val = 0 then (if kb v = 0 then cyc j (kc v) else kc v)
  else kb v

lemma preK_0 (v : Word (j + 3) (m + 3)) : preK v ⟨0, by omega⟩ = if kb v = 0 then cyc j (kc v) else kc v := by
  simp [preK]
lemma preK_1 (v : Word (j + 3) (m + 3)) : preK v ⟨1, by omega⟩ = kb v := by simp [preK]

lemma preK_injective : Function.Injective (preK (j := j) (m := m)) := by
  intro v w h
  have hb : kb v = kb w := by rw [← preK_1, ← preK_1, h]
  have hc : kc v = kc w := by
    have : (if kb v = 0 then cyc j (kc v) else kc v) = if kb w = 0 then cyc j (kc w) else kc w := by
      rw [← preK_0, ← preK_0, h]
    rw [hb] at this
    split_ifs at this
    · exact (cyc j).injective this
    · exact this
  funext p
  rcases Nat.lt_or_ge p.val (m + 1) with hp | hp
  · have := congrFun h ⟨p.val + 2, by omega⟩
    simpa [preK] using this
  · obtain ⟨p, hp'⟩ := p
    simp only at hp
    obtain rfl | rfl : p = m + 1 ∨ p = m + 2 := by omega
    exacts [hb, hc]

/-- The word `0…000`. -/
def kx (j m : ℕ) : Word (j + 3) (m + 3) := fun _ => 0
/-- The word `0…012`. -/
def ky (j m : ℕ) : Word (j + 3) (m + 3) := fun p => if p.val = m + 1 then 1 else if p.val = m + 2 then 2 else 0

noncomputable def orderK (j m : ℕ) : Equiv.Perm (Word (j + 3) (m + 3)) :=
  (Equiv.swap (kx j m) (ky j m)).trans
    (Equiv.ofBijective preK (Finite.injective_iff_bijective.1 preK_injective))

lemma orderK_of_ne {v : Word (j + 3) (m + 3)} (h1 : v ≠ kx j m) (h2 : v ≠ ky j m) : orderK j m v = preK v := by
  simp [orderK, Equiv.swap_apply_of_ne_of_ne h1 h2]
lemma orderK_x : orderK j m (kx j m) = preK (ky j m) := by simp [orderK]
lemma orderK_y : orderK j m (ky j m) = preK (kx j m) := by simp [orderK]

lemma kb_x : kb (kx j m) = 0 := rfl
lemma kc_x : kc (kx j m) = 0 := rfl
lemma kb_y : kb (ky j m) = 1 := by simp [kb, ky]
lemma kc_y : kc (ky j m) = 2 := by simp [kc, ky]

lemma winK_inj {t : ℕ} {c : ℕ → Word (j + 3) (m + 3) → Fin (j + 3)}
    (h : Function.Bijective (fun x (i : Fin (m + 2 + 1)) => c (t + i) x)) {v w : Word (j + 3) (m + 3)}
    (H : ∀ p, t ≤ p → p < t + m + 3 → c p v = c p w) : v = w :=
  h.1 (funext fun i => H _ (by omega) (by omega))

lemma winK_surj {t : ℕ} {c : ℕ → Word (j + 3) (m + 3) → Fin (j + 3)}
    (h : Function.Bijective (fun x (i : Fin (m + 2 + 1)) => c (t + i) x)) (f : ℕ → Fin (j + 3)) :
    ∃ v, ∀ p, t ≤ p → p < t + m + 3 → c p v = f p := by
  obtain ⟨v, hv⟩ := h.2 (fun i => f (t + i))
  refine ⟨v, fun p h1 h2 => ?_⟩
  have := congrFun hv ⟨p - t, by omega⟩
  simpa [Nat.add_sub_cancel' h1] using this

def fillK (s0 : Fin m → Fin (j + 3)) (g : ℕ → Fin (j + 3)) : ℕ → Fin (j + 3) := fun p =>
  if h : m + 4 ≤ p ∧ p < 2 * m + 4 then s0 ⟨p - (m + 4), by omega⟩ else g p

lemma fillK_s (s0 : Fin m → Fin (j + 3)) (g : ℕ → Fin (j + 3)) (i : Fin m) : fillK s0 g (m + 4 + i) = s0 i := by
  have : m + 4 ≤ m + 4 + (i : ℕ) ∧ m + 4 + (i : ℕ) < 2 * m + 4 := by omega
  simp [fillK, this]

lemma fillK_g (s0 : Fin m → Fin (j + 3)) (g : ℕ → Fin (j + 3)) (p : ℕ) (h : ¬ (m + 4 ≤ p ∧ p < 2 * m + 4)) :
    fillK s0 g p = g p := by simp only [fillK, h, dite_false]

lemma midK {c : ℕ → Word (j + 3) (m + 3) → Fin (j + 3)} {v w : Word (j + 3) (m + 3)}
    (h : (fun i : Fin m => c (m + 4 + i) v) = fun i : Fin m => c (m + 4 + i) w) (p : ℕ) (h1 : m + 4 ≤ p)
    (h2 : p < 2 * m + 4) : c p v = c p w := by
  have := congrFun h ⟨p - (m + 4), by omega⟩
  simpa [Nat.add_sub_cancel' h1] using this

theorem orderK_not_routable (j m : ℕ) :
    orderK j m ∉ (exchange (j + 3) (m + 3) * {shuffle (j + 3) (m + 3)}) ^ (2 * (m + 3) - 1) := by
  intro hP
  obtain ⟨c, c1, c2, c3⟩ := columns (j + 3) (m + 2) (2 * (m + 3) - 1) (orderK j m) hP
  have cb : ∀ v, c (m + 1) v = kb v := fun v => c1 v ⟨m + 1, by omega⟩
  have cc : ∀ v, c (m + 2) v = kc v := fun v => c1 v ⟨m + 2, by omega⟩
  have cout : ∀ x (i p : ℕ) (h : i < m + 3), p = 2 * m + 5 + i → c p x = orderK j m x ⟨i, h⟩ := by
    rintro x i p h rfl
    rw [← c2 x ⟨i, h⟩]
    congr 1
  have w1 := c3 (m + 2) (by omega)
  have w2 := c3 (m + 1) (by omega)
  have w3 := c3 (m + 3) (by omega)
  have w4 := c3 (m + 4) (by omega)
  have b1 : ∀ v, c (2 * m + 5) v = orderK j m v ⟨0, by omega⟩ := fun v => cout v 0 _ (by omega) (by omega)
  have b2 : ∀ v, c (2 * m + 6) v = orderK j m v ⟨1, by omega⟩ := fun v => cout v 1 _ (by omega) (by omega)
  have d0 : ∀ v, v ≠ kx j m → v ≠ ky j m →
      c (2 * m + 5) v = if c (m + 1) v = 0 then cyc j (c (m + 2) v) else c (m + 2) v := by
    intro v h1 h2
    rw [b1, cb, cc, orderK_of_ne h1 h2, preK_0]
  refine coreK (E := Word (j + 3) (m + 3)) (K := Fin m → Fin (j + 3)) (c (m + 1)) (c (m + 2)) (c (m + 3))
    (c (2 * m + 4)) (c (2 * m + 5)) (c (2 * m + 6)) (fun v i => c (m + 4 + i) v) (kx j m) (ky j m) 0 1 2
    f01 f02 f12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v w h1 h2 h3 h4
    refine winK_inj w1 fun p p1 p2 => ?_
    by_cases hp : m + 4 ≤ p ∧ p < 2 * m + 4
    · exact midK h3 p hp.1 hp.2
    obtain rfl | rfl | rfl : p = m + 2 ∨ p = m + 3 ∨ p = 2 * m + 4 := by omega
    all_goals assumption
  · intro c0 a0 s0 z0
    obtain ⟨v, hv⟩ := winK_surj w1 (fillK s0 fun p => if p = m + 2 then c0 else if p = m + 3 then a0 else z0)
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [hv _ (by omega) (by omega), fillK_s])
      | (rw [hv _ (by omega) (by omega), fillK_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro v w h1 h2 h3 h4
    refine winK_inj w2 fun p p1 p2 => ?_
    by_cases hp : m + 4 ≤ p ∧ p < 2 * m + 4
    · exact midK h4 p hp.1 hp.2
    obtain rfl | rfl | rfl : p = m + 1 ∨ p = m + 2 ∨ p = m + 3 := by omega
    all_goals assumption
  · intro b0 c0 a0 s0
    obtain ⟨v, hv⟩ := winK_surj w2 (fillK s0 fun p => if p = m + 1 then b0 else if p = m + 2 then c0 else a0)
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [hv _ (by omega) (by omega), fillK_s])
      | (rw [hv _ (by omega) (by omega), fillK_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro v w h1 h2 h3 h4
    refine winK_inj w3 fun p p1 p2 => ?_
    by_cases hp : m + 4 ≤ p ∧ p < 2 * m + 4
    · exact midK h2 p hp.1 hp.2
    obtain rfl | rfl | rfl : p = m + 3 ∨ p = 2 * m + 4 ∨ p = 2 * m + 5 := by omega
    all_goals assumption
  · intro a0 s0 z0 u0
    obtain ⟨v, hv⟩ := winK_surj w3 (fillK s0 fun p => if p = m + 3 then a0 else if p = 2 * m + 4 then z0 else u0)
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [hv _ (by omega) (by omega), fillK_s])
      | (rw [hv _ (by omega) (by omega), fillK_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro v w h1 h2 h3 h4
    refine winK_inj w4 fun p p1 p2 => ?_
    by_cases hp : m + 4 ≤ p ∧ p < 2 * m + 4
    · exact midK h1 p hp.1 hp.2
    obtain rfl | rfl | rfl : p = 2 * m + 4 ∨ p = 2 * m + 5 ∨ p = 2 * m + 6 := by omega
    all_goals assumption
  · intro s0 z0 u0 e0
    obtain ⟨v, hv⟩ := winK_surj w4 (fillK s0 fun p => if p = 2 * m + 4 then z0 else if p = 2 * m + 5 then u0 else e0)
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (funext i; rw [hv _ (by omega) (by omega), fillK_s])
      | (rw [hv _ (by omega) (by omega), fillK_g _ _ _ (by omega)]; (split_ifs <;> first | rfl | (exfalso; omega)))
  · intro v h1 h2
    rw [b2, cb, orderK_of_ne h1 h2, preK_1]
  · intro v h1 h2 h3
    rw [d0 v h1 h2, ite_eq_right h3]
  · intro v h1 h2 h3 h4
    rw [d0 v h1 h2, ite_eq_left h3, h4, cyc0]
  · intro v h1 h2 h3 h4
    rw [d0 v h1 h2, ite_eq_left h3, h4, cyc1]
  · intro v h1 h2 h3 h4
    rw [d0 v h1 h2, ite_eq_left h3, h4, cyc2]
  · intro v h1 h2 h3 h4
    rw [d0 v h1 h2, ite_eq_left h3] at h4
    exact (cyc j).injective (h4.trans cyc2.symm)
  · rw [cb, kb_x]
  · rw [cc, kc_x]
  · rw [b1, orderK_x, preK_0, kb_y, kc_y, ite_eq_right f01.symm]
  · rw [cb, kb_y]; exact f01.symm
  · rw [cc, kc_y]
  · rw [b1, orderK_y, preK_0, kb_x, kc_x, ite_eq_left rfl, cyc0]

end

end ShuffleExchange
