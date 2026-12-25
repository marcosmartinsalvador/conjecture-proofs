import conjectures.heawood_empire.TabMerge
import conjectures.heawood_empire.Bound

/-! # The two-sided surfaces: what is left, and what one table gives -/

namespace HeawoodEmpire
open Lin

/-- `n` empires of `m` countries on a two-sided surface with as few handles as the bound allows. -/
def Best2 (m n : ℕ) : Prop :=
  ∃ c N : ℕ, Tq c m n N ∧ 3 < c ∧ 12 ∣ c + 6 * N ∧ 6 * (m * n) + c < n * (n - 1) + 6 * N + 12

theorem Tq.tubes {c m n N : ℕ} (h : Tq c m n N) (hc : 3 < c) (k : ℕ) : Tq (c + 12 * k) m n N := by
  induction k with
  | zero => simpa using h
  | succ k ih => have := ih.tube (by omega); rwa [show c + 12 * (k + 1) = c + 12 * k + 12 by ring]

theorem twoSided_of_best (h0 : ∀ m : ℕ, 2 ≤ m → Possible true 2 m (6 * m))
    (h : ∀ m n : ℕ, 2 ≤ m → 6 * m < n → Best2 m n) : TwoSidedClaim := by
  intro m g hm
  obtain ⟨h1, h2, h3⟩ := heawood_spec (χ := 2 - 2 * g) (m := m) hm (by omega)
  refine ⟨?_, fun n hn => h3 n (Possible.bound hn)⟩
  change Possible true (2 - 2 * g) m (heawood (2 - 2 * g) m)
  rcases h1.eq_or_lt with h1 | h1
  · rcases Nat.eq_zero_or_pos g with rfl | hg
    · rw [← h1]; simpa using h0 m hm
    · have := h3 (6 * m + 1) (by push_cast; nlinarith)
      omega
  · obtain ⟨c, N, hp, hc, hd, hb⟩ := h m _ hm h1
    set n := heawood (2 - 2 * g) m
    have hn : 1 ≤ n := by omega
    obtain ⟨χ, e, -⟩ := hp.possible
    zify [hn] at hb
    obtain ⟨d, hd⟩ := hd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (N : ℤ) - (2 * d - N) - 2 * k = 2 - 2 * g :=
      ⟨((N : ℤ) - d - 1 + g).toNat, by omega⟩
    obtain ⟨χ', e', hp'⟩ := (hp.tubes hc k).possible
    have : χ' = 2 - 2 * g := by push_cast at e'; omega
    rwa [this] at hp'

namespace Head

/-- The numbers `m` that a table with `hc` pieces in the head and `2 s + Na` rungs gives. -/
def Cov2 (hc : ℕ) (Na : ℤ) (s m : ℕ) : Prop :=
  (hc : ℤ) ≤ m ∧ (m : ℤ) + 1 ≤ hc + 2 * s + Na ∧ ((hc : ℤ) + Na + m) % 2 = 1
instance (hc Na s m) : Decidable (Cov2 hc Na s m) := by unfold Cov2; infer_instance

theorem Cov2.get {hc Na s m} (h : Cov2 hc Na s m) :
    ∃ N J : ℕ, (N : ℤ) = 2 * s + Na ∧ 0 < N ∧ 2 * J < N ∧ m = hc + (N - 1 - 2 * J) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(2 * s + Na).toNat, ((hc + (2 * s + Na) - 1 - m) / 2).toNat, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sum_ln (l : List (ℕ × ℕ)) (t : ℕ) :
    (l.map (ln t)).sum = (l.map Prod.fst).sum * t + (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, ln]; ring

/-- The count of a table: the left-out steps `e`, the handles, and the sign of the surface. -/
def TabNum (H : Head) (W : Two H.k) (e : ℕ) : Prop :=
  6 * H.Na + 3 * H.k + 1 + e = H.r ∧ 4 ∣ H.r * (H.k + 2 * H.hc + 2) ∧
    ((W.ts.map fun u => u.q.1).sum ≤ W.T * e) ∧
    12 * (W.ts.map fun u => u.q.2).sum < (12 * W.τ + H.r) * e + 12
instance (H : Head) (W : Two H.k) (e) : Decidable (TabNum H W e) := by unfold TabNum; infer_instance

theorem cnt_eq_two {H : Head} (W : Two H.k) (t : ℕ) :
    W.cnt t = (W.ts.map fun u => u.q.1).sum * t + (W.ts.map fun u => u.q.2).sum := by
  have := sum_ln (W.ts.map fun u => u.q) t
  simpa [Two.cnt, List.map_map, Function.comp_def] using this

theorem four_dvd {r k hc s N J m : ℕ} (n2 : 4 ∣ r * (k + 2 * hc + 2)) (h3 : 2 * J < N)
    (h4 : m = hc + (N - 1 - 2 * J)) : 4 ∣ (12 * s + r) * (2 * N + k + 2 * m) := by
  obtain ⟨q, hq⟩ := n2
  have e2 : 2 * N + k + 2 * m + 4 * J + 4 = 4 * N + (k + 2 * hc + 2) := by omega
  have h5 : 4 ∣ (12 * s + r) * (2 * N + k + 2 * m + 4 * J + 4) := by
    rw [e2]
    exact ⟨(12 * s + r) * N + 3 * s * (k + 2 * hc + 2) + q, by linear_combination hq⟩
  have h6 : 4 ∣ (12 * s + r) * (4 * J + 4) := ⟨(12 * s + r) * (J + 1), by ring⟩
  rw [add_assoc, Nat.mul_add] at h5
  exact (Nat.dvd_add_left h6).1 h5

theorem c_pos {r k s N c : ℕ} (hr : 0 < r) (h2 : 0 < N) :
    3 < (12 * s + r) * (6 * N + 3 * k) + 12 * c := by
  have : 1 * 6 ≤ (12 * s + r) * (6 * N + 3 * k) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- What one table gives. -/
theorem TabOk.best {H : Head} {W : Two H.k} (h : TabOk H W) {e : ℕ} (hn : TabNum H W e)
    {t s m : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t) (hc : Cov2 H.hc H.Na s m) :
    Best2 m (12 * s + H.r) := by
  obtain ⟨N, J, h1, h2, h3, h4⟩ := hc.get
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have T := (h.tp hs ht h1 h2 h3).tq
  rw [← h4] at T
  have hle : 12 * W.cnt t < (12 * s + H.r) * e + 12 := by
    rw [cnt_eq_two, hs]; nlinarith [Nat.mul_le_mul_right t n3]
  refine ⟨_, _, T, c_pos h.1.1 h2, ?_, ?_⟩
  · have := four_dvd (s := s) n2 h3 h4
    have e1 : (12 * s + H.r) * (6 * N + 3 * H.k) + 12 * W.cnt t + 6 * ((12 * s + H.r) * m) =
        12 * W.cnt t + 3 * ((12 * s + H.r) * (2 * N + H.k + 2 * m)) := by ring
    omega
  · have e3 : 12 * s + H.r - 1 = 6 * N + 3 * H.k + e := by omega
    rw [e3]
    nlinarith

/-- The count of a table with glueings, `e` steps left out before them. -/
def MgNum (H : Head) (W : Two H.k) (M : Mg H.k) (e : ℕ) : Prop :=
  6 * H.Na + 3 * H.k + 1 + e = H.r ∧ 4 ∣ H.r * (H.k + 2 * H.hc + 2) ∧
    ((W.ts.map fun u => u.q.1).sum + M.q.1 ≤ W.T * (e + 6)) ∧
    12 * ((W.ts.map fun u => u.q.2).sum + M.q.2) < (12 * W.τ + H.r) * (e + 6) + 12 ∧
    M.q.1 ≤ 12 * W.T ∧ M.q.2 ≤ 12 * W.τ + H.r
instance (H : Head) (W : Two H.k) (M e) : Decidable (MgNum H W M e) := by unfold MgNum; infer_instance

/-- What one table with glueings gives. -/
theorem TabOk.bestM {H : Head} {W : Two H.k} (h : TabOk H W) {gs M} (h' : MgOk H W gs M) {e : ℕ}
    (hn : MgNum H W M e) {t s m : ℕ} (hs : s = W.T * t + W.τ) (ht : W.t0 ≤ t) (hm : 0 < m)
    (hc : Cov2 H.hc H.Na s (m + 1)) : Best2 m (12 * s + H.r) := by
  obtain ⟨N, J, h1, h2, h3, h4⟩ := hc.get
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
  have T := h.tq h' hs ht h1 h2 h3 h4.symm
  have hle : 12 * (W.cnt t + ln t M.q) < (12 * s + H.r) * (e + 6) + 12 := by
    rw [cnt_eq_two, hs, ln]; nlinarith [Nat.mul_le_mul_right t n3]
  have hq : ln t M.q ≤ 12 * s + H.r := by
    rw [hs, ln]; nlinarith [Nat.mul_le_mul_right t n5]
  have hq2 : 2 * ln t M.q ≤ (12 * s + H.r) * (m + 1) := by nlinarith
  obtain ⟨N', hN'⟩ := Nat.exists_eq_add_of_le hq2
  rw [hN', Nat.add_sub_cancel_left] at T
  refine ⟨_, _, T, c_pos h.1.1 h2, ?_, ?_⟩
  · have := four_dvd (s := s) n2 h3 h4
    have e1 : (12 * s + H.r) * (6 * N + 3 * H.k) + 12 * W.cnt t + 6 * ((12 * s + H.r) * (m + 1)) =
        12 * W.cnt t + 3 * ((12 * s + H.r) * (2 * N + H.k + 2 * (m + 1))) := by ring
    rw [hN'] at e1
    omega
  · have e3 : 12 * s + H.r - 1 = 6 * N + 3 * H.k + e := by omega
    rw [e3]
    nlinarith

end Head
end HeawoodEmpire
