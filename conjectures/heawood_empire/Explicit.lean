import conjectures.heawood_empire.TwoSided

/-! # One whole map as a few long numbers

The triangles are `3 i, 3 i + 1, 3 i + 2`. The other tables (the same border from the other side, the country, and
certificates) are kept as the digits of one number each, so that the kernel checks thousands of borders in seconds. -/

open Function

namespace HeawoodEmpire

theorem beqN (a b : ℕ) : (Nat.beq a b = true) = (a = b) := propext ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- The next border of the same triangle. -/
def nx3 (d : ℕ) : ℕ := bif (d % 3).beq 2 then d - 2 else d + 1

theorem nx3_eq (d : ℕ) : nx3 d = if d % 3 = 2 then d - 2 else d + 1 := by
  unfold nx3; by_cases h : d % 3 = 2 <;> simp [h]

/-- `p` holds for the `2 ^ k` numbers from `lo` on. -/
def allN (p : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun lo => p lo) (fun k r lo => r lo && r (lo + 2 ^ k)) k
/-- The numbers `f d` for these `d`, put together digit by digit. -/
def orN (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun lo => f lo) (fun k r lo => r lo ||| r (lo + 2 ^ k)) k

theorem of_allN {p : ℕ → Bool} : ∀ {k lo : ℕ}, allN p k lo = true → ∀ d, lo ≤ d → d < lo + 2 ^ k → p d = true
  | 0, lo, h, d, h1, h2 => by
      have : d = lo := by omega
      subst this; exact h
  | k + 1, lo, h, d, h1, h2 => by
      have h' : (allN p k lo && allN p k (lo + 2 ^ k)) = true := h
      rw [Bool.and_eq_true] at h'
      rw [pow_succ] at h2
      by_cases hd : d < lo + 2 ^ k
      · exact of_allN h'.1 d h1 hd
      · exact of_allN h'.2 d (by omega) (by omega)

theorem of_orN {f : ℕ → ℕ} {c : ℕ} : ∀ {k lo : ℕ}, (orN f k lo).testBit c = true → ∃ d, (f d).testBit c = true
  | 0, lo, h => ⟨lo, h⟩
  | k + 1, lo, h => by
      have h' : (orN f k lo ||| orN f k (lo + 2 ^ k)).testBit c = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h'
      exact h'.elim of_orN of_orN

/-- A whole map: `n` empires of `m` countries, `3 K` borders. -/
structure Exp where
  n : ℕ
  m : ℕ
  K : ℕ
  /-- digits per entry -/
  w : ℕ
  /-- the same border from the other side; the country (`m` times the empire, plus which of its countries) -/
  rv : ℕ
  lab : ℕ
  /-- how far from the first border; the first border of each country, and how far from it -/
  ht : ℕ
  rt : ℕ
  rk : ℕ

namespace Exp
variable (T : Exp)

def at' (X d : ℕ) : ℕ := (X >>> (T.w * d)) &&& (2 ^ T.w - 1)

def okD (d : ℕ) : Bool := Nat.ble (3 * T.K) d ||
  (Nat.blt (T.at' T.rv d) (3 * T.K) && Nat.blt (T.at' T.lab d) (T.n * T.m) &&
    Nat.beq (T.at' T.rv (T.at' T.rv d)) d && !(Nat.beq (T.at' T.rv d) d) &&
    Nat.beq (T.at' T.lab (T.at' T.rv d)) (T.at' T.lab (nx3 d)) &&
    (Nat.beq d 0 || Nat.blt (T.at' T.ht (nx3 d)) (T.at' T.ht d) || Nat.blt (T.at' T.ht (T.at' T.rv d)) (T.at' T.ht d)) &&
    (Nat.beq (T.at' T.rt (T.at' T.lab d)) d || Nat.blt (T.at' T.rk (nx3 (T.at' T.rv d))) (T.at' T.rk d)))
def okC (c : ℕ) : Bool := Nat.ble (T.n * T.m) c ||
  (Nat.blt (T.at' T.rt c) (3 * T.K) && Nat.beq (T.at' T.lab (T.at' T.rt c)) c)
def ky (d : ℕ) : ℕ := bif Nat.blt d (3 * T.K) then 2 ^ (T.at' T.lab d / T.m * T.n + T.at' T.lab (nx3 d) / T.m) else 0
def dg (i : ℕ) : ℕ := bif Nat.blt i T.n then 2 ^ (i * T.n + i) else 0

def ok : Bool := Nat.blt 0 T.K && Nat.blt 0 T.m && Nat.ble (3 * T.K) (2 ^ T.w) && Nat.ble (T.n * T.m) (2 ^ T.w) &&
  allN T.okD T.w 0 && allN T.okC T.w 0 &&
  Nat.beq (orN T.ky T.w 0 ||| orN T.dg T.w 0) (2 ^ (T.n * T.n) - 1) &&
  Nat.blt 1 T.K && Nat.beq ((3 * T.K + 6 * (T.n * T.m)) % 12) 0 && Nat.blt (3 * T.K) (T.n * (T.n - 1) + 12)

variable {T}

theorem best (h : T.ok = true) : Best2 T.m T.n := by
  simp only [ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beqN] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨N0, m0⟩, w1⟩, w2⟩, hD⟩, hC⟩, hK⟩, k1⟩, k2⟩, k3⟩ := h
  set N := 3 * T.K with hN
  have a : ∀ d : Fin N, T.at' T.rv d < N ∧ T.at' T.lab d < T.n * T.m ∧ T.at' T.rv (T.at' T.rv d) = d ∧ T.at' T.rv d ≠ d ∧
      T.at' T.lab (T.at' T.rv d) = T.at' T.lab (nx3 d) ∧
      ((d.1 = 0 ∨ T.at' T.ht (nx3 d) < T.at' T.ht d) ∨ T.at' T.ht (T.at' T.rv d) < T.at' T.ht d) ∧
      (T.at' T.rt (T.at' T.lab d) = d ∨ T.at' T.rk (nx3 (T.at' T.rv d)) < T.at' T.rk d) := by
    intro d
    have := of_allN hD d (Nat.zero_le _) (by have := d.2; omega)
    simp only [okD, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beqN, Bool.not_eq_true',
      ← hN] at this
    rcases this with h | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    · exact absurd d.2 (by omega)
    · exact ⟨h1, h2, h3, fun h => by rw [h] at h4; simp at h4, h5, h6, h7⟩
  have r : ∀ c < T.n * T.m, T.at' T.rt c < N ∧ T.at' T.lab (T.at' T.rt c) = c := by
    intro c hc
    have := of_allN hC c (Nat.zero_le _) (by omega)
    simp only [okC, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beqN, ← hN] at this
    rcases this with h | h
    · omega
    · exact h
  have nlt : ∀ d < N, nx3 d < N := fun d hd => by rw [nx3_eq]; split <;> omega
  have n3 : ∀ d, nx3 (nx3 (nx3 d)) = d := fun d => by simp only [nx3_eq]; split_ifs <;> omega
  have nne : ∀ d, nx3 d ≠ d := fun d => by rw [nx3_eq]; split_ifs <;> omega
  have j : ∀ i < T.n, ∀ j < T.n, i ≠ j → ∃ d < N, T.at' T.lab d / T.m = i ∧ T.at' T.lab (nx3 d) / T.m = j := by
    intro i hi j hj hne
    have hlt : i * T.n + j < T.n * T.n := by nlinarith
    have h1 := Nat.testBit_two_pow_sub_one (T.n * T.n) (i * T.n + j)
    rw [← hK, Nat.testBit_or, decide_eq_true hlt, Bool.or_eq_true] at h1
    have un : ∀ i' j', j' < T.n → i' * T.n + j' = i * T.n + j → i' = i ∧ j' = j := by
      intro i' j' hj' e
      have e1 := congrArg (· / T.n) e
      have e2 := congrArg (· % T.n) e
      simp only [Nat.mul_comm _ T.n, Nat.mul_add_div (by omega : T.n > 0), Nat.mul_add_mod, Nat.div_eq_of_lt hj',
        Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj, Nat.add_zero] at e1 e2
      exact ⟨e1, e2⟩
    rcases h1 with h1 | h1
    · obtain ⟨d, hd⟩ := of_orN h1
      unfold ky at hd
      by_cases hdN : d < N
      · rw [show Nat.blt d (3 * T.K) = true from by simpa using hdN, Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at hd
        refine ⟨d, hdN, un _ _ ?_ hd⟩
        have := (a ⟨_, nlt d hdN⟩).2.1
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
      · rw [show Nat.blt d (3 * T.K) = false from Bool.eq_false_iff.2 (fun h => hdN (by simpa using h))] at hd
        simp at hd
    · obtain ⟨d, hd⟩ := of_orN h1
      unfold dg at hd
      by_cases hdN : d < T.n
      · rw [show Nat.blt d T.n = true from by simpa using hdN, Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at hd
        obtain ⟨e1, e2⟩ := un _ _ hdN hd
        exact absurd (e1.symm.trans e2) hne
      · rw [show Nat.blt d T.n = false from Bool.eq_false_iff.2 (fun h => hdN (by simpa using h))] at hd
        simp at hd
  refine ⟨N, T.n * T.m, Tp.tq ?_, by omega, by omega, by rw [Nat.mul_comm T.m T.n]; omega⟩
  have N0' : 0 < N := by omega
  let nx : Fin N → Fin N := fun d => ⟨nx3 d, nlt d d.2⟩
  let rv : Fin N → Fin N := fun d => ⟨_, (a d).1⟩
  let E : Darts (Fin N) :=
    { nxt := nx
      nxt3 := fun d => Fin.ext (n3 d)
      nxt_ne := fun d h => nne d (congrArg Fin.val h)
      rev := rv
      rev_rev := fun d => Fin.ext (a d).2.2.1
      rev_ne := fun d h => (a d).2.2.2.1 (congrArg Fin.val h)
      tw := fun _ => false
      tw_rev := fun _ => rfl
      root := ⟨0, N0'⟩
      conn := by
        intro g h1 h2
        have key : ∀ k, ∀ d : Fin N, T.at' T.ht d = k → g d = g ⟨0, N0'⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro d hd
            rcases (a d).2.2.2.2.2.1 with (h | h) | h
            · rw [show d = ⟨0, N0'⟩ from Fin.ext h]
            · rw [← h1 d]; exact ih _ (hd ▸ h) (nx d) rfl
            · rw [← h2 d]; exact ih _ (hd ▸ h) (rv d) rfl
        exact fun d => key _ d rfl }
  let vt : Fin N → Fin T.n × Fin T.m := fun d =>
    (⟨T.at' T.lab d / T.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact (a d).2.1)⟩, ⟨T.at' T.lab d % T.m, Nat.mod_lt _ m0⟩)
  have lv : ∀ d d', T.at' T.lab (d : Fin N) = T.at' T.lab (d' : Fin N) → vt d = vt d' := fun d d' h =>
    Prod.ext (Fin.ext (congrArg (· / T.m) h)) (Fin.ext (congrArg (· % T.m) h))
  have vl : ∀ d d', vt d = vt d' → T.at' T.lab (d : Fin N) = T.at' T.lab (d' : Fin N) := fun d d' h => by
    have h1 : T.at' T.lab d / T.m = T.at' T.lab d' / T.m := congrArg (fun x => x.1.1) h
    have h2 : T.at' T.lab d % T.m = T.at' T.lab d' % T.m := congrArg (fun x => x.2.1) h
    rw [← Nat.div_add_mod (T.at' T.lab d) T.m, h1, h2, Nat.div_add_mod]
  refine ⟨Fin N, inferInstance, E, vt, ⟨fun _ => rfl, fun d => lv _ _ (a d).2.2.2.2.1, ?_, ?_⟩, Fintype.card_fin _, ?_⟩
  · rintro ⟨i, q⟩
    have hc : i.1 * T.m + q.1 < T.n * T.m := by
      calc i.1 * T.m + q.1 < i.1 * T.m + T.m := by omega
        _ = (i.1 + 1) * T.m := by ring
        _ ≤ T.n * T.m := Nat.mul_le_mul_right _ i.2
    obtain ⟨h1, h2⟩ := r _ hc
    refine ⟨⟨_, h1⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change T.at' T.lab (T.at' T.rt (i.1 * T.m + q.1)) / T.m = i
      rw [h2, Nat.mul_comm, Nat.mul_add_div m0, Nat.div_eq_of_lt q.2, Nat.add_zero]
    · change T.at' T.lab (T.at' T.rt (i.1 * T.m + q.1)) % T.m = q
      rw [h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
  · intro g hg
    have key : ∀ k, ∀ d : Fin N, T.at' T.rk d = k → ∃ d' : Fin N, T.at' T.rt (T.at' T.lab d) = d' ∧ g d = g d' := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro d hd
        rcases (a d).2.2.2.2.2.2 with h | h
        · exact ⟨d, h, rfl⟩
        · obtain ⟨d', e1, e2⟩ := ih _ (hd ▸ h) (nx (rv d)) rfl
          have h1 : T.at' T.lab (nx (rv d)) = T.at' T.lab d := by
            have := (a (rv d)).2.2.2.2.1
            rw [show T.at' T.rv (rv d) = d from (a d).2.2.1] at this
            exact this.symm
          refine ⟨d', by rw [← h1]; exact e1, ?_⟩
          have h2 := hg (rv d)
          rw [show E.rev (rv d) = d from E.rev_rev d] at h2
          rw [h2]; exact e2
    intro d d' h
    obtain ⟨e, h1, h2⟩ := key _ d rfl
    obtain ⟨e', h1', h2'⟩ := key _ d' rfl
    have : e = e' := Fin.ext (by rw [← h1, ← h1', vl _ _ h])
    rw [h2, h2', this]
  · intro i i' hne
    obtain ⟨d, h1, h2, h3⟩ := j i i.2 i' i'.2 (fun h => hne (Fin.ext h))
    exact .inl ⟨⟨_, h1⟩, Fin.ext h2, Fin.ext h3⟩

end Exp
end HeawoodEmpire
