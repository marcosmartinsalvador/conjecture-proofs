import conjectures.tripartite_odd.Cover

/-!
# The sizes `r, r, k r` for odd `k` (PROOF.md, section 9, the case `b = 1`)
-/

namespace TripartiteOdd

private lemma bo_ite_neg {α : Type} {c : Prop} [Decidable c] (hc : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [hc]

private lemma bo_ite_pos {α : Type} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by simp [hc]

/-- The vertex at position `n < L` of the cycle `q = (i, j)`. -/
def bo_v (h r : ℕ) (q : ZMod r × ZMod r) (n : ℕ) :
    ZMod r ⊕ ZMod r ⊕ (Fin (2 * h + 1) × ZMod r) :=
  if n = 0 then Sum.inr (Sum.inl q.2)
  else if n = 4 * h + 1 then Sum.inl q.1
  else if n = 4 * h + 2 then Sum.inr (Sum.inr (⟨0, by omega⟩, q.1 + q.2))
  else if (n - 1) % 4 = 0 then
    Sum.inr (Sum.inr (⟨min (2 * ((n - 1) / 4) + 1) (2 * h), by omega⟩, q.1 + q.2))
  else if (n - 1) % 4 = 1 then Sum.inl (q.1 + (((n - 1) / 4 + 1 : ℕ) : ZMod r))
  else if (n - 1) % 4 = 2 then
    Sum.inr (Sum.inr (⟨min (2 * ((n - 1) / 4) + 2) (2 * h), by omega⟩, q.1 + q.2))
  else Sum.inr (Sum.inl (q.2 + (((n - 1) / 4 + 1 : ℕ) : ZMod r)))

def bo_w (h r : ℕ) (q : ZMod r × ZMod r) (p : ℕ) :
    ZMod r ⊕ ZMod r ⊕ (Fin (2 * h + 1) × ZMod r) :=
  bo_v h r q (p % (2 * (2 * h + 1) + 1))

lemma bo_v_0 (h r : ℕ) (q : ZMod r × ZMod r) : bo_v h r q 0 = Sum.inr (Sum.inl q.2) := by
  simp [bo_v]

lemma bo_v_A0 (h r : ℕ) (q : ZMod r × ZMod r) : bo_v h r q (4 * h + 1) = Sum.inl q.1 := by
  simp [bo_v]

lemma bo_v_C0 (h r : ℕ) (q : ZMod r × ZMod r) (n : Fin (2 * h + 1)) (hn : n.val = 0) :
    bo_v h r q (4 * h + 2) = Sum.inr (Sum.inr (n, q.1 + q.2)) := by
  have : n = ⟨0, by omega⟩ := Fin.ext hn
  rw [this]
  simp [bo_v]

lemma bo_v_C1 (h r : ℕ) (q : ZMod r × ZMod r) (l : ℕ) (hl : l < h) (n : Fin (2 * h + 1))
    (hn : n.val = 2 * l + 1) :
    bo_v h r q (4 * l + 1) = Sum.inr (Sum.inr (n, q.1 + q.2)) := by
  unfold bo_v
  rw [bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_pos (by omega)]
  congr 3
  apply Fin.ext
  simp only
  omega

lemma bo_v_A1 (h r : ℕ) (q : ZMod r × ZMod r) (l : ℕ) (_hl : l < h) :
    bo_v h r q (4 * l + 2) = Sum.inl (q.1 + ((l + 1 : ℕ) : ZMod r)) := by
  unfold bo_v
  rw [bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega),
    bo_ite_pos (by omega)]
  have : (4 * l + 2 - 1) / 4 = l := by omega
  rw [this]

lemma bo_v_C2 (h r : ℕ) (q : ZMod r × ZMod r) (l : ℕ) (_hl : l < h) (n : Fin (2 * h + 1))
    (hn : n.val = 2 * l + 2) :
    bo_v h r q (4 * l + 3) = Sum.inr (Sum.inr (n, q.1 + q.2)) := by
  unfold bo_v
  rw [bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega),
    bo_ite_neg (by omega), bo_ite_pos (by omega)]
  congr 3
  apply Fin.ext
  simp only
  omega

lemma bo_v_B1 (h r : ℕ) (q : ZMod r × ZMod r) (l : ℕ) (_hl : l < h) :
    bo_v h r q (4 * l + 4) = Sum.inr (Sum.inl (q.2 + ((l + 1 : ℕ) : ZMod r))) := by
  unfold bo_v
  rw [bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega), bo_ite_neg (by omega),
    bo_ite_neg (by omega), bo_ite_neg (by omega)]
  have : (4 * l + 4 - 1) / 4 = l := by omega
  rw [this]


/-- The kind (part) of the vertex at position `n`. -/
def bo_kind (h n : ℕ) : Fin 3 :=
  if n = 0 then 1
  else if n = 4 * h + 1 then 0
  else if n = 4 * h + 2 then 2
  else if (n - 1) % 4 = 0 then 2
  else if (n - 1) % 4 = 1 then 0
  else if (n - 1) % 4 = 2 then 2
  else 1

lemma bo_prt_v (h r : ℕ) (q : ZMod r × ZMod r) (n : ℕ) : prt (bo_v h r q n) = bo_kind h n := by
  unfold bo_v bo_kind
  split_ifs <;> rfl

lemma bo_kind_step (h n : ℕ) (hn : n + 1 < 4 * h + 3) : bo_kind h n ≠ bo_kind h (n + 1) := by
  unfold bo_kind
  split_ifs <;> first | decide | (exfalso; omega)

lemma bo_kind_last (h : ℕ) : bo_kind h (4 * h + 2) ≠ bo_kind h 0 := by
  unfold bo_kind
  split_ifs <;> first | decide | (exfalso; omega)

lemma bo_hpart (h r : ℕ) (q : ZMod r × ZMod r) (p : ℕ) :
    prt (bo_w h r q p) ≠ prt (bo_w h r q (p + 1)) := by
  unfold bo_w
  rw [bo_prt_v, bo_prt_v]
  have hL : 2 * (2 * h + 1) + 1 = 4 * h + 3 := by ring
  rw [hL]
  have key := Nat.mod_add_div p (4 * h + 3)
  have hlt := Nat.mod_lt p (show 4 * h + 3 > 0 by omega)
  rcases Nat.lt_or_ge (p % (4 * h + 3) + 1) (4 * h + 3) with h1 | h1
  · have : (p + 1) % (4 * h + 3) = p % (4 * h + 3) + 1 := by
      rw [show p + 1 = (p % (4 * h + 3) + 1) + (4 * h + 3) * (p / (4 * h + 3)) by
        linarith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    rw [this]
    exact bo_kind_step h _ h1
  · have h2 : p % (4 * h + 3) = 4 * h + 2 := by omega
    have : (p + 1) % (4 * h + 3) = 0 := by
      rw [show p + 1 = (4 * h + 3) * (p / (4 * h + 3) + 1) by rw [mul_add]; linarith,
        Nat.mul_mod_right]
    rw [this, h2]
    exact bo_kind_last h

lemma bo_z1 {r : ℕ} (a : ℕ) (ha : a + 1 < r) (he : ((a : ℕ) : ZMod r) + 1 = 0) : False := by
  have h0 : ((a + 1 : ℕ) : ZMod r) = 0 := by push_cast; exact he
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.le_of_dvd (by omega) h0
  omega

lemma bo_z2 {r : ℕ} (a b : ℕ) (he : ((a : ℕ) : ZMod r) = (b : ℕ)) (ha : a < r) (hb : b < r) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
  exact he

lemma bo_hinj (h r : ℕ) (hr : h < r) (q : ZMod r × ZMod r) (i j : ℕ)
    (hi : i < 2 * (2 * h + 1) + 1) (hj : j < 2 * (2 * h + 1) + 1)
    (he : bo_w h r q i = bo_w h r q j) : i = j := by
  unfold bo_w at he
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  unfold bo_v at he
  split_ifs at he <;> simp at he
  all_goals first
    | omega
    | (exfalso; exact bo_z1 _ (by omega) he)
    | (have := bo_z2 _ _ he (by omega) (by omega); omega)


lemma bo_w_eq (h r : ℕ) (q : ZMod r × ZMod r) (p : ℕ) (hp : p < 4 * h + 3) :
    bo_w h r q p = bo_v h r q p := by
  unfold bo_w
  rw [Nat.mod_eq_of_lt (by omega)]

lemma bo_w_last (h r : ℕ) (q : ZMod r × ZMod r) :
    bo_w h r q (4 * h + 3) = Sum.inr (Sum.inl q.2) := by
  unfold bo_w
  rw [show 2 * (2 * h + 1) + 1 = 4 * h + 3 by ring, Nat.mod_self, bo_v_0]

/-- An edge between `A a` and `B b` (side S5). -/
lemma bo_cov_AB (h r : ℕ) (hh : 1 ≤ h) (a b : ZMod r) :
    ∃ q i, bo_w h r q i = Sum.inr (Sum.inl b) ∧ bo_w h r q (i + 1) = Sum.inl a := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  refine ⟨(a, b - ((g + 1 : ℕ) : ZMod r)), 4 * g + 4, ?_, ?_⟩
  · rw [bo_w_eq _ _ _ _ (by omega), bo_v_B1 _ _ _ g (by omega)]
    simp
  · rw [bo_w_eq _ _ _ _ (by omega), show 4 * g + 4 + 1 = 4 * (g + 1) + 1 by ring, bo_v_A0]

/-- An edge between `A a` and `C (n, x)`. -/
lemma bo_cov_AC (h r : ℕ) (a : ZMod r) (n : Fin (2 * h + 1)) (x : ZMod r) :
    ∃ q i, (bo_w h r q i = Sum.inl a ∧ bo_w h r q (i + 1) = Sum.inr (Sum.inr (n, x))) ∨
      (bo_w h r q i = Sum.inr (Sum.inr (n, x)) ∧ bo_w h r q (i + 1) = Sum.inl a) := by
  rcases Nat.even_or_odd' n.val with ⟨m, hm | hm⟩
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · refine ⟨(a, x - a), 4 * h + 1, Or.inl ⟨?_, ?_⟩⟩
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_A0]
      · rw [bo_w_eq _ _ _ _ (by omega), show 4 * h + 1 + 1 = 4 * h + 2 by ring,
          bo_v_C0 _ _ _ n (by omega)]
        simp
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      have hl : l < h := by have := n.isLt; omega
      refine ⟨(a - ((l + 1 : ℕ) : ZMod r), x - (a - ((l + 1 : ℕ) : ZMod r))), 4 * l + 2,
        Or.inl ⟨?_, ?_⟩⟩
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_A1 _ _ _ l hl]
        simp
      · rw [bo_w_eq _ _ _ _ (by omega), show 4 * l + 2 + 1 = 4 * l + 3 by ring,
          bo_v_C2 _ _ _ l hl n (by omega)]
        simp
  · have hl : m < h := by have := n.isLt; omega
    refine ⟨(a - ((m + 1 : ℕ) : ZMod r), x - (a - ((m + 1 : ℕ) : ZMod r))), 4 * m + 1,
      Or.inr ⟨?_, ?_⟩⟩
    · rw [bo_w_eq _ _ _ _ (by omega), bo_v_C1 _ _ _ m hl n (by omega)]
      simp
    · rw [bo_w_eq _ _ _ _ (by omega), show 4 * m + 1 + 1 = 4 * m + 2 by ring, bo_v_A1 _ _ _ m hl]
      simp

/-- An edge between `B b` and `C (n, x)`. -/
lemma bo_cov_BC (h r : ℕ) (b : ZMod r) (n : Fin (2 * h + 1)) (x : ZMod r) :
    ∃ q i, (bo_w h r q i = Sum.inr (Sum.inl b) ∧ bo_w h r q (i + 1) = Sum.inr (Sum.inr (n, x))) ∨
      (bo_w h r q i = Sum.inr (Sum.inr (n, x)) ∧ bo_w h r q (i + 1) = Sum.inr (Sum.inl b)) := by
  rcases Nat.even_or_odd' n.val with ⟨m, hm | hm⟩
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · refine ⟨(x - b, b), 4 * h + 2, Or.inr ⟨?_, ?_⟩⟩
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_C0 _ _ _ n (by omega)]
        simp
      · rw [show 4 * h + 2 + 1 = 4 * h + 3 by ring, bo_w_last]
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      have hl : l < h := by have := n.isLt; omega
      refine ⟨(x - (b - ((l + 1 : ℕ) : ZMod r)), b - ((l + 1 : ℕ) : ZMod r)), 4 * l + 3,
        Or.inr ⟨?_, ?_⟩⟩
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_C2 _ _ _ l hl n (by omega)]
        simp
      · rw [bo_w_eq _ _ _ _ (by omega), show 4 * l + 3 + 1 = 4 * l + 4 by ring,
          bo_v_B1 _ _ _ l hl]
        simp
  · have hl : m < h := by have := n.isLt; omega
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      refine ⟨(x - b, b), 0, Or.inl ⟨?_, ?_⟩⟩
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_0]
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_C1 _ _ _ 0 hl n (by omega)]
        simp
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      refine ⟨(x - (b - ((l + 1 : ℕ) : ZMod r)), b - ((l + 1 : ℕ) : ZMod r)), 4 * l + 4,
        Or.inl ⟨?_, ?_⟩⟩
      · rw [bo_w_eq _ _ _ _ (by omega), bo_v_B1 _ _ _ l (by omega)]
        simp
      · rw [bo_w_eq _ _ _ _ (by omega), show 4 * l + 4 + 1 = 4 * (l + 1) + 1 by ring,
          bo_v_C1 _ _ _ (l + 1) hl n (by omega)]
        simp

theorem boundary_equal_odd (k r : ℕ) (hk : 4 ≤ k) (hodd : k % 2 = 1) (hr : 0 < r)
    (h3 : k + 1 ≤ 2 * r) :
    HasCycleDecomposition (2 * k + 1) r r (k * r) := by
  obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h + 1 := ⟨k / 2, by omega⟩
  have : NeZero r := ⟨by omega⟩
  have hhr : h < r := by omega
  have H := decomp_of_cover (ι := ZMod r × ZMod r) (A := ZMod r) (B := ZMod r)
    (C := Fin (2 * h + 1) × ZMod r) (2 * (2 * h + 1) + 1) (bo_w h r)
    (fun q i => by
      unfold bo_w
      rw [Nat.add_mod_right])
    (fun q i j hi hj he => bo_hinj h r hhr q i j hi hj he)
    (fun q i => bo_hpart h r q i)
    (by simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring)
    (by
      intro u v huv
      rcases u with a | b | ⟨n, x⟩ <;> rcases v with a' | b' | ⟨n', x'⟩
      · exact absurd rfl huv
      · obtain ⟨q, i, h1, h2⟩ := bo_cov_AB h r (by omega) a b'
        exact ⟨q, i, Or.inr ⟨h1, h2⟩⟩
      · obtain ⟨q, i, hq⟩ := bo_cov_AC h r a n' x'
        exact ⟨q, i, hq⟩
      · obtain ⟨q, i, h1, h2⟩ := bo_cov_AB h r (by omega) a' b
        exact ⟨q, i, Or.inl ⟨h1, h2⟩⟩
      · exact absurd rfl huv
      · obtain ⟨q, i, hq⟩ := bo_cov_BC h r b n' x'
        exact ⟨q, i, hq⟩
      · obtain ⟨q, i, hq⟩ := bo_cov_AC h r a' n x
        exact ⟨q, i, hq.symm⟩
      · obtain ⟨q, i, hq⟩ := bo_cov_BC h r b' n x
        exact ⟨q, i, hq.symm⟩
      · exact absurd rfl huv)
  simpa only [Fintype.card_prod, ZMod.card, Fintype.card_fin] using H

end TripartiteOdd
