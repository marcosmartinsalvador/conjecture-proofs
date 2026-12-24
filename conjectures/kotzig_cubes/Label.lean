import conjectures.kotzig_cubes.Basic

/-! Labels of the cube (Kotzig, Rosa, Maheo): complete graphs on `d * 2 ^ d * x + 1` vertices and
complete bipartite graphs with `d * 2 ^ d` vertices on each side. The cube has dimension `m + 1`,
and `q = (m + 1) * 2 ^ m` is the number of its edges. -/

namespace Kotzig

/-- The parity of a word. -/
def par {d : ℕ} (v : W d) : ZMod 2 := ∑ i, v i

theorem par_add_e {d : ℕ} (v : W d) (i : Fin d) : par (v + e i) = par v + 1 := by
  simp [par, Finset.sum_add_distrib]

theorem par_cons {d : ℕ} (a : ZMod 2) (v : W d) :
    par (Fin.cons a v : W (d + 1)) = a + par v := by
  simp [par, Fin.sum_univ_succ]

theorem cons_add_zero {d : ℕ} (a : ZMod 2) (v : W d) :
    (Fin.cons a v : W (d + 1)) + e 0 = Fin.cons (a + 1) v := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [e, Fin.succ_ne_zero]

theorem cons_add_succ {d : ℕ} (a : ZMod 2) (v : W d) (i : Fin d) :
    (Fin.cons a v : W (d + 1)) + e i.succ = Fin.cons a (v + e i) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [e, (Fin.succ_ne_zero i).symm]
  · simp [e, Pi.single_apply, Fin.succ_inj]

theorem zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- A labelling of the `(m+1)`-cube with `K` a bound between the two sides (after a shift), all
differences `1, ..., q`, and the middle differences on the direction `0`. -/
structure Lab (m : ℕ) (F : W (m + 1) → ℕ) (K : ℕ) : Prop where
  hK : 2 * K = (m + 1) * 2 ^ m + 2 ^ m
  ev : ∀ v, par v = 0 → F v + K ≤ (m + 1) * 2 ^ m
  od : ∀ v, par v = 1 → (m + 1) * 2 ^ m < F v + K ∧ F v ≤ (m + 1) * 2 ^ m
  inj : Function.Injective F
  cov : ∀ t, 1 ≤ t → t ≤ (m + 1) * 2 ^ m → ∃ v i, par v = 0 ∧ F (v + e i) = F v + t
  mid : ∀ t, 1 ≤ t → t ≤ 2 ^ m → ∃ v, par v = 0 ∧ F (v + e 0) + K = F v + (m + 1) * 2 ^ m + t

/-- The next labelling. -/
def nextLab (m : ℕ) (F : W (m + 1) → ℕ) (K : ℕ) (w : W (m + 2)) : ℕ :=
  if w 0 = 0 then
    F (Fin.tail w) + (if par (Fin.tail w) = 1 then (m + 1) * 2 ^ m + 2 * 2 ^ m else 0)
  else F (Fin.tail w + e 0) + K

theorem nextLab_zero {m : ℕ} {F : W (m + 1) → ℕ} {K : ℕ} (v : W (m + 1)) (h : par v = 0) :
    nextLab m F K (Fin.cons 0 v) = F v := by
  simp [nextLab, h]

theorem nextLab_zero' {m : ℕ} {F : W (m + 1) → ℕ} {K : ℕ} (v : W (m + 1)) (h : par v = 1) :
    nextLab m F K (Fin.cons 0 v) = F v + ((m + 1) * 2 ^ m + 2 * 2 ^ m) := by
  simp [nextLab, h]

theorem nextLab_one {m : ℕ} {F : W (m + 1) → ℕ} {K : ℕ} (v : W (m + 1)) :
    nextLab m F K (Fin.cons 1 v) = F (v + e 0) + K := by
  simp [nextLab]

theorem Lab.step {m : ℕ} {F : W (m + 1) → ℕ} {K : ℕ} (h : Lab m F K) :
    Lab (m + 1) (nextLab m F K) ((m + 1) * 2 ^ m + 2 * 2 ^ m) := by
  obtain ⟨hK, ev, od, inj, cov, mid⟩ := h
  have hq : (m + 1 + 1) * 2 ^ (m + 1) = 2 * ((m + 1) * 2 ^ m) + 2 * 2 ^ m := by
    rw [pow_succ]; ring
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ m := by positivity
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  have ex : ∀ w : W (m + 2), ∃ a v, w = Fin.cons a v := fun w =>
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  have flip : ∀ v : W (m + 1), par v = 0 → par (v + e 0) = 1 := fun v h => by
    rw [par_add_e, h, zero_add]
  have flip' : ∀ v : W (m + 1), par v = 1 → par (v + e 0) = 0 := fun v h => by
    rw [par_add_e, h, e1]
  constructor
  · rw [hq, hp]; ring
  · intro w hw
    rw [hq]
    obtain ⟨a, v, rfl⟩ := ex w
    rw [par_cons] at hw
    rcases zmod2 a with rfl | rfl
    · rw [zero_add] at hw
      rw [nextLab_zero v hw]
      have := ev v hw
      omega
    · have hv : par v = 1 := by
        rcases zmod2 (par v) with h | h
        · rw [h] at hw; exact absurd hw (by decide)
        · exact h
      rw [nextLab_one]
      have := ev _ (flip' v hv)
      omega
  · intro w hw
    rw [hq]
    obtain ⟨a, v, rfl⟩ := ex w
    rw [par_cons] at hw
    rcases zmod2 a with rfl | rfl
    · rw [zero_add] at hw
      rw [nextLab_zero' v hw]
      have := od v hw
      omega
    · have hv : par v = 0 := by
        rcases zmod2 (par v) with h | h
        · exact h
        · rw [h] at hw; exact absurd hw (by decide)
      rw [nextLab_one]
      have := od _ (flip v hv)
      omega
  · intro w w' hww
    obtain ⟨a, v, rfl⟩ := ex w
    obtain ⟨a', v', rfl⟩ := ex w'
    have key : ∀ v v' : W (m + 1),
        nextLab m F K (Fin.cons 0 v) = nextLab m F K (Fin.cons 1 v') → False := by
      intro v v' h
      rw [nextLab_one] at h
      have b : F (v' + e 0) ≤ (m + 1) * 2 ^ m := by
        rcases zmod2 (par (v' + e 0)) with h1 | h1
        · have := ev _ h1; omega
        · exact (od _ h1).2
      rcases zmod2 (par v) with h1 | h1
      · rw [nextLab_zero v h1] at h
        have := ev v h1
        rcases zmod2 (par (v' + e 0)) with h2 | h2
        · have := ev _ h2; omega
        · have := od _ h2; omega
      · rw [nextLab_zero' v h1] at h
        have := od v h1
        omega
    rcases zmod2 a with rfl | rfl <;> rcases zmod2 a' with rfl | rfl
    · rcases zmod2 (par v) with h1 | h1 <;> rcases zmod2 (par v') with h2 | h2
      · rw [nextLab_zero v h1, nextLab_zero v' h2] at hww
        rw [inj hww]
      · rw [nextLab_zero v h1, nextLab_zero' v' h2] at hww
        have := ev v h1; have := od v' h2
        omega
      · rw [nextLab_zero' v h1, nextLab_zero v' h2] at hww
        have := od v h1; have := ev v' h2
        omega
      · rw [nextLab_zero' v h1, nextLab_zero' v' h2] at hww
        rw [inj (Nat.add_right_cancel hww)]
    · exact (key v v' hww).elim
    · exact (key v' v hww.symm).elim
    · rw [nextLab_one, nextLab_one] at hww
      rw [add_right_cancel (inj (Nat.add_right_cancel hww))]
  · intro t h1 h2
    rw [hq] at h2
    have mid2 : ∀ t, 1 ≤ t → t ≤ 2 * 2 ^ m → ∃ w : W (m + 2), par w = 0 ∧
        nextLab m F K (w + e 0) = nextLab m F K w + ((m + 1) * 2 ^ m + t) := by
      intro t h1 h2
      by_cases ht : t ≤ 2 ^ m
      · obtain ⟨v, hv, hF⟩ := mid t h1 ht
        refine ⟨Fin.cons 0 v, by rw [par_cons, hv, add_zero], ?_⟩
        rw [cons_add_zero, zero_add, nextLab_one, nextLab_zero v hv]
        omega
      · obtain ⟨v, hv, hF⟩ := mid (t - 2 ^ m) (by omega) (by omega)
        refine ⟨Fin.cons 1 (v + e 0), by rw [par_cons, flip v hv, e1], ?_⟩
        rw [cons_add_zero, e1, nextLab_one, nextLab_zero' _ (flip v hv), add_add_self]
        omega
    by_cases ht : t ≤ (m + 1) * 2 ^ m
    · obtain ⟨v, i, hv, hF⟩ := cov t h1 ht
      refine ⟨Fin.cons 1 (v + e 0), i.succ, by rw [par_cons, flip v hv, e1], ?_⟩
      rw [cons_add_succ, nextLab_one, nextLab_one, add_add_self, add_right_comm v, add_add_self, hF]
      omega
    · by_cases ht2 : t ≤ (m + 1) * 2 ^ m + 2 * 2 ^ m
      · obtain ⟨w, hw, hF⟩ := mid2 (t - (m + 1) * 2 ^ m) (by omega) (by omega)
        exact ⟨w, 0, hw, by rw [hF]; omega⟩
      · obtain ⟨v, i, hv, hF⟩ := cov (t - ((m + 1) * 2 ^ m + 2 * 2 ^ m)) (by omega) (by omega)
        refine ⟨Fin.cons 0 v, i.succ, by rw [par_cons, hv, add_zero], ?_⟩
        rw [cons_add_succ, nextLab_zero v hv, nextLab_zero' _ (by rw [par_add_e, hv, zero_add]), hF]
        omega
  · intro t h1 h2
    rw [hp] at h2
    rw [hq]
    by_cases ht : t ≤ 2 ^ m
    · obtain ⟨v, hv, hF⟩ := mid t h1 ht
      refine ⟨Fin.cons 0 v, by rw [par_cons, hv, add_zero], ?_⟩
      rw [cons_add_zero, zero_add, nextLab_one, nextLab_zero v hv]
      omega
    · obtain ⟨v, hv, hF⟩ := mid (t - 2 ^ m) (by omega) (by omega)
      refine ⟨Fin.cons 1 (v + e 0), by rw [par_cons, flip v hv, e1], ?_⟩
      rw [cons_add_zero, e1, nextLab_one, nextLab_zero' _ (flip v hv), add_add_self]
      omega

theorem exists_lab : ∀ m : ℕ, ∃ F K, Lab m F K
  | 0 => ⟨fun v => (v 0).val, 1, by
      constructor
      · norm_num
      · decide
      · decide
      · decide
      · intro t h1 h2
        have : t = 1 := by norm_num at h2; omega
        subst this; decide
      · intro t h1 h2
        have : t = 1 := by norm_num at h2; omega
        subst this; decide⟩
  | m + 1 => by
    obtain ⟨F, K, h⟩ := exists_lab m
    exact ⟨_, _, h.step⟩

theorem card_W (d : ℕ) : Nat.card (W d) = 2 ^ d := by
  rw [Nat.card_eq_fintype_card]; simp

theorem card_top (V : Type) [Fintype V] :
    Nat.card {p : V × V // (⊤ : SimpleGraph V).Adj p.1 p.2}
      = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.offDiag_card (Finset.univ : Finset V)
  rw [Finset.card_univ] at this
  rw [Nat.mul_sub, mul_one, ← this]
  congr 1
  ext p; simp [Finset.mem_offDiag]

/-- Kotzig: complete graphs with `2 q x + 1` vertices. -/
theorem dec_odd (m x : ℕ) :
    Dec (m + 1) (⊤ : SimpleGraph (ZMod (2 * ((m + 1) * 2 ^ m) * x + 1))) := by
  obtain ⟨F, K, hK, ev, od, inj, cov, -⟩ := exists_lab m
  have hp : 0 < (m + 1) * 2 ^ m := by positivity
  set q := (m + 1) * 2 ^ m with hq
  set N := 2 * q * x + 1 with hN
  have : NeZero N := ⟨by omega⟩
  let g : Fin x → W (m + 1) → ℕ := fun j v => F v + if par v = 1 then q * j else 0
  have hg0 : ∀ j v, par v = 0 → g j v = F v := fun j v h => by simp [g, h]
  have hg1 : ∀ j v, par v = 1 → g j v = F v + q * j := fun j v h => by simp [g, h]
  have hjx : ∀ j : Fin x, q * j + q ≤ q * x := fun j => by
    calc q * j + q = q * (j + 1) := by ring
      _ ≤ q * x := Nat.mul_le_mul_left _ j.2
  have h2x : 2 * q * x = 2 * (q * x) := by ring
  have hgN : ∀ j v, g j v < N := by
    intro j v
    have := hjx j
    rcases zmod2 (par v) with h | h
    · rw [hg0 j v h]; have := ev v h; omega
    · rw [hg1 j v h]; have := od v h; omega
  have hgi : ∀ j, Function.Injective (g j) := by
    intro j v v' h
    rcases zmod2 (par v) with h1 | h1 <;> rcases zmod2 (par v') with h2 | h2
    · rw [hg0 j v h1, hg0 j v' h2] at h; exact inj h
    · rw [hg0 j v h1, hg1 j v' h2] at h
      have := ev v h1; have := od v' h2; omega
    · rw [hg1 j v h1, hg0 j v' h2] at h
      have := od v h1; have := ev v' h2; omega
    · rw [hg1 j v h1, hg1 j v' h2] at h; exact inj (Nat.add_right_cancel h)
  let φ : Fin x × ZMod N → W (m + 1) → ZMod N := fun p v => (g p.1 v : ZMod N) + p.2
  have hφ : ∀ p, Function.Injective (φ p) := by
    intro p v v' h
    have h1 : ((g p.1 v : ℕ) : ZMod N) = (g p.1 v' : ℕ) := add_right_cancel h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hgN _ _), Nat.mod_eq_of_lt (hgN _ _)] at h1
    exact hgi _ h1
  have hcov : ∀ (u : ZMod N) (t : ℕ), 1 ≤ t → t ≤ q * x →
      ∃ p v i, φ p v = u ∧ φ p (v + e i) = u + t := by
    intro u t h1 h2
    have hj : (t - 1) / q < x := by
      rw [Nat.div_lt_iff_lt_mul hp]; rw [mul_comm] at h2; omega
    have hr := Nat.mod_lt (t - 1) hp
    have hdm := Nat.div_add_mod (t - 1) q
    obtain ⟨v, i, hv, hF⟩ := cov ((t - 1) % q + 1) (by omega) (by omega)
    refine ⟨(⟨(t - 1) / q, hj⟩, u - (F v : ZMod N)), v, i, ?_, ?_⟩
    · simp only [φ]; rw [hg0 _ v hv]; ring
    · simp only [φ]
      rw [hg1 _ _ (by rw [par_add_e, hv, zero_add]), hF]
      have : t = (t - 1) % q + 1 + q * ((t - 1) / q) := by omega
      conv_rhs => rw [this]
      push_cast; ring
  refine Dec.of_count φ hφ (fun p x i => ?_) ?_ ?_
  · rw [SimpleGraph.top_adj]
    exact fun h => add_e_ne x i (hφ p h).symm
  · intro u w huw
    rw [SimpleGraph.top_adj] at huw
    have h1 := ZMod.val_lt (w - u)
    have h2 : (w - u).val ≠ 0 := by
      rw [Ne, ZMod.val_eq_zero, sub_eq_zero]; exact huw.symm
    by_cases h3 : (w - u).val ≤ q * x
    · obtain ⟨p, v, i, a, b⟩ := hcov u _ (by omega) h3
      exact ⟨p, v, i, a, by rw [b, ZMod.natCast_zmod_val]; ring⟩
    · obtain ⟨p, v, i, a, b⟩ := hcov w (N - (w - u).val) (by omega) (by omega)
      refine ⟨p, v + e i, i, ?_, by rw [add_add_self, a]⟩
      rw [b, Nat.cast_sub h1.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  · rw [card_top, ZMod.card]
    simp only [Nat.card_prod, Nat.card_fin, Nat.card_zmod, card_W]
    have : N - 1 = 2 * q * x := by omega
    rw [this, hq, pow_succ]
    apply le_of_eq; ring

/-- Complete bipartite graphs with `2 q` vertices on each side. -/
theorem dec_bip (m : ℕ) : Dec (m + 1)
    (completeBipartiteGraph (ZMod (2 * ((m + 1) * 2 ^ m))) (ZMod (2 * ((m + 1) * 2 ^ m)))) := by
  obtain ⟨F, K, hK, ev, od, inj, cov, -⟩ := exists_lab m
  have hp : 0 < (m + 1) * 2 ^ m := by positivity
  set q := (m + 1) * 2 ^ m with hq
  set N := 2 * q with hN
  have : NeZero N := ⟨by omega⟩
  let φ : Fin 2 × ZMod N → W (m + 1) → ZMod N ⊕ ZMod N := fun p v =>
    if par v = 0 then Sum.inl ((F v : ZMod N) + p.2) else Sum.inr ((F v + q * p.1 : ℕ) + p.2)
  have h0 : ∀ p v, par v = 0 → φ p v = Sum.inl ((F v : ZMod N) + p.2) := fun p v h => by
    simp [φ, h]
  have h1 : ∀ p v, par v = 1 → φ p v = Sum.inr ((F v + q * p.1 : ℕ) + p.2) := fun p v h => by
    simp only [φ, h, one_ne_zero, ite_false]
  have hF : ∀ v, F v < N := by
    intro v
    rcases zmod2 (par v) with h | h
    · have := ev v h; omega
    · have := od v h; omega
  have hFi : ∀ v v', (F v : ZMod N) = F v' → v = v' := by
    intro v v' h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hF _), Nat.mod_eq_of_lt (hF _)] at h
    exact inj h
  have hφ : ∀ p, Function.Injective (φ p) := by
    intro p v v' h
    rcases zmod2 (par v) with a | a <;> rcases zmod2 (par v') with b | b
    · rw [h0 p v a, h0 p v' b] at h
      exact hFi _ _ (add_right_cancel (Sum.inl.inj h))
    · rw [h0 p v a, h1 p v' b] at h; exact absurd h (by simp)
    · rw [h1 p v a, h0 p v' b] at h; exact absurd h (by simp)
    · rw [h1 p v a, h1 p v' b] at h
      have h2 := add_right_cancel (Sum.inr.inj h)
      push_cast at h2
      exact hFi _ _ (add_right_cancel h2)
  have hcov : ∀ a b : ZMod N, ∃ p v i, par v = 0 ∧ φ p v = Sum.inl a ∧
      φ p (v + e i) = Sum.inr b := by
    intro a b
    have hlt := ZMod.val_lt (b - a - 1)
    set s := (b - a - 1).val with hs
    have hj : s / q < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
    have hr := Nat.mod_lt s hp
    have hdm := Nat.div_add_mod s q
    obtain ⟨v, i, hv, hFv⟩ := cov (s % q + 1) (by omega) (by omega)
    refine ⟨(⟨s / q, hj⟩, a - (F v : ZMod N)), v, i, hv, ?_, ?_⟩
    · rw [h0 _ v hv]; congr 1; ring
    · rw [h1 _ _ (by rw [par_add_e, hv, zero_add]), hFv]
      congr 1
      have e1 : (s : ZMod N) = b - a - 1 := by rw [hs, ZMod.natCast_zmod_val]
      have e2 : F v + (s % q + 1) + q * (s / q) = F v + 1 + s := by omega
      simp only
      rw [e2]
      push_cast
      rw [e1]; ring
  refine Dec.of_count φ hφ (fun p v i => ?_) ?_ ?_
  · rcases zmod2 (par v) with a | a
    · rw [h0 p v a, h1 p _ (by rw [par_add_e, a, zero_add])]; simp
    · rw [h1 p v a, h0 p _ (by rw [par_add_e, a]; decide)]; simp
  · rintro (a | a) (b | b) hab
    · simp at hab
    · obtain ⟨p, v, i, -, h2, h3⟩ := hcov a b
      exact ⟨p, v, i, h2, h3⟩
    · obtain ⟨p, v, i, -, h2, h3⟩ := hcov b a
      exact ⟨p, v + e i, i, h3, by rw [add_add_self]; exact h2⟩
    · simp at hab
  · let T : Bool × ZMod N × ZMod N →
        {p : (ZMod N ⊕ ZMod N) × (ZMod N ⊕ ZMod N) //
          (completeBipartiteGraph (ZMod N) (ZMod N)).Adj p.1 p.2} := fun p =>
      if p.1 then ⟨(Sum.inl p.2.1, Sum.inr p.2.2), by simp⟩
      else ⟨(Sum.inr p.2.1, Sum.inl p.2.2), by simp⟩
    have hT : Function.Injective T := by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      cases a <;> cases a' <;> simp [T] at h <;> simp [h]
    refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective T hT)
    have hb : Nat.card Bool = 2 := by simp
    simp only [Nat.card_prod, Nat.card_fin, Nat.card_zmod, card_W, hb]
    rw [pow_succ]
    have : 2 ^ m * 2 * (m + 1) = N := by rw [hN, hq]; ring
    rw [this]; ring

end Kotzig
