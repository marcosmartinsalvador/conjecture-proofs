import conjectures.heawood_empire.Fams

/-! # Tables: a head with everything that has to be checked about it -/

open Function

namespace HeawoodEmpire
namespace Head

section
variable {H : Head} (G : H.Good) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N)

def sgn (sg : List Bool) (s : HS H.k) : Bool := sg.getD (s.1 / 3) false
/-- the sign on the other side of `s` -/
def osg (sg : List Bool) (s : HS H.k) : Bool := match H.hg s with | .inl s' => sgn sg s' | .inr _ => false

/-- No way to give signs to the triangles: the surface is one-sided when `n` is odd. -/
def Twisted (H : Head) (sg : List Bool) (bad : ℕ) : Prop :=
  H.r % 2 = 1 ∧ (∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k,
    osg sg (⟨_, h⟩ : HS H.k) = xor (H.tw ⟨_, h⟩) (sgn sg (⟨_, h⟩ : HS H.k))) ∧
  ∃ h : bad < 3 * H.k, osg sg (⟨_, h⟩ : HS H.k) ≠ xor (H.tw ⟨_, h⟩) (sgn sg (⟨_, h⟩ : HS H.k))

instance (sg bad) : Decidable (H.Twisted sg bad) := by unfold Twisted; infer_instance

theorem no_signs (hJ : 2 * J < N) (W : H.Walked) {sg bad} (hT : H.Twisted sg bad)
    (F : ZMod (12 * t + H.r) × Side H N → Bool) :
    ¬ (cyc G J hN h0).Joined (cyc G J hN h0).tw F := by
  intro hF
  obtain ⟨hr, hT, hb, hbad⟩ := hT
  -- the sign does not depend on the place
  have g1 : (cyc G J hN h0).Joined (fun _ => false) (fun d => xor (F (d.1 + 1, d.2)) (F d)) := by
    constructor
    · intro x s
      simp only
      rw [hF.1 x s, show x + (cyc G J hN h0).c s + 1 = (x + 1) + (cyc G J hN h0).c s by ring, hF.1]
    · intro x s
      simp only
      rw [hF.2 x s, show x + (cyc G J hN h0).sh s + 1 = (x + 1) + (cyc G J hN h0).sh s by ring, hF.2]
      cases (cyc G J hN h0).tw s <;> simp
  have g2 := F_const G hN h0 hJ g1 W
  generalize xor (F (0 + 1, _)) (F (0, _)) = σ at g2
  have g3 : ∀ x s, F (x + 1, s) = xor σ (F (x, s)) := fun x s => by
    have := g2 (x, s); simp only at this; rw [← this]; simp
  have g4 : ∀ k : ℕ, ∀ x s, F (x + k, s) = xor (decide (k % 2 = 1) && σ) (F (x, s)) := by
    intro k
    induction k with
    | zero => intro x s; simp
    | succ k ih =>
      intro x s
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, g3, ih]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [show (k + 1) % 2 = 1 by omega, h]; simp
      · rw [show (k + 1) % 2 = 0 by omega, h]; simp
  have g5 : σ = false := by
    have := g4 (12 * t + H.r) 0 (cyc G J hN h0).root
    rw [ZMod.natCast_self, add_zero, show (12 * t + H.r) % 2 = 1 by omega] at this
    cases σ
    · rfl
    · simp at this
  have g6 : ∀ x s, F (x, s) = F (0, s) := fun x s => by
    have h := g4 (ZMod.cast x : ZMod (12 * t + H.r)).val 0 s
    haveI : NeZero (12 * t + H.r) := ⟨by omega⟩
    rw [g5, ZMod.cast_id, ZMod.natCast_zmod_val, zero_add] at h
    simpa using h
  let f : Side H N → Bool := fun s => F (0, s)
  have f1 : ∀ s, f (cnx J s) = f s := fun s => by
    have := hF.1 0 s; rw [g6] at this; exact this
  have f2 : ∀ s, f (cg G h0 s) = xor (ctw G s) (f s) := fun s => by
    have := hF.2 0 s; rw [g6] at this; exact this
  -- one sign on the ladder
  have hl : ∀ x y, lg x = .inl y → f (.inl y) = f (.inl (lnx J x)) := fun x y h => by
    have := f2 (.inl x)
    rw [cg_ll G h0 h, ctw_ll G h, Bool.false_xor] at this
    rw [this]; exact (f1 (.inl x)).symm
  obtain ⟨X, -, x1, x2, x3, x4, x5, x6⟩ := ladder_inv h0 hJ (fun x => f (.inl x)) hl
  have k1 : ∀ i j, f (.inl (i, true, j)) = f (.inl (i, true, 0)) := fun i j => by
    have a1 := f1 (.inl (i, true, 0))
    have a2 := f1 (.inl (i, true, 1))
    have a3 := f1 (.inl (i, true, 2))
    simp only [cnx, Sum.map_inl, lnx] at a1 a2 a3
    rcases h : turned J i with _ | _ <;> simp only [h] at a1 a2 a3 <;> fin_cases j
    · rfl
    · exact a1
    · exact a2.trans a1
    · rfl
    · exact a3.trans a1
    · exact a1
  have k2 : ∀ i j, f (.inl (i, false, j)) = f (.inl (i, false, 0)) := fun i j => by
    have a1 := f1 (.inl (i, false, 0))
    have a2 := f1 (.inl (i, false, 1))
    fin_cases j
    · rfl
    · exact a1
    · exact a2.trans a1
  have k3 : ∀ i, f (.inl (i, false, 0)) = f (.inl (i, true, 0)) := fun i =>
    (x4 i).trans ((x2 i).symm.trans (k1 i 1))
  have k4 : ∀ x, f (.inl x) = f (.inl (⟨0, h0⟩, true, 0)) := by
    rintro ⟨i, b, j⟩
    cases b
    · rw [k2, k3]; exact x1 i
    · rw [k1]; exact x1 i
  generalize f (.inl (⟨0, h0⟩, true, 0)) = v at k4
  have f3 : ∀ s s' : HS H.k, s.1 / 3 = s'.1 / 3 → f (.inr s) = f (.inr s') := by
    intro s s' h
    have st : ∀ s : HS H.k, f (.inr (hnx s)) = f (.inr s) := fun s => f1 (.inr s)
    have : s' = s ∨ s' = hnx s ∨ s' = hnx (hnx s) := by
      have : (hnx s).1 = if s.1 % 3 = 2 then s.1 - 2 else s.1 + 1 := rfl
      have e2 : (hnx (hnx s)).1 = if (hnx s).1 % 3 = 2 then (hnx s).1 - 2 else (hnx s).1 + 1 := rfl
      simp only [Fin.ext_iff]
      split_ifs at this e2 <;> omega
    rcases this with rfl | rfl | rfl
    · rfl
    · exact (st _).symm
    · exact ((st _).trans (st _)).symm
  have key : ∀ r, ∀ s : HS H.k, H.ht.getD (s.1 / 3) 0 = r → f (.inr s) = xor v (sgn sg s) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro s h
      obtain ⟨h1, h2, h3, h4⟩ := W.tree ⟨s.1 / 3, by omega⟩
      obtain ⟨h1', h5⟩ := hT ⟨s.1 / 3, by omega⟩
      replace h5 : osg sg (⟨_, h1⟩ : HS H.k) = xor (H.tw ⟨_, h1⟩) (sgn sg (⟨_, h1⟩ : HS H.k)) := h5
      clear h1'
      generalize H.ent.getD (⟨s.1 / 3, by omega⟩ : Fin H.k).1 0 = e at h1 h2 h3 h4 h5
      replace h2 : e / 3 = s.1 / 3 := h2
      have e1 : sgn sg (⟨e, h1⟩ : HS H.k) = sgn sg s := by simp only [sgn, h2]
      rw [f3 s ⟨e, h1⟩ h2.symm]
      have h6 := f2 (.inr ⟨e, h1⟩)
      have e5 : ctw G (.inr ⟨e, h1⟩ : Side H N) = H.tw ⟨e, h1⟩ := rfl
      rw [e5] at h6
      rw [e1] at h5
      unfold Up at h4
      unfold osg at h5
      rcases hg : H.hg ⟨e, h1⟩ with s' | j
      · rw [hg] at h4 h5
        simp only at h4 h5
        rw [cg_rr G h0 hg, ih _ (by rw [← h, ← h2]; exact h4) s' rfl, h5] at h6
        revert h6
        cases f (.inr ⟨e, h1⟩) <;> cases H.tw ⟨e, h1⟩ <;> cases v <;> cases sgn sg s <;> simp
      · rw [hg] at h5
        simp only at h5
        have e7 : cg G h0 (.inr ⟨e, h1⟩ : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
        rw [e7, k4] at h6
        revert h5 h6
        cases f (.inr ⟨e, h1⟩) <;> cases H.tw ⟨e, h1⟩ <;> cases v <;> cases sgn sg s <;> simp
  apply hbad
  have h6 := f2 (.inr ⟨bad, hb⟩)
  have e5 : ctw G (.inr ⟨bad, hb⟩ : Side H N) = H.tw ⟨bad, hb⟩ := rfl
  rw [e5, key _ _ rfl] at h6
  unfold osg
  rcases hg : H.hg ⟨bad, hb⟩ with s' | j
  · rw [cg_rr G h0 hg, key _ _ rfl] at h6
    simp only
    revert h6
    cases H.tw ⟨bad, hb⟩ <;> cases v <;> cases sgn sg s' <;> cases sgn sg (⟨bad, hb⟩ : HS H.k) <;> simp
  · have e7 : cg G h0 (.inr ⟨bad, hb⟩ : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
    rw [e7, k4] at h6
    simp only
    revert h6
    cases H.tw ⟨bad, hb⟩ <;> cases v <;> cases sgn sg (⟨bad, hb⟩ : HS H.k) <;> simp

end

/-- A head, the steps left out, the stars, the runs of stars, and signs when there are no stars. -/
structure Tab where
  H : Head
  D : List (ℤ × ℤ)
  fs : List (Fam H.k)
  bk : List ((ℤ × ℤ) × ℕ × List (Cls H.k))
  sg : List Bool
  bad : ℕ

def cnt2 {H : Head} (fs : List (Fam H.k)) : ℕ × ℕ := ((fs.map fun f => f.q.1).sum, (fs.map fun f => f.q.2).sum)

theorem cnt_eq {H : Head} (t : ℕ) : ∀ fs : List (Fam H.k), cnt t fs = (cnt2 fs).1 * t + (cnt2 fs).2
  | [] => by simp [cnt, cnt2]
  | f :: l => by
    have := cnt_eq t l
    simp only [cnt, cnt2, sz, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; ring

/-- Everything to be checked about a table. -/
def Tab.Ok (T : Tab) : Prop :=
  (∃ (r0 : 0 < T.H.r) (k0 : 0 < T.H.k),
    (∀ s, eqv T.H.r (T.H.cu s + T.H.cu (hnx s) + T.H.cu (hnx (hnx s))) 0) ∧ (∀ s, T.H.Fit k0 s) ∧
    ∀ j, T.H.hg (T.H.hl k0 j) = .inr j ∧
      eqv T.H.r (T.H.cu (T.H.hl k0 j)) (if T.H.tw (T.H.hl k0 j) then T.H.lcs j else -T.H.lcs j)) ∧
  ((∀ a, T.H.kapN a < T.H.hc) ∧ (∀ b c, T.H.kapN (T.H.link b c) = T.H.kapN (nd b)) ∧
    (∀ a, T.H.rkN a = 0 ∨ T.H.Down a) ∧ (∀ a, T.H.rkN a = 0 → T.H.roots.getD (T.H.kapN a) 0 = a.1) ∧
    ∀ c : Fin T.H.hc, ∃ h : T.H.roots.getD c 0 < 3 * T.H.k + 4, T.H.kapN ⟨_, h⟩ = c) ∧
  ((∀ c : Fin T.H.k, ∃ h : T.H.ent.getD c 0 < 3 * T.H.k, T.H.ent.getD c 0 / 3 = c ∧
    eqv T.H.r (T.H.hol ⟨_, h⟩) 0 ∧ T.H.Up ⟨_, h⟩) ∧
    comb T.H T.H.cmb + (12 * T.H.cmn.2, 12 * T.H.cmn.1 + T.H.r * T.H.cmn.2, T.H.r * T.H.cmn.1) =
      (0, 0, 1)) ∧
  (∀ f ∈ T.fs, f.Ok T.H) ∧
  (T.fs.Pairwise fun f f' => ∀ x ∈ T.H.cl f.s, ∀ y ∈ T.H.cl f'.s, x ≠ y) ∧
  T.H.Covered T.D ∧ (∀ δ ∈ T.D, ∃ b ∈ T.bk, b.1 = δ ∧ Back T.H T.fs δ b.2.1 b.2.2) ∧
  ((∃ f ∈ T.fs, 0 < f.q.2) ∨ T.H.Twisted T.sg T.bad) ∧
  6 * (cnt2 T.fs).1 ≤ 12 * (T.H.r - 1 - 6 * T.H.Na - 3 * T.H.k) ∧
  6 * (cnt2 T.fs).2 < T.H.r * (T.H.r - 1 - 6 * T.H.Na - 3 * T.H.k) + 6

instance (T : Tab) : Decidable T.Ok := by unfold Tab.Ok; infer_instance

/-- What a table gives: maps with `n = 12 t + r` countries of `m = hc + (N - 1 - 2 J)` pieces each. -/
theorem Tab.maps {T : Tab} (h : T.Ok) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + T.H.Na) (h0 : 0 < N)
    (hJ : 2 * J < N) {n m : ℕ} (hn : n = 12 * t + T.H.r) (hm : m = T.H.hc + (N - 1 - 2 * J)) :
    ∃ χ : ℤ, Possible false χ m n ∧ 6 * ((m * n : ℤ) - χ) < (n * (n - 1) : ℤ) + 6 := by
  subst hn hm
  obtain ⟨⟨r0, k0, a1, a2, a3⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d1, d2, e1, e2, f1, g1, g2⟩ := h
  have G : T.H.Good := ⟨r0, k0, a1, a2, a3⟩
  have W : T.H.Walked := ⟨c1, c2⟩
  obtain ⟨χ, h1, h2⟩ := possible G (J := J) hN h0 ⟨b1, b2, b3, b4, b5⟩ W d1 d2 e1
    (fun δ hδ => by obtain ⟨b, -, rfl, hb⟩ := e2 δ hδ; exact ⟨_, _, hb⟩) hJ
    (f1.imp (fun ⟨f, hf, h⟩ => ⟨f, hf, by unfold sz; omega⟩) fun h F => no_signs G hN h0 hJ W h F)
  refine ⟨χ, h2, ?_⟩
  have hc : (cnt t T.fs : ℤ) = (cnt2 T.fs).1 * t + (cnt2 T.fs).2 := by exact_mod_cast cnt_eq t T.fs
  push_cast at h1 ⊢
  rw [hc, hN] at h1
  have h3 := mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.2 g1)
  linarith

end Head
end HeawoodEmpire
