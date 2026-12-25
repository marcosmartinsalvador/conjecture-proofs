import conjectures.heawood_empire.Walk

/-! # The drawing is in one piece, for sizes in one class -/

open Function

namespace HeawoodEmpire
namespace Head
variable {H : Head}

/-- Every triangle is reached. -/
def Tree (H : Head) : Prop := ∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k, H.ent.getD c 0 / 3 = c ∧
    eqv H.r (H.hol ⟨_, h⟩) 0 ∧ H.Up ⟨_, h⟩
instance (H : Head) : Decidable H.Tree := by unfold Tree; infer_instance

/-- For `t = T u + τ`, the walks `w` with weights `a + b u` add up to the coefficients of `u ^ 2`, `u` and `1`. -/
def combT (H : Head) (T τ : ℕ) : List (ℕ × ℤ × ℤ) → ℤ × ℤ × ℤ
  | [] => 0
  | (s, a, b) :: l => (if h : s < 3 * H.k then
      (b * ((H.hol ⟨s, h⟩).1 * T), a * ((H.hol ⟨s, h⟩).1 * T) + b * ((H.hol ⟨s, h⟩).1 * τ + (H.hol ⟨s, h⟩).2),
        a * ((H.hol ⟨s, h⟩).1 * τ + (H.hol ⟨s, h⟩).2)) else 0) + combT H T τ l

structure WalkedT (H : Head) (T τ : ℕ) : Prop where
  tree : H.Tree
  one : combT H T τ H.cmb + (12 * T * H.cmn.2, 12 * T * H.cmn.1 + (12 * τ + H.r) * H.cmn.2,
    (12 * τ + H.r) * H.cmn.1) = (0, 0, 1)

section
variable (G : H.Good) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N) (hJ : 2 * J < N)
  {F : ZMod (12 * t + H.r) × Side H N → Bool}
  (hF : (cyc G J hN h0).Joined (fun _ => false) F)

include hF hJ in
theorem F_headT (K : H.Tree) (s : HS H.k) (y) :
    F (y + val _ t (H.pl s), .inr s) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  induction h : H.ht.getD (s.1 / 3) 0 using Nat.strong_induction_on generalizing s y with
  | _ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := K ⟨s.1 / 3, by omega⟩
    generalize H.ent.getD (⟨s.1 / 3, by omega⟩ : Fin H.k).1 0 = e at h1 h2 h3 h4
    rw [F_tri G hN h0 hF y s ⟨e, h1⟩ h2.symm, ← F_g G hN h0 hF _ (.inr ⟨e, h1⟩)]
    have h5 := val_eqv (t := t) h3
    unfold Up at h4
    unfold hol at h5
    have e5 : ctw G (.inr ⟨e, h1⟩ : Side H N) = H.tw ⟨e, h1⟩ := rfl
    rw [e5]
    rcases hg : H.hg ⟨e, h1⟩ with s' | j
    · rw [hg] at h4 h5
      simp only [val_sub, val_add, val_zero] at h4 h5
      rw [cg_rr G h0 hg, ← ih _ (by replace h2 : e / 3 = s.1 / 3 := h2; rw [← h, ← h2]; exact h4) s' y rfl]
      congr 2
      split_ifs at h5 ⊢ <;> simp only [val_zero, cc, Sum.elim_inr] at h5 ⊢ <;> linear_combination h5
    · have h6 := G.fit ⟨e, h1⟩
      rw [Fit, hg] at h6
      rw [hg] at h5
      simp only [val_sub, val_add, val_zero] at h5
      rw [← F_loose G hN h0 hJ hF j y]
      have e7 : cg G h0 (.inr ⟨e, h1⟩ : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
      rw [e7]
      congr 2
      split_ifs at h5 ⊢ <;> simp only [val_zero, cc, Sum.elim_inr] at h5 ⊢ <;> linear_combination h5

include hF hJ in
theorem F_holT (K : H.Tree) (s : HS H.k) (y) :
    F (y + val _ t (H.hol s), .inl (⟨0, h0⟩, false, 0)) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  rw [← F_headT G hN h0 hJ hF K s y, ← F_g G hN h0 hF _ (.inr s)]
  have e5 : ctw G (.inr s : Side H N) = H.tw s := rfl
  rw [e5]
  unfold hol
  rcases hg : H.hg s with s' | j
  · rw [cg_rr G h0 hg, ← F_headT G hN h0 hJ hF K s']
    simp only [val_sub, val_add]
    congr 2
    split_ifs <;> simp [val_zero, cc] <;> ring
  · have e7 : cg G h0 (.inr s : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
    rw [e7, ← F_loose G hN h0 hJ hF j]
    simp only [val_sub, val_add]
    congr 2
    split_ifs <;> simp [val_zero, cc] <;> ring

theorem combT_mem {T τ u : ℕ} (hu : t = T * u + τ) {n : ℕ} (A : AddSubgroup (ZMod n)) (hA : ∀ s, val n t (H.hol s) ∈ A) :
    ∀ l, (((H.combT T τ l).1 * u ^ 2 + (H.combT T τ l).2.1 * u + (H.combT T τ l).2.2 : ℤ) : ZMod n) ∈ A
  | [] => by simp [combT]
  | (s, a, b) :: l => by
    have := combT_mem hu A hA l
    rw [combT]
    by_cases h : s < 3 * H.k
    · have h2 := A.add_mem (A.zsmul_mem (hA ⟨s, h⟩) (a + b * u)) this
      simp only [h, dite_true, Prod.fst_add, Prod.snd_add]
      convert h2 using 1
      simp only [val, zsmul_eq_mul, hu]
      push_cast; ring
    · simpa [h] using this

include hF hJ in
theorem F_constT {T τ u : ℕ} (hu : t = T * u + τ) (K : H.WalkedT T τ) (d : ZMod (12 * t + H.r) × Side H N) :
    F d = F (0, (cyc G J hN h0).root) := by
  have key : ∀ y, F (y, .inl (⟨0, h0⟩, false, 0)) = F (0, .inl (⟨0, h0⟩, false, 0)) := by
    let A := stab fun y => F (y, .inl (⟨0, h0⟩, false, 0))
    have h1 := combT_mem hu A (fun s y => F_holT G hN h0 hJ hF K.tree s y) H.cmb
    have h2 : (1 : ZMod (12 * t + H.r)) ∈ A := by
      have e := K.one
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
      obtain ⟨e1, e2, e3⟩ := e
      convert h1 using 1
      have hn : ((12 * t + H.r : ℕ) : ZMod (12 * t + H.r)) = 0 := ZMod.natCast_self _
      push_cast at hn
      have e1' := congrArg (Int.cast : ℤ → ZMod (12 * t + H.r)) e1
      have e2' := congrArg (Int.cast : ℤ → ZMod (12 * t + H.r)) e2
      have e3' := congrArg (Int.cast : ℤ → ZMod (12 * t + H.r)) e3
      push_cast at e1' e2' e3' ⊢
      have ht' : (t : ZMod (12 * t + H.r)) = T * u + τ := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (12 * t + H.r)) hu
      linear_combination (H.cmn.1 + H.cmn.2 * u) * (hn - 12 * ht') - e1' * u ^ 2 - e2' * u - e3'
    intro y
    have h3 := A.zsmul_mem h2 (ZMod.cast y) 0
    simpa using h3
  have all : ∀ s, ∃ p, ∀ y, F (y + p, s) = F (y, .inl (⟨0, h0⟩, false, 0))
    | .inl s => F_all G hN h0 hF s
    | .inr s => ⟨_, F_headT G hN h0 hJ hF K.tree s⟩
  have fin : ∀ d, F d = F (0, .inl (⟨0, h0⟩, false, 0)) := by
    rintro ⟨x, s⟩
    obtain ⟨p, hp⟩ := all s
    rw [← key (x - p), ← hp, sub_add_cancel]
  exact (fin d).trans (fin _).symm

end
end Head
end HeawoodEmpire
