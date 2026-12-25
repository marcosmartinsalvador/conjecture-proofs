import conjectures.heawood_empire.Table
import conjectures.heawood_empire.TabStar

/-! # One-sidedness without stars, for every `n` -/

open Function

namespace HeawoodEmpire
namespace Head
namespace Sg
variable {H : Head}

section
variable (G : H.Good) {t N J : ℕ} (h0 : 0 < N) (hN : (N : ℤ) = 2 * t + H.Na) 
  {F : ZMod (12 * t + H.r) × Side H N → Bool} {w : HS H.k → Bool}
  (hn : ∀ x s, F (x + cc t s, cnx J s) = F (x, s))
  (hl : ∀ x {a b : LS N}, lg a = .inl b → F (x + ((H.lc t a : ℤ) : ZMod _), .inl b) = F (x, .inl a))
  (hh : ∀ x s, F (x + (if H.tw s then 0 else cc t (.inr s : Side H N)), cg G h0 (.inr s)) = xor (w s) (F (x, .inr s)))
  (hJ : 2 * J < N)

local notation "↑ᶻ" => fun (z : ℤ) => (z : ZMod (12 * t + H.r))

include hn hl hh in
theorem F_low (i : Fin N) (y : ZMod (12 * t + H.r)) :
    F (y - (H.u t i + H.d t : ℤ), .inl (i, false, 1)) = F (y, .inl (i, false, 0)) ∧
    F (y + (H.u t (i + 1) - H.u t i : ℤ), .inl (i, false, 2)) = F (y, .inl (i, false, 0)) ∧
    F (y, .inl (i, true, 1)) = F (y, .inl (i, false, 0)) := by
  have e1 := hn y (.inl (i, false, 0))
  have e2 := hn (y - (H.u t i + H.d t : ℤ)) (.inl (i, false, 1))
  have e3 := @hl (y + (H.u t (i + 1) - H.u t i : ℤ)) (i, false, 2) _ rfl
  simp only [cnx, cc, Sum.map_inl, Sum.elim_inl, lnx, lc] at e1 e2 e3
  have f1 : F (y - (H.u t i + H.d t : ℤ), .inl (i, false, 1)) = F (y, .inl (i, false, 0)) := by
    rw [← e1]; push_cast; rw [sub_eq_add_neg]
  have f2 : F (y + (H.u t (i + 1) - H.u t i : ℤ), .inl (i, false, 2)) = F (y, .inl (i, false, 0)) := by
    rw [← f1, ← e2]
    congr 2
    push_cast; ring
  refine ⟨f1, f2, ?_⟩
  rw [← f2, ← e3]
  congr 2
  push_cast; ring

include hn hl hh in
theorem F_rung : ∀ i (hi : i < N) (y : ZMod (12 * t + H.r)),
    F (y + (H.u t i - H.u t 0 : ℤ), .inl (⟨i, hi⟩, false, 0)) = F (y, .inl (⟨0, h0⟩, false, 0))
  | 0, _, y => by simp
  | i + 1, hi, y => by
    rw [← F_rung i (by omega) y, ← (F_low G h0 hn hl hh ⟨i, by omega⟩ _).1,
      ← @hl _ (⟨i, by omega⟩, false, 1) (⟨i + 1, hi⟩, false, 0)
        (by simp [lg, hi])]
    congr 2
    simp only [lc]; push_cast; ring

include hN hn hl hh hJ in
theorem F_loose (j : Fin 4) (y) :
    F (y + val _ t (H.lpl j), .inl (ll h0 j)) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  have e1 : N - 1 + 1 = N := by omega
  have e2 : turned J 0 = false := rfl
  have e3 : turned J (N - 1) = false := by simp [turned]; omega
  have u0 := H.u_zero t
  have uN := H.u_N t N hN
  have r1 := F_rung G h0 hn hl hh (N - 1) (by omega) y
  fin_cases j
  · have := hn (y - (H.u t 0 : ℤ)) (.inl (⟨0, h0⟩, true, 0))
    simp only [cnx, Sum.map_inl, lnx, e2, cc, Sum.elim_inl, lc, sub_add_cancel] at this
    rw [← (F_low G h0 hn hl hh ⟨0, h0⟩ y).2.2]
    refine Eq.trans ?_ this.symm
    simp only [ll, lpl, val, u0]
    congr 2
    simp; ring
  · have := hn (y + (H.u t (N - 1) - H.u t 0 : ℤ)) (.inl (⟨N - 1, by omega⟩, true, 1))
    simp only [cnx, Sum.map_inl, lnx, e3, cc, Sum.elim_inl, lc, e1] at this
    rw [← r1, ← (F_low G h0 hn hl hh ⟨N - 1, by omega⟩ _).2.2]
    refine Eq.trans ?_ this
    simp only [ll, lpl, val, u0, uN]
    congr 2
    simp; ring
  · simp [ll, lpl, val]
  · rw [← r1, ← (F_low G h0 hn hl hh ⟨N - 1, by omega⟩ _).1]
    simp only [ll, lpl, val, u0, d]
    congr 2
    simp; ring

include hn hl hh in
theorem F_tri (y) (s s' : HS H.k) (h : s.1 / 3 = s'.1 / 3) :
    F (y + val _ t (H.pl s), .inr s) = F (y + val _ t (H.pl s'), .inr s') := by
  have step : ∀ s : HS H.k, F (y + val _ t (H.pl (hnx s)), .inr (hnx s)) =
      F (y + val _ t (H.pl s), .inr s) := fun s => by
    have e : (hnx s).1 / 3 = s.1 / 3 := by simp only [hnx]; split_ifs <;> omega
    rw [← hn _ (.inr s)]
    simp only [pl, val_add, e, hpos_nx G, cc, Sum.elim_inr, cnx, Sum.map_inr, add_assoc]
  have : s' = s ∨ s' = hnx s ∨ s' = hnx (hnx s) := by
    have : (hnx s).1 = if s.1 % 3 = 2 then s.1 - 2 else s.1 + 1 := rfl
    have e2 : (hnx (hnx s)).1 = if (hnx s).1 % 3 = 2 then (hnx s).1 - 2 else (hnx s).1 + 1 := rfl
    simp only [Fin.ext_iff]
    split_ifs at this e2 <;> omega
  rcases this with rfl | rfl | rfl
  · rfl
  · exact (step _).symm
  · exact ((step _).trans (step _)).symm

variable (htree : ∀ c : Fin H.k, ∀ h : H.ent.getD c 0 < 3 * H.k, w ⟨_, h⟩ = false)

include hN hn hl hh hJ htree in
theorem F_head (K : H.Walked) (s : HS H.k) (y) :
    F (y + val _ t (H.pl s), .inr s) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  induction h : H.ht.getD (s.1 / 3) 0 using Nat.strong_induction_on generalizing s y with
  | _ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := K.tree ⟨s.1 / 3, by omega⟩
    have hw := htree ⟨s.1 / 3, by omega⟩ h1
    generalize H.ent.getD (⟨s.1 / 3, by omega⟩ : Fin H.k).1 0 = e at h1 h2 h3 h4 hw
    have e8 := hh (y + val _ t (H.pl ⟨e, h1⟩)) ⟨e, h1⟩
    rw [hw, Bool.false_xor] at e8
    rw [F_tri G h0 hn hl hh y s ⟨e, h1⟩ h2.symm, ← e8]
    have h5 := val_eqv (t := t) h3
    unfold Up at h4
    unfold hol at h5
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
      rw [← F_loose G h0 hN hn hl hh hJ j y]
      have e7 : cg G h0 (.inr ⟨e, h1⟩ : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
      rw [e7]
      congr 2
      split_ifs at h5 ⊢ <;> simp only [val_zero, cc, Sum.elim_inr] at h5 ⊢ <;> linear_combination h5

include hN hn hl hh hJ htree in
theorem F_hol (K : H.Walked) (s : HS H.k) (y) :
    F (y + val _ t (H.hol s), .inl (⟨0, h0⟩, false, 0)) = xor (w s) (F (y, .inl (⟨0, h0⟩, false, 0))) := by
  rw [← F_head G h0 hN hn hl hh hJ htree K s y, ← hh _ s]
  unfold hol
  rcases hg : H.hg s with s' | j
  · rw [cg_rr G h0 hg, ← F_head G h0 hN hn hl hh hJ htree K s']
    simp only [val_sub, val_add]
    congr 2
    split_ifs <;> simp [val_zero, cc] <;> ring
  · have e7 : cg G h0 (.inr s : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
    rw [e7, ← F_loose G h0 hN hn hl hh hJ j]
    simp only [val_sub, val_add]
    congr 2
    split_ifs <;> simp [val_zero, cc] <;> ring

end

variable (H) in
/-- A walk along sides, each forwards or backwards: how far it goes, and its sign. -/
def path (w : HS H.k → Bool) : List (ℕ × Bool) → (ℤ × ℤ) × Bool
  | [] => (0, false)
  | (s, b) :: l => if h : s < 3 * H.k then
      ((if b then -H.hol ⟨s, h⟩ else H.hol ⟨s, h⟩) + (path w l).1, xor (w ⟨s, h⟩) (path w l).2) else path w l

variable (H) in
/-- Where the signs `sg` do not fit. -/
def dfc (sg : List Bool) (s : HS H.k) : Bool := xor (H.tw s) (xor (sgn sg s) (osg sg s))

variable (H) in
/-- A closed walk that turns the sides over: the surface is one-sided. -/
def Flips (sg : List Bool) (l : List (ℕ × Bool)) : Prop :=
  (∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k, dfc H sg ⟨_, h⟩ = false) ∧
    eqv H.r (path H (dfc H sg) l).1 0 ∧ (path H (dfc H sg) l).2 = true
instance (sg l) : Decidable (Flips H sg l) := by unfold Flips; infer_instance

theorem no_signs (G : H.Good) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N) (hJ : 2 * J < N)
    (K : H.Walked) {sg l} (hT : Flips H sg l) (F : ZMod (12 * t + H.r) × Side H N → Bool) :
    ¬ (cyc G J hN h0).Joined (cyc G J hN h0).tw F := by
  intro hF
  obtain ⟨ht, hz, ho⟩ := hT
  let F' : ZMod (12 * t + H.r) × Side H N → Bool
    | (x, .inl a) => F (x, .inl a)
    | (x, .inr s) => xor (F (x, .inr s)) (sgn sg s)
  have g1 : ∀ x s, F (x + cc t s, cnx J s) = F (x, s) := hF.1
  have g2 : ∀ x s, F (x + (if ctw G s then 0 else cc t s), cg G h0 s) = xor (ctw G s) (F (x, s)) := hF.2
  have hn : ∀ x s, F' (x + cc t s, cnx J s) = F' (x, s) := by
    rintro x (a | s)
    · exact g1 x (.inl a)
    · have e : sgn sg (hnx s) = sgn sg s := by
        have : (hnx s).1 / 3 = s.1 / 3 := by simp only [hnx]; split_ifs <;> omega
        simp only [sgn, this]
      have := g1 x (.inr s)
      simp only [cnx, Sum.map_inr] at this
      simp only [F', cnx, Sum.map_inr, e, this]
  have hl : ∀ x {a b : LS N}, lg a = .inl b →
      F' (x + ((H.lc t a : ℤ) : ZMod _), .inl b) = F' (x, .inl a) := by
    intro x a b h
    have := g2 x (.inl a)
    rw [cg_ll G h0 h, ctw_ll G h] at this
    simpa [F', cc] using this
  have hh : ∀ x s, F' (x + (if H.tw s then 0 else cc t (.inr s : Side H N)), cg G h0 (.inr s)) =
      xor (dfc H sg s) (F' (x, .inr s)) := by
    intro x s
    have := g2 x (.inr s)
    have e5 : ctw G (.inr s : Side H N) = H.tw s := rfl
    rw [e5] at this
    unfold dfc osg
    rcases hg : H.hg s with s' | j
    · rw [cg_rr G h0 hg] at this ⊢
      simp only [F', this]
      cases H.tw s <;> cases sgn sg s <;> cases sgn sg s' <;> simp
    · have e7 : cg G h0 (.inr s : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
      rw [e7] at this ⊢
      simp only [F', this]
      cases H.tw s <;> cases sgn sg s <;> simp
  have hh' := F_hol G h0 hN hn hl hh hJ (fun c _ => (ht c).2) K
  have key : ∀ l, ∀ y, F' (y + val _ t (path H (dfc H sg) l).1, .inl (⟨0, h0⟩, false, 0)) =
      xor (path H (dfc H sg) l).2 (F' (y, .inl (⟨0, h0⟩, false, 0))) := by
    intro l
    induction l with
    | nil => intro y; simp [path, val_zero]
    | cons a l ih =>
      obtain ⟨s, b⟩ := a
      intro y
      by_cases h : s < 3 * H.k
      · simp only [path, h, dite_true, val_add]
        rw [← add_assoc, ih]
        cases b
        · simp only [Bool.false_eq_true, if_false]
          rw [hh']
          cases dfc H sg ⟨s, h⟩ <;> cases (path H (dfc H sg) l).2 <;> simp
        · have := hh' ⟨s, h⟩ (y + val _ t (-H.hol ⟨s, h⟩))
          rw [show y + val _ t (-H.hol ⟨s, h⟩) + val _ t (H.hol ⟨s, h⟩) = y by simp [val]; ring] at this
          simp only [if_true]
          rw [this]
          cases dfc H sg ⟨s, h⟩ <;> cases (path H (dfc H sg) l).2 <;> simp
      · simp only [path, h, dite_false]; exact ih y
  have := key l 0
  have e := val_eqv (t := t) hz
  rw [e, val_zero, ho, add_zero] at this
  simp at this

/-- A table without stars: maps with `n = 12 t + r` empires of `m = hc + (N - 1 - 2 J)` countries. -/
theorem maps {H : Head} {sg l} (h : BaseOk H []) (hT : Flips H sg l)
    (hb : 6 * H.Na + 3 * H.k ≤ (H.r : ℤ) - 1) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N)
    (hJ : 2 * J < N) {n m : ℕ} (hn : n = 12 * t + H.r) (hm : m = H.hc + (N - 1 - 2 * J)) :
    ∃ χ : ℤ, Possible false χ m n ∧ 6 * ((m * n : ℤ) - χ) < (n * (n - 1) : ℤ) + 6 := by
  subst hn hm
  obtain ⟨⟨r0, k0, a1, a2, a3⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2⟩, d⟩ := h
  have G : H.Good := ⟨r0, k0, a1, a2, a3⟩
  have W : H.Walked := ⟨c1, c2⟩
  obtain ⟨χ, h1, h2⟩ := possible G (J := J) hN h0 ⟨b1, b2, b3, b4, b5⟩ W (fs := []) (by simp) (by simp) d
    (by simp) hJ (.inr fun F => no_signs G hN h0 hJ W hT F)
  refine ⟨χ, h2, ?_⟩
  have hc : cnt t ([] : List (Fam H.k)) = 0 := rfl
  rw [hc] at h1
  push_cast at h1 ⊢
  rw [hN] at h1
  have h3 := mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ 12 * t + H.r by positivity)
  linarith

end Sg
end Head
end HeawoodEmpire
