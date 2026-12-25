import conjectures.heawood_empire.Count

/-! # The drawing is in one piece -/

open Function

namespace HeawoodEmpire
namespace Head
variable {H : Head}

variable (H) in
/-- Where the side `s` starts, seen from the first rung. -/
def pl (s : HS H.k) : ℤ × ℤ := H.pot.getD (s.1 / 3) 0 + H.hpos s
variable (H) in
def lpl : Fin 4 → ℤ × ℤ := ![-H.u0, H.uN - H.u0, 0, -H.u0 - (2, H.d0)]
variable (H) in
/-- The closed walk through side `s`. -/
def hol (s : HS H.k) : ℤ × ℤ :=
  H.pl s + (if H.tw s then 0 else H.cu s) - match H.hg s with | .inl s' => H.pl s' | .inr j => H.lpl j

def Up (H : Head) (e : HS H.k) : Prop :=
  match H.hg e with | .inl s' => H.ht.getD (s'.1 / 3) 0 < H.ht.getD (e.1 / 3) 0 | .inr _ => True

instance (H : Head) (e) : Decidable (H.Up e) := by unfold Up; split <;> infer_instance

/-- The walks `w` with weights `a + b t` add up to the coefficients of `t ^ 2`, `t` and `1`. -/
def comb (H : Head) : List (ℕ × ℤ × ℤ) → ℤ × ℤ × ℤ
  | [] => 0
  | (s, a, b) :: l => (if h : s < 3 * H.k then
      (b * (H.hol ⟨s, h⟩).1, a * (H.hol ⟨s, h⟩).1 + b * (H.hol ⟨s, h⟩).2, a * (H.hol ⟨s, h⟩).2) else 0) +
      comb H l

structure Walked (H : Head) : Prop where
  tree : ∀ c : Fin H.k, ∃ h : H.ent.getD c 0 < 3 * H.k, H.ent.getD c 0 / 3 = c ∧
    eqv H.r (H.hol ⟨_, h⟩) 0 ∧ H.Up ⟨_, h⟩
  one : comb H H.cmb + (12 * H.cmn.2, 12 * H.cmn.1 + H.r * H.cmn.2, H.r * H.cmn.1) = (0, 0, 1)

section
variable (G : H.Good) {t N J : ℕ} (hN : (N : ℤ) = 2 * t + H.Na) (h0 : 0 < N) (hJ : 2 * J < N)
  {F : ZMod (12 * t + H.r) × Side H N → Bool}
  (hF : (cyc G J hN h0).Joined (fun _ => false) F)

include hF in
theorem F_nx (x s) : F (x + cc t s, cnx J s) = F (x, s) := hF.1 x s
include hF in
theorem F_g (x s) : F (x + (if ctw G s then 0 else cc t s), cg G h0 s) = F (x, s) := by
  exact (hF.2 x s).trans (Bool.false_xor _)
include hF in
theorem F_ll (x) {a b : LS N} (h : lg a = .inl b) :
    F (x + ((H.lc t a : ℤ) : ZMod _), .inl b) = F (x, .inl a) := by
  have := F_g G hN h0 hF x (.inl a)
  rw [cg_ll G h0 h, ctw_ll G h] at this
  simpa [cc] using this

local notation "↑ᶻ" => fun (z : ℤ) => (z : ZMod (12 * t + H.r))

include hF in
theorem F_low (i : Fin N) (y : ZMod (12 * t + H.r)) :
    F (y - (H.u t i + H.d t : ℤ), .inl (i, false, 1)) = F (y, .inl (i, false, 0)) ∧
    F (y + (H.u t (i + 1) - H.u t i : ℤ), .inl (i, false, 2)) = F (y, .inl (i, false, 0)) ∧
    F (y, .inl (i, true, 1)) = F (y, .inl (i, false, 0)) := by
  have e1 := F_nx G hN h0 hF y (.inl (i, false, 0))
  have e2 := F_nx G hN h0 hF (y - (H.u t i + H.d t : ℤ)) (.inl (i, false, 1))
  have e3 := F_ll G hN h0 hF (y + (H.u t (i + 1) - H.u t i : ℤ)) (a := (i, false, 2)) rfl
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

include hF in
theorem F_rung : ∀ i (hi : i < N) (y : ZMod (12 * t + H.r)),
    F (y + (H.u t i - H.u t 0 : ℤ), .inl (⟨i, hi⟩, false, 0)) = F (y, .inl (⟨0, h0⟩, false, 0))
  | 0, _, y => by simp
  | i + 1, hi, y => by
    rw [← F_rung i (by omega) y, ← (F_low G hN h0 hF ⟨i, by omega⟩ _).1,
      ← F_ll G hN h0 hF _ (a := (⟨i, by omega⟩, false, 1)) (b := (⟨i + 1, hi⟩, false, 0))
        (by simp [lg, hi])]
    congr 2
    simp only [lc]; push_cast; ring

include hF in
theorem F_all (s : LS N) : ∃ p, ∀ y, F (y + p, .inl s) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  obtain ⟨i, b, j⟩ := s
  have a0 : ∃ p, ∀ y, F (y + p, .inl (i, false, 0)) = F (y, .inl (⟨0, h0⟩, false, 0)) :=
    ⟨_, fun y => F_rung G hN h0 hF i i.2 y⟩
  have step : ∀ s, (∃ p, ∀ y, F (y + p, .inl s) = F (y, .inl (⟨0, h0⟩, false, 0))) →
      ∃ p, ∀ y, F (y + p, .inl (lnx J s)) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
    rintro s ⟨p, hp⟩
    refine ⟨p + cc t (.inl s : Side H N), fun y => ?_⟩
    rw [← hp, ← F_nx G hN h0 hF _ (.inl s), add_assoc]; rfl
  have a1 := step _ a0
  have a2 := step _ a1
  have b1 : ∃ p, ∀ y, F (y + p, .inl (i, true, 1)) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
    obtain ⟨p, hp⟩ := a0
    exact ⟨p, fun y => by rw [(F_low G hN h0 hF i _).2.2, hp]⟩
  have b2 := step _ b1
  have b3 := step _ b2
  cases b
  · fin_cases j
    exacts [a0, a1, a2]
  · rcases h : turned J i with _ | _ <;> simp only [lnx, h] at b2 b3 <;> fin_cases j
    exacts [b3, b1, b2, b2, b1, b3]

include hF hJ in
theorem F_loose (j : Fin 4) (y) :
    F (y + val _ t (H.lpl j), .inl (ll h0 j)) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  have e1 : N - 1 + 1 = N := by omega
  have e2 : turned J 0 = false := rfl
  have e3 : turned J (N - 1) = false := by simp [turned]; omega
  have u0 := H.u_zero t
  have uN := H.u_N t N hN
  have r1 := F_rung G hN h0 hF (N - 1) (by omega) y
  fin_cases j
  · have := F_nx G hN h0 hF (y - (H.u t 0 : ℤ)) (.inl (⟨0, h0⟩, true, 0))
    simp only [cnx, Sum.map_inl, lnx, e2, cc, Sum.elim_inl, lc, sub_add_cancel] at this
    rw [← (F_low G hN h0 hF ⟨0, h0⟩ y).2.2]
    refine Eq.trans ?_ this.symm
    simp only [ll, lpl, val, u0]
    congr 2
    simp; ring
  · have := F_nx G hN h0 hF (y + (H.u t (N - 1) - H.u t 0 : ℤ)) (.inl (⟨N - 1, by omega⟩, true, 1))
    simp only [cnx, Sum.map_inl, lnx, e3, cc, Sum.elim_inl, lc, e1] at this
    rw [← r1, ← (F_low G hN h0 hF ⟨N - 1, by omega⟩ _).2.2]
    refine Eq.trans ?_ this
    simp only [ll, lpl, val, u0, uN]
    congr 2
    simp; ring
  · simp [ll, lpl, val]
  · rw [← r1, ← (F_low G hN h0 hF ⟨N - 1, by omega⟩ _).1]
    simp only [ll, lpl, val, u0, d]
    congr 2
    simp; ring

include hF in
theorem F_tri (y) (s s' : HS H.k) (h : s.1 / 3 = s'.1 / 3) :
    F (y + val _ t (H.pl s), .inr s) = F (y + val _ t (H.pl s'), .inr s') := by
  have step : ∀ s : HS H.k, F (y + val _ t (H.pl (hnx s)), .inr (hnx s)) =
      F (y + val _ t (H.pl s), .inr s) := fun s => by
    have e : (hnx s).1 / 3 = s.1 / 3 := by simp only [hnx]; split_ifs <;> omega
    rw [← F_nx G hN h0 hF _ (.inr s)]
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

include hF hJ in
theorem F_head (K : H.Walked) (s : HS H.k) (y) :
    F (y + val _ t (H.pl s), .inr s) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  induction h : H.ht.getD (s.1 / 3) 0 using Nat.strong_induction_on generalizing s y with
  | _ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := K.tree ⟨s.1 / 3, by omega⟩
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
theorem F_hol (K : H.Walked) (s : HS H.k) (y) :
    F (y + val _ t (H.hol s), .inl (⟨0, h0⟩, false, 0)) = F (y, .inl (⟨0, h0⟩, false, 0)) := by
  rw [← F_head G hN h0 hJ hF K s y, ← F_g G hN h0 hF _ (.inr s)]
  have e5 : ctw G (.inr s : Side H N) = H.tw s := rfl
  rw [e5]
  unfold hol
  rcases hg : H.hg s with s' | j
  · rw [cg_rr G h0 hg, ← F_head G hN h0 hJ hF K s']
    simp only [val_sub, val_add]
    congr 2
    split_ifs <;> simp [val_zero, cc] <;> ring
  · have e7 : cg G h0 (.inr s : Side H N) = .inl (ll h0 j) := by simp only [cg, hg]
    rw [e7, ← F_loose G hN h0 hJ hF j]
    simp only [val_sub, val_add]
    congr 2
    split_ifs <;> simp [val_zero, cc] <;> ring

/-- The shifts that leave a function unchanged. -/
def stab {n : ℕ} (h : ZMod n → Bool) : AddSubgroup (ZMod n) where
  carrier := {z | ∀ y, h (y + z) = h y}
  add_mem' := fun {a b} ha hb y => by rw [← add_assoc, hb, ha]
  zero_mem' := fun y => by rw [add_zero]
  neg_mem' := fun {a} ha y => by have := ha (y + -a); rwa [neg_add_cancel_right, eq_comm] at this

theorem comb_mem {n : ℕ} (A : AddSubgroup (ZMod n)) (hA : ∀ s, val n t (H.hol s) ∈ A) :
    ∀ l, (((H.comb l).1 * t ^ 2 + (H.comb l).2.1 * t + (H.comb l).2.2 : ℤ) : ZMod n) ∈ A
  | [] => by simp [comb]
  | (s, a, b) :: l => by
    have := comb_mem A hA l
    rw [comb]
    by_cases h : s < 3 * H.k
    · have h2 := A.add_mem (A.zsmul_mem (hA ⟨s, h⟩) (a + b * t)) this
      simp only [h, dite_true, Prod.fst_add, Prod.snd_add]
      convert h2 using 1
      simp only [val, zsmul_eq_mul]
      push_cast; ring
    · simpa [h] using this

include hF hJ in
theorem F_const (K : H.Walked) (d : ZMod (12 * t + H.r) × Side H N) :
    F d = F (0, (cyc G J hN h0).root) := by
  have key : ∀ y, F (y, .inl (⟨0, h0⟩, false, 0)) = F (0, .inl (⟨0, h0⟩, false, 0)) := by
    let A := stab fun y => F (y, .inl (⟨0, h0⟩, false, 0))
    have h1 := comb_mem A (fun s y => F_hol G hN h0 hJ hF K s y) H.cmb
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
      linear_combination (H.cmn.1 + H.cmn.2 * t) * hn - e1' * t ^ 2 - e2' * t - e3'
    intro y
    have h3 := A.zsmul_mem h2 (ZMod.cast y) 0
    simpa using h3
  have all : ∀ s, ∃ p, ∀ y, F (y + p, s) = F (y, .inl (⟨0, h0⟩, false, 0))
    | .inl s => F_all G hN h0 hF s
    | .inr s => ⟨_, F_head G hN h0 hJ hF K s⟩
  have fin : ∀ d, F d = F (0, .inl (⟨0, h0⟩, false, 0)) := by
    rintro ⟨x, s⟩
    obtain ⟨p, hp⟩ := all s
    rw [← key (x - p), ← hp, sub_add_cancel]
  exact (fin d).trans (fin _).symm

end
end Head
end HeawoodEmpire
