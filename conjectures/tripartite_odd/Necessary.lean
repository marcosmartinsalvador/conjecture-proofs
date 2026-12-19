import Mathlib
import conjectures.tripartite_odd.Statement

/-!
# Necessary conditions (PROOF.md, sections 1 and 9)

Even degrees give the parity. Counting sides gives the divisibility. Every cycle of odd
length has a side between the parts 0 and 1, so there are at most `r s` cycles. A vertex of
part 0 lies on `(s + t)/2` different cycles.
-/

namespace TripartiteOdd

variable {r s t n L : ℕ}

def nec_deg (x : V r s t) := ∑ y : V r s t, if part x ≠ part y then 1 else 0

def nec_hits (u v x y : V r s t) : ℕ := if s(u,v) = s(x,y) then 1 else 0

lemma nec_hits_sum (u v x : V r s t) (hne : u ≠ v) :
    (∑ y, nec_hits u v x y) = (if u=x then 1 else 0) + (if v=x then 1 else 0) := by
  by_cases hu : u=x
  · subst x
    simp [nec_hits, hne.symm]
  by_cases hv : v=x
  · subst x
    simp [nec_hits, hne]
  simp [nec_hits, hu, hv]

lemma nec_twice [NeZero L] (c : Fin n → Fin L → V r s t)
    (hp : ∀ k i, part (c k i) ≠ part (c k (i+1)))
    (he : ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin L, s(c p.1 p.2, c p.1 (p.2+1)) = s(u,v))
    (x : V r s t) :
    nec_deg x = 2 * ∑ p : Fin n × Fin L, if c p.1 p.2 = x then 1 else 0 := by
  have one (y : V r s t) : (if part x ≠ part y then 1 else 0) =
      ∑ p : Fin n × Fin L, nec_hits (c p.1 p.2) (c p.1 (p.2+1)) x y := by
    unfold nec_hits
    by_cases h : part x ≠ part y
    · obtain ⟨p,hp',hu⟩ := he x y h
      have hh (q : Fin n × Fin L) : s(c q.1 q.2, c q.1 (q.2+1)) = s(x,y) ↔ q=p :=
        ⟨hu q, fun heq => heq.symm ▸ hp'⟩
      simp only [hh, ite_eq_left h]
      simp
    · have hh (p : Fin n × Fin L) : s(c p.1 p.2, c p.1 (p.2+1)) ≠ s(x,y) := by
        intro e
        have hne := hp p.1 p.2
        rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h hne
        · exact h hne.symm
      simp [hh,h]
  unfold nec_deg
  simp_rw [one]
  rw [Finset.sum_comm]
  have hne (p : Fin n × Fin L) : c p.1 p.2 ≠ c p.1 (p.2+1) :=
    fun h => hp p.1 p.2 (congrArg part h)
  simp_rw [fun p => nec_hits_sum _ _ x (hne p)]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (1 : Fin L))).sum_comp
    (fun p => if c p.1 p.2 = x then 1 else 0)

open Fin.NatCast in
lemma nec_crosses (k : ℕ) (w : Fin (2*k+1) → V r s t) (h : ∀ i, part (w i) ≠ part (w (i+1))) :
    ∃ a : Fin r, ∃ b : Fin s, ∃ i : Fin (2*k+1),
      s(w i, w (i+1)) = s((Sum.inl a : V r s t), Sum.inr (Sum.inl b)) := by
  by_contra hn
  have alt (i : Fin (2*k+1)) : part (w (i+1)) = 2 ↔ part (w i) ≠ 2 := by
    have ne := h i
    have no (a : Fin r) (b : Fin s) : s(w i, w (i+1)) ≠
        s((Sum.inl a : V r s t), Sum.inr (Sum.inl b)) :=
      fun he => hn ⟨a,b,i,he⟩
    generalize w i = u, w (i+1) = v at ne no ⊢
    rcases u with a|b|d <;> rcases v with x|y|z <;> simp [part] at ne ⊢
    · exact (no a y rfl).elim
    · exact (no x b (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))).elim
  let g : ℕ → Prop := fun m => part (w (Nat.cast m : Fin (2*k+1))) = 2
  have step (m : ℕ) : g (m+1) ↔ ¬ g m := by
    simp only [g]; rw [Nat.cast_succ]; exact alt _
  have ev (m : ℕ) : g (2*m) ↔ g 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = (2*m+1)+1 by ring, step, step, not_not, ih]
  have hL : g (2*k+1) ↔ g 0 := by
    simp only [g]; rw [Fin.natCast_self]; simp
  have h2 : g (2*k+1) ↔ ¬ g 0 := (step (2*k)).trans (not_congr (ev k))
  exact (iff_not_self (hL.symm.trans h2)).elim

lemma nec_occ_le [NeZero L] (c : Fin n → Fin L → V r s t) (hi : ∀ k, Function.Injective (c k))
    (x : V r s t) : (∑ p : Fin n × Fin L, if c p.1 p.2 = x then 1 else 0) ≤ n := by
  rw [Fintype.sum_prod_type]
  calc (∑ j : Fin n, ∑ i : Fin L, if c j i = x then 1 else 0) ≤ ∑ _j : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact hi j (ha.2.trans hb.2.symm)
    _ = n := by simp

theorem necessary (k r s t : ℕ) (hk : 4 ≤ k) (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (h : HasCycleDecomposition (2 * k + 1) r s t) :
    r % 2 = s % 2 ∧ s % 2 = t % 2 ∧ (2 * k + 1) ∣ r * s + r * t + s * t ∧
      t * (r + s) ≤ 2 * k * r * s ∧ (2 * k + 1) * (s + t) ≤ 2 * (r * s + r * t + s * t) := by
  obtain ⟨n,c,hi,hp,he⟩ := h
  let a : V r s t := .inl ⟨0, hr⟩
  let b : V r s t := .inr (.inl ⟨0, by omega⟩)
  let d : V r s t := .inr (.inr ⟨0, by omega⟩)
  have ha := nec_twice c hp he a
  have hb := nec_twice c hp he b
  have hd := nec_twice c hp he d
  have hoa := nec_occ_le c hi a
  have da : nec_deg a = s+t := by simp [nec_deg,Fintype.sum_sum_type,part,a]
  have db : nec_deg b = r+t := by simp [nec_deg,Fintype.sum_sum_type,part,b]
  have dd : nec_deg d = r+s := by simp [nec_deg,Fintype.sum_sum_type,part,d]
  have tot : (∑ x : V r s t, nec_deg x) = 2*(n*(2*k+1)) := by
    simp_rw [nec_twice c hp he]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp
  have tot' : (∑ x : V r s t, nec_deg x) = 2*(r*s+r*t+s*t) := by
    simp [nec_deg,Fintype.sum_sum_type,part]
    ring
  have eq : r*s+r*t+s*t = n*(2*k+1) := by omega
  choose i j l hl using fun q => nec_crosses k (c q) (hp q)
  have inj : Function.Injective (fun q => (i q, j q)) := by
    intro q q' h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have h' := hl q
    rw [h1,h2] at h'
    have huniq := he (.inl (i q')) (.inr (.inl (j q'))) (by simp [part])
    have : (q,l q) = (q',l q') := huniq.unique h' (hl q')
    exact congrArg Prod.fst this
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,Fintype.card_fin] at le
  have h5 : s + t ≤ 2 * n := by omega
  refine ⟨by omega, by omega, ⟨n, by rw [eq]; ring⟩, ?_, ?_⟩
  · have e2 : n * (2*k+1) ≤ r * s * (2*k+1) := Nat.mul_le_mul_right _ le
    nlinarith
  · calc (2*k+1)*(s+t) ≤ (2*k+1)*(2*n) := Nat.mul_le_mul_left _ h5
      _ = 2*(r*s+r*t+s*t) := by rw [eq]; ring

end TripartiteOdd
