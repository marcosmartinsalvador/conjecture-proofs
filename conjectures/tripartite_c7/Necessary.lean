import Mathlib.Algebra.Group.Fin.Basic
import conjectures.tripartite_c7.Statement

/-! Necessity. Count ordered incidences at a vertex and choose an edge
between the first two parts on every odd cycle. -/

namespace TripartiteC7

variable {r s t n : ℕ}

def deg (x : V r s t) := ∑ y : V r s t, if part x ≠ part y then 1 else 0

def hits (u v x y : V r s t) : ℕ := if s(u,v) = s(x,y) then 1 else 0

lemma hits_sum (u v x : V r s t) (hne : u ≠ v) :
    (∑ y, hits u v x y) = (if u=x then 1 else 0) + (if v=x then 1 else 0) := by
  by_cases hu : u=x
  · subst x
    simp [hits, hne.symm]
  by_cases hv : v=x
  · subst x
    simp [hits, hne]
  simp [hits, hu, hv]

lemma twice (c : Fin n → Fin 7 → V r s t)
    (hp : ∀ k i, part (c k i) ≠ part (c k (i+1)))
    (he : ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin 7, s(c p.1 p.2, c p.1 (p.2+1)) = s(u,v))
    (x : V r s t) :
    deg x = 2 * ∑ p : Fin n × Fin 7, if c p.1 p.2 = x then 1 else 0 := by
  have one (y : V r s t) : (if part x ≠ part y then 1 else 0) =
      ∑ p : Fin n × Fin 7, hits (c p.1 p.2) (c p.1 (p.2+1)) x y := by
    unfold hits
    by_cases h : part x ≠ part y
    · obtain ⟨p,hp',hu⟩ := he x y h
      have hh (q : Fin n × Fin 7) : s(c q.1 q.2, c q.1 (q.2+1)) = s(x,y) ↔ q=p :=
        ⟨hu q, fun heq => heq.symm ▸ hp'⟩
      simp only [hh, ite_eq_left h]
      simp
    · have hh (p : Fin n × Fin 7) : s(c p.1 p.2, c p.1 (p.2+1)) ≠ s(x,y) := by
        intro e
        have hne := hp p.1 p.2
        rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h hne
        · exact h hne.symm
      simp [hh,h]
  unfold deg
  simp_rw [one]
  rw [Finset.sum_comm]
  have hne (p : Fin n × Fin 7) : c p.1 p.2 ≠ c p.1 (p.2+1) :=
    fun h => hp p.1 p.2 (congrArg part h)
  simp_rw [fun p => hits_sum _ _ x (hne p)]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (1 : Fin 7))).sum_comp
    (fun p => if c p.1 p.2 = x then 1 else 0)

lemma crosses (w : Fin 7 → V r s t) (h : ∀ i, part (w i) ≠ part (w (i+1))) :
    ∃ a : Fin r, ∃ b : Fin s, ∃ i : Fin 7,
      s(w i, w (i+1)) = s((Sum.inl a : V r s t), Sum.inr (Sum.inl b)) := by
  by_contra hn
  have alt (i : Fin 7) : part (w (i+1)) = 2 ↔ part (w i) ≠ 2 := by
    have ne := h i
    have no (a : Fin r) (b : Fin s) : s(w i, w (i+1)) ≠
        s((Sum.inl a : V r s t), Sum.inr (Sum.inl b)) :=
      fun he => hn ⟨a,b,i,he⟩
    generalize w i = u, w (i+1) = v at ne no ⊢
    rcases u with a|b|d <;> rcases v with x|y|z <;> simp [part] at ne ⊢
    · exact (no a y rfl).elim
    · exact (no x b (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))).elim
  have hh (i : Fin 7) : part (w (i+1+1)) = 2 ↔ part (w i) = 2 := by
    rw [alt, Ne, alt, not_not]
  have he : part (w 6) = 2 ↔ part (w 0) = 2 := (hh 4).trans ((hh 2).trans (hh 0))
  have hf : part (w 0) = 2 ↔ part (w 6) ≠ 2 := alt 6
  exact (iff_not_self (he.trans hf)).elim

theorem necessary (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t)
    (hc : HasC7Decomposition r s t) :
    7 ≤ r+s+t ∧ r%2 = s%2 ∧ s%2 = t%2 ∧
    7 ∣ r*s+r*t+s*t ∧ t*(r+s) ≤ 6*r*s := by
  obtain ⟨n,c,hi,hp,he⟩ := hc
  let a : V r s t := .inl ⟨0, hr⟩
  let b : V r s t := .inr (.inl ⟨0, by omega⟩)
  let d : V r s t := .inr (.inr ⟨0, by omega⟩)
  obtain ⟨p,_⟩ := he a b (by simp [a,b,part])
  have order := Fintype.card_le_of_injective (c p.1) (hi p.1)
  simp only [V,Fintype.card_sum,Fintype.card_fin] at order
  have ha := twice c hp he a
  have hb := twice c hp he b
  have hd := twice c hp he d
  have da : deg a = s+t := by simp [deg,Fintype.sum_sum_type,part,a]
  have db : deg b = r+t := by simp [deg,Fintype.sum_sum_type,part,b]
  have dd : deg d = r+s := by simp [deg,Fintype.sum_sum_type,part,d]
  have tot : (∑ x : V r s t, deg x) = 2*(n*7) := by
    simp_rw [twice c hp he]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp
  have tot' : (∑ x : V r s t, deg x) = 2*(r*s+r*t+s*t) := by
    simp [deg,Fintype.sum_sum_type,part]
    ring
  have eq : r*s+r*t+s*t = n*7 := by omega
  choose i j l hl using fun k => crosses (c k) (hp k)
  have inj : Function.Injective (fun k => (i k, j k)) := by
    intro k k' h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have h' := hl k
    rw [h1,h2] at h'
    have huniq := he (.inl (i k')) (.inr (.inl (j k'))) (by simp [part])
    have : (k,l k) = (k',l k') := huniq.unique h' (hl k')
    exact congrArg Prod.fst this
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,Fintype.card_fin] at le
  exact ⟨by omega,by omega,by omega,⟨n,by omega⟩,by nlinarith⟩

end TripartiteC7
