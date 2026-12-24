import Mathlib
import conjectures.berge_side_arcs.Statement
import conjectures.berge_side_arcs.Dual
import conjectures.berge_side_arcs.Chains

/-!
The labels of a `k`-optimal path partition, inside an acyclic digraph that contains its arcs.
-/

namespace BergeSideArcs

open Finset Classical Relation

variable {V : Type}

theorem tele_le (a b : V → ℤ) : ∀ (x : V) (t : List V),
    (x :: t).IsChain (fun u v => b v ≤ a u) →
      ((x :: t).map fun v => b v - a v).sum ≤ b x - a ((x :: t).getLast (by simp)) ∧
      (b x - a ((x :: t).getLast (by simp)) ≤ ((x :: t).map fun v => b v - a v).sum →
        (x :: t).IsChain (fun u v => a u = b v)) := by
  intro x t
  induction t generalizing x with
  | nil => intro _; simp
  | cons y t ih =>
    intro hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h1, h2⟩ := ih y hc.2
    have h3 := hc.1
    rw [List.map_cons, List.sum_cons, List.getLast_cons (by simp)]
    refine ⟨by linarith, fun h => ?_⟩
    rw [List.isChain_cons_cons]
    exact ⟨by linarith, h2 (by linarith)⟩

theorem tele_eq (a b : V → ℤ) (x : V) (t : List V)
    (h : (x :: t).IsChain (fun u v => a u = b v)) :
    ((x :: t).map fun v => b v - a v).sum = b x - a ((x :: t).getLast (by simp)) := by
  induction t generalizing x with
  | nil => simp
  | cons y t ih =>
    rw [List.isChain_cons_cons] at h
    have := ih y h.2
    have h1 := h.1
    rw [List.map_cons, List.sum_cons, List.getLast_cons (by simp), this]
    linarith

theorem sum_le_length (g : V → ℤ) (hg : ∀ v, g v ≤ 1) : ∀ l : List V,
    (l.map g).sum ≤ l.length ∧ ((l.length : ℤ) ≤ (l.map g).sum → ∀ v ∈ l, g v = 1) := by
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    have := hg x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.mem_cons, forall_eq_or_imp]
    exact ⟨by linarith [ih.1], fun h => ⟨by linarith [ih.1], ih.2 (by linarith)⟩⟩

variable [Fintype V]

/-- Labels along which everything is tight on the path partition `P`. -/
theorem exists_labels {adj H : V → V → Prop} {k : ℕ} {P : Finset (List V)}
    (hH : ∀ u v, H u v → adj u v) (hac : ∀ v, ¬ TransGen H v v) (hP : IsKOptimal adj k P)
    (hPH : ∀ p ∈ P, p.IsChain H) :
    ∃ a b : V → ℤ, Feas H k a b ∧ ∀ p ∈ P, ∀ hne : p ≠ [],
      (k ≤ p.length → b (p.head hne) = k ∧ p.IsChain (fun u v => a u = b v) ∧
        a (p.getLast hne) = 0) ∧
      (p.length < k → ∀ v ∈ p, b v = a v + 1) := by
  obtain ⟨a, b, hF, f, hf, hT⟩ := exists_match H k
  refine ⟨a, b, hF, ?_⟩
  -- the matching gives a path partition `Q` of norm at most `∑ (b - a)`
  let S : V → V → Prop := fun u w => f (Sum.inl u) = Sum.inl w ∧ u ≠ w
  have hSH : ∀ u w, S u w → H u w ∧ b w = a u := by
    rintro u w ⟨h1, h2⟩
    have := hT (Sum.inl u)
    rw [h1] at this
    exact this.resolve_right fun h => h2 h.1
  have hSac : ∀ v, ¬ TransGen S v v := fun v hv =>
    hac v (TransGen.mono (fun u w h => (hSH u w h).1) _ _ hv)
  obtain ⟨Q, hQ, hQe⟩ := exists_partition hSac
    (fun u v w h1 h2 => Sum.inl.inj (h1.1.symm.trans h2.1))
    (fun u v w h1 h2 => Sum.inl.inj (hf (h1.1.trans h2.1.symm)))
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hf
  have hQadj : IsPathPartition adj Q :=
    ⟨fun p hp => ⟨(hQ.1 p hp).1, (hQ.1 p hp).2.1,
      (hQ.1 p hp).2.2.imp fun u w h => hH u w (hSH u w h).1⟩, hQ.2⟩
  have hQle : (kNorm k Q : ℤ) ≤ ∑ v, (b v - a v) := by
    rw [← sum_partition hQ, kNorm, Nat.cast_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hc := (hQ.1 q hq).2.2
    have hne := (hQ.1 q hq).1
    obtain ⟨h1, h2⟩ := hQe q hq hne
    cases q with
    | nil => exact absurd rfl hne
    | cons x t =>
      simp only [List.head_cons] at h1
      obtain ⟨y, hy⟩ := hsurj (Sum.inl x)
      have hTy := hT y
      rw [hy] at hTy
      cases y with
      | inl u =>
        have hux : u = x := by
          by_contra hne
          exact h1 u ⟨hy, hne⟩
        subst hux
        have ht : t = [] := by
          cases t with
          | nil => rfl
          | cons w t =>
            have := (List.isChain_cons_cons.1 hc).1
            exact absurd (Sum.inl.inj (hy.symm.trans this.1)) this.2
        subst ht
        have : b u = a u + 1 := by
          rcases hTy with h | h
          · exact absurd (TransGen.single h.1) (hac u)
          · exact h.2
        simp [this]
      | inr s =>
        have hbx : b x = k := hTy
        have hc' : (x :: t).IsChain (fun u v => a u = b v) :=
          hc.imp fun u v h => (hSH u v h).2.symm
        rw [tele_eq a b x t hc', hbx]
        have hlast : a ((x :: t).getLast hne) = 0 := by
          have hTl := hT (Sum.inl ((x :: t).getLast hne))
          cases hfl : f (Sum.inl ((x :: t).getLast hne)) with
          | inr s => rw [hfl] at hTl; exact hTl
          | inl w =>
            exfalso
            have hw : (x :: t).getLast hne = w := by
              by_contra hn
              exact h2 w ⟨hfl, hn⟩
            rcases pred_mem x t hc _ (List.getLast_mem hne) with h | ⟨u, _, h⟩
            · rw [h] at hw hfl
              rw [← hw] at hfl
              exact absurd (hf (hy.trans hfl.symm)) (by simp)
            · have h3 := h.1
              rw [← hw] at hfl
              exact h.2 (Sum.inl.inj (hf (h3.trans hfl.symm)))
        rw [hlast]
        simp
  -- on every path of `P` the sum of `b - a` is at most the norm of the path
  have hterm : ∀ p ∈ P, (p.map fun v => b v - a v).sum ≤ ((min p.length k : ℕ) : ℤ) := by
    intro p hp
    have h1 := (sum_le_length (fun v => b v - a v) (fun v => by have := hF.one v; omega) p).1
    have h2 : (p.map fun v => b v - a v).sum ≤ k := by
      have hc := hPH p hp
      have hne := (hP.1.1 p hp).1
      cases p with
      | nil => exact absurd rfl hne
      | cons x t =>
        have h3 := (tele_le a b x t (hc.imp fun u w h => hF.arc u w h)).1
        have := hF.bk x
        have := hF.a0 ((x :: t).getLast hne)
        linarith
    rw [Nat.cast_min]
    exact le_min h1 h2
  have hsum : ∑ p ∈ P, (p.map fun v => b v - a v).sum = ∑ p ∈ P, ((min p.length k : ℕ) : ℤ) := by
    apply le_antisymm (Finset.sum_le_sum hterm)
    rw [sum_partition hP.1, ← Nat.cast_sum]
    have : (kNorm k P : ℤ) ≤ kNorm k Q := by exact_mod_cast hP.2 Q hQadj
    exact this.trans hQle
  have heq := (Finset.sum_eq_sum_iff_of_le hterm).1 hsum
  intro p hp hne
  have hpe := heq p hp
  constructor
  · intro hk
    rw [min_eq_right hk] at hpe
    have hc := hPH p hp
    cases p with
    | nil => exact absurd rfl hne
    | cons x t =>
      obtain ⟨h3, h4⟩ := tele_le a b x t (hc.imp fun u w h => hF.arc u w h)
      have h5 := hF.bk x
      have h6 := hF.a0 ((x :: t).getLast hne)
      refine ⟨?_, h4 (by linarith), by linarith⟩
      simp only [List.head_cons]
      linarith
  · intro hk v hv
    rw [min_eq_left hk.le] at hpe
    have := (sum_le_length (fun v => b v - a v) (fun v => by have := hF.one v; omega) p).2
      hpe.ge v hv
    linarith

end BergeSideArcs
