import Mathlib
import conjectures.berge_side_arcs.Statement
import conjectures.berge_side_arcs.Labels
import conjectures.berge_side_arcs.Acyclic

/-!
The `k` sets read off the labels, and the proof that no arc joins two vertices of one set.
-/

namespace BergeSideArcs

open Relation Classical

variable {V : Type}

/-- What the labels satisfy on the path partition `P`. -/
def Good (b a : V → ℤ) (k : ℕ) (P : Finset (List V)) : Prop :=
  ∀ p ∈ P, ∀ hne : p ≠ [],
    (k ≤ p.length → b (p.head hne) = k ∧ p.IsChain (fun u v => a u = b v) ∧
      a (p.getLast hne) = 0) ∧
    (p.length < k → ∀ v ∈ p, b v = a v + 1)

/-- After `v` on its path, if that path is long, all labels `b` are below `e`. -/
def Later (b : V → ℤ) (k : ℕ) (P : Finset (List V)) (e : ℤ) (v : V) : Prop :=
  ∀ p ∈ P, k ≤ p.length → ∀ l1 l2, p = l1 ++ v :: l2 → ∀ w ∈ l2, b w < e

/-- The set number `e`: label `b = e`, and on a long path the last vertex with `b ≥ e`. -/
def Cls (b a : V → ℤ) (k : ℕ) (P : Finset (List V)) (e : ℤ) (v : V) : Prop :=
  b v = e ∧ a v < e ∧ Later b k P e v

/-- On a path with at most `k + 1` vertices the labels `b` never go up. -/
theorem antitone_of_length_le {k : ℕ} {a b : V → ℤ} (hab : ∀ v, b v ≤ a v + 1) :
    ∀ (x : V) (t : List V), b x = k → (x :: t).IsChain (fun u v => a u = b v) →
      a ((x :: t).getLast (by simp)) = 0 → (x :: t).length ≤ k + 1 →
      (x :: t).Pairwise (fun u v => b v ≤ b u) := by
  intro x t hx hc hl hlen
  have h1 := tele_eq a b x t hc
  rw [hx, hl, sub_zero] at h1
  have h2 : ∀ v ∈ x :: t, a v ≤ b v := by
    intro v hv
    obtain ⟨l1, l2, hpe⟩ := List.append_of_mem hv
    have h3 := (sum_le_length (fun v => b v - a v) (fun v => by have := hab v; omega) l1).1
    have h4 := (sum_le_length (fun v => b v - a v) (fun v => by have := hab v; omega) l2).1
    rw [hpe] at h1 hlen
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      List.length_append, List.length_cons] at h1 hlen
    omega
  have h5 : (x :: t).IsChain (fun u v => b v ≤ b u) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    have h6 := List.isChain_iff_getElem.1 hc i hi
    have h7 := h2 _ (List.getElem_mem (show i < (x :: t).length by omega))
    omega
  have : IsTrans V (fun u v => b v ≤ b u) := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
  exact h5.pairwise

/-- Along the arcs of `A`, starting in set number `e`, all labels `b` stay below `e`. -/
theorem step {adj A : V → V → Prop} {k : ℕ} {P : Finset (List V)} {a b : V → ℤ}
    (hP : IsPathPartition adj P) (hG : Good b a k P) (hab : ∀ v, b v ≤ a v + 1)
    (hAb : ∀ u v, A u v → b v ≤ a u) (hAs : ∀ u v, A u v → ¬ Side k P u v)
    {e : ℤ} (hek : e ≤ k) (he : 1 ≤ e) {w v : V} (h : A w v)
    (haw : a w < e) (hLw : Later b k P e w) : b v < e ∧ a v < e ∧ Later b k P e v := by
  have hbv : b v < e := lt_of_le_of_lt (hAb w v h) haw
  have hL : Later b k P e v := by
    intro p hp hk l1 l2 hpe x hx
    have hne := (hP.1 p hp).1
    rcases List.eq_nil_or_concat l1 with rfl | ⟨l0, u, rfl⟩
    · have := ((hG p hp hne).1 hk).1
      simp only [hpe, List.nil_append, List.head_cons] at this
      omega
    · by_cases huw : u = w
      · subst huw
        exact hLw p hp hk l0 (v :: l2) (by simp [hpe]) x (List.mem_cons_of_mem _ hx)
      · -- a side arc of `A` enters a path with at most `k + 1` vertices
        have hlen : p.length ≤ k + 1 := by
          by_contra hn
          exact hAs w v h ⟨p, hp, by omega, u, ⟨l0, l2, by simp [hpe]⟩, huw⟩
        obtain ⟨h1, h2, h3⟩ := (hG p hp hne).1 hk
        have h4 : p.Pairwise (fun u v => b v ≤ b u) := by
          cases p with
          | nil => exact absurd rfl hne
          | cons y t => exact antitone_of_length_le hab y t h1 h2 h3 hlen
        rw [hpe, List.pairwise_append] at h4
        exact lt_of_le_of_lt (List.rel_of_pairwise_cons h4.2.1 hx) hbv
  refine ⟨hbv, ?_, hL⟩
  obtain ⟨p, ⟨hp, hvp⟩, _⟩ := hP.2 v
  have hne := (hP.1 p hp).1
  rcases Nat.lt_or_ge p.length k with hk | hk
  · have := (hG p hp hne).2 hk v hvp
    omega
  · obtain ⟨l1, l2, hpe⟩ := List.append_of_mem hvp
    obtain ⟨_, h2, h3⟩ := (hG p hp hne).1 hk
    cases l2 with
    | nil =>
      have : a v = 0 := by simpa [hpe] using h3
      omega
    | cons x l2 =>
      have h4 := hL p hp hk l1 (x :: l2) hpe x (by simp)
      rw [hpe, List.isChain_append] at h2
      have := (List.isChain_cons_cons.1 h2.2.1).1
      omega

/-- No arc joins two vertices of the same set. -/
theorem stable {adj A : V → V → Prop} {k : ℕ} {P : Finset (List V)} {a b : V → ℤ}
    (hirr : ∀ v, ¬ adj v v)
    (hP : IsPathPartition adj P) (hG : Good b a k P) (hab : ∀ v, b v ≤ a v + 1)
    (hHb : ∀ u v, Hrel adj A k P u v → b v ≤ a u) (hAs : ∀ u v, A u v → ¬ Side k P u v)
    (hmax : ∀ u v, adj u v → ¬ Side k P u v → ¬ A u v → ReflTransGen A v u)
    {e : ℤ} (hek : e ≤ k) (he : 1 ≤ e) {y z : V} (hy : Cls b a k P e y) (hz : Cls b a k P e z) :
    ¬ adj y z := by
  intro hyz
  have hreach : ReflTransGen A z y := by
    by_contra hn
    have hH : ¬ Hrel adj A k P y z := by
      intro h
      have := hHb y z h
      have := hy.2.1
      have := hz.1
      omega
    by_cases hA : A y z
    · exact hH (Or.inl hA)
    · by_cases hs : Side k P y z
      · exact hH (Or.inr ⟨hyz, hs, hn⟩)
      · exact hn (hmax y z hyz hs hA)
  have key : ∀ w, ReflTransGen A z w → (w = z ∨ b w < e) ∧ a w < e ∧ Later b k P e w := by
    intro w hw
    induction hw with
    | refl => exact ⟨Or.inl rfl, hz.2.1, hz.2.2⟩
    | tail _ h ih =>
      have := step hP hG hab (fun u v h => hHb u v (Or.inl h)) hAs hek he h ih.2.1 ih.2.2
      exact ⟨Or.inr this.1, this.2⟩
  rcases (key y hreach).1 with h | h
  · subst h; exact hirr _ hyz
  · have := hy.1; omega

/-- On a long path every number `1 ≤ e ≤ k` is taken, by the last vertex with `b ≥ e`. -/
theorem exists_last (a b : V → ℤ) (e : ℤ) (he : 1 ≤ e) (hab : ∀ v, b v ≤ a v + 1) :
    ∀ (x : V) (t : List V), (x :: t).IsChain (fun u v => a u = b v) → (∃ w ∈ x :: t, e ≤ b w) →
      a ((x :: t).getLast (by simp)) = 0 →
      ∃ l1 v l2, x :: t = l1 ++ v :: l2 ∧ b v = e ∧ a v < e ∧ ∀ w ∈ l2, b w < e := by
  intro x t
  induction t generalizing x with
  | nil =>
    rintro _ ⟨w, hw, h1⟩ h2
    obtain rfl : w = x := by simpa using hw
    have := hab w
    simp only [List.getLast_singleton] at h2
    exact ⟨[], w, [], rfl, by omega, by omega, by simp⟩
  | cons y t ih =>
    rintro hc ⟨w, hw, h1⟩ h2
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast_cons (by simp)] at h2
    by_cases hall : ∃ w ∈ y :: t, e ≤ b w
    · obtain ⟨l1, v, l2, h3, h4⟩ := ih y hc.2 hall h2
      exact ⟨x :: l1, v, l2, by rw [h3]; rfl, h4⟩
    · push Not at hall
      have h5 := hab x
      have h6 := hall y (by simp)
      have h7 := hc.1
      have h8 : e ≤ b x := by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h1
        · exact absurd h1 (not_le.2 (hall w hw))
      exact ⟨[], x, y :: t, rfl, by omega, by omega, hall⟩

end BergeSideArcs
