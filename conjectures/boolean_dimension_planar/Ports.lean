import Mathlib

/-!
PROOF.md, C1: families of sets of ports with the property (AX), their right parts and left
parts with gaps, and the rules (CR) and (AR).
-/

namespace BDP

variable {X U : Type*}

/-- **(AX)** -/
structure PF (S : X → U → Prop) (m : U → ℤ) (ρ : X → ℤ) : Prop where
  inj : ∀ u v, m u = m v → u = v
  ax : ∀ x n p e q z, S x p → S x q → S n e → ¬ S x e → S n z → m p < m e → m e < m q →
    (m z < m p ∨ m q < m z) → S x z ∧ ρ n < ρ x

/-- `x` gives `n` the constraint `(p, e, q)` -/
def Kon (S : X → U → Prop) (m : U → ℤ) (x n : X) (p e q : U) : Prop :=
  S x p ∧ S x q ∧ S n e ∧ m p < m e ∧ m e < m q ∧ ∀ r, S x r → m r ≤ m p ∨ m q ≤ m r

/-- the right part of a set -/
def Rt (S : X → U → Prop) (m : U → ℤ) (n : X) (u : U) : Prop :=
  S n u ∧ ∀ x p e q, Kon S m x n p e q → m p < m u

/-- the left part -/
def Lt (S : X → U → Prop) (m : U → ℤ) (n : X) (u : U) : Prop :=
  S n u ∧ ∀ x p e q, Kon S m x n p e q → m u < m q

theorem exMax [Finite U] (m : U → ℤ) (C : U → Prop) (Lo : ℤ) :
    ∃ M, (∀ u, C u → m u ≤ M) ∧ ((∃ u, C u ∧ m u = M) ∨ ((∀ u, ¬ C u) ∧ M = Lo)) := by
  by_cases h : ∃ u, C u
  · obtain ⟨u, h1, h2⟩ := Set.exists_max_image {u | C u} m (Set.toFinite _) h
    exact ⟨m u, h2, Or.inl ⟨u, h1, rfl⟩⟩
  · push Not at h
    exact ⟨Lo, fun u hu => absurd hu (h u), Or.inr ⟨h, rfl⟩⟩

theorem exMin [Finite U] (m : U → ℤ) (C : U → Prop) (Hi : ℤ) :
    ∃ M, (∀ u, C u → M ≤ m u) ∧ ((∃ u, C u ∧ m u = M) ∨ ((∀ u, ¬ C u) ∧ M = Hi)) := by
  obtain ⟨M, h1, h2⟩ := exMax (fun u => - m u) C (-Hi)
  refine ⟨-M, fun u hu => by have := h1 u hu; omega, ?_⟩
  rcases h2 with ⟨u, h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨u, h3, by omega⟩
  · exact Or.inr ⟨h3, by omega⟩

variable {S : X → U → Prop} {m : U → ℤ} {ρ : X → ℤ}

/-- a port of `n` between two ports of `x`, not in `x`: there is a constraint -/
theorem kon_of [Finite U] {x n : X} {p e q : U} (hp : S x p) (hq : S x q) (he : S n e) (ne : ¬ S x e)
    (h1 : m p < m e) (h2 : m e < m q) (inj : ∀ u v, m u = m v → u = v) :
    ∃ p' q', Kon S m x n p' e q' ∧ m p ≤ m p' ∧ m q' ≤ m q := by
  obtain ⟨p', ⟨a1, a2⟩, a3⟩ := Set.exists_max_image {u | S x u ∧ m u < m e} m (Set.toFinite _) ⟨p, hp, h1⟩
  obtain ⟨q', ⟨b1, b2⟩, b3⟩ := Set.exists_min_image {u | S x u ∧ m e < m u} m (Set.toFinite _) ⟨q, hq, h2⟩
  refine ⟨p', q', ⟨a1, b1, he, a2, b2, fun r hr => ?_⟩, a3 p ⟨hp, h1⟩, b3 q ⟨hq, h2⟩⟩
  rcases lt_trichotomy (m r) (m e) with h | h | h
  · exact Or.inl (a3 r ⟨hr, h⟩)
  · rw [inj _ _ h] at hr; exact absurd hr ne
  · exact Or.inr (b3 r ⟨hr, h⟩)

/-- **Windows** -/
theorem PF.window (F : PF S m ρ) {x x' n : X} {p e q p' e' q' : U} (h : Kon S m x n p e q)
    (h' : Kon S m x' n p' e' q') : m p < m q' := by
  by_contra c
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  have n1 : ¬ S x e := fun k => by have := a6 e k; omega
  have n2 : ¬ S x' e' := fun k => by have := b6 e' k; omega
  have c1 := (F.ax x' n p' e' q' e b1 b2 b3 n2 a3 b4 b5 (Or.inr (by omega))).1
  have c2 := (F.ax x n p e q e' a1 a2 a3 n1 b3 a4 a5 (Or.inl (by omega))).1
  have d1 := (F.ax x x' p e q p' a1 a2 c1 n1 b1 a4 a5 (Or.inl (by omega))).2
  have d2 := (F.ax x' x p' e' q' q b1 b2 c2 n2 a2 b4 b5 (Or.inr (by omega))).2
  omega

theorem PF.split (F : PF S m ρ) (n : X) (u : U) : S n u ↔ Rt S m n u ∨ Lt S m n u := by
  constructor
  · intro h
    by_contra c
    push Not at c
    obtain ⟨c1, c2⟩ := c
    unfold Rt at c1
    unfold Lt at c2
    push Not at c1 c2
    obtain ⟨x, p, e, q, h1, h2⟩ := c1 h
    obtain ⟨x', p', e', q', h1', h2'⟩ := c2 h
    have := F.window h1 h1'
    omega
  · rintro (h | h) <;> exact h.1

/-- **(CR)** and **(AR)** -/
theorem PF.right [Finite U] [Finite X] (F : PF S m ρ) (Lo : ℤ) (hLo : ∀ u, Lo < m u) :
    ∃ γ : X → ℤ, (∀ n, γ n = Lo ∨ ∃ u, γ n = m u) ∧ (∀ n u, Rt S m n u → γ n < m u) ∧
      (∀ x y e q r, Rt S m y q → Rt S m x e → Rt S m x r → γ y < m e → m e < m q → m q < m r →
        Rt S m x q) ∧
      (∀ x y e q, Rt S m y q → Rt S m x e → γ x < γ y → γ y < m e → m e < m q → Rt S m x q) := by
  have h := fun n : X => exMax m
    (fun p => ∃ y, (∀ u, Rt S m n u → Rt S m y u) ∧ ∃ x e q, Kon S m x y p e q) Lo
  choose γ g1 g2 using h
  have self : ∀ {n x p e q}, Kon S m x n p e q → m p ≤ γ n := fun {n x p e q} h =>
    g1 n p ⟨n, fun _ => id, x, e, q, h⟩
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases g2 n with ⟨u, -, h⟩ | ⟨-, h⟩
    · exact Or.inr ⟨u, h.symm⟩
    · exact Or.inl h
  · intro n u hu
    rcases g2 n with ⟨p, ⟨y, h1, x, e, q, h2⟩, h3⟩ | ⟨-, h⟩
    · rw [← h3]; exact (h1 u hu).2 _ _ _ _ h2
    · rw [h]; exact hLo u
  · intro x y e q r hq he hr h1 h2 h3
    refine ⟨?_, fun w p e' q' h => by have := he.2 _ _ _ _ h; omega⟩
    by_contra c
    obtain ⟨p', q', h4, h5, -⟩ := kon_of he.1 hr.1 hq.1 c h2 h3 F.inj
    have := self h4; omega
  · intro x y e q hq he h1 h2 h3
    refine ⟨?_, fun w p e' q' h => by have := he.2 _ _ _ _ h; omega⟩
    by_contra c
    have lo : Lo ≤ γ x := by
      rcases g2 x with ⟨p, -, h⟩ | ⟨-, h⟩
      · have := hLo p; omega
      · omega
    rcases g2 y with ⟨p0, ⟨y', k1, w, e0, q0, k2⟩, k3⟩ | ⟨-, h⟩
    swap
    · omega
    have k2' := k2
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := k2
    have hq' := k1 q hq
    -- nothing at or above `p0` constrains `x`
    have sx : ∀ {v p e1 q1}, S v p → S v q1 → S x e1 → ¬ S v e1 → m p < m e1 → m e1 < m q1 → m p0 ≤ m p →
        False := by
      intro v p e1 q1 a1 a2 a3 a4 a5 a6 a7
      obtain ⟨p', q', b1, b2, -⟩ := kon_of a1 a2 a3 a4 a5 a6 F.inj
      have := self b1; omega
    have nw : ∀ u, m p0 < m u → m u < m q0 → ¬ S w u := fun u a1 a2 a3 => by have := w6 u a3; omega
    have s1 : m q0 ≤ m e := by
      by_contra k
      exact sx w1 w2 he.1 (nw e (by omega) (by omega)) (by omega) (by omega) le_rfl
    have s2 : S y' e := by
      by_contra k
      exact sx w3 hq'.1 he.1 k (by omega) h3 (by omega)
    obtain ⟨u, u1, u2⟩ : ∃ u, Rt S m x u ∧ ¬ Rt S m y' u := by
      by_contra k
      push Not at k
      have := g1 x p0 ⟨y', k, w, e0, q0, k2'⟩
      omega
    have u3 : S y' u → m u ≤ m p0 := by
      intro k
      unfold Rt at u2
      push Not at u2
      obtain ⟨v, p1, e1, q1, a1, a2⟩ := u2 k
      have := g1 y p1 ⟨y', k1, v, e1, q1, a1⟩
      omega
    have nuq : m u ≠ m q := fun k => by rw [F.inj _ _ k] at u1; exact c u1.1
    have nue : m u ≠ m e0 := fun k => by
      rw [F.inj _ _ k] at u3; have := u3 w3; omega
    have s3 : m u ≤ m p0 := by
      by_contra k
      have nu : ¬ S y' u := fun k' => k (u3 k')
      rcases lt_or_gt_of_ne nue with a | a
      · exact sx w1 w2 u1.1 (nw u (by omega) (by omega)) (by omega) (by omega) le_rfl
      · rcases lt_or_gt_of_ne nuq with b | b
        · exact sx w3 hq'.1 u1.1 nu a b (by omega)
        · obtain ⟨p', q', b1, b2, -⟩ := kon_of he.1 u1.1 hq'.1 c h3 b F.inj
          have := g1 y p' ⟨y', k1, _, _, _, b1⟩
          omega
    by_cases s4 : S x e0
    · exact sx w1 w2 s4 (nw e0 w4 w5) w4 w5 le_rfl
    · exact c (F.ax x y' u e0 e q u1.1 he.1 w3 s4 hq'.1 (by omega) (by omega) (Or.inr h3)).1

/-- the mirror image -/
theorem PF.neg (F : PF S m ρ) : PF S (fun u => - m u) ρ where
  inj u v h := F.inj u v (by beta_reduce at *; omega)
  ax x n p e q z h1 h2 h3 h4 h5 h6 h7 h8 :=
    F.ax x n q e p z h2 h1 h3 h4 h5 (by beta_reduce at *; omega) (by beta_reduce at *; omega) (by beta_reduce at *; omega)

theorem Kon_neg {x n : X} {p e q : U} : Kon S (fun u => - m u) x n p e q ↔ Kon S m x n q e p := by
  unfold Kon
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    exact ⟨a2, a1, a3, by beta_reduce at *; omega, by beta_reduce at *; omega, fun r hr => by have := a6 r hr; beta_reduce at *; omega⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    exact ⟨a2, a1, a3, by beta_reduce at *; omega, by beta_reduce at *; omega, fun r hr => by have := a6 r hr; beta_reduce at *; omega⟩

theorem Rt_neg {n : X} {u : U} : Rt S (fun u => - m u) n u ↔ Lt S m n u := by
  unfold Rt Lt
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x p e q h => by have := h2 x q e p (Kon_neg.2 h); beta_reduce at *; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x p e q h => by have := h2 x q e p (Kon_neg.1 h); beta_reduce at *; omega⟩

theorem PF.left [Finite U] [Finite X] (F : PF S m ρ) (Hi : ℤ) (hHi : ∀ u, m u < Hi) :
    ∃ g : X → ℤ, (∀ n, g n = Hi ∨ ∃ u, g n = m u) ∧ (∀ n u, Lt S m n u → m u < g n) ∧
      (∀ x y e q r, Lt S m y q → Lt S m x e → Lt S m x r → m e < g y → m q < m e → m r < m q →
        Lt S m x q) ∧
      (∀ x y e q, Lt S m y q → Lt S m x e → g y < g x → m e < g y → m q < m e → Lt S m x q) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := F.neg.right (-Hi) (fun u => by have := hHi u; omega)
  refine ⟨fun n => - γ n, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases h1 n with h | ⟨u, h⟩
    · exact Or.inl (by beta_reduce at *; omega)
    · exact Or.inr ⟨u, by beta_reduce at *; omega⟩
  · intro n u hu
    have := h2 n u (Rt_neg.2 hu); beta_reduce at *; omega
  · intro x y e q r a1 a2 a3 a4 a5 a6
    exact Rt_neg.1 (h3 x y e q r (Rt_neg.2 a1) (Rt_neg.2 a2) (Rt_neg.2 a3) (by beta_reduce at *; omega) (by beta_reduce at *; omega) (by beta_reduce at *; omega))
  · intro x y e q a1 a2 a3 a4 a5
    exact Rt_neg.1 (h4 x y e q (Rt_neg.2 a1) (Rt_neg.2 a2) (by beta_reduce at *; omega) (by beta_reduce at *; omega) (by beta_reduce at *; omega))

end BDP
