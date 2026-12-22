import conjectures.steinitz_polynomial_grid.Tutte

/-! (8.1) of `PROOF.md`: jumps across the edges that balance at the inner corners come from a function on the
inner triangles. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V}

/-- zero sum on every triangle: a gradient -/
theorem exact (hT : S.T (a 0) (a 1) (a 2)) {y : V → V → ℝ} (anti : ∀ u v, y v u = -y u v)
    (cl : ∀ u v w, S.T u v w → y u v + y v w + y w u = 0) : ∃ φ : V → ℝ, ∀ u v, S.Adj u v → y u v = φ v - φ u := by
  obtain ⟨r, hr, ha, hb, hc, hlow, hhigh⟩ := exists_order hT
  have hs := s_eq_one_of_inner hr hT (fun v h0 h1 h2 => by
    obtain ⟨y, -, -, hy, -, hy', -⟩ := hlow v h0 h1
    obtain ⟨z, hz, hz'⟩ := hhigh v h2
    obtain ⟨p, q, h1, h2, h3⟩ := s_pos hr hy hy' hz hz'
    exact one_le_s h1 h2 h3)
  -- the place where the lower neighbours end is unique
  have huniq : ∀ v u u' t t', S.T v u u' → r u < r v → r v < r u' → S.T v t t' → r t < r v → r v < r t' → u = t := by
    intro v u u' t t' h1 h2 h3 h4 h5 h6
    by_cases h0 : v = a 0
    · subst h0
      by_cases hu : u = a 0
      · rw [hu] at h2; exact absurd h2 (lt_irrefl _)
      · exact absurd (ha u hu) (not_lt.2 h2.le)
    by_cases h1' : v = a 1
    · subst h1'
      have : ∀ u, r u < r (a 1) → u = a 0 := fun u hu => by
        by_contra h
        by_cases h7 : u = a 1
        · rw [h7] at hu; exact lt_irrefl _ hu
        · exact lt_asymm hu (hb u h h7)
      rw [this u h2, this t h5]
    by_cases h2' : v = a 2
    · subst h2'
      by_cases hu : u' = a 2
      · rw [hu] at h3; exact absurd h3 (lt_irrefl _)
      · exact absurd (hc u' hu) (not_lt.2 h3.le)
    exact (s_eq_one_uniq (hs v h0 h1' h2') ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩).1
  have key : ∀ k : ℕ, ∃ φ : V → ℝ, ∀ u v, S.Adj u v → r u < k → r v < k → y u v = φ v - φ u := by
    intro k
    induction k with
    | zero => exact ⟨0, fun u v _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨φ, hφ⟩ := ih
      by_cases hex : ∃ v, r v = k
      · obtain ⟨v, hv⟩ := hex
        have hne : ∀ u, r u < k + 1 → u ≠ v → r u < k := fun u h1 h2 => by
          have := hr.ne h2; omega
        have hstep : ∀ u u', S.T v u u' → r u < k → r u' < k → φ u + y u v = φ u' + y u' v := by
          intro u u' h h1 h2
          have e1 := cl v u u' h
          have e2 := hφ u u' h.adj₂ h1 h2
          have e3 := anti u v
          linarith
        obtain ⟨K, hK⟩ : ∃ K, ∀ u, S.Adj v u → r u < k → φ u + y u v = K := by
          by_cases hl : ∃ u, S.Adj v u ∧ r u < k
          · obtain ⟨u0, hu0, hk0⟩ := hl
            obtain ⟨t, ht, htk, htu⟩ : ∃ t, S.Adj v t ∧ r t < k ∧ ∀ u u', S.T v u u' → r u < k → k ≤ r u' → u = t := by
              by_cases hp : ∃ t t', S.T v t t' ∧ r t < k ∧ k ≤ r t'
              · obtain ⟨t, t', h1, h2, h3⟩ := hp
                have hlt : ∀ t t', S.T v t t' → k ≤ r t' → r v < r t' := fun t t' h h' => by
                  have := hr.ne (irr₃ h); omega
                exact ⟨t, h1.adj, h2, fun u u' h4 h5 h6 =>
                  huniq v u u' t t' h4 (by omega) (hlt u u' h4 h6) h1 (by omega) (hlt t t' h1 h3)⟩
              · push Not at hp
                exact ⟨u0, hu0, hk0, fun u u' h1 h2 h3 => absurd (hp u u' h1 h2) (not_lt.2 h3)⟩
            refine ⟨φ t + y t v, fun u hu huk => ?_⟩
            by_contra hcon
            obtain ⟨w, hw⟩ := hu; obtain ⟨w', hw'⟩ := ht
            have := S.link v {u | r u < k ∧ φ u + y u v ≠ φ t + y t v} ⟨u, w, ⟨huk, hcon⟩, hw⟩ (fun p q hpq hp => by
              have hq : r q < k := by
                by_contra h
                have := htu p q hpq hp.1 (not_lt.1 h); subst this; exact hp.2 rfl
              exact ⟨hq, by rw [← hstep p q hpq hp.1 hq]; exact hp.2⟩) t w' hw'
            exact this.2 rfl
          · push Not at hl
            exact ⟨0, fun u h1 h2 => absurd h2 (not_lt.2 (hl u h1))⟩
        refine ⟨Function.update φ v K, fun u w huw hu hw => ?_⟩
        by_cases h1 : u = v
        · subst h1
          have hwu := huw.ne.symm
          rw [Function.update_self, Function.update_of_ne hwu]
          have := hK w huw (hne w hw hwu); have := anti u w; linarith
        · by_cases h2 : w = v
          · subst h2
            rw [Function.update_self, Function.update_of_ne h1]
            have := hK u huw.symm (hne u hu h1); linarith
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hφ u w huw (hne u hu h1) (hne w hw h2)
      · refine ⟨φ, fun u v huv hu hv => hφ u v huv ?_ ?_⟩
        · have : r u ≠ k := fun h => hex ⟨u, h⟩
          omega
        · have : r v ≠ k := fun h => hex ⟨v, h⟩
          omega
  obtain ⟨φ, hφ⟩ := key (r (a 2) + 1)
  have hle : ∀ x, r x < r (a 2) + 1 := fun x => by
    by_cases hx : x = a 2
    · rw [hx]; omega
    · have := hc x hx; omega
  exact ⟨φ, fun u v h => hφ u v h (hle u) (hle v)⟩

/-- the third corner -/
noncomputable def nx (S : Sphere V) (u v : V) : V := if h : ∃ w, S.T u v w then h.choose else u

theorem nx_eq {u v w : V} (h : S.T u v w) : nx S u v = w := by
  unfold nx; rw [dif_pos ⟨w, h⟩]; exact S.uniq (Exists.choose_spec (⟨w, h⟩ : ∃ w, S.T u v w)) h

/-- an edge between two inner triangles -/
def Ie (S : Sphere V) (a : Fin 3 → V) (u v : V) : Prop := (∃ w, InF S a u v w) ∧ ∃ w, InF S a v u w

theorem Ie.symm {u v : V} (h : Ie S a u v) : Ie S a v u := ⟨h.2, h.1⟩

def cy (A : V × V × V → ℝ) (x y z : V) : ℝ := A (x, y, z) + A (y, z, x) + A (z, x, y)

noncomputable def chi (p q r u v : V) : ℝ := (if u = p then if v = q then 1 else 0 else 0) +
  (if u = r then if v = p then 1 else 0 else 0) + (if u = q then if v = r then 1 else 0 else 0)

theorem cy_chi {p q r u v w : V} (h : S.T p q r) (huv : S.T u v w) :
    cy (fun t => if t = (p, q, r) then 1 else 0) u v w = chi p q r u v := by
  have k1 : (u = p ∧ v = q ∧ w = r) ↔ (u = p ∧ v = q) :=
    ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, by subst h1; subst h2; exact S.uniq huv h⟩⟩
  have k2 : (v = p ∧ w = q ∧ u = r) ↔ (u = r ∧ v = p) :=
    ⟨fun h => ⟨h.2.2, h.1⟩, fun ⟨h1, h2⟩ => ⟨h2, by subst h1; subst h2; exact S.uniq huv (cyc' h), h1⟩⟩
  have k3 : (w = p ∧ u = q ∧ v = r) ↔ (u = q ∧ v = r) :=
    ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ => ⟨by subst h1; subst h2; exact S.uniq huv (S.cyc h), h1, h2⟩⟩
  simp only [cy, chi, Prod.mk.injEq, k1, k2, k3, ite_and]

theorem sum_chi (p q r : V) (g : V → V → ℝ) : ∑ u, ∑ v, chi p q r u v * g u v = g p q + g r p + g q r := by
  simp only [chi, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, if_true]

/-- the map of (8.1) that takes values on triangles to jumps -/
noncomputable def jump (S : Sphere V) (a : Fin 3 → V) : (V × V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) where
  toFun := fun A p => if Ie S a p.1 p.2 then cy A p.2 p.1 (nx S p.2 p.1) - cy A p.1 p.2 (nx S p.1 p.2) else 0
  map_add' := fun A A' => by funext p; simp only [cy, Pi.add_apply]; split_ifs <;> ring
  map_smul' := fun k A => by funext p; simp only [cy, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem jump_apply (A : V × V × V → ℝ) (u v : V) : jump S a A (u, v) =
    if Ie S a u v then cy A v u (nx S v u) - cy A u v (nx S u v) else 0 := rfl

theorem jump_ind {p q r : V} (h : S.T p q r) (z : V → V → ℝ)
    (h1 : ∑ u, ∑ v, jump S a (fun t => if t = (p, q, r) then 1 else 0) (u, v) * z u v = 0) :
    ∑ u, ∑ v, chi p q r u v * (if Ie S a u v then z u v - z v u else 0) = 0 := by
  have h3 : ∀ u v, jump S a (fun t => if t = (p, q, r) then 1 else 0) (u, v) * z u v =
      (if Ie S a u v then chi p q r v u * z u v else 0) - (if Ie S a u v then chi p q r u v * z u v else 0) := by
    intro u v
    rw [jump_apply]
    split_ifs with hI
    · obtain ⟨⟨w, hw⟩, w', hw'⟩ := hI
      rw [nx_eq hw.1, nx_eq hw'.1, cy_chi h hw.1, cy_chi h hw'.1]; ring
    · ring
  have h4 : ∑ u, ∑ v, (if Ie S a u v then chi p q r v u * z u v else 0) =
      ∑ u, ∑ v, (if Ie S a u v then chi p q r u v * z v u else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : Ie S a u v
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  simp only [h3, sum_sub_distrib] at h1
  rw [h4, ← sum_sub_distrib] at h1
  refine neg_eq_zero.1 (Eq.trans ?_ h1)
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- (8.1) -/
theorem exists_pot (hT : S.T (a 0) (a 1) (a 2)) {J : V → V → ℝ} (anti : ∀ u v, J v u = -J u v)
    (hz : ∀ u v, ¬S.Adj u v → J u v = 0) (bal : ∀ x, Inn a x → ∑ v, J x v = 0) :
    ∃ A : V → V → V → ℝ, (∀ x y z, A y z x = A x y z) ∧
      ∀ u v w w', InF S a u v w → InF S a v u w' → A v u w' - A u v w = J u v := by
  let J' : V × V → ℝ := fun p => if Ie S a p.1 p.2 then J p.1 p.2 else 0
  by_cases hJ : J' ∈ LinearMap.range (jump S a)
  · obtain ⟨A, hA⟩ := hJ
    refine ⟨cy A, fun x y z => by simp only [cy]; ring, fun u v w w' h h' => ?_⟩
    have h1 := congrFun hA (u, v)
    have hI : Ie S a u v := ⟨⟨w, h⟩, w', h'⟩
    have h2 : (if Ie S a u v then cy A v u (nx S v u) - cy A u v (nx S u v) else 0) = if Ie S a u v then J u v else 0 := h1
    rwa [if_pos hI, if_pos hI, nx_eq h.1, nx_eq h'.1] at h2
  · exfalso
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hJ inferInstance
    have hfd : ∀ A, f (jump S a A) = 0 := fun A => by
      have : f (jump S a A) ∈ (LinearMap.range (jump S a)).map f := ⟨jump S a A, ⟨A, rfl⟩, rfl⟩
      rw [hf0] at this; exact this
    let z : V → V → ℝ := fun u v => f (fun j => if (u, v) = j then 1 else 0)
    have hfz : ∀ g : V × V → ℝ, f g = ∑ u, ∑ v, g (u, v) * z u v := fun g => by
      rw [LinearMap.pi_apply_eq_sum_univ f g, Fintype.sum_prod_type]; rfl
    let y : V → V → ℝ := fun u v => if Ie S a u v then z u v - z v u else 0
    have hya : ∀ u v, y v u = -y u v := fun u v => by
      simp only [y]
      by_cases h : Ie S a u v
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg fun h' => h h'.symm]; ring
    have hout : ∀ i, ¬Ie S a (a i) (a (i + 1)) := fun i ⟨⟨w, hw⟩, _⟩ =>
      hw.2 ⟨i, rfl, rfl, S.uniq hw.1 (outT hT i)⟩
    have hyc : ∀ p q r, S.T p q r → y p q + y q r + y r p = 0 := by
      intro p q r h
      by_cases hin : InF S a p q r
      · have h1 := hfd (fun t => if t = (p, q, r) then 1 else 0)
        rw [hfz] at h1
        have h6 := jump_ind h z h1
        rw [sum_chi] at h6
        change y p q + y r p + y q r = 0 at h6
        linarith
      · obtain ⟨i, rfl, rfl, rfl⟩ : ∃ i, p = a i ∧ q = a (i + 1) ∧ r = a (i + 2) := by
          by_contra h'; exact hin ⟨h, h'⟩
        have e1 : y (a i) (a (i + 1)) = 0 := if_neg (hout i)
        have e2 : y (a (i + 1)) (a (i + 2)) = 0 := by
          have := hout (i + 1); rw [(by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) i] at this; exact if_neg this
        have e3 : y (a (i + 2)) (a i) = 0 := by
          have := hout (i + 2)
          rw [(by decide : ∀ i : Fin 3, i + 2 + 1 = i) i] at this; exact if_neg this
        rw [e1, e2, e3]; ring
    obtain ⟨φ, hφ⟩ := exact hT hya hyc
    have hφa : ∀ i, φ (a i) = φ (a 0) := by
      have h1 : ∀ i, φ (a (i + 1)) = φ (a i) := fun i => by
        have h2 := hφ _ _ (outT hT i).adj
        have h3 : y (a i) (a (i + 1)) = 0 := if_neg (hout i)
        linarith
      have h01 := h1 0; have h12 := h1 1
      intro i
      fin_cases i
      · rfl
      · exact h01
      · exact h12.trans h01
    apply hf
    rw [hfz]
    have h1 : ∑ u, ∑ v, J' (u, v) * z u v = (∑ u, ∑ v, J u v * ((φ v - φ (a 0)) - (φ u - φ (a 0)))) / 2 := by
      have h2 : ∑ u, ∑ v, J' (u, v) * z u v = ∑ u, ∑ v, -(J' (u, v) * z v u) := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        simp only [J']
        by_cases h : Ie S a u v
        · rw [if_pos h, if_pos h.symm, anti]; ring
        · rw [if_neg h, if_neg fun h' => h h'.symm]; ring
      have h3 : ∑ u, ∑ v, J u v * ((φ v - φ (a 0)) - (φ u - φ (a 0))) =
          ∑ u, ∑ v, J' (u, v) * z u v + ∑ u, ∑ v, -(J' (u, v) * z v u) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases hA : S.Adj u v
        · have h4 := hφ u v hA
          simp only [y, J'] at h4 ⊢
          split_ifs at h4 ⊢ with hI
          · rw [show (φ v - φ (a 0)) - (φ u - φ (a 0)) = φ v - φ u by ring, ← h4]; ring
          · rw [show (φ v - φ (a 0)) - (φ u - φ (a 0)) = φ v - φ u by ring, ← h4]; ring
        · have : ¬Ie S a u v := fun ⟨⟨w, hw⟩, _⟩ => hA hw.1.adj
          simp only [J', if_neg this, hz u v hA]; ring
      rw [h3, ← h2]; ring
    have h2 : ∑ u, ∑ v, J u v * (φ v - φ (a 0)) = -∑ u, ∑ v, J u v * (φ u - φ (a 0)) := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun v _ => by rw [anti]; ring
    have h3 : ∑ u, ∑ v, J u v * (φ u - φ (a 0)) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      rw [← sum_mul]
      by_cases hu : Inn a u
      · rw [bal u hu, zero_mul]
      · obtain ⟨i, rfl⟩ := not_inn hu; rw [hφa i, sub_self, mul_zero]
    rw [h1]
    simp only [mul_sub (J _ _) (φ _ - φ (a 0)), sum_sub_distrib]
    rw [h2, h3]; norm_num

end Sphere

end PolyhedraGrid
