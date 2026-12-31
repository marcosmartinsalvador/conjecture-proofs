import conjectures.shuffle_sorting.LowPass

/-! The lower bound of Plaxton and Suel, part 3: after a few passes there are still items that never met. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- Labels: the old pattern, then a number, then `0` for the items that are still in use. -/
def lb {P : Type} (a : P) (i r : ℕ) : P ×ₗ (ℕ ×ₗ ℕ) := toLex (a, toLex (i, r))

lemma lb_lt {P : Type} [LinearOrder P] {a a' : P} {i r i' r' : ℕ} :
    lb a i r < lb a' i' r' ↔ a < a' ∨ a = a' ∧ (i < i' ∨ i = i' ∧ r < r') := by
  simp only [lb, Prod.Lex.toLex_lt_toLex]

lemma lb_inj {P : Type} {a a' : P} {i r i' r' : ℕ} : lb a i r = lb a' i' r' ↔ a = a' ∧ i = i' ∧ r = r' := by
  simp [lb]

lemma lb_surj {P : Type} (z : P ×ₗ (ℕ ×ₗ ℕ)) : ∃ a i r, z = lb a i r := ⟨(ofLex z).1, (ofLex (ofLex z).2).1, (ofLex (ofLex z).2).2, rfl⟩

def consE (k : ℕ) : Bool × V k ≃ V (k + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by simp
  right_inv v := by simp

lemma card_cons {k : ℕ} (P : V (k + 1) → Prop) [DecidablePred P] :
    #{w | P w} = #{u : V k | P (Fin.cons false u)} + #{u : V k | P (Fin.cons true u)} := by
  rw [card_filter, card_filter, card_filter, ← (consE k).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl

/-- **One pass** (Plaxton and Suel): nearly all items stay in use, in few classes, and no two of one class ever meet. -/
theorem one_pass (s : ℕ) (hs : 0 < s) : ∀ (k : ℕ) (o : OpsL k) {P : Type} [LinearOrder P] (p : V k → P) (μ : P), ∃ idx r : V k → ℕ,
    (∀ i, ∃ π, Route (gbL k o) (fun w => lb (p w) (idx w) (r w)) (lb μ i 0) π) ∧ (∀ w, r w = 0 → idx w < k * s + 1) ∧
      #{w | p w = μ} * s ≤ #{w | p w = μ ∧ r w = 0} * s + k * #{w | p w = μ}
  | 0, o, P, _, p, μ => by
    refine ⟨fun _ => 0, fun _ => 0, fun i => ⟨id, fun β _ x _ w _ => rfl⟩, fun w _ => by simp, by simp⟩
  | k + 1, o, P, _, p, μ => by
    classical
    obtain ⟨idx0, r0, hR0, hb0, hc0⟩ := one_pass s hs k (o.1 false) (fun u => p (Fin.cons false u)) μ
    obtain ⟨idx1, r1, hR1, hb1, hc1⟩ := one_pass s hs k (o.1 true) (fun u => p (Fin.cons true u)) μ
    choose π0 hπ0 using hR0
    choose π1 hπ1 using hR1
    let y1 : V k → P ×ₗ (ℕ ×ₗ ℕ) := gbL k (o.1 true) _ (fun u => lb (p (Fin.cons true u)) (idx1 u) (r1 u))
    let coll : ℕ → V k → Prop := fun σ w => p (Fin.cons false w) = μ ∧ r0 w = 0 ∧ ∃ j, y1 (π0 (idx0 w) w) = lb μ j 0 ∧ j + σ = idx0 w
    -- a good shift
    obtain ⟨σ, hσ, hcoll⟩ : ∃ σ ∈ range s, s * #{w | coll σ w} ≤ #{w | p (Fin.cons false w) = μ ∧ r0 w = 0} := by
      refine exists_le_of_sum_le ⟨0, by simpa using hs⟩ ?_
      rw [← mul_sum, sum_const, card_range, smul_eq_mul]
      refine Nat.mul_le_mul_left _ ?_
      rw [← card_biUnion]
      · refine card_le_card fun w hw => ?_
        simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hw ⊢
        obtain ⟨σ, _, h⟩ := hw
        exact ⟨h.1, h.2.1⟩
      · intro σ _ σ' _ hne
        rw [Function.onFun, disjoint_filter]
        rintro w _ ⟨_, _, j, h1, h2⟩ ⟨_, _, j', h1', h2'⟩
        rw [h1, lb_inj] at h1'
        omega
    let r0' : V k → ℕ := fun u => if coll σ u then 1 else if r0 u = 0 then 0 else r0 u + 1
    have hr0' : ∀ u, r0' u = 0 ↔ r0 u = 0 ∧ ¬ coll σ u := by
      intro u
      simp only [r0']
      by_cases h1 : coll σ u
      · simp [h1]
      · by_cases h2 : r0 u = 0 <;> simp [h1, h2]
    let idx : V (k + 1) → ℕ := fun w => if w 0 then idx1 (Fin.tail w) + σ else idx0 (Fin.tail w)
    let r : V (k + 1) → ℕ := fun w => if w 0 then r1 (Fin.tail w) else r0' (Fin.tail w)
    have i0 : ∀ u, idx (Fin.cons false u) = idx0 u := fun u => by simp [idx]
    have i1 : ∀ u, idx (Fin.cons true u) = idx1 u + σ := fun u => by simp [idx]
    have j0 : ∀ u, r (Fin.cons false u) = r0' u := fun u => by simp [r]
    have j1 : ∀ u, r (Fin.cons true u) = r1 u := fun u => by simp [r]
    refine ⟨idx, r, fun i => ?_, fun w hw => ?_, ?_⟩
    · -- the items of class `i`
      have R0 : Route (gbL k (o.1 false)) (fun u => lb (p (Fin.cons false u)) (idx (Fin.cons false u)) (r (Fin.cons false u))) (lb μ i 0) (π0 i) := by
        refine (hπ0 i).refine (fun u v huv => ?_) (fun w hw => ?_)
        · simp only [i0, j0]
          rw [lb_lt] at huv ⊢
          rcases huv with h | ⟨h, h' | ⟨h', h''⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inl h'⟩
          · refine Or.inr ⟨h, Or.inr ⟨h', ?_⟩⟩
            have h2 : ¬ coll σ v := fun hc => by have := hc.2.1; omega
            have h3 : r0 v ≠ 0 := by omega
            have h4 : r0' v = r0 v + 1 := by simp [r0', h2, h3]
            rw [h4]
            simp only [r0']
            split_ifs <;> omega
        · simp only [i0, j0] at hw
          rw [lb_inj, hr0'] at hw
          rw [lb_inj]
          exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
      obtain ⟨π1', R1⟩ : ∃ π, Route (gbL k (o.1 true)) (fun u => lb (p (Fin.cons true u)) (idx (Fin.cons true u)) (r (Fin.cons true u))) (lb μ i 0) π := by
        by_cases hi : σ ≤ i
        · refine ⟨π1 (i - σ), (hπ1 (i - σ)).refine (fun u v huv => ?_) (fun w hw => ?_)⟩
          · simp only [i1, j1]
            rw [lb_lt] at huv ⊢
            exact huv.imp_right (And.imp_right (by omega))
          · simp only [i1, j1] at hw
            rw [lb_inj] at hw ⊢
            exact ⟨hw.1, by omega, hw.2.2⟩
        · refine ⟨id, fun β _ x _ w hw => ?_⟩
          simp only [i1, j1] at hw
          rw [lb_inj] at hw
          omega
      refine Route.join o _ (lb μ i 0) (π0 i) π1' R0 R1 ?_
      rintro v ⟨h1, h2⟩
      obtain ⟨t, ht⟩ := Countable.exists_injective_nat (V k)
      obtain ⟨w, hw, hwv⟩ := R0.onto (gbL_good k (o.1 false)) t ht v h1
      simp only [i0, j0] at hw
      rw [lb_inj, hr0'] at hw
      refine hw.2.2.2 ⟨hw.1, hw.2.2.1, ?_⟩
      rw [hw.2.1, hwv]
      let e : P ×ₗ (ℕ ×ₗ ℕ) → P ×ₗ (ℕ ×ₗ ℕ) := fun z => lb (ofLex z).1 ((ofLex (ofLex z).2).1 + σ) (ofLex (ofLex z).2).2
      have he : ∀ a i r, e (lb a i r) = lb a (i + σ) r := fun a i r => rfl
      have hm : Monotone e := by
        refine StrictMono.monotone fun z z' hz => ?_
        obtain ⟨a, i, r, rfl⟩ := lb_surj z
        obtain ⟨a', i', r', rfl⟩ := lb_surj z'
        rw [he, he, lb_lt]
        rw [lb_lt] at hz
        exact hz.imp_right (And.imp_right (by omega))
      have h3 := congrFun ((gbL_good k (o.1 true)).nat _ _ e hm (fun u => lb (p (Fin.cons true u)) (idx1 u) (r1 u))) v
      have h4 : (e ∘ fun u => lb (p (Fin.cons true u)) (idx1 u) (r1 u)) = fun u => lb (p (Fin.cons true u)) (idx (Fin.cons true u)) (r (Fin.cons true u)) := by
        funext u; simp only [Function.comp, he, i1, j1]
      rw [h4, h2] at h3
      obtain ⟨a, j, r', hy⟩ := lb_surj (y1 v)
      have h5 : lb μ i 0 = e (y1 v) := h3
      rw [hy, he, lb_inj] at h5
      exact ⟨j, by rw [hy, lb_inj]; exact ⟨h5.1.symm, rfl, h5.2.2.symm⟩, h5.2.1.symm⟩
    · -- the number of classes
      have hσ' : σ < s := by simpa using hσ
      have h1 : (k + 1) * s = k * s + s := by ring
      obtain ⟨b, u, rfl⟩ : ∃ (b : Bool) (u : V k), w = Fin.cons b u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
      cases b
      · rw [j0, hr0'] at hw
        have := hb0 u hw.1
        rw [i0]; omega
      · rw [j1] at hw
        have := hb1 u hw
        rw [i1]; omega
    · -- the number of items
      rw [card_cons, card_cons (fun w => p w = μ ∧ r w = 0)]
      simp only [j0, j1, hr0']
      have h1 : #{u : V k | p (Fin.cons false u) = μ ∧ r0 u = 0} ≤ #{u : V k | p (Fin.cons false u) = μ ∧ r0 u = 0 ∧ ¬ coll σ u} + #{w | coll σ w} := by
        refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
        simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
        by_cases h : coll σ w
        · exact Or.inr h
        · exact Or.inl ⟨hw.1, hw.2, h⟩
      have h2 : #{u : V k | p (Fin.cons false u) = μ ∧ r0 u = 0} ≤ #{u : V k | p (Fin.cons false u) = μ} := by
        refine card_le_card fun w hw => ?_
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact hw.1
      have h3 := Nat.mul_le_mul_right s h1
      have key : ∀ A0 A1 g0 g0' g1 c : ℕ, A0 * s ≤ g0 * s + k * A0 → A1 * s ≤ g1 * s + k * A1 → g0 * s ≤ (g0' + c) * s → s * c ≤ g0 → g0 ≤ A0 →
          (A0 + A1) * s ≤ (g0' + g1) * s + (k + 1) * (A0 + A1) := by
        intro A0 A1 g0 g0' g1 c h1 h2 h3 h4 h5; nlinarith
      exact key _ _ _ _ _ _ hc0 hc1 h3 hcoll h2

/-- One large class. -/
lemma one_class {k : ℕ} (hk : 1 ≤ k) (o : OpsL k) {P : Type} [LinearOrder P] (p : V k → P) (μ : P) : ∃ (idx r : V k → ℕ) (i : ℕ) (π : V k → V k),
    Route (gbL k o) (fun w => lb (p w) (idx w) (r w)) (lb μ i 0) π ∧ #{w | p w = μ} ≤ (4 * k ^ 2 + 2) * #{w | p w = μ ∧ idx w = i ∧ r w = 0} := by
  classical
  obtain ⟨idx, r, h1, h2, h3⟩ := one_pass (2 * k) (by omega) k o p μ
  have h4 : #{w | p w = μ} ≤ 2 * #{w | p w = μ ∧ r w = 0} := by
    have : k * #{w | p w = μ} ≤ k * (2 * #{w | p w = μ ∧ r w = 0}) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  obtain ⟨i, _, hi⟩ : ∃ i ∈ range (2 * k ^ 2 + 1), #{w | p w = μ ∧ r w = 0} ≤ (2 * k ^ 2 + 1) * #{w | p w = μ ∧ idx w = i ∧ r w = 0} := by
    refine exists_le_of_sum_le ⟨0, by simp⟩ ?_
    rw [← mul_sum, sum_const, card_range, smul_eq_mul]
    refine Nat.mul_le_mul_left _ ?_
    rw [card_eq_sum_card_fiberwise (f := idx) (t := range (2 * k ^ 2 + 1)) (fun w hw => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
      have := h2 w hw.2
      rw [show k * (2 * k) = 2 * k ^ 2 by ring] at this
      simpa using this)]
    refine sum_le_sum fun i _ => card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hw.1.1, hw.2, hw.1.2⟩
  obtain ⟨π, hπ⟩ := h1 i
  refine ⟨idx, r, i, π, hπ, ?_⟩
  calc _ ≤ 2 * #{w | p w = μ ∧ r w = 0} := h4
    _ ≤ 2 * ((2 * k ^ 2 + 1) * #{w | p w = μ ∧ idx w = i ∧ r w = 0}) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

/-- Some passes, the last one at the head of the list. -/
def runL {k : ℕ} : List (OpsL k) → Nk (V k) (V k)
  | [], _, _, x => x
  | o :: l, α, _, x => gbL k o α (runL l α x)

lemma runL_good {k : ℕ} : ∀ l : List (OpsL k), Good (runL l)
  | [] => ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ h => h⟩
  | o :: l => (runL_good l).comp (gbL_good k o)

/-- **Some passes.** -/
theorem many_passes {k : ℕ} (hk : 1 ≤ k) : ∀ l : List (OpsL k), ∃ (P : Type) (_ : LinearOrder P) (p : V k → P) (μ : P) (π : V k → V k),
    Route (runL l) p μ π ∧ 2 ^ k ≤ (4 * k ^ 2 + 2) ^ l.length * #{w | p w = μ}
  | [] => ⟨ℕ, inferInstance, fun _ => 0, 0, id, fun β _ x _ w _ => rfl, by simp⟩
  | o :: l => by
    classical
    obtain ⟨P, _, p, μ, π, hR, hc⟩ := many_passes hk l
    have hG := runL_good l
    obtain ⟨t, ht⟩ := Countable.exists_injective_nat (V k)
    let p' : V k → P := runL l P p
    obtain ⟨idx, r, i, π', hR', hc'⟩ := one_class hk o p' μ
    let q : V k → P ×ₗ (ℕ ×ₗ ℕ) := fun w => if p w = μ then lb μ (idx (π w)) (r (π w)) else lb (p w) 0 0
    have hq1 : ∀ w, p w = μ → q w = lb μ (idx (π w)) (r (π w)) := fun w hw => by simp [q, hw]
    have hq2 : (fun z : P ×ₗ (ℕ ×ₗ ℕ) => (ofLex z).1) ∘ q = p := by
      funext w
      by_cases hw : p w = μ
      · simp only [Function.comp, hq1 w hw, hw]; rfl
      · simp only [Function.comp, q, hw, ite_false]; rfl
    have m1 : Monotone fun z : P ×ₗ (ℕ ×ₗ ℕ) => (ofLex z).1 := fun _ _ h => Prod.Lex.monotone_fst _ _ h
    have hpq : Ref p q := by have := Ref.of_mono _ m1 q; rwa [hq2] at this
    have hπ : ∀ w, p w = μ → p' (π w) = μ := fun w hw => by rw [← hw]; exact hR P p (Ref.refl _) w hw
    have hcl : ∀ w, q w = lb μ i 0 ↔ p w = μ ∧ idx (π w) = i ∧ r (π w) = 0 := by
      intro w
      constructor
      · intro h
        have h1 : p w = μ := by have := congrFun hq2 w; simp only [Function.comp, h] at this; exact this.symm
        rw [hq1 w h1, lb_inj] at h
        exact ⟨h1, h.2⟩
      · rintro ⟨h1, h2, h3⟩
        rw [hq1 w h1, h2, h3]
    refine ⟨P ×ₗ (ℕ ×ₗ ℕ), inferInstance, q, lb μ i 0, π' ∘ π, fun β _ x hx w hw => ?_, ?_⟩
    · have hw' := (hcl w).1 hw
      have hy : runL l β x (π w) = x w := hR β x (hpq.trans hx) w hw'.1
      have hyr : Ref (runL l _ q) (runL l β x) := hG.ref hx
      have hz : runL l _ q (π w) = lb μ i 0 := by rw [hR _ q hpq w hw'.1, hw]
      have hz1 : ∀ u, p' u = μ → runL l _ q u = lb (p' u) (idx u) (r u) := by
        intro u hu
        obtain ⟨a, ha, hau⟩ := hR.onto hG t ht u hu
        rw [hu, ← hau, hR _ q hpq a ha, hq1 a ha]
      have hz2 : ∀ u, (ofLex (runL l _ q u)).1 = p' u := by
        intro u
        have := congrFun (hG.nat _ _ _ m1 q) u
        rw [hq2] at this
        exact this.symm
      show gbL k o β (runL l β x) (π' (π w)) = x w
      rw [← hy]
      refine hR'.coarse (gbL_good k o) (runL l β x) (π w) (by rw [lb_inj]; exact ⟨hπ w hw'.1, hw'.2⟩) (fun u hu => ?_) (fun u hu => ?_)
      · refine hyr _ _ ?_
        rw [hz]
        by_cases h1 : p' u = μ
        · rw [hz1 u h1]; exact hu
        · rw [lb_lt] at hu
          have h2 : p' u < μ := by
            rcases hu with h | h
            · exact h
            · exact absurd h.1 h1
          exact Prod.Lex.lt_iff.2 (Or.inl (by rw [hz2]; exact h2))
      · refine hyr _ _ ?_
        rw [hz]
        by_cases h1 : p' u = μ
        · rw [hz1 u h1]; exact hu
        · rw [lb_lt] at hu
          have h2 : μ < p' u := by
            rcases hu with h | h
            · exact h
            · exact absurd h.1.symm h1
          exact Prod.Lex.lt_iff.2 (Or.inl (by rw [hz2]; exact h2))
    · have h1 : #{w | p w = μ} ≤ #{w | p' w = μ} :=
        card_le_card_of_injOn π (fun w hw => by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢; exact hπ w hw)
          (fun a ha b hb hab => by
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
            exact hR.inj t ht ha hb hab)
      have h2 : #{w | p' w = μ ∧ idx w = i ∧ r w = 0} ≤ #{w | q w = lb μ i 0} := by
        refine (card_le_card fun u hu => ?_).trans (card_image_le (f := π))
        simp only [mem_filter, mem_univ, true_and, mem_image] at hu ⊢
        obtain ⟨a, ha, hau⟩ := hR.onto hG t ht u hu.1
        exact ⟨a, (hcl a).2 ⟨ha, by rw [hau]; exact hu.2⟩, hau⟩
      calc 2 ^ k ≤ (4 * k ^ 2 + 2) ^ l.length * #{w | p w = μ} := hc
        _ ≤ (4 * k ^ 2 + 2) ^ l.length * ((4 * k ^ 2 + 2) * #{w | q w = lb μ i 0}) :=
          Nat.mul_le_mul_left _ (h1.trans (hc'.trans (Nat.mul_le_mul_left _ h2)))
        _ = _ := by rw [List.length_cons, pow_succ]; ring

/-- Two items that never meet: the network does not sort. -/
theorem not_sorted {k : ℕ} {F : Nk (V k) (V k)} (hF : Good F) {P : Type} [LinearOrder P] {p : V k → P} {μ : P} {π : V k → V k} (hR : Route F p μ π)
    {n : ℕ} (e : Fin n ≃ V k) (hs : ∀ (α : Type) [LinearOrder α] (x : V k → α), Monotone (F α x ∘ e)) : #{w | p w = μ} ≤ 1 := by
  classical
  by_contra hcon
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (not_le.1 hcon)
  simp only [mem_filter, mem_univ, true_and] at ha hb
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat (V k)
  let x0 : V k → P ×ₗ ℕ := fun w => toLex (p w, t w)
  have hx0 : Function.Injective x0 := fun a b hab => ht (by simpa [x0] using congrArg (fun p => (ofLex p).2) hab)
  let x1 : V k → P ×ₗ ℕ := x0 ∘ Equiv.swap a b
  have hx1 : Function.Injective x1 := hx0.comp (Equiv.injective _)
  have r0 : Ref p x0 := fun u v h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hp : ∀ u, p (Equiv.swap a b u) = p u := by
    intro u
    rcases Equiv.swap_apply_eq_iff.1 (rfl : Equiv.swap a b u = Equiv.swap a b u) with _
    by_cases h1 : u = a
    · subst h1; rw [Equiv.swap_apply_left, ha, hb]
    · by_cases h2 : u = b
      · subst h2; rw [Equiv.swap_apply_right, ha, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have r1 : Ref p x1 := fun u v h => Prod.Lex.toLex_lt_toLex.2 (Or.inl (by rw [hp, hp]; exact h))
  have rng : ∀ x : V k → P ×ₗ ℕ, Function.Injective x → Set.range (F _ x ∘ e) = Set.range x := by
    intro x hx
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    have h1 : univ.image (F _ x) ⊆ univ.image x := by
      intro y hy
      obtain ⟨v, _, rfl⟩ := mem_image.1 hy
      obtain ⟨w, hw⟩ := hF.mem x v
      exact mem_image.2 ⟨w, mem_univ _, hw⟩
    have h2 := eq_of_subset_of_card_le h1 (by rw [card_image_of_injective _ hx, card_image_of_injective _ (hF.inj _ x hx)])
    have h3 := congrArg (fun s : Finset (P ×ₗ ℕ) => (s : Set (P ×ₗ ℕ))) h2
    simpa using h3
  have s0 : StrictMono (F _ x0 ∘ e) := (hs _ x0).strictMono_of_injective ((hF.inj _ x0 hx0).comp e.injective)
  have s1 : StrictMono (F _ x1 ∘ e) := (hs _ x1).strictMono_of_injective ((hF.inj _ x1 hx1).comp e.injective)
  have h1 : F _ x0 ∘ e = F _ x1 ∘ e := by
    refine (StrictMono.range_inj s0 s1).1 ?_
    rw [rng x0 hx0, rng x1 hx1]
    exact ((Equiv.surjective (Equiv.swap a b)).range_comp x0).symm
  have h2 : F _ x0 (π a) = F _ x1 (π a) := by
    have := congrFun h1 (e.symm (π a)); simpa using this
  rw [hR _ x0 r0 a ha, hR _ x1 r1 a ha] at h2
  have h3 : x1 a = x0 b := by simp [x1]
  rw [h3] at h2
  exact hab (hx0 h2)

end ShuffleSort
