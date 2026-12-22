import conjectures.online_chains.Moves

/-! Case 4 of Lemma 3: no side shrinks, so the core is a union of complete blocks. -/

namespace OnlineChains
open Finset
open scoped Classical

variable {n : ℕ}

namespace Par
variable (p : Par n)

/-- The number of middle points between `l` and `t`. -/
noncomputable def mid (G₁ G₂ : Rel n) (l t : Fin n) : ℕ :=
  (univ.filter fun m => G₁ l m ∧ G₂ m t).card

/-- The answer: equal shares. -/
noncomputable def share (G₁ G₂ : Rel n) (c : Fin n → Fin n → ℕ) (l m t : Fin n) : ℕ :=
  if G₁ l m ∧ G₂ m t then c l t / mid G₁ G₂ l t else 0

theorem share_flip (G₁ G₂ : Rel n) (c : Fin n → Fin n → ℕ) (l m t : Fin n) :
    share (flip' G₂) (flip' G₁) (fun a b => c b a) t m l = share G₁ G₂ c l m t := by
  have : mid (flip' G₂) (flip' G₁) t l = mid G₁ G₂ l t := by
    unfold mid flip'
    simp only [and_comm]
  unfold share
  rw [this]
  unfold flip'
  simp only [and_comm]

theorem share_le (G₁ G₂ : Rel n) (c : Fin n → Fin n → ℕ) (l t : Fin n) :
    ∑ m, share G₁ G₂ c l m t ≤ c l t := by
  unfold share
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_div_le _ _

theorem side_one {H G₁ G₂ : Rel n} {c : Fin n → Fin n → ℕ} (hH : IsCore H) (h1 : IsCore G₁)
    (h2 : IsCore G₂) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hg : p.Good H c)
    (s1 : sz G₁ = sz H) (s2 : sz G₂ = sz H) :
    p.Inv G₁ (fun l m => ∑ t, share G₁ G₂ c l m t) := by
  obtain ⟨σ, hσ⟩ := h2.pm
  have hcp := copy_iff s1 hc hσ
  have T1 : ∀ {m t}, G₂ m t → ∀ l, G₁ l m ↔ H l t := fun h l => col_iff s1 h2 hc h l
  have T2 : ∀ {l m}, G₁ l m → ∀ t, G₂ m t ↔ H l t := fun {l m} h t =>
    col_iff (G₁ := flip' G₂) (G₂ := flip' G₁) (H := flip' H) (by rw [sz_flip, sz_flip, s2]) h1.flip
      (fun a b d h h' => hc d b a h' h) (m := m) (t := l) h t
  have dg : ∀ l, degR G₁ l = degR H l := degR_copy σ hcp
  have dpos : ∀ l, 0 < degR H l := fun l => by
    obtain ⟨q, hq⟩ := hH.pm
    exact Finset.card_pos.2 ⟨q l, by simpa using hq l⟩
  have dn : ∀ l, degR H l ≤ n := fun l => (Finset.card_le_univ _).trans (by simp)
  have d2 : ∀ {l m}, G₁ l m → degR G₂ m = degR H l := fun h => by
    unfold degR
    congr 1
    exact Finset.filter_congr fun t _ => T2 h t
  have md : ∀ {l t}, H l t → mid G₁ G₂ l t = degR H l := fun {l t} h => by
    rw [← dg]
    unfold mid degR
    congr 1
    exact Finset.filter_congr fun m _ => ⟨fun h' => h'.1, fun h' => ⟨h', (T2 h' t).2 h⟩⟩
  have md' : ∀ {l t}, H l t → mid G₁ G₂ l t = (univ.filter fun m => G₂ m t).card := fun {l t} h => by
    unfold mid
    congr 1
    exact Finset.filter_congr fun m _ => ⟨fun h' => h'.2, fun h' => ⟨(T1 h' l).2 h, h'⟩⟩
  set ρ : Fin n → ℕ := fun l => ∑ t, c l t / degR H l with hρ
  have c1 : ∀ l m, ∑ t, share G₁ G₂ c l m t = if G₁ l m then ρ l else 0 := by
    intro l m
    split_ifs with h
    · refine Finset.sum_congr rfl fun t _ => ?_
      unfold share
      by_cases h' : H l t
      · have : G₁ l m ∧ G₂ m t := ⟨h, (T2 h t).2 h'⟩
        simp only [this, and_self, if_true, md h']
      · have : ¬ (G₁ l m ∧ G₂ m t) := fun h2 => h' (hc _ _ _ h2.1 h2.2)
        simp only [this, if_false, hg.off _ _ h', Nat.zero_div]
    · refine Finset.sum_eq_zero fun t _ => ?_
      unfold share
      simp only [h, false_and, if_false]
  have supp_sum : ∀ (l : Fin n) (f : ℕ → ℕ), f 0 = 0 →
      ∑ t, f (c l t) = ∑ t ∈ univ.filter (H l), f (c l t) := by
    intro l f hf
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rfl
    · rw [hg.off _ _ h, hf]
  have hle := share_le G₁ G₂ c
  by_cases hrow : Row H c
  · -- an exact copy
    have e : (fun l m => ∑ t, share G₁ G₂ c l m t) = fun l m => c l (σ m) := by
      funext l m
      rw [c1]
      split_ifs with h
      · have hm := (hcp l m).1 h
        have : ∀ t ∈ univ.filter (H l), c l t / degR H l = c l (σ m) / degR H l := fun t ht => by
          rw [(hrow l t (σ m) (mem_filter.1 ht).2 hm).1]
        rw [hρ]
        simp only
        rw [supp_sum l (fun x => x / degR H l) (Nat.zero_div _), Finset.sum_congr rfl this,
          Finset.sum_const, smul_eq_mul]
        exact Nat.mul_div_cancel' (hrow l (σ m) (σ m) hm hm).2
      · exact (hg.off _ _ fun h' => h ((hcp l m).2 h')).symm
    rw [e]
    exact Good.inv p (p.good_copy σ hcp s1 hg)
  · -- round down to a multiple of the degree
    set c' : Fin n → Fin n → ℕ := fun l m => if G₁ l m then degR H l * (ρ l / degR H l) else 0
      with hc'
    have c'le : ∀ l m, c' l m ≤ ∑ t, share G₁ G₂ c l m t := by
      intro l m
      rw [c1, hc']
      simp only
      split_ifs
      · exact Nat.mul_div_le _ _
      · exact le_rfl
    set D : Mat n := fun m t => if G₂ m t then 1 / (degR G₂ m : ℝ) else 0 with hD
    have d2pos : ∀ m, 0 < degR G₂ m := fun m => Finset.card_pos.2 ⟨σ m, by simpa using hσ m⟩
    have hDS : DS G₂ D := by
      refine ⟨fun m t => ?_, fun m t h => ?_, fun m => ?_, fun t => ?_⟩
      · simp only [hD]; split_ifs
        · positivity
        · exact le_rfl
      · simp only [hD, h, if_false]
      · simp only [hD]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact div_self (by exact_mod_cast (d2pos m).ne')
      · obtain ⟨q, hq⟩ := hH.pm
        have hl : H (q.symm t) t := by have := hq (q.symm t); simpa using this
        simp only [hD]
        rw [← Finset.sum_filter]
        have : ∀ m ∈ univ.filter (fun m => G₂ m t), 1 / (degR G₂ m : ℝ) =
            1 / (degR H (q.symm t) : ℝ) := fun m hm => by
          rw [d2 ((T1 (mem_filter.1 hm).2 _).2 hl)]
        rw [Finset.sum_congr rfl this, Finset.sum_const, ← md' hl, md hl, nsmul_eq_mul, mul_one_div]
        exact div_self (by exact_mod_cast (dpos _).ne')
    have v1 := averaged hc hg.val (up_nonneg c) hDS
    have avg : ∀ l m, G₁ l m → ∑ t, up c l t * D m t = ∑ t, (c l t : ℝ) / degR H l := by
      intro l m h
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h' : H l t
      · simp only [hD, (T2 h t).2 h', if_true, d2 h, up, mul_one_div]
      · simp only [up, hg.off _ _ h', Nat.cast_zero, zero_mul, zero_div]
    have avg0 : ∀ l m, 0 ≤ ∑ t, up c l t * D m t := fun l m =>
      Finset.sum_nonneg fun t _ => mul_nonneg (up_nonneg _ _ _) (hDS.nonneg _ _)
    have upper : ∀ l m, (c' l m : ℝ) ≤ ∑ t, up c l t * D m t := by
      intro l m
      by_cases h : G₁ l m
      · rw [avg l m h]
        have e1 : c' l m ≤ ρ l := by
          simp only [hc', h, if_true]; exact Nat.mul_div_le _ _
        have e2 : (ρ l : ℝ) ≤ ∑ t, (c l t : ℝ) / degR H l := by
          simp only [hρ]
          push_cast
          exact Finset.sum_le_sum fun t _ => Nat.cast_div_le
        exact (Nat.cast_le.2 e1).trans e2
      · simp only [hc', h, if_false, Nat.cast_zero]
        exact avg0 l m
    have lower : ∀ l m, G₁ l m → (∑ t, up c l t * D m t) - 2 * n ≤ up c' l m := by
      intro l m h
      rw [avg l m h]
      have dp : (0:ℝ) < degR H l := by exact_mod_cast dpos l
      have dn' : (degR H l : ℝ) ≤ n := by exact_mod_cast dn l
      have e1 : ∀ t, (c l t : ℝ) / degR H l - 1 ≤ ((c l t / degR H l : ℕ) : ℝ) := fun t => by
        rw [← Nat.floor_div_eq_div (K := ℝ)]
        exact (Nat.sub_one_lt_floor _).le
      have e2 : ∑ t, (c l t : ℝ) / degR H l - n ≤ ρ l := by
        have := Finset.sum_le_sum fun t (_ : t ∈ univ) => e1 t
        rw [Finset.sum_sub_distrib] at this
        simp only [hρ]
        push_cast at this ⊢
        simpa using this
      have e3 : (ρ l : ℝ) - degR H l ≤ up c' l m := by
        have : ρ l < degR H l * (ρ l / degR H l) + degR H l := by
          have := Nat.lt_div_mul_add (a := ρ l) (dpos l)
          rwa [mul_comm] at this
        have h3 : c' l m = degR H l * (ρ l / degR H l) := by simp only [hc', h, if_true]
        have h4 : ρ l ≤ c' l m + degR H l := by rw [h3]; exact this.le
        have h5 : (ρ l : ℝ) ≤ c' l m + degR H l := by exact_mod_cast h4
        unfold up
        linarith
      linarith
    have hpsi : psi c' ≤ psi c := by
      refine le_trans ?_ (averaged_sq hDS (up c))
      exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (upper l m) 2
    have hr1 : Row G₁ c' := by
      intro l m m' h h'
      simp only [hc', h, h', if_true, dg, true_and]
      exact dvd_mul_right _ _
    have hcol : Col H c → Col G₁ c' := by
      intro hcl m l l' h h'
      have h : G₁ l m := h
      have h' : G₁ l' m := h'
      have nb : ∀ t, H l t ↔ H l' t := fun t => (T2 h t).symm.trans (T2 h' t)
      have ed : degR H l = degR H l' := by
        unfold degR; congr 1; exact Finset.filter_congr fun t _ => nb t
      have er : ρ l = ρ l' := by
        simp only [hρ, ed]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : H l t
        · have := (hcl t l l' ht ((nb t).1 ht)).1
          simp only at this
          rw [this]
        · rw [hg.off _ _ ht, hg.off _ _ fun h => ht ((nb t).2 h)]
      have hm := hσ m
      have hlt := (T2 h (σ m)).1 hm
      have e1 : degR (flip' G₁) m = degR H l := by
        have a1 : degR (flip' G₁) m = degR (flip' H) (σ m) := by
          unfold degR flip'
          congr 1
          exact Finset.filter_congr fun a _ => T1 hm a
        have a2 : degR (flip' G₂) (σ m) = degR (flip' H) (σ m) := by
          obtain ⟨τ, hτ⟩ := h1.pm
          exact degR_copy (G := flip' G₂) (H := flip' H) τ.symm (fun t m' => by
            have := hτ (τ.symm m')
            rw [Equiv.apply_symm_apply] at this
            exact T2 this t) (σ m)
        rw [a1, ← a2, ← md hlt, md' hlt]
        rfl
      constructor
      · simp only [hc', h, h', if_true, ed, er]
      · rw [e1]
        simp only [hc', h, if_true]
        exact dvd_mul_right _ _
    have hst : stage G₁ c' ≤ stage H c - 1 := by
      unfold stage
      simp only [hr1, hrow, if_true, if_false]
      by_cases h : Col H c
      · simp [h, hcol h]
      · simp only [h, if_false]; split_ifs <;> norm_num
    have hR : p.R G₁ c' ≤ p.R H c - 2 * n := by
      have e1 := mul_le_mul_of_nonneg_left hpsi p.hq
      have e2 := mul_le_mul_of_nonneg_left hst (show (0:ℝ) ≤ 2 * n by positivity)
      unfold R
      rw [s1]
      linarith
    have hp := p.R_pos G₁ c'
    refine ⟨c', c'le, fun l m h => by simp only [hc', h, if_false], ?_, ?_⟩
    · exact (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => c'le l m).trans
        (p.tot₁ hg.tot hle)
    · exact (v1.sub h1 (δ := 2 * n) (by positivity) (by linarith) lower).mono_M hp hR

theorem case_none {H G₁ G₂ : Rel n} {c : Fin n → Fin n → ℕ} (hH : IsCore H) (h1 : IsCore G₁)
    (h2 : IsCore G₂) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hg : p.Good H c)
    (s1 : sz G₁ = sz H) (s2 : sz G₂ = sz H) : p.Answer H G₁ G₂ c := by
  refine ⟨share G₁ G₂ c, fun l m t h => ?_, share_le G₁ G₂ c, p.side_one hH h1 h2 hc hg s1 s2, ?_⟩
  · by_contra h'
    exact h (by unfold share; simp only [h', if_false])
  · have := (p.side_one hH.flip h2.flip h1.flip (fun a b d h h' => hc d b a h' h) hg.flip
      (by rw [sz_flip, sz_flip, s2]) (by rw [sz_flip, sz_flip, s1])).flip
    simp only [share_flip] at this
    exact this

/-- **Lemma 3.** -/
theorem answer {H G₁ G₂ : Rel n} {c : Fin n → Fin n → ℕ} (hH : IsCore H) (h1 : IsCore G₁)
    (h2 : IsCore G₂) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hg : p.Good H c) :
    p.Answer H G₁ G₂ c := by
  have hc' : ∀ a b d, flip' G₂ a b → flip' G₁ b d → flip' H a d := fun a b d h h' => hc d b a h' h
  have e1 : sz G₁ ≤ sz H := sz_le h2 hc
  have e2 : sz G₂ ≤ sz H := by
    have := sz_le h1.flip hc'
    rwa [sz_flip, sz_flip] at this
  rcases e1.eq_or_lt with s1 | s1 <;> rcases e2.eq_or_lt with s2 | s2
  · exact p.case_none hH h1 h2 hc hg s1 s2
  · exact p.case_left hH h1 h2 hc hg s1 s2
  · exact (p.case_left hH.flip h2.flip h1.flip hc' hg.flip (by rw [sz_flip, sz_flip, s2])
      (by rw [sz_flip, sz_flip]; exact s1)).flip
  · exact p.case_both h1 h2 hc hg s1 s2

end Par
end OnlineChains
