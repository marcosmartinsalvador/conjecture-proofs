import conjectures.online_chains.Minimax

/-! Lemma 1: colours that can be divided lose nothing. -/

namespace OnlineChains
open Finset Topology
open scoped Classical

variable {n : ℕ}

/-- The positive routings of `c` through `G₁`, `G₂`. -/
def Routings (G₁ G₂ : Rel n) (c : Mat n) : Set (Fin n → Fin n → Fin n → ℝ) :=
  {x | (∀ l m t, G₁ l m → G₂ m t → 0 < x l m t) ∧ (∀ l m t, ¬ (G₁ l m ∧ G₂ m t) → x l m t = 0) ∧
    ∀ l t, ∑ m, x l m t ≤ c l t}

theorem Routings.convex (G₁ G₂ : Rel n) (c : Mat n) : Convex ℝ (Routings G₁ G₂ c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun l m t h1 h2 => ?_, fun l m t h => ?_, fun l t => ?_⟩
  · have h3 := hx.1 l m t h1 h2
    have h4 := hy.1 l m t h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · have := mul_pos ha h3
      have := mul_nonneg hb h4.le
      linarith
  · simp [hx.2.1 l m t h, hy.2.1 l m t h]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hx.2.2 l t) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2 l t) hb
    have : a * c l t + b * c l t = c l t := by rw [← add_mul, hab, one_mul]
    linarith

section sums
variable {G₁ G₂ H : Rel n} {c : Mat n} {x : Fin n → Fin n → Fin n → ℝ}

theorem Routings.nonneg (hx : x ∈ Routings G₁ G₂ c) (l m t : Fin n) : 0 ≤ x l m t := by
  by_cases h : G₁ l m ∧ G₂ m t
  · exact (hx.1 l m t h.1 h.2).le
  · exact (hx.2.1 l m t h).ge

theorem Routings.pos₁ (hx : x ∈ Routings G₁ G₂ c) (h2 : IsCore G₂) {l m : Fin n} (h : G₁ l m) :
    0 < ∑ t, x l m t := by
  obtain ⟨σ, hσ⟩ := h2.pm
  exact Finset.sum_pos' (fun t _ => Routings.nonneg hx l m t)
    ⟨σ m, Finset.mem_univ _, hx.1 l m _ h (hσ m)⟩

theorem Routings.pos₂ (hx : x ∈ Routings G₁ G₂ c) (h1 : IsCore G₁) {m t : Fin n} (h : G₂ m t) :
    0 < ∑ l, x l m t := by
  obtain ⟨σ, hσ⟩ := h1.pm
  refine Finset.sum_pos' (fun t _ => Routings.nonneg hx _ m _)
    ⟨σ.symm m, Finset.mem_univ _, hx.1 _ m _ ?_ h⟩
  have := hσ (σ.symm m)
  simpa using this

end sums

/-- The explicit routing `c P Q / (P Q)`. -/
theorem explicit {G₁ G₂ H : Rel n} (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) {c : Mat n} {M : ℝ}
    (hV : Val H c M) (hcn : ∀ l t, 0 ≤ c l t) {P Q : Mat n} (hP : DS G₁ P) (hQ : DS G₂ Q)
    (hP' : ∀ l m, G₁ l m → 0 < P l m) (hQ' : ∀ m t, G₂ m t → 0 < Q m t) :
    ∃ x ∈ Routings G₁ G₂ c, (∑ l, ∑ m, P l m / ∑ t, x l m t) ≤ 1 / M ∧
      (∑ m, ∑ t, Q m t / ∑ l, x l m t) ≤ 1 / M := by
  set D : Mat n := fun l t => ∑ m, P l m * Q m t with hD
  have hDS : DS H D := hP.mul hQ hc
  have hDpos : ∀ l m t, G₁ l m → G₂ m t → 0 < D l t := fun l m t h1 h2 =>
    Finset.sum_pos' (fun m _ => mul_nonneg (hP.nonneg _ _) (hQ.nonneg _ _))
      ⟨m, Finset.mem_univ _, mul_pos (hP' _ _ h1) (hQ' _ _ h2)⟩
  set x : Fin n → Fin n → Fin n → ℝ := fun l m t => c l t * (P l m * Q m t / D l t) with hx
  have hx0 : ∀ l m t, ¬ (G₁ l m ∧ G₂ m t) → x l m t = 0 := by
    intro l m t h
    by_cases h1 : G₁ l m
    · have h2 : ¬ G₂ m t := fun h2 => h ⟨h1, h2⟩
      simp [hx, hQ.supp _ _ h2]
    · simp [hx, hP.supp _ _ h1]
  have hxp : ∀ l m t, G₁ l m → G₂ m t → 0 < x l m t := fun l m t h1 h2 =>
    mul_pos (hV.pos _ _ (hc l m t h1 h2))
      (div_pos (mul_pos (hP' _ _ h1) (hQ' _ _ h2)) (hDpos l m t h1 h2))
  have hxs : ∀ l t, ∑ m, x l m t ≤ c l t := by
    intro l t
    simp only [hx]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    exact mul_le_of_le_one_right (hcn l t) (div_self_le_one _)
  refine ⟨x, ⟨hxp, hx0, hxs⟩, ?_, ?_⟩
  · refine le_trans ?_ (hV.le D hDS)
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : ∀ m, P l m / ∑ t, x l m t ≤ ∑ t, D l t / c l t * Q m t := by
      intro m
      by_cases hm : G₁ l m
      · have e : ∑ t, x l m t = ∑ t ∈ univ.filter (G₂ m), x l m t := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with h
          · rfl
          · exact hx0 _ _ _ (fun h' => h h'.2)
        have q1 : ∑ t ∈ univ.filter (G₂ m), Q m t = 1 := by
          rw [Finset.sum_filter, ← hQ.row m]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with h
          · rfl
          · exact (hQ.supp _ _ h).symm
        have T := titu (univ.filter (G₂ m)) (Q m) (x l m)
          (fun t ht => hxp l m t hm (Finset.mem_filter.1 ht).2) q1
        rw [e, div_eq_mul_one_div]
        refine (mul_le_mul_of_nonneg_left T (hP.nonneg l m)).trans ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with h
        · refine le_of_eq ?_
          have a1 := (hP' _ _ hm).ne'
          have a2 := (hQ' _ _ h).ne'
          have a3 := (hDpos l m t hm h).ne'
          have a4 := (hV.pos _ _ (hc l m t hm h)).ne'
          simp only [hx]
          field_simp
        · rw [hQ.supp _ _ h, mul_zero]
      · rw [hP.supp _ _ hm, zero_div]
        exact Finset.sum_nonneg fun t _ =>
          mul_nonneg (div_nonneg (hDS.nonneg _ _) (hcn _ _)) (hQ.nonneg _ _)
    refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.mul_sum, hQ.col, mul_one]
  · refine le_trans ?_ (hV.le D hDS)
    have h1 : ∀ m t, Q m t / ∑ l, x l m t ≤ ∑ l, D l t / c l t * P l m := by
      intro m t
      by_cases hm : G₂ m t
      · have e : ∑ l, x l m t = ∑ l ∈ univ.filter (fun l => G₁ l m), x l m t := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with h
          · rfl
          · exact hx0 _ _ _ (fun h' => h h'.1)
        have q1 : ∑ l ∈ univ.filter (fun l => G₁ l m), P l m = 1 := by
          rw [Finset.sum_filter, ← hP.col m]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with h
          · rfl
          · exact (hP.supp _ _ h).symm
        have T := titu (univ.filter (fun l => G₁ l m)) (fun l => P l m) (fun l => x l m t)
          (fun l ht => hxp l m t (Finset.mem_filter.1 ht).2 hm) q1
        rw [e, div_eq_mul_one_div]
        refine (mul_le_mul_of_nonneg_left T (hQ.nonneg m t)).trans ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with h
        · refine le_of_eq ?_
          have a1 := (hP' _ _ h).ne'
          have a2 := (hQ' _ _ hm).ne'
          have a3 := (hDpos l m t h hm).ne'
          have a4 := (hV.pos _ _ (hc l m t h hm)).ne'
          simp only [hx]
          field_simp
        · rw [hP.supp _ _ h, mul_zero]
      · rw [hQ.supp _ _ hm, zero_div]
        exact Finset.sum_nonneg fun t _ =>
          mul_nonneg (div_nonneg (hDS.nonneg _ _) (hcn _ _)) (hP.nonneg _ _)
    refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun t _ => h1 m t).trans ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := univ) (t := univ) (f := fun m l => D l _ / c l _ * P l m)]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.mul_sum, hP.row, mul_one]

/-- The adversary's side of the game: `(s, s P, (1 - s) Q)`. -/
def Adv (G₁ G₂ : Rel n) : Set (ℝ × Mat n × Mat n) :=
  {y | y ∈ Set.Icc (0 : ℝ × Mat n × Mat n) (1, fun _ _ => 1, fun _ _ => 1) ∧
    (∀ l m, ¬ G₁ l m → y.2.1 l m = 0) ∧ (∀ m t, ¬ G₂ m t → y.2.2 m t = 0) ∧
    (∀ l, ∑ m, y.2.1 l m = y.1) ∧ (∀ m, ∑ l, y.2.1 l m = y.1) ∧
    (∀ m, ∑ t, y.2.2 m t = 1 - y.1) ∧ (∀ t, ∑ m, y.2.2 m t = 1 - y.1)}

theorem Adv.compact (G₁ G₂ : Rel n) : IsCompact (Adv G₁ G₂) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ × Mat n × Mat n))
    (b := (1, fun _ _ => 1, fun _ _ => 1))) ?_ (fun y hy => hy.1)
  simp only [Adv, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter isClosed_Icc (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_)))))
  · exact isClosed_iInter fun l => isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun l => isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  all_goals exact isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)

theorem Adv.convex (G₁ G₂ : Rel n) : Convex ℝ (Adv G₁ G₂) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := hy
  refine ⟨convex_Icc _ _ x0 y0 ha hb hab, fun l m h => ?_, fun l m h => ?_, fun l => ?_, fun l => ?_,
    fun l => ?_, fun l => ?_⟩
  · simp [x1 l m h, y1 l m h]
  · simp [x2 l m h, y2 l m h]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, x3, y3]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, x4, y4]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, x5, y5]; linear_combination hab
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, x6, y6]; linear_combination hab

end OnlineChains
