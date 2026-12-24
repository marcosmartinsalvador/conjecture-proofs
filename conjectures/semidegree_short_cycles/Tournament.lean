import conjectures.semidegree_short_cycles.Basic

/-! Residuals, and the main lemma when every two vertices are adjacent in `H`. -/

namespace KN

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The largest relation `R` with `A R ⊆ H`. -/
def res (A H : V → Finset V) (x : V) : Finset V :=
  Finset.univ.filter fun y => ∀ u, x ∈ A u → y ∈ H u

theorem mem_res {A H : V → Finset V} {x y : V} : y ∈ res A H x ↔ ∀ u, x ∈ A u → y ∈ H u := by
  simp [res]

theorem res_sub {A H : V → Finset V} {u x : V} (h : x ∈ A u) : res A H x ⊆ H u :=
  fun _ hy => mem_res.1 hy u h

theorem self_mem_res {A H : V → Finset V} (h : ∀ v, A v ⊆ H v) (x : V) : x ∈ res A H x :=
  mem_res.2 fun u hu => h u hu

/-- The pairs `(v, y)` with `y` in `H_v A` but not in `H_v`. -/
def D (A H : V → Finset V) : Finset (Σ _ : V, V) :=
  Finset.univ.sigma fun v => im A (H v) \ H v

theorem mem_D {A H : V → Finset V} {p : Σ _ : V, V} :
    p ∈ D A H ↔ p.2 ∈ im A (H p.1) ∧ p.2 ∉ H p.1 := by
  simp [D]

theorem card_D {A : V → Finset V} (hA : ∀ v, v ∈ A v) (H : V → Finset V) :
    ((D A H).card : ℤ) = ∑ v, (((im A (H v)).card : ℤ) - (H v).card) := by
  rw [D, Finset.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : H v ⊆ im A (H v) := fun x hx => mem_im.2 ⟨x, hx, hA x⟩
  have := Finset.card_sdiff_add_card_eq_card h
  zify at this
  linarith

/-- The counting step for two relations `A`, `B`. -/
theorem tour {A B H : V → Finset V} (hA : ∀ v, v ∈ A v) (hB : ∀ v, v ∈ B v)
    (hAH : ∀ v, A v ⊆ H v) (hBH : ∀ v, B v ⊆ H v) (hO : Oriented H)
    (hT : ∀ u v, v ∈ H u ∨ u ∈ H v) :
    ((D A (res B H)).filter fun p => p.1 ∈ H p.2).card +
      ((D B (res A H)).filter fun p => ¬ p.1 ∈ H p.2).card ≤ (D A H).card := by
  let sw : (Σ _ : V, V) → (Σ _ : V, V) := fun p => ⟨p.2, p.1⟩
  have hsw : Function.Injective sw := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [sw, Sigma.mk.injEq, heq_eq_eq] at h
    simp [h.1, h.2]
  rw [← Finset.card_image_of_injective ((D B (res A H)).filter fun p => ¬ p.1 ∈ H p.2) hsw,
    ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card ?_
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨hp, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp3⟩ := mem_D.1 hp
      refine mem_D.2 ⟨im_mono (res_sub (hB _)) hp1, fun h => ?_⟩
      have := hO _ _ h h2
      rw [this] at hp3
      exact hp3 (self_mem_res hBH _)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hq, h2⟩ := Finset.mem_filter.1 hq
      obtain ⟨-, hq3⟩ := mem_D.1 hq
      rw [mem_res] at hq3
      push Not at hq3
      obtain ⟨u, hu, hu'⟩ := hq3
      exact mem_D.2 ⟨mem_im.2 ⟨u, (hT u q.2).resolve_left hu', hu⟩, h2⟩
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨hp, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp1, -⟩ := mem_D.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨hq, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq1, hq3⟩ := mem_D.1 hq
    obtain ⟨x, hx, hbx⟩ := mem_im.1 hp1
    obtain ⟨y, hy, hay⟩ := mem_im.1 hq1
    simp only [sw] at hx hbx
    have hxy : x = y := hO _ _ (mem_res.1 hy x hbx) (mem_res.1 hx y hay)
    subst hxy
    have h1 : x = q.1 := hO _ _ (hAH _ hbx) (res_sub (hA _) hy)
    have h2 : x = q.2 := hO _ _ (hBH _ hay) (res_sub (hB _) hx)
    have h3 : q.2 = q.1 := h2.symm.trans h1
    rw [h3] at hq3
    exact hq3 (self_mem_res hAH _)

/-- `Φ(H)`. -/
def Phi (G : V → Finset V) (j : ℕ) (H : V → Finset V) : ℤ := ∑ v, f G j (H v)

theorem Phi_eq {G : V → Finset V} (hG : ∀ v, v ∈ G v) (j : ℕ) (H : V → Finset V) :
    Phi G j H = ∑ s ∈ Finset.range j, ((D (pw G (s + 1)) H).card : ℤ) := by
  unfold Phi f
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [card_D (self_mem_pw hG _)]

/-- The main lemma for tournaments. -/
theorem main_tour {G H : V → Finset V} {j : ℕ} (hG : ∀ v, v ∈ G v) (hGH : ∀ v, pw G j v ⊆ H v)
    (hO : Oriented H) (hT : ∀ u v, v ∈ H u ∨ u ∈ H v) :
    ∑ t ∈ Finset.range j, Phi G j (res (pw G (t + 1)) H) ≤ j * Phi G j H := by
  let a : ℕ → ℕ → ℤ := fun s t =>
    (((D (pw G (s + 1)) (res (pw G (t + 1)) H)).filter fun p => p.1 ∈ H p.2).card : ℤ)
  let b : ℕ → ℕ → ℤ := fun s t =>
    (((D (pw G (s + 1)) (res (pw G (t + 1)) H)).filter fun p => ¬ p.1 ∈ H p.2).card : ℤ)
  have h1 : ∀ s t, ((D (pw G (s + 1)) (res (pw G (t + 1)) H)).card : ℤ) = a s t + b s t := by
    intro s t
    have := Finset.card_filter_add_card_filter_not (s := D (pw G (s + 1)) (res (pw G (t + 1)) H))
      (fun p => p.1 ∈ H p.2)
    simp only [a, b]
    exact_mod_cast this.symm
  have hsub : ∀ s < j, ∀ v, pw G (s + 1) v ⊆ H v := fun s hs v =>
    (pw_mono hG (Nat.succ_le_of_lt hs) v).trans (hGH v)
  have h2 : ∀ s < j, ∀ t < j, a s t + b t s ≤ ((D (pw G (s + 1)) H).card : ℤ) := by
    intro s hs t ht
    have := tour (self_mem_pw hG (s + 1)) (self_mem_pw hG (t + 1)) (hsub s hs) (hsub t ht) hO hT
    simp only [a, b]
    exact_mod_cast this
  calc ∑ t ∈ Finset.range j, Phi G j (res (pw G (t + 1)) H)
      = ∑ t ∈ Finset.range j, ∑ s ∈ Finset.range j, (a s t + b s t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Phi_eq hG]
        exact Finset.sum_congr rfl fun s _ => h1 s t
    _ = ∑ t ∈ Finset.range j, ∑ s ∈ Finset.range j, (a s t + b t s) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun t s => b s t)]
    _ ≤ ∑ t ∈ Finset.range j, ∑ s ∈ Finset.range j, ((D (pw G (s + 1)) H).card : ℤ) := by
        refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s hs => ?_
        exact h2 s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht)
    _ = j * Phi G j H := by
        rw [Phi_eq hG, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end KN
