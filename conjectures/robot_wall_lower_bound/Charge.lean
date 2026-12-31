import conjectures.robot_wall_lower_bound.Step

/-! What is charged to a copy is really walked. -/

namespace WallLower

open Finset

section Charge

variable {T : ℕ} [NeZero T] {Λ : TopLaw T} {n : ℕ} {R₀ : ℝ} {D : ℕ → ℝ}

/-- step `i` crosses the place between the corridors `z` and `z + 1` in the leaf `a` -/
def Crosses (p : ℕ → ℤ × Str) (i : ℕ) (z : ℤ) (a : Str) : Prop :=
  (p i).2 = a ∧ (p (i + 1)).2 = a ∧
    ((p i).1 = z ∧ (p (i + 1)).1 = z + 1 ∨ (p i).1 = z + 1 ∧ (p (i + 1)).1 = z)

/-- step `i` crosses a place with a box for the first time -/
def FstB (h : ℤ → Str → Bool) (p : ℕ → ℤ × Str) (i : ℕ) : Prop :=
  ∃ z a, Crosses p i z a ∧ h z a = true ∧ ∀ j < i, ¬ Crosses p j z a

open Classical in
/-- cost of passing a box -/
noncomputable def cstB (R₀ : ℝ) (h : ℤ → Str → Bool) (p : ℕ → ℤ × Str) (i : ℕ) : ℝ :=
  if FstB h p i then R₀ else 0

open Classical in
/-- cost of a change of side at level `l + 1` -/
noncomputable def cstV (T : ℕ) (D : ℕ → ℝ) (l : ℕ) (p : ℕ → ℤ × Str) (i : ℕ) : ℝ :=
  if (pl (l + 1) p i).2 = (pl (l + 1) p (i + 1)).2 ∧ (pl l p i).2 0 ≠ (pl l p (i + 1)).2 0
    then D l else 0

lemma cstB_nonneg (hR : 0 ≤ R₀) (h : ℤ → Str → Bool) (p : ℕ → ℤ × Str) (i : ℕ) :
    0 ≤ cstB R₀ h p i := by unfold cstB; split_ifs <;> [exact hR; exact le_rfl]

lemma J_nonneg (hR : 0 ≤ R₀) (hD : ∀ l, 0 ≤ D l) : ∀ (l : ℕ) (ω : Cnt Λ l) (p : ℕ → ℤ × Str)
    (c : Str × ℤ), 0 ≤ J Λ n R₀ D l ω p c
  | 0, _, p, c => by unfold J; split_ifs <;> [exact hR; exact le_rfl]
  | l + 1, ω, p, c => by
    unfold J
    refine add_nonneg (mul_nonneg (by have := hD l; positivity) (by positivity))
      (sum_nonneg fun B _ => ?_)
    split_ifs
    · exact J_nonneg hR hD l _ _ _
    · exact le_rfl

/-- a copy of level 0 that is crossed is crossed in one step -/
lemma crosses_of_crs {p : ℕ → ℤ × Str} (g : Good 1 p) {c : Str × ℤ} (hc : crs 1 n p c) :
    ∃ i < n, Crosses p i c.2 c.1 := by
  classical
  obtain ⟨o, i, h1, h2, h3, h4, h5, h6⟩ := hc
  have hex : ∃ j, o ≤ j ∧ atE 1 p c j ∧ (p j).1 ≠ (p o).1 := ⟨i, h1, h5, h6⟩
  have hs := Nat.find_spec hex
  have hle := Nat.find_min' hex ⟨h1, h5, h6⟩
  have hmin := fun j => Nat.find_min hex (m := j)
  set j := Nat.find hex
  clear_value j
  obtain ⟨h7, h8, h9⟩ := hs
  have h10 : o ≠ j := by intro h; exact h9 (by rw [← h])
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hact : act 1 p c j' := ⟨o, by omega, h3, fun k h11 h12 => ⟨h4 k h11 (by omega), fun h13 => by
    by_contra h14
    exact hmin k (by omega) ⟨h11, h13, h14⟩⟩⟩
  have h15 := abs_le.1 (g.step j')
  refine ⟨j', by omega, h4 j' (by omega) (by omega), h4 _ h7 hle, ?_⟩
  rcases h3.1.2 with h11 | h11
  · have h12 := hact.lt_right g h3 h11
    have h13 : (p (j' + 1)).1 = c.2 + 1 := by
      rcases h8.2 with h | h
      · exact absurd (h.trans h11.symm) h9
      · simpa using h
    left; constructor <;> omega
  · have h12 := hact.gt_left g h3 h11
    have h13 : (p (j' + 1)).1 = c.2 := by
      rcases h8.2 with h | h
      · simpa using h
      · exact absurd (h.trans h11.symm) h9
    right; constructor <;> omega

lemma crosses_unique {p : ℕ → ℤ × Str} {i : ℕ} {z z' : ℤ} {a a' : Str} (h : Crosses p i z a)
    (h' : Crosses p i z' a') : z = z' ∧ a = a' := by
  obtain ⟨h1, _, h2⟩ := h
  obtain ⟨h3, _, h4⟩ := h'
  refine ⟨?_, h1.symm.trans h3⟩
  omega

lemma charge_zero (hR : 0 ≤ R₀) {p : ℕ → ℤ × Str} (g : GoodP T p) (h : ℤ → Str → Bool)
    (F : Finset (Str × ℤ)) (hF : ∀ c ∈ F, h c.2 c.1 = true) (ω : Str × ℤ → Cnt Λ 0) :
    ∑ c ∈ F, J Λ n R₀ D 0 (ω c) p c ≤ ∑ i ∈ range n, cstB R₀ h p i := by
  classical
  have h1 : ∀ c, crs 1 n p c → ∃ i < n, Crosses p i c.2 c.1 ∧ ∀ j < i, ¬ Crosses p j c.2 c.1 := by
    intro c hc
    have hex := crosses_of_crs (g 0) hc
    obtain ⟨h2, h3⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, h2, h3, fun j hj h4 => Nat.find_min hex hj ⟨hj.trans h2, h4⟩⟩
  choose! f hf1 hf2 using h1
  have e1 : ∑ c ∈ F, J Λ n R₀ D 0 (ω c) p c = #{c ∈ F | crs 1 n p c} * R₀ := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun c _ => by unfold J; congr
  have e2 : ∑ i ∈ range n, cstB R₀ h p i
      = #{i ∈ range n | FstB h p i} * R₀ := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]; rfl
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_right ?_ hR
  have : #{c ∈ F | crs 1 n p c} ≤ #{i ∈ range n | FstB h p i} := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro c hc
      simp only [coe_filter, Set.mem_setOf_eq] at hc
      simp only [coe_filter, mem_range, Set.mem_setOf_eq]
      exact ⟨hf1 c hc.2, c.2, c.1, (hf2 c hc.2).1, hF c hc.1, (hf2 c hc.2).2⟩
    · intro c hc d hd hcd
      simp only [coe_filter, Set.mem_setOf_eq] at hc hd
      have h2 := (hf2 c hc.2).1
      rw [hcd] at h2
      obtain ⟨h3, h4⟩ := crosses_unique h2 (hf2 d hd.2).1
      exact Prod.ext h4 h3
  exact_mod_cast this

/-- changes of side, summed over copies of the same level -/
lemma charge_side {p : ℕ → ℤ × Str} (hD : ∀ l, 0 ≤ D l) (g : GoodP T p) (l : ℕ)
    (F : Finset (Str × ℤ)) :
    ∑ c ∈ F, D l / 2 * (sch (qq T l) n (pl l p) c T : ℝ) ≤ ∑ i ∈ range n, cstV T D l p i := by
  classical
  have e1 : ∀ c, D l / 2 * (sch (qq T l) n (pl l p) c T : ℝ) = ∑ i ∈ range n,
      if act (qq T l * T) (tl (pl l p)) c i ∧ act (qq T l * T) (tl (pl l p)) c (i + 1) ∧
        (pl l p i).2 0 ≠ (pl l p (i + 1)).2 0 then D l / 2 else 0 := by
    intro c
    unfold sch
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : #{c ∈ F | act (qq T l * T) (tl (pl l p)) c i ∧ act (qq T l * T) (tl (pl l p)) c (i + 1) ∧
      (pl l p i).2 0 ≠ (pl l p (i + 1)).2 0} ≤ 2 :=
    (card_le_card fun c hc => by
      simp only [mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.1⟩).trans (card_act_le (g (l + 1)) F i)
  have hD' := hD l
  unfold cstV
  split_ifs with h2
  · have : ((#{c ∈ F | act (qq T l * T) (tl (pl l p)) c i ∧
        act (qq T l * T) (tl (pl l p)) c (i + 1) ∧
        (pl l p i).2 0 ≠ (pl l p (i + 1)).2 0} : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h1
    nlinarith
  · have : {c ∈ F | act (qq T l * T) (tl (pl l p)) c i ∧ act (qq T l * T) (tl (pl l p)) c (i + 1) ∧
        (pl l p i).2 0 ≠ (pl l p (i + 1)).2 0} = ∅ := by
      refine filter_eq_empty_iff.2 fun c _ h3 => h2 ⟨?_, h3.2.2⟩
      exact h3.1.strip.trans h3.2.1.strip.symm
    rw [this]; simp

/-- the content of a small copy, found from its name -/
def subC {l : ℕ} (ω : Str × ℤ → Λ.Θ × (Fin T × Bool → Cnt Λ l)) (c : Str × ℤ) : Cnt Λ l :=
  (ω (fun j => c.1 (j + 1), c.2 / T)).2 (slt c.2, c.1 0)

lemma sbc_up (c : Str × ℤ) (t : Fin T) (σ : Bool) :
    ((fun j => (sbc c t σ).1 (j + 1), (sbc c t σ).2 / T) : Str × ℤ) = c ∧
      slt (T := T) (sbc c t σ).2 = t ∧ (sbc c t σ).1 0 = σ := by
  have hT : (0 : ℤ) < T := by exact_mod_cast NeZero.pos T
  refine ⟨Prod.ext rfl ?_, slt_sbc _ _, rfl⟩
  simp only [sbc]
  rw [add_comm, Int.add_mul_ediv_right _ _ hT.ne',
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast t.2)]; simp

/-- **Charging.** The costs charged to different copies of the same level are together at most the
cost of the walk. -/
theorem charge (hR : 0 ≤ R₀) (hD : ∀ l, 0 ≤ D l) {p : ℕ → ℤ × Str} (g : GoodP T p)
    (h : ℤ → Str → Bool) (l : ℕ) :
    ∀ (F : Finset (Str × ℤ)) (ω : Str × ℤ → Cnt Λ l),
      (∀ c ∈ F, ∀ z a, Ein T l c z a → h z a = blk Λ l (ω c) z a) →
      ∑ c ∈ F, J Λ n R₀ D l (ω c) p c
        ≤ ∑ i ∈ range n, (cstB R₀ h p i + ∑ l' ∈ range l, cstV T D l' p i) := by
  classical
  induction l with
  | zero =>
    intro F ω hF
    simp only [range_zero, sum_empty, add_zero]
    refine charge_zero hR g h F (fun c hc => ?_) ω
    rw [hF c hc c.2 c.1 ⟨by simp [qq], rfl⟩]; rfl
  | succ l ih =>
    intro F ω hF
    let F' : Finset (Str × ℤ) := ((F ×ˢ (univ : Finset (Fin T × Bool))).filter fun x =>
      Λ.on (ω x.1).1 x.2.1 x.2.2 = true).image fun x => sbc x.1 x.2.1 x.2.2
    have hinj : Function.Injective fun x : (Str × ℤ) × (Fin T × Bool) => sbc x.1 x.2.1 x.2.2 := by
      rintro ⟨c, t, σ⟩ ⟨d, t', σ'⟩ hcd
      simp only at hcd
      obtain ⟨h1, h2, h3⟩ := sbc_up c t σ
      obtain ⟨h1', h2', h3'⟩ := sbc_up d t' σ'
      rw [hcd] at h1 h2 h3
      rw [← h1, ← h2, ← h3, h1', h2', h3']
    have h1 := ih F' (subC ω) (by
      intro c' hc' z a hz
      simp only [F', mem_image, mem_filter, mem_product, mem_univ, and_true] at hc'
      obtain ⟨⟨c, t, σ⟩, ⟨hc, hon⟩, rfl⟩ := hc'
      obtain ⟨h2, h3, h4⟩ := ein_sub.1 hz
      obtain ⟨h5, h6, h7⟩ := sbc_up c t σ
      rw [hF c hc z a h2]
      unfold subC
      rw [h5, h6, h7]
      change (Λ.on (ω c).1 (slt (z / qq T l)) (upr l a 0) && _) = _
      rw [h3, h4, hon, Bool.true_and])
    have h2 : ∑ c ∈ F, J Λ n R₀ D (l + 1) (ω c) p c
        ≤ (∑ c ∈ F, D l / 2 * (sch (qq T l) n (pl l p) c T : ℝ))
          + ∑ c' ∈ F', J Λ n R₀ D l (subC ω c') p c' := by
      rw [sum_image (fun x _ y _ hxy => hinj hxy), sum_filter, sum_product, ← sum_add_distrib]
      refine sum_le_sum fun c _ => ?_
      refine add_le_add le_rfl (sum_le_sum fun B _ => ?_)
      obtain ⟨h5, h6, h7⟩ := sbc_up c B.1 B.2
      have h8 : subC ω (sbc c B.1 B.2) = (ω c).2 B := by
        unfold subC; rw [h5, h6, h7]
      dsimp only
      rw [h8]
      split_ifs with a1 a2 a2
      · exact le_rfl
      · exact absurd a1.1 a2
      · exact J_nonneg hR hD l _ _ _
      · exact le_rfl
    refine h2.trans ?_
    have h3 := charge_side (n := n) hD g l F
    simp_rw [sum_range_succ, ← add_assoc, sum_add_distrib] at h1 ⊢
    linarith

end Charge

end WallLower
