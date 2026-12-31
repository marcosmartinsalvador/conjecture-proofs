import conjectures.robot_wall_lower_bound.Statement

/-! A robot whose choices are fixed in advance by a table: its path, and that this path does not depend on
boxes that it has not touched. -/

namespace WallLower

open RobotWall Set

noncomputable section

lemma isClosed_free (S : Scene) : IsClosed S.free := by
  have : S.free = ⋂ O ∈ S.obstacles, O.interiorᶜ := by
    ext z; simp [Scene.free]
  rw [this]
  refine isClosed_biInter fun O _ => ?_
  rw [isClosed_compl_iff]
  have : O.interior = (Complex.re ⁻¹' Set.Ioo O.left O.right) ∩
      (Complex.im ⁻¹' Set.Ioo O.bottom O.top) := by
    ext z; simp [Obstacle.interior, and_assoc]
  rw [this]
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- the distances that a command allows -/
def okd (S : Scene) (z : ℂ) (o : Command) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ s ≤ o.dist ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ s → z + r * o.dir.vec ∈ S.free) ∧
    (∀ h ∈ o.hand, ∀ r : ℝ, 0 ≤ r → r < s → S.Blocked (z + r * o.dir.vec) h)}

variable {S S' : Scene}

lemma travel_nonneg (z : ℂ) (o : Command) : 0 ≤ S.travel z o :=
  Real.sSup_nonneg fun _ h => h.1

lemma le_travel {z : ℂ} {o : Command} {s : ℝ} (h : s ∈ okd S z o) : s ≤ S.travel z o :=
  le_csSup ⟨o.dist, fun _ h => h.2.1⟩ h

lemma travel_mem {z : ℂ} {o : Command} (hz : z ∈ S.free) (ho : 0 ≤ o.dist) :
    S.travel z o ∈ okd S z o := by
  have h0 : (0 : ℝ) ∈ okd S z o := by
    refine ⟨le_rfl, ho, fun r h h' => ?_, fun _ _ r h h' => absurd h' (not_lt.2 h)⟩
    obtain rfl : r = 0 := le_antisymm h' h
    simpa using hz
  have hlt : ∀ r : ℝ, 0 ≤ r → r < S.travel z o → ∃ s ∈ okd S z o, r < s := fun r _ h' =>
    exists_lt_of_lt_csSup ⟨0, h0⟩ h'
  refine ⟨travel_nonneg z o, csSup_le ⟨0, h0⟩ fun _ h => h.2.1, ?_, ?_⟩
  · intro r hr hr'
    rcases hr'.lt_or_eq with h | h
    · obtain ⟨s, hs, hrs⟩ := hlt r hr h
      exact hs.2.2.1 r hr hrs.le
    · rcases hr.lt_or_eq with h0r | h0r
      · have hcl : IsClosed {r : ℝ | z + r * o.dir.vec ∈ S.free} :=
          (isClosed_free S).preimage (by fun_prop)
        have hsub : Set.Ico 0 r ⊆ {r : ℝ | z + r * o.dir.vec ∈ S.free} := fun q hq => by
          obtain ⟨s, hs, hrs⟩ := hlt q hq.1 (h ▸ hq.2)
          exact hs.2.2.1 q hq.1 hrs.le
        have := hcl.closure_subset_iff.2 hsub
        rw [closure_Ico h0r.ne] at this
        exact this ⟨hr, le_rfl⟩
      · rw [← h0r]; simpa using hz
  · intro d hd r hr hr'
    obtain ⟨s, hs, hrs⟩ := hlt r hr hr'
    exact hs.2.2.2 d hd r hr hrs

lemma travel_neg {z : ℂ} {o : Command} (ho : o.dist < 0) : S.travel z o = 0 := by
  have : {s : ℝ | 0 ≤ s ∧ s ≤ o.dist ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ s → z + r * o.dir.vec ∈ S.free) ∧
    (∀ h ∈ o.hand, ∀ r : ℝ, 0 ≤ r → r < s → S.Blocked (z + r * o.dir.vec) h)} = ∅ := by
    ext s
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, _⟩
    linarith
  unfold Scene.travel
  rw [this, Real.sSup_empty]

/-- the way of a command is free -/
lemma travel_free {z : ℂ} (o : Command) (hz : z ∈ S.free) {r : ℝ} (h0 : 0 ≤ r)
    (hr : r ≤ S.travel z o) : z + r * o.dir.vec ∈ S.free := by
  by_cases ho : 0 ≤ o.dist
  · exact (travel_mem hz ho).2.2.1 r h0 hr
  · rw [travel_neg (not_le.1 ho)] at hr
    obtain rfl : r = 0 := le_antisymm hr h0
    simpa using hz

lemma norm_vec (d : Dir) : ‖d.vec‖ = 1 := by cases d <;> simp [Dir.vec]

lemma travel_le_aux {D : Set ℂ} (hD : IsClosed D) (hS : ∀ p, p ∉ D → (p ∈ S.free ↔ p ∈ S'.free))
    {z : ℂ} (hz' : z ∈ S'.free) (o : Command)
    (hn : ∀ r, 0 ≤ r → r ≤ S.travel z o → z + r * o.dir.vec ∉ D) :
    S'.travel z o ≤ S.travel z o := by
  by_contra hlt
  push_neg at hlt
  have ho : 0 ≤ o.dist := by
    by_contra ho
    rw [travel_neg (not_le.1 ho), travel_neg (not_le.1 ho)] at hlt
    exact lt_irrefl _ hlt
  have h0 := travel_nonneg (S := S) z o
  have h1 := travel_mem hz' ho
  set τ := S.travel z o with hτ
  set τ' := S'.travel z o
  have hop : IsOpen {r : ℝ | z + r * o.dir.vec ∉ D} := by
    have : IsClosed {r : ℝ | z + r * o.dir.vec ∈ D} := hD.preimage (by fun_prop)
    exact this.isOpen_compl
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hop τ (hn τ h0 le_rfl)
  have h3 : ∀ r, 0 ≤ r → r < τ + ε → z + r * o.dir.vec ∉ D := by
    intro r hr hr'
    by_cases h4 : r ≤ τ
    · exact hn r hr h4
    · refine h2 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  have h4 : min τ' (τ + ε / 2) ∈ okd S z o := by
    refine ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans h1.2.1, fun r hr hr' => ?_,
      fun d hd r hr hr' => ?_⟩
    · rw [hS _ (h3 r hr (by linarith [min_le_right τ' (τ + ε / 2)]))]
      exact h1.2.2.1 r hr (hr'.trans (min_le_left _ _))
    · have h5 := h1.2.2.2 d hd r hr (hr'.trans_le (min_le_left _ _))
      have h6 := h3 r hr (by linarith [min_le_right τ' (τ + ε / 2)])
      obtain ⟨δ, hδ, h7⟩ := Metric.isOpen_iff.1 hD.isOpen_compl _ h6
      intro η hη
      obtain ⟨q, hq, hq', h8⟩ := h5 (min η δ) (lt_min hη hδ)
      refine ⟨q, hq, hq'.trans_le (min_le_left _ _), ?_⟩
      rwa [hS _ (h7 ?_)]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_vec, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      exact hq'.trans_le (min_le_right _ _)
  have h5 := le_travel h4
  rcases le_total τ' (τ + ε / 2) with h6 | h6
  · rw [min_eq_left h6] at h5; linarith
  · rw [min_eq_right h6] at h5; linarith

/-- a command does the same in two scenes, or the robot touches a place where they differ -/
lemma travel_agree {D : Set ℂ} (hD : IsClosed D) (hS : ∀ p, p ∉ D → (p ∈ S.free ↔ p ∈ S'.free))
    {z : ℂ} (hz : z ∈ S.free) (hz' : z ∈ S'.free) (o : Command) :
    S.travel z o = S'.travel z o ∨
      ∃ r, 0 ≤ r ∧ r ≤ S.travel z o ∧ r ≤ S'.travel z o ∧ z + r * o.dir.vec ∈ D := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, hn⟩ := hcon
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (travel_le_aux hD hS hz' o fun r h0 h1 => hn r h0 h1 (h1.trans h.le)) (not_le.2 h)
  · exact absurd (travel_le_aux hD (fun p hp => (hS p hp).symm) hz o
      fun r h0 h1 => hn r h0 (h1.trans h.le) h1) (not_le.2 h)

/-- a command, and how the memory changes -/
abbrev Act (M : Type) := Command × (ℝ → M)

variable {M : Type}

open Classical in
/-- how far the robot goes in one step -/
def dst (S : Scene) (n : ℝ) (α : Act M) (c : Config M) : ℝ :=
  if n ≤ c.pos.re then 0 else S.travel c.pos α.1

open Classical in
/-- one step with a fixed action -/
def act1 (S : Scene) (n : ℝ) (α : Act M) (c : Config M) : Config M :=
  if n ≤ c.pos.re then c
  else { pos := c.pos + S.travel c.pos α.1 * α.1.dir.vec
         memory := α.2 (S.travel c.pos α.1)
         length := c.length + S.travel c.pos α.1 }

lemma act1_pos (n : ℝ) (α : Act M) (c : Config M) :
    (act1 S n α c).pos = c.pos + dst S n α c * α.1.dir.vec := by
  unfold act1 dst; split_ifs <;> simp

lemma act1_length (n : ℝ) (α : Act M) (c : Config M) :
    (act1 S n α c).length = c.length + dst S n α c := by
  unfold act1 dst; split_ifs <;> simp

lemma dst_nonneg (n : ℝ) (α : Act M) (c : Config M) : 0 ≤ dst S n α c := by
  unfold dst; split_ifs <;> [exact le_rfl; exact travel_nonneg _ _]

lemma dst_free {n : ℝ} {α : Act M} {c : Config M} (hc : c.pos ∈ S.free) {r : ℝ} (h0 : 0 ≤ r)
    (hr : r ≤ dst S n α c) : c.pos + r * α.1.dir.vec ∈ S.free := by
  unfold dst at hr
  split_ifs at hr
  · obtain rfl : r = 0 := le_antisymm hr h0
    simpa using hc
  · exact travel_free _ hc h0 hr

/-- the run of a robot whose actions are given by a table -/
def runD (S : Scene) (n : ℝ) (tb : ℕ → M → Act M) (c₀ : Config M) : ℕ → Config M
  | 0 => c₀
  | k + 1 => act1 S n (tb k (runD S n tb c₀ k).memory) (runD S n tb c₀ k)

variable (S) in
/-- the path of this run, by its length -/
def pth (n : ℝ) (tb : ℕ → M → Act M) (c₀ : Config M) : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | k + 1 => fun t =>
    if t ≤ (runD S n tb c₀ k).length then pth n tb c₀ k t
    else (runD S n tb c₀ k).pos + (min (t - (runD S n tb c₀ k).length)
      (dst S n (tb k (runD S n tb c₀ k).memory) (runD S n tb c₀ k)) : ℝ) *
        (tb k (runD S n tb c₀ k).memory).1.dir.vec

section Run

variable (n : ℝ) (tb : ℕ → M → Act M) (m₀ : M)

/-- the start -/
def ini (m₀ : M) : Config M := ⟨0, m₀, 0⟩

lemma run_inv (k : ℕ) : 0 ≤ (runD S n tb (ini m₀) k).length ∧
    (∀ t, (runD S n tb (ini m₀) k).length ≤ t → pth S n tb (ini m₀) k t = (runD S n tb (ini m₀) k).pos) ∧
    (∀ t ≤ 0, pth S n tb (ini m₀) k t = 0) ∧ (∀ t, pth S n tb (ini m₀) k t ∈ S.free) ∧
    (∀ s t, s ≤ t → ‖pth S n tb (ini m₀) k s - pth S n tb (ini m₀) k t‖ ≤ t - s) := by
  induction k with
  | zero =>
    refine ⟨le_rfl, fun t _ => rfl, fun t _ => rfl, fun t => ?_, fun s t h => ?_⟩
    · intro O hO; exact S.start_free O hO
    · simp only [pth, sub_self, norm_zero]; linarith
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hpos : (runD S n tb (ini m₀) k).pos ∈ S.free := h2 _ le_rfl ▸ h4 _
    simp only [runD, pth, act1_length, act1_pos]
    set c := runD S n tb (ini m₀) k with hc
    set α := tb k c.memory with hα
    have hd := dst_nonneg (S := S) n α c
    refine ⟨by linarith, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun s t hst => ?_⟩
    · split_ifs with h6
      · have h7 : dst S n α c = 0 := by linarith
        rw [h7, h2 t (by linarith)]; simp
      · rw [min_eq_right (by linarith)]
    · rw [if_pos (by linarith)]; exact h3 t ht
    · split_ifs with h6
      · exact h4 t
      · exact dst_free hpos (le_min (by linarith) hd) (min_le_right _ _)
    · by_cases h6 : t ≤ c.length
      · rw [if_pos h6, if_pos (hst.trans h6)]; exact h5 s t hst
      · push_neg at h6
        rw [if_neg (not_le.2 h6)]
        by_cases h7 : s ≤ c.length
        · rw [if_pos h7]
          have h8 := h5 s c.length h7
          rw [h2 _ le_rfl] at h8
          calc _ = ‖(pth S n tb (ini m₀) k s - c.pos) - ((min (t - c.length) (dst S n α c) : ℝ) : ℂ) * α.1.dir.vec‖ := by
                congr 1; ring
            _ ≤ _ := norm_sub_le _ _
            _ ≤ (c.length - s) + (t - c.length) := by
                refine add_le_add h8 ?_
                rw [norm_mul, norm_vec, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (le_min (by linarith) hd)]
                exact min_le_left _ _
            _ = _ := by ring
        · push_neg at h7
          rw [if_neg (not_le.2 h7)]
          have e : c.pos + ((min (s - c.length) (dst S n α c) : ℝ) : ℂ) * α.1.dir.vec
              - (c.pos + ((min (t - c.length) (dst S n α c) : ℝ) : ℂ) * α.1.dir.vec)
              = ((min (s - c.length) (dst S n α c) - min (t - c.length) (dst S n α c) : ℝ) : ℂ)
                * α.1.dir.vec := by push_cast; ring
          rw [e, norm_mul, norm_vec, mul_one, Complex.norm_real, Real.norm_eq_abs]
          refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
          rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith

/-- **Two scenes.** The runs are the same, or up to some time the paths are the same and then a place is
touched where the scenes differ. -/
lemma run_agree {D : Set ℂ} (hD : IsClosed D) (hS : ∀ p, p ∉ D → (p ∈ S.free ↔ p ∈ S'.free)) (k : ℕ) :
    (runD S n tb (ini m₀) k = runD S' n tb (ini m₀) k ∧
      pth S n tb (ini m₀) k = pth S' n tb (ini m₀) k) ∨
    ∃ r, 0 ≤ r ∧ r ≤ (runD S n tb (ini m₀) k).length ∧ r ≤ (runD S' n tb (ini m₀) k).length ∧
      (∀ s ≤ r, pth S n tb (ini m₀) k s = pth S' n tb (ini m₀) k s) ∧ pth S n tb (ini m₀) k r ∈ D := by
  induction k with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨r, h0, h1, h2, h3, h4⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := run_inv (S := S) n tb m₀ k
      obtain ⟨b1, b2, b3, b4, b5⟩ := run_inv (S := S') n tb m₀ k
      have hpos : (runD S n tb (ini m₀) k).pos ∈ S.free := a2 _ le_rfl ▸ a4 _
      have hpos' : (runD S n tb (ini m₀) k).pos ∈ S'.free := h1 ▸ (b2 _ le_rfl ▸ b4 _)
      have h3 : dst S n (tb k (runD S n tb (ini m₀) k).memory) (runD S n tb (ini m₀) k)
          = dst S' n (tb k (runD S n tb (ini m₀) k).memory) (runD S n tb (ini m₀) k) ∨
          ∃ r, 0 ≤ r ∧ r ≤ dst S n (tb k (runD S n tb (ini m₀) k).memory) (runD S n tb (ini m₀) k) ∧
            r ≤ dst S' n (tb k (runD S n tb (ini m₀) k).memory) (runD S n tb (ini m₀) k) ∧
            (runD S n tb (ini m₀) k).pos + r * (tb k (runD S n tb (ini m₀) k).memory).1.dir.vec ∈ D := by
        unfold dst
        split_ifs
        · exact Or.inl rfl
        · exact travel_agree hD hS hpos hpos' _
      simp only [runD, pth]
      rw [← h1, ← h2]
      set c := runD S n tb (ini m₀) k with hc
      set α := tb k c.memory with hα
      rcases h3 with h3 | ⟨r, h4, h5, h6, h7⟩
      · left
        constructor
        · unfold act1
          unfold dst at h3
          split_ifs at h3 ⊢
          · rfl
          · rw [h3]
        · rw [h3]
      · right
        simp only [act1_length]
        refine ⟨c.length + r, by linarith, by linarith, by linarith, fun s hs => ?_, ?_⟩
        · split_ifs with h8
          · rfl
          · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
        · split_ifs with h8
          · have h9 : r = 0 := by linarith
            rw [h9, add_zero, a2 _ le_rfl]
            rw [h9] at h7
            simpa using h7
          · rw [add_sub_cancel_left, min_eq_left h5]
            exact h7
    · right
      simp only [runD, pth, act1_length]
      have a := dst_nonneg (S := S) n (tb k (runD S n tb (ini m₀) k).memory) (runD S n tb (ini m₀) k)
      have b := dst_nonneg (S := S') n (tb k (runD S' n tb (ini m₀) k).memory) (runD S' n tb (ini m₀) k)
      refine ⟨r, h0, by linarith, by linarith, fun s hs => ?_, ?_⟩
      · rw [if_pos (hs.trans h1), if_pos (hs.trans h2)]; exact h3 s hs
      · rw [if_pos h1]; exact h4

end Run

end

end WallLower
