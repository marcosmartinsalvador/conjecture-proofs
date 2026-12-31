import conjectures.robot_wall_problem.Geometry

/-! Two small programs: cross a window of length one, and go to a cell. -/

namespace RobotWall

variable {S : Scene}

/-- A robot at the left side of an obstacle cannot run. -/
lemma at_run {O : Obstacle} {z : ℂ} {l : ℝ} (h : At S O z) : S.travel z (run l) = 0 := by
  obtain ⟨hO, h1, h2, h3⟩ := h
  have w := O.one_le_width
  refine le_antisymm (travel_le_of ?_ le_rfl) (travel_nonneg _ _)
  rintro s ⟨s0, s1, s2, _⟩
  by_contra hs
  push Not at hs
  have a1 : 0 < min s (1 / 2) := by positivity
  have a2 : min s (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine s2 (min s (1 / 2)) a1.le (min_le_left _ _) O hO ?_
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [run, Dir.vec] <;> linarith

lemma go_eq {z : ℂ} {l : ℝ} (h : At S O z) : S.go z (run l) = z := by
  unfold Scene.go; rw [at_run h]; simp

open Classical in
/-- Cross a window of length at most one, going around at most one obstacle inside `[lo, hi]`. -/
noncomputable def crawl (lo hi e : ℝ) (z : ℂ) : Prog Bool :=
  .move (run (e - z.re)) fun z1 =>
    if z1.re = e then .ret true else
      .move (climb (hi - z1.im)) fun z2 => .move (run (e - z2.re)) fun z3 =>
        if z3.re = e then .ret true else
          .move (desc (z3.im - lo)) fun z4 => .move (run (e - z4.re)) fun z5 =>
            if z5.re = e then .ret true else .ret false

/-- What is always true at the end. -/
def Post (S : Scene) (lo hi e : ℝ) (z : ℂ) (B : ℝ) (b : Bool) (w : ℂ) (c : ℝ) : Prop :=
  w ∈ S.free ∧ z.re ≤ w.re ∧ w.re ≤ e ∧ lo ≤ w.im ∧ w.im ≤ hi ∧ (b = true → w.re = e) ∧
    c ≤ w.re - z.re + B

/-- The robot may stand at `z`: a free point in the strip, not beyond the target. -/
structure Ok (S : Scene) (lo hi e : ℝ) (z : ℂ) : Prop where
  free : z ∈ S.free
  lo : lo ≤ z.im
  hi : z.im ≤ hi
  re : z.re ≤ e

lemma Ok.run {lo hi e : ℝ} {z : ℂ} (h : Ok S lo hi e z) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ e - z.re) :
    Ok S lo hi e (S.go z (run l)) := by
  refine ⟨go_free h.free hl, by simpa using h.lo, by simpa using h.hi, ?_⟩
  have := travel_le (S := S) (o := RobotWall.run l) h.free hl
  simp at this ⊢; linarith

lemma Ok.climb {lo hi e : ℝ} {z : ℂ} (h : Ok S lo hi e z) {l : ℝ} (hl : 0 ≤ l)
    (hl' : l ≤ hi - z.im) : Ok S lo hi e (S.go z (climb l)) := by
  have h1 := travel_le (S := S) (o := RobotWall.climb l) h.free hl
  have h2 := travel_nonneg (S := S) z (RobotWall.climb l)
  simp at h1
  refine ⟨go_free h.free hl, ?_, ?_, by simpa using h.re⟩ <;> simp
  · linarith [h.lo]
  · linarith

lemma Ok.desc {lo hi e : ℝ} {z : ℂ} (h : Ok S lo hi e z) {l : ℝ} (hl : 0 ≤ l)
    (hl' : l ≤ z.im - lo) : Ok S lo hi e (S.go z (desc l)) := by
  have h1 := travel_le (S := S) (o := RobotWall.desc l) h.free hl
  have h2 := travel_nonneg (S := S) z (RobotWall.desc l)
  simp at h1
  refine ⟨go_free h.free hl, ?_, ?_, by simpa using h.re⟩ <;> simp
  · linarith
  · linarith [h.hi]

lemma crawl_sure {lo hi e : ℝ} {z : ℂ} (h : Ok S lo hi e z) :
    sure S (crawl lo hi e z) z (Post S lo hi e z (2 * (hi - lo))) := by
  have hlh : lo ≤ hi := h.lo.trans h.hi
  have k1 := h.run (sub_nonneg.2 h.re) le_rfl
  have k2 := k1.climb (sub_nonneg.2 k1.hi) le_rfl
  have k3 := k2.run (sub_nonneg.2 k2.re) le_rfl
  have k4 := k3.desc (sub_nonneg.2 k3.lo) le_rfl
  have k5 := k4.run (sub_nonneg.2 k4.re) le_rfl
  have t1 := travel_nonneg (S := S) z (run (e - z.re))
  simp only [crawl, sure]
  set z1 := S.go z (run (e - z.re)) with hz1
  have e1 : z1.re = z.re + S.travel z (run (e - z.re)) := by simp [hz1]
  split_ifs with c1
  · refine ⟨k1.free, by linarith, k1.re, k1.lo, k1.hi, fun _ => c1, by linarith⟩
  simp only [sure]
  have t2 := travel_nonneg (S := S) z1 (climb (hi - z1.im))
  have t2' := travel_le (S := S) (o := climb (hi - z1.im)) k1.free (sub_nonneg.2 k1.hi)
  set z2 := S.go z1 (climb (hi - z1.im)) with hz2
  have e2 : z2.re = z1.re := by simp [hz2]
  have t3 := travel_nonneg (S := S) z2 (run (e - z2.re))
  set z3 := S.go z2 (run (e - z2.re)) with hz3
  have e3 : z3.re = z2.re + S.travel z2 (run (e - z2.re)) := by simp [hz3]
  simp only [climb_dist] at t2'
  split_ifs with c2
  · refine ⟨k3.free, by linarith, k3.re, k3.lo, k3.hi, fun _ => c2, by linarith [k1.lo]⟩
  simp only [sure]
  have t4 := travel_nonneg (S := S) z3 (desc (z3.im - lo))
  have t4' := travel_le (S := S) (o := desc (z3.im - lo)) k3.free (sub_nonneg.2 k3.lo)
  set z4 := S.go z3 (desc (z3.im - lo)) with hz4
  have e4 : z4.re = z3.re := by simp [hz4]
  have t5 := travel_nonneg (S := S) z4 (run (e - z4.re))
  set z5 := S.go z4 (run (e - z4.re)) with hz5
  have e5 : z5.re = z4.re + S.travel z4 (run (e - z4.re)) := by simp [hz5]
  simp only [desc_dist] at t4'
  split_ifs with c3
  · refine ⟨k5.free, by linarith, k5.re, k5.lo, k5.hi, fun _ => c3, by linarith [k1.lo, k3.hi]⟩
  · refine ⟨k5.free, by linarith, k5.re, k5.lo, k5.hi, by simp, by linarith [k1.lo, k3.hi]⟩

/-- If the best route stays in the strip then the window is crossed. -/
lemma crawl_true {lo hi e : ℝ} {z : ℂ} (h : Ok S lo hi e z) (he : e ≤ z.re + 1) {Q : ℝ → ℝ}
    (hQ : ∀ s, z.re ≤ s → s ≤ e → lo ≤ Q s ∧ Q s ≤ hi)
    (hav : ∀ O ∈ S.obstacles, z.re ≤ O.left → O.left < e →
      ¬(O.bottom < Q O.left ∧ Q O.left < O.top)) :
    sure S (crawl lo hi e z) z fun b _ _ => b = true := by
  have hlh : lo ≤ hi := h.lo.trans h.hi
  have k1 := h.run (sub_nonneg.2 h.re) le_rfl
  have k2 := k1.climb (sub_nonneg.2 k1.hi) le_rfl
  have k3 := k2.run (sub_nonneg.2 k2.re) le_rfl
  have k4 := k3.desc (sub_nonneg.2 k3.lo) le_rfl
  have t1 := travel_nonneg (S := S) z (run (e - z.re))
  have t1' := travel_le (S := S) (o := run (e - z.re)) h.free (sub_nonneg.2 h.re)
  have st := run_stopped (S := S) (z := z) (l := e - z.re) h.free (sub_nonneg.2 h.re)
  simp only [crawl, sure]
  set z1 := S.go z (run (e - z.re)) with hz1
  have e1 : z1.re = z.re + S.travel z (run (e - z.re)) := by simp [hz1]
  split_ifs with c1
  · simp [sure]
  simp only [run_dist] at t1'
  obtain ⟨O, hO⟩ := st (lt_of_le_of_ne t1' fun hc => c1 (by linarith))
  have k1re : z1.re < e := lt_of_le_of_ne k1.re c1
  have q1 := hQ O.left (by linarith [hO.2.1]) (by linarith [hO.2.1])
  have q2 := hav O hO.1 (by linarith [hO.2.1]) (by linarith [hO.2.1])
  have ct := climb_travel hO (sub_nonneg.2 k1.hi)
  simp only [sure]
  set z2 := S.go z1 (climb (hi - z1.im)) with hz2
  have e2 : z2.re = z1.re := by simp [hz2]
  have i2 : z2.im = z1.im + min (hi - z1.im) (O.top - z1.im) := by rw [← ct]; simp [hz2]
  rcases le_or_gt O.top hi with hc | hc
  · rw [min_eq_right (by linarith)] at i2
    have := corner_run (S := S) (z := z2) (l := e - z2.re) hO.1 (by rw [e2, hO.2.1])
      (Or.inl (by linarith)) (by linarith) (by linarith)
    have : (S.go z2 (run (e - z2.re))).re = e := by rw [go_run_re, this]; ring
    rw [ite_eq_left this]
    simp [sure]
  · rw [min_eq_left (by linarith)] at i2
    have a2 : At S O z2 := ⟨hO.1, by rw [e2, hO.2.1], by linarith [hO.2.2.1, k1.hi], by linarith⟩
    rw [go_eq a2]
    rw [ite_eq_right (by rw [e2]; exact c1)]
    have hb : lo ≤ O.bottom := by
      by_contra hcc
      exact q2 ⟨by linarith, by linarith⟩
    have dt := desc_travel a2 (l := z2.im - lo) (by linarith)
    simp only [sure]
    set z4 := S.go z2 (desc (z2.im - lo)) with hz4
    have e4 : z4.re = z2.re := by simp [hz4]
    have i4 : z4.im = z2.im - min (z2.im - lo) (z2.im - O.bottom) := by rw [← dt]; simp [hz4]
    rw [min_eq_right (by linarith)] at i4
    have := corner_run (S := S) (z := z4) (l := e - z4.re) hO.1 (by rw [e4, e2, hO.2.1])
      (Or.inr (by linarith)) (by linarith) (by linarith)
    have : (S.go z4 (run (e - z4.re))).re = e := by rw [go_run_re, this]; ring
    rw [ite_eq_left this]
    simp [sure]

open Classical in
/-- Go to the cell `[lo, hi]`, moving up or down only along obstacles in the way. -/
noncomputable def goto (lo hi e : ℝ) : ℕ → ℂ → Prog Unit
  | 0, _ => .ret ()
  | f + 1, z =>
    if lo ≤ z.im ∧ z.im ≤ hi then .ret () else
      .move (run (e - z.re)) fun z1 =>
        if z1.re = e then .ret () else
          if z1.im < lo then
            .move (climb (lo - z1.im)) fun z2 =>
              if z2.im = lo then .ret () else
                .move (run (min 1 (e - z2.re))) fun z3 => goto lo hi e f z3
          else
            .move (desc (z1.im - hi)) fun z2 =>
              if z2.im = hi then .ret () else
                .move (run (min 1 (e - z2.re))) fun z3 => goto lo hi e f z3

/-- The distance to a cell. -/
noncomputable def gap (lo hi y : ℝ) : ℝ := max 0 (max (lo - y) (y - hi))

lemma goto_sure {lo hi e A D : ℝ} (hAl : A ≤ lo) (hlh : lo ≤ hi) (hhD : hi ≤ D) (f : ℕ) (z : ℂ)
    (h : Ok S A D e z) (hf : e - z.re ≤ f) :
    sure S (goto lo hi e f z) z fun _ w c => Ok S A D e w ∧ z.re ≤ w.re ∧
      (w.re = e ∨ (lo ≤ w.im ∧ w.im ≤ hi)) ∧ c ≤ w.re - z.re + gap lo hi z.im := by
  induction f generalizing z with
  | zero =>
    simp only [Nat.cast_zero] at hf
    exact ⟨h, le_rfl, Or.inl (by linarith [h.re]), by simp [gap]⟩
  | succ f ih =>
    have hg : 0 ≤ gap lo hi z.im := le_max_left _ _
    unfold goto
    split_ifs with c0
    · exact ⟨h, le_rfl, Or.inr c0, by simp [gap]⟩
    have k1 := h.run (sub_nonneg.2 h.re) le_rfl
    have t1 := travel_nonneg (S := S) z (run (e - z.re))
    have t1' := travel_le (S := S) (o := run (e - z.re)) h.free (sub_nonneg.2 h.re)
    have st := run_stopped (S := S) (z := z) (l := e - z.re) h.free (sub_nonneg.2 h.re)
    simp only [sure]
    set z1 := S.go z (run (e - z.re)) with hz1
    have e1 : z1.re = z.re + S.travel z (run (e - z.re)) := by simp [hz1]
    have i1 : z1.im = z.im := by simp [hz1]
    split_ifs with c1 c2
    · exact ⟨k1, by linarith, Or.inl c1, by linarith⟩
    · simp only [run_dist] at t1'
      obtain ⟨O, hO⟩ := st (lt_of_le_of_ne t1' fun hc => c1 (by linarith))
      have k1re : z1.re < e := lt_of_le_of_ne k1.re c1
      have k2 := k1.climb (l := lo - z1.im) (by linarith) (by linarith)
      have ct := climb_travel hO (l := lo - z1.im) (by linarith)
      have gz : gap lo hi z.im = lo - z1.im := by
        unfold gap; rw [max_eq_left (a := lo - z.im) (by linarith), max_eq_right (by linarith)]
        linarith
      simp only [sure]
      set z2 := S.go z1 (climb (lo - z1.im)) with hz2
      have e2 : z2.re = z1.re := by simp [hz2]
      have i2 : z2.im = z1.im + S.travel z1 (climb (lo - z1.im)) := by simp [hz2]
      split_ifs with c3
      · refine ⟨k2, by linarith, Or.inr ⟨c3.ge, by linarith⟩, by linarith⟩
      have htop : O.top - z1.im < lo - z1.im := by
        by_contra hc
        rw [min_eq_left (by linarith)] at ct
        exact c3 (by linarith)
      rw [min_eq_right htop.le] at ct
      have cr := corner_run (S := S) (z := z2) (l := min 1 (e - z2.re)) hO.1 (by rw [e2, hO.2.1])
        (Or.inl (by linarith)) (le_min zero_le_one (by linarith)) (min_le_left _ _)
      have k3 := k2.run (l := min 1 (e - z2.re)) (le_min zero_le_one (by linarith))
        (min_le_right _ _)
      simp only [sure]
      set z3 := S.go z2 (run (min 1 (e - z2.re))) with hz3
      have e3 : z3.re = z2.re + min 1 (e - z2.re) := by rw [← cr]; simp [hz3]
      have i3 : z3.im = z2.im := by simp [hz3]
      have hmin : 0 ≤ min 1 (e - z2.re) := le_min zero_le_one (by linarith)
      have hf3 : e - z3.re ≤ f := by
        push_cast at hf
        rcases min_cases 1 (e - z2.re) with hm | hm
        · rw [e3, hm.1]; linarith
        · rw [e3, hm.1]; have : (0 : ℝ) ≤ f := f.cast_nonneg
          linarith
      refine sure_mono (ih z3 k3 hf3) ?_
      rintro _ w c ⟨a1, a2, a3, a4⟩
      have gz3 : gap lo hi z3.im = lo - z3.im := by
        unfold gap; rw [max_eq_left (a := lo - z3.im) (by linarith), max_eq_right (by linarith)]
      refine ⟨a1, by linarith, a3, ?_⟩
      rw [cr]
      linarith
    · simp only [run_dist] at t1'
      obtain ⟨O, hO⟩ := st (lt_of_le_of_ne t1' fun hc => c1 (by linarith))
      have k1re : z1.re < e := lt_of_le_of_ne k1.re c1
      have c2' : hi < z1.im := by
        by_contra hc
        exact c0 ⟨by linarith, by linarith⟩
      have k2 := k1.desc (l := z1.im - hi) (by linarith) (by linarith)
      have ct := desc_travel hO (l := z1.im - hi) (by linarith)
      have gz : gap lo hi z.im = z1.im - hi := by
        unfold gap; rw [max_eq_right (a := lo - z.im) (by linarith), max_eq_right (by linarith)]
        linarith
      simp only [sure]
      set z2 := S.go z1 (desc (z1.im - hi)) with hz2
      have e2 : z2.re = z1.re := by simp [hz2]
      have i2 : z2.im = z1.im - S.travel z1 (desc (z1.im - hi)) := by simp [hz2]
      split_ifs with c3
      · refine ⟨k2, by linarith, Or.inr ⟨by linarith, c3.le⟩, by linarith⟩
      have htop : z1.im - O.bottom < z1.im - hi := by
        by_contra hc
        rw [min_eq_left (by linarith)] at ct
        exact c3 (by linarith)
      rw [min_eq_right htop.le] at ct
      have cr := corner_run (S := S) (z := z2) (l := min 1 (e - z2.re)) hO.1 (by rw [e2, hO.2.1])
        (Or.inr (by linarith)) (le_min zero_le_one (by linarith)) (min_le_left _ _)
      have k3 := k2.run (l := min 1 (e - z2.re)) (le_min zero_le_one (by linarith))
        (min_le_right _ _)
      simp only [sure]
      set z3 := S.go z2 (run (min 1 (e - z2.re))) with hz3
      have e3 : z3.re = z2.re + min 1 (e - z2.re) := by rw [← cr]; simp [hz3]
      have i3 : z3.im = z2.im := by simp [hz3]
      have hmin : 0 ≤ min 1 (e - z2.re) := le_min zero_le_one (by linarith)
      have hf3 : e - z3.re ≤ f := by
        push_cast at hf
        rcases min_cases 1 (e - z2.re) with hm | hm
        · rw [e3, hm.1]; linarith
        · rw [e3, hm.1]; have : (0 : ℝ) ≤ f := f.cast_nonneg
          linarith
      refine sure_mono (ih z3 k3 hf3) ?_
      rintro _ w c ⟨a1, a2, a3, a4⟩
      have gz3 : gap lo hi z3.im = z3.im - hi := by
        unfold gap; rw [max_eq_right (a := lo - z3.im) (by linarith), max_eq_right (by linarith)]
      refine ⟨a1, by linarith, a3, ?_⟩
      rw [cr]
      linarith

end RobotWall
