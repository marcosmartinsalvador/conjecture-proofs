import conjectures.robot_wall_problem.Expect

/-! From an infinite list of stages to a robot. -/

namespace RobotWall

open Finset

section pmf

variable {α β : Type*}

/-- Expected value of a nonnegative function. -/
noncomputable def pe (p : PMF α) (f : α → ENNReal) : ENNReal := ∑' a, p a * f a

lemma pe_pure (a : α) (f : α → ENNReal) : pe (PMF.pure a) f = f a := by
  unfold pe
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma pe_bind (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pe (p.bind q) f = pe p fun a => pe (q a) f := by
  unfold pe
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring

lemma pe_map (p : PMF α) (g : α → β) (f : β → ENNReal) : pe (p.map g) f = pe p fun a => f (g a) := by
  unfold PMF.map
  rw [pe_bind]
  simp only [Function.comp, pe_pure]

lemma pe_mono (p : PMF α) {f g : α → ENNReal} (h : ∀ a, f a ≤ g a) : pe p f ≤ pe p g :=
  tsum_le_tsum fun a => mul_le_mul_right (h a) _

end pmf

/-- The coin with the given weights. -/
noncomputable def W.pmf {m : ℕ} (p : W m) : PMF (Fin m) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => p.nonneg i, p.sum, ENNReal.ofReal_one])

lemma pe_pmf {m : ℕ} (p : W m) (f : Fin m → ENNReal) :
    pe p.pmf f = ∑ i, ENNReal.ofReal (p.val i) * f i := by
  unfold pe; rw [tsum_fintype]; rfl

/-- The robot that plays the stages `st 0, st 1, ...`, each from where the last one stopped. It remembers the
number of the stage, its own position, and what is left of the program. -/
noncomputable def rob (st : ℕ → ℂ → Prog Bool) : Robot where
  Memory := ℕ × ℂ × Prog Bool
  start := (0, 0, st 0 0)
  next q := match q with
    | (i, z, .ret _) => PMF.pure (run 0, fun _ => (i + 1, z, st (i + 1) z))
    | (i, z, .move o k) => PMF.pure (o, fun t => (i, z + t * o.dir.vec, k (z + t * o.dir.vec)))
    | (i, z, .flip p k) => p.pmf.map fun j => (run 0, fun _ => (i, z, k j))

section iter

variable (R : Robot) (S : Scene) (n : ℝ)

/-- `k` commands from any situation. -/
noncomputable def iter : ℕ → Config R.Memory → PMF (Config R.Memory)
  | 0, c => PMF.pure c
  | k + 1, c => (R.step S n c).bind (iter k)

lemma iter_succ' (k : ℕ) (c : Config R.Memory) :
    iter R S n (k + 1) c = (iter R S n k c).bind (R.step S n) := by
  induction k generalizing c with
  | zero => simp only [iter, PMF.pure_bind]; exact PMF.bind_pure _
  | succ k ih =>
    rw [iter]
    conv_rhs => rw [iter, PMF.bind_bind]
    congr 1; funext c'; exact ih c'

lemma run_eq_iter (k : ℕ) : R.run S n k = iter R S n k ⟨0, R.start, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ', ← ih]; rfl

/-- Expected value after `k` commands. -/
noncomputable def ev (k : ℕ) (c : Config R.Memory) (f : Config R.Memory → ENNReal) : ENNReal :=
  pe (iter R S n k c) f

lemma ev_zero (c : Config R.Memory) (f : Config R.Memory → ENNReal) : ev R S n 0 c f = f c :=
  pe_pure _ _

lemma ev_wall (k : ℕ) {c : Config R.Memory} (h : n ≤ c.pos.re) (f : Config R.Memory → ENNReal) :
    ev R S n (k + 1) c f = ev R S n k c f := by
  unfold ev
  rw [iter, pe_bind]
  unfold Robot.step
  rw [ite_eq_left h, pe_pure]

lemma ev_succ (k : ℕ) {c : Config R.Memory} (h : ¬ n ≤ c.pos.re) (f : Config R.Memory → ENNReal) :
    ev R S n (k + 1) c f = pe (R.next c.memory) fun a => ev R S n k
      { pos := c.pos + S.travel c.pos a.1 * a.1.dir.vec
        memory := a.2 (S.travel c.pos a.1)
        length := c.length + S.travel c.pos a.1 } f := by
  unfold ev
  rw [iter, pe_bind]
  unfold Robot.step
  rw [ite_eq_right h, pe_map]

open Classical in
/-- Not at the wall. -/
noncomputable def miss (c : Config R.Memory) : ENNReal := if n ≤ c.pos.re then 0 else 1

lemma miss_antitone (c : Config R.Memory) :
    Antitone fun k => ev R S n k c (miss R n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k generalizing c with
  | zero =>
    by_cases h : n ≤ c.pos.re
    · rw [ev_wall R S n 0 h]
    · rw [ev_zero]
      have : miss R n c = 1 := by unfold miss; rw [ite_eq_right h]
      rw [this]
      unfold ev pe
      calc _ ≤ ∑' a, iter R S n (0 + 1) c a * 1 := by
            refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
            unfold miss; split_ifs <;> simp
        _ = 1 := by simp [PMF.tsum_coe]
  | succ k ih =>
    by_cases h : n ≤ c.pos.re
    · rw [ev_wall R S n (k + 1) h]
    · rw [ev_succ R S n (k + 1) h, ev_succ R S n k h]
      exact pe_mono _ fun a => ih _

end iter

lemma travel_zero {S : Scene} {z : ℂ} (hz : z ∈ S.free) : S.travel z (run 0) = 0 :=
  le_antisymm (by simpa using travel_le (S := S) (o := run 0) hz le_rfl) (travel_nonneg _ _)

/-- Expected value of a function that also sees the distance travelled. -/
noncomputable def exc (S : Scene) {α : Type} : Prog α → ℂ → (α → ℂ → ℝ → ℝ) → ℝ
  | .ret a, z, f => f a z 0
  | .move o g, z, f => exc S (g (S.go z o)) (S.go z o) fun a w c => f a w (S.travel z o + c)
  | .flip p g, z, f => ∑ i, p.val i * exc S (g i) z f

variable {S : Scene}

lemma exc_le_ex {α : Type} {P : Prog α} {z : ℂ} {φ : α → ℂ → ℝ → Prop} {f : α → ℂ → ℝ → ℝ}
    {g : α → ℂ → ℝ} (h : sure S P z φ) (hfg : ∀ a w c, φ a w c → f a w c ≤ g a w) :
    exc S P z f ≤ ex S P z g := by
  induction P generalizing z φ f with
  | ret a => exact hfg _ _ _ h
  | move o k ih => exact ih _ h fun a w c hh => hfg _ _ _ hh
  | flip p k ih =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (h i) hfg) (p.nonneg i)

lemma le_exc {α : Type} {P : Prog α} {z : ℂ} {φ : α → ℂ → ℝ → Prop} {f : α → ℂ → ℝ → ℝ}
    {b : ℝ} (h : sure S P z φ) (hfg : ∀ a w c, φ a w c → b ≤ f a w c) :
    b ≤ exc S P z f := by
  induction P generalizing z φ f with
  | ret a => exact hfg _ _ _ h
  | move o k ih => exact ih _ h fun a w c hh => hfg _ _ _ hh
  | flip p k ih =>
    calc b = ∑ i, p.val i * b := by rw [← sum_mul, p.sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ih i (h i) hfg) (p.nonneg i)

lemma exc_const_add {α : Type} (P : Prog α) (z : ℂ) (b : ℝ) (f : α → ℂ → ℝ → ℝ) :
    exc S P z (fun a w c => b + f a w c) = b + exc S P z f := by
  induction P generalizing z f with
  | ret a => rfl
  | move o k ih => exact ih _ _ _
  | flip p k ih => simp only [exc, ih, mul_add, sum_add_distrib, ← sum_mul, p.sum, one_mul]

lemma sure_nonneg {α : Type} (P : Prog α) (z : ℂ) : sure S P z fun _ _ c => 0 ≤ c := by
  induction P generalizing z with
  | ret _ => exact le_rfl
  | move o k ih =>
    have h : sure S (k (S.go z o)) (S.go z o) fun _ _ c => 0 ≤ S.travel z o + c :=
      sure_mono (ih _ _) fun a w c h => add_nonneg (travel_nonneg _ _) h
    exact h
  | flip p k ih => exact fun i => ih i z

/-- What is needed of the stages: `V i` is where stage `i` may start, `G i` bounds what is still to come. -/
structure Stages (S : Scene) (n : ℝ) (st : ℕ → ℂ → Prog Bool) (V : ℕ → ℂ → Prop)
    (G : ℕ → ℂ → ℝ) : Prop where
  free : ∀ i z, V i z → z ∈ S.free
  surely : ∀ i z, V i z → sure S (st i z) z fun b w _ => V (i + 1) w ∧ (b = true → n ≤ w.re)
  G0 : ∀ i z, V i z → 0 ≤ G i z
  bound : ∀ i z, V i z → exc S (st i z) z (fun b w c => c + if b then 0 else G (i + 1) w) ≤ G i z

variable {n : ℝ} {st : ℕ → ℂ → Prog Bool} {V : ℕ → ℂ → Prop} {G : ℕ → ℂ → ℝ}

lemma length_le (h : Stages S n st V G) (k i : ℕ) (z : ℂ) (P : Prog Bool) (l : ℝ) (hl : 0 ≤ l)
    (hz : z ∈ S.free) (hP : sure S P z fun b w _ => V (i + 1) w ∧ (b = true → n ≤ w.re)) :
    ev (rob st) S n k ⟨z, (i, z, P), l⟩ (fun c => ENNReal.ofReal c.length) ≤
      ENNReal.ofReal (exc S P z fun b w c => l + (c + if b then 0 else G (i + 1) w)) := by
  induction k generalizing i z P l with
  | zero =>
    rw [ev_zero]
    refine ENNReal.ofReal_le_ofReal (le_exc (sure_and hP (sure_nonneg P z)) ?_)
    rintro b w c ⟨⟨h1, _⟩, h2⟩
    have := h.G0 _ _ h1
    split_ifs <;> simp <;> linarith
  | succ k ih =>
    by_cases hw : n ≤ z.re
    · rw [ev_wall _ _ _ _ hw]; exact ih i z P l hl hz hP
    rw [ev_succ _ _ _ _ hw]
    cases P with
    | ret b =>
      have hb : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hP.2 rfl) hw
      subst hb
      have hV := hP.1
      simp only [rob, pe_pure]
      rw [travel_zero hz]
      have := ih (i + 1) z (st (i + 1) z) l hl hz (h.surely _ _ hV)
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [exc_const_add]
      simp only [exc]
      have := h.bound _ _ hV
      simp; linarith
    | move o g =>
      simp only [rob, pe_pure]
      have hz' : S.go z o ∈ S.free ∨ ¬ S.go z o ∈ S.free := em _
      have ht := travel_nonneg (S := S) z o
      by_cases ho : 0 ≤ o.dist
      · have := ih i (S.go z o) (g (S.go z o)) (l + S.travel z o) (by linarith) (go_free hz ho) hP
        refine this.trans (le_of_eq ?_)
        congr 1
        simp only [exc]
        congr 1; funext a w c; ring
      · have h0 : S.travel z o = 0 := by
          refine le_antisymm (travel_le_of (fun s hs => ?_) le_rfl) ht
          exact absurd (hs.1.trans hs.2.1) ho
        have hgo : S.go z o = z := by unfold Scene.go; rw [h0]; simp
        have := ih i (S.go z o) (g (S.go z o)) (l + S.travel z o) (by linarith)
          (by rw [hgo]; exact hz) hP
        refine this.trans (le_of_eq ?_)
        congr 1
        simp only [exc]
        congr 1; funext a w c; ring
    | flip p g =>
      simp only [rob, pe_map]
      rw [travel_zero hz, pe_pmf]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hnn : ∀ j, 0 ≤ exc S (g j) z fun b w c => l + (c + if b then 0 else G (i + 1) w) := by
        intro j
        refine le_exc (sure_and (hP j) (sure_nonneg (g j) z)) ?_
        rintro b w c ⟨⟨h1, _⟩, h2⟩
        have := h.G0 _ _ h1
        split_ifs <;> linarith
      simp only [exc]
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (p.nonneg j) (hnn j)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.ofReal_mul (p.nonneg j)]
      exact mul_le_mul_right (ih i z (g j) l hl hz (hP j)) _

lemma miss_le (i : ℕ) (a : ENNReal)
    (ha : ∀ w, V (i + 1) w → ∀ l, ∃ k, ev (rob st) S n k ⟨w, (i + 1, w, st (i + 1) w), l⟩
      (miss (rob st) n) ≤ a) (P : Prog Bool) (z : ℂ) (l : ℝ) (hz : z ∈ S.free)
    (hP : sure S P z fun b w _ => V (i + 1) w ∧ (b = true → n ≤ w.re)) :
    ∃ k, ev (rob st) S n k ⟨z, (i, z, P), l⟩ (miss (rob st) n) ≤
      ENNReal.ofReal (ex S P z bad) * a := by
  induction P generalizing z l with
  | ret b =>
    by_cases hw : n ≤ z.re
    · exact ⟨0, by rw [ev_zero]; simp [miss, hw]⟩
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (hP.2 rfl) hw
    subst hb
    obtain ⟨k, hk⟩ := ha z hP.1 l
    refine ⟨k + 1, ?_⟩
    rw [ev_succ _ _ _ _ hw]
    simp only [rob, pe_pure]
    rw [travel_zero hz]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    refine hk.trans ?_
    simp [ex, bad]
  | move o g ih =>
    by_cases hw : n ≤ z.re
    · exact ⟨0, by rw [ev_zero]; simp [miss, hw]⟩
    have hgo : S.go z o ∈ S.free := by
      by_cases ho : 0 ≤ o.dist
      · exact go_free hz ho
      · have h0 : S.travel z o = 0 := by
          refine le_antisymm (travel_le_of (fun s hs => ?_) le_rfl) (travel_nonneg _ _)
          exact absurd (hs.1.trans hs.2.1) ho
        have hgo : S.go z o = z := by unfold Scene.go; rw [h0]; simp
        rw [hgo]; exact hz
    obtain ⟨k, hk⟩ := ih (S.go z o) (S.go z o) (l + S.travel z o) hgo hP
    refine ⟨k + 1, ?_⟩
    rw [ev_succ _ _ _ _ hw]
    simp only [rob, pe_pure]
    exact hk
  | flip p g ih =>
    by_cases hw : n ≤ z.re
    · exact ⟨0, by rw [ev_zero]; simp [miss, hw]⟩
    choose k hk using fun j => ih j z l hz (hP j)
    refine ⟨univ.sup k + 1, ?_⟩
    rw [ev_succ _ _ _ _ hw]
    simp only [rob, pe_map]
    rw [travel_zero hz, pe_pmf]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    simp only [ex]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (p.nonneg j) (ex_bad_nonneg _ _),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ENNReal.ofReal_mul (p.nonneg j), mul_assoc]
    refine mul_le_mul_right (le_trans ?_ (hk j)) _
    exact miss_antitone (rob st) S n _ (le_sup (f := k) (mem_univ j))

end RobotWall
