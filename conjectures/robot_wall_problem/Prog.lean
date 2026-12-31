import conjectures.robot_wall_problem.Statement

/-! Programs of the robot as trees, their expected values and their sure properties. -/

namespace RobotWall

/-- The least weight of a cell. -/
noncomputable def del (m : ℕ) : ℝ := 1 / (128 * (m : ℝ) ^ 2)

lemma del_nonneg (m : ℕ) : 0 ≤ del m := by unfold del; positivity

/-- A probability vector on `m` cells, no weight below `del m`. -/
structure W (m : ℕ) where
  val : Fin m → ℝ
  low : ∀ j, del m ≤ val j
  sum : ∑ j, val j = 1

lemma W.nonneg {m : ℕ} (p : W m) (j : Fin m) : 0 ≤ p.val j := (del_nonneg m).trans (p.low j)

/-- A program: a tree of commands and coin flips. After a command it goes on from the new position. -/
inductive Prog (α : Type) : Type
  | ret (a : α) : Prog α
  | move (o : Command) (k : ℂ → Prog α) : Prog α
  | flip {m : ℕ} (p : W m) (k : Fin m → Prog α) : Prog α

variable {α β : Type}

/-- One program after another; `z` is the position at the start. -/
def Prog.bind : Prog α → ℂ → (α → ℂ → Prog β) → Prog β
  | .ret a, z, k => k a z
  | .move o g, _, k => .move o fun z' => (g z').bind z' k
  | .flip p g, z, k => .flip p fun i => (g i).bind z k

/-- The position after a command. -/
noncomputable def Scene.go (S : Scene) (z : ℂ) (o : Command) : ℂ := z + S.travel z o * o.dir.vec

/-- The expected value of `f (result, final position)`. -/
noncomputable def ex (S : Scene) : Prog α → ℂ → (α → ℂ → ℝ) → ℝ
  | .ret a, z, f => f a z
  | .move o g, z, f => ex S (g (S.go z o)) (S.go z o) f
  | .flip p g, z, f => ∑ i, p.val i * ex S (g i) z f

/-- `φ (result, final position, distance travelled)` holds whatever the coins say. -/
def sure (S : Scene) : Prog α → ℂ → (α → ℂ → ℝ → Prop) → Prop
  | .ret a, z, φ => φ a z 0
  | .move o g, z, φ => sure S (g (S.go z o)) (S.go z o) fun a w c => φ a w (S.travel z o + c)
  | .flip _ g, z, φ => ∀ i, sure S (g i) z φ

variable {S : Scene}

lemma ex_bind (P : Prog α) (k : α → ℂ → Prog β) (z : ℂ) (f : β → ℂ → ℝ) :
    ex S (P.bind z k) z f = ex S P z fun a w => ex S (k a w) w f := by
  induction P generalizing z with
  | ret a => rfl
  | move o g ih => simp only [Prog.bind, ex]; exact ih _ _
  | flip p g ih => simp only [Prog.bind, ex, ih]

lemma sure_bind (P : Prog α) (k : α → ℂ → Prog β) (z : ℂ) (φ : β → ℂ → ℝ → Prop) :
    sure S (P.bind z k) z φ ↔
      sure S P z fun a w c => sure S (k a w) w fun b v d => φ b v (c + d) := by
  induction P generalizing z φ with
  | ret a => simp [Prog.bind, sure]
  | move o g ih => simp only [Prog.bind, sure, ih, add_assoc]
  | flip p g ih => simp only [Prog.bind, sure, ih]

lemma sure_mono {P : Prog α} {z : ℂ} {φ ψ : α → ℂ → ℝ → Prop} (h : sure S P z φ)
    (hφ : ∀ a w c, φ a w c → ψ a w c) : sure S P z ψ := by
  induction P generalizing z φ ψ with
  | ret a => exact hφ _ _ _ h
  | move o g ih => exact ih _ h fun a w c => hφ _ _ _
  | flip p g ih => exact fun i => ih i (h i) hφ

lemma sure_and {P : Prog α} {z : ℂ} {φ ψ : α → ℂ → ℝ → Prop} (h : sure S P z φ)
    (h' : sure S P z ψ) : sure S P z fun a w c => φ a w c ∧ ψ a w c := by
  induction P generalizing z φ ψ with
  | ret a => exact ⟨h, h'⟩
  | move o g ih => exact ih _ h h'
  | flip p g ih => exact fun i => ih i (h i) (h' i)

lemma ex_mono {P : Prog α} {z : ℂ} {φ : α → ℂ → ℝ → Prop} {f g : α → ℂ → ℝ} (h : sure S P z φ)
    (hfg : ∀ a w c, φ a w c → f a w ≤ g a w) : ex S P z f ≤ ex S P z g := by
  induction P generalizing z φ with
  | ret a => exact hfg _ _ _ h
  | move o k ih => exact ih _ h fun a w c => hfg _ _ _
  | flip p k ih =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (h i) hfg) (p.nonneg i)

lemma ex_const (P : Prog α) (z : ℂ) (a : ℝ) : ex S P z (fun _ _ => a) = a := by
  induction P generalizing z with
  | ret _ => rfl
  | move o k ih => exact ih _ _
  | flip p k ih => simp only [ex, ih, ← Finset.sum_mul, p.sum, one_mul]

lemma ex_add (P : Prog α) (z : ℂ) (f g : α → ℂ → ℝ) :
    ex S P z (fun a w => f a w + g a w) = ex S P z f + ex S P z g := by
  induction P generalizing z with
  | ret _ => rfl
  | move o k ih => exact ih _ _
  | flip p k ih => simp only [ex, ih, mul_add, Finset.sum_add_distrib]

lemma ex_mul (P : Prog α) (z : ℂ) (b : ℝ) (f : α → ℂ → ℝ) :
    ex S P z (fun a w => b * f a w) = b * ex S P z f := by
  induction P generalizing z with
  | ret _ => rfl
  | move o k ih => exact ih _ _
  | flip p k ih =>
    simp only [ex, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma sure_true (P : Prog α) (z : ℂ) : sure S P z fun _ _ _ => True := by
  induction P generalizing z with
  | ret _ => trivial
  | move o k ih => exact ih _ _
  | flip p k ih => exact fun i => ih i z

/-- An upper bound that is linear in the probability of an event. -/
lemma ex_le_linear {P : Prog α} {z : ℂ} {φ : α → ℂ → ℝ → Prop} {f g : α → ℂ → ℝ} {a b : ℝ}
    (h : sure S P z φ) (hf : ∀ r w c, φ r w c → f r w ≤ a + b * g r w) :
    ex S P z f ≤ a + b * ex S P z g := by
  refine (ex_mono h hf).trans (le_of_eq ?_)
  rw [ex_add P z (fun _ _ => a) (fun r w => b * g r w), ex_const, ex_mul]

end RobotWall
