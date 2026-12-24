import conjectures.angular_resolution.LocalLemma
import conjectures.angular_resolution.Colouring

/-!
Families of rare events, and the local lemma for several families at once.
-/

open Finset Function

namespace AngRes

universe u w

open Classical in
/-- The indicator of a proposition. -/
noncomputable def I (p : Prop) : ℝ := if p then 1 else 0

theorem I_nonneg (p : Prop) : 0 ≤ I p := by unfold I; split_ifs <;> norm_num
theorem I_le_one (p : Prop) : I p ≤ 1 := by unfold I; split_ifs <;> norm_num
theorem I_true {p : Prop} (h : p) : I p = 1 := by unfold I; rw [ite_eq_left h]
theorem I_false {p : Prop} (h : ¬ p) : I p = 0 := by unfold I; rw [ite_eq_right h]
theorem I_and (p q : Prop) : I (p ∧ q) = I p * I q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [I, hp, hq]
theorem I_congr {p q : Prop} (h : p ↔ q) : I p = I q := by rw [propext h]

/-- A family of events with their probabilities. -/
structure Fam (V : Type u) (Ω : Type w) [Fintype V] [DecidableEq V] [Fintype Ω] where
  /-- the names of the events -/
  ι : Type u
  /-- finitely many -/
  fin : Fintype ι
  /-- the points an event looks at -/
  supp : ι → Finset V
  /-- the event -/
  bad : ι → (V → Ω) → Prop
  /-- a bound for its probability -/
  P : ι → ℝ
  dep : ∀ i (f g : V → Ω), (∀ v ∈ supp i, f v = g v) → bad i f → bad i g
  ne : ∀ i, (supp i).Nonempty
  hP : ∀ i, ∑ f : V → Ω, I (bad i f) ≤ P i * Fintype.card (V → Ω)

variable {V : Type u} {Ω : Type w} [Fintype V] [DecidableEq V] [Fintype Ω]

attribute [instance] Fam.fin

/-- The weight of the events that look at `v`. -/
noncomputable def Fam.load (F : Fam V Ω) (v : V) : ℝ :=
  ∑ i, if v ∈ F.supp i then F.P i * 2 ^ #(F.supp i) else 0

/-- Two families together. -/
def Fam.add (F G : Fam V Ω) : Fam V Ω where
  ι := F.ι ⊕ G.ι
  fin := inferInstance
  supp := Sum.elim F.supp G.supp
  bad := Sum.elim F.bad G.bad
  P := Sum.elim F.P G.P
  dep := by rintro (i | i) f g h; exacts [F.dep i f g h, G.dep i f g h]
  ne := by rintro (i | i); exacts [F.ne i, G.ne i]
  hP := by rintro (i | i); exacts [F.hP i, G.hP i]

theorem Fam.load_add (F G : Fam V Ω) (v : V) : (F.add G).load v = F.load v + G.load v :=
  Fintype.sum_sum_type _

theorem Fam.avoid [Nonempty Ω] (F : Fam V Ω) (h : ∀ v, F.load v ≤ 1) :
    ∃ f : V → Ω, ∀ i, ¬ F.bad i f := by
  classical
  refine local_lemma F.supp F.bad F.P F.dep F.ne ?_ ?_
  · intro i
    have := F.hP i
    unfold I at this
    rw [Finset.sum_boole] at this
    convert this
  · intro v
    rw [Finset.sum_filter]; exact h v

/-- A family of events of one kind, over those names that satisfy `cond`. -/
noncomputable def Fam.mk' (ι : Type u) [Fintype ι] (cond : ι → Prop) (supp : ι → Finset V)
    (bad : ι → (V → Ω) → Prop) (p : ℝ)
    (dep : ∀ i (f g : V → Ω), (∀ v ∈ supp i, f v = g v) → bad i f → bad i g)
    (ne : ∀ i, (supp i).Nonempty)
    (hP : ∀ i, cond i → ∑ f : V → Ω, I (bad i f) ≤ p * Fintype.card (V → Ω)) : Fam V Ω where
  ι := ι
  fin := inferInstance
  supp := supp
  bad := fun i f => cond i ∧ bad i f
  P := fun i => I (cond i) * p
  dep := fun i f g h hb => ⟨hb.1, dep i f g h hb.2⟩
  ne := ne
  hP := by
    intro i
    by_cases h : cond i
    · rw [I_true h, one_mul]
      refine le_trans (le_of_eq ?_) (hP i h)
      exact Finset.sum_congr rfl fun f _ => I_congr ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩
    · rw [I_false h, zero_mul, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun f _ => I_false fun h' => h h'.1)

theorem Fam.load_mk' (ι : Type u) [Fintype ι] (cond : ι → Prop) (supp : ι → Finset V)
    (bad : ι → (V → Ω) → Prop) (p : ℝ) (dep) (ne) (hP) (hp : 0 ≤ p) (s : ℕ)
    (hs : ∀ i, cond i → #(supp i) ≤ s) (v : V) (M : ℝ)
    (hM : ∀ S : Finset ι, (∀ i ∈ S, cond i ∧ v ∈ supp i) → (#S : ℝ) ≤ M) :
    (Fam.mk' (Ω := Ω) ι cond supp bad p dep ne hP).load v ≤ M * (p * 2 ^ s) := by
  classical
  change (∑ i : ι, if v ∈ supp i then I (cond i) * p * 2 ^ #(supp i) else 0) ≤ _
  have h1 : ∀ i : ι, (if v ∈ supp i then I (cond i) * p * 2 ^ #(supp i) else 0) ≤
      if cond i ∧ v ∈ supp i then p * 2 ^ s else 0 := by
    intro i
    by_cases hv : v ∈ supp i
    · by_cases hc : cond i
      · rw [ite_eq_left hv, ite_eq_left ⟨hc, hv⟩, I_true hc, one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hs i hc)) hp
      · rw [ite_eq_left hv, ite_eq_right (fun h => hc h.1), I_false hc]; simp
    · rw [ite_eq_right hv, ite_eq_right (fun h => hv h.2)]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact hM _ (by simp)

/-- One point at a time: to bound a sum over all assignments, average over the place of `u`. -/
theorem sum_le_step [Nonempty Ω] (u : V) (φ ψ : (V → Ω) → ℝ)
    (h : ∀ f, ∑ ω : Ω, φ (update f u ω) ≤ Fintype.card Ω * ψ f) :
    ∑ f : V → Ω, φ f ≤ ∑ f : V → Ω, ψ f := by
  have hq : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hq
  rw [← sum_update u, Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => h f

end AngRes
