import conjectures.tripartite_odd.Vec

/-!
# Realised vectors and packets (PROOF.md, section 5)

`Real σ m L D`: there is a finite family of closed words of length `L` on the labels
`Lab m`, each without a repeated label and turning, whose edge vectors add up to `D` on
every pair of labels in different parts.
-/

open Finset

namespace TripartiteOdd

/-- A table of closed walks on types with the same number of sides on every pair of types
of each pair of parts. -/
structure PTab (σ : Ty → Ty → Bool) (L V : ℕ) (c : Fin 3 → ℕ) {n : ℕ}
    (T : Fin n → ℕ → Ty) : Prop where
  per : ∀ j, Per L (T j)
  turn : ∀ j, Turning tp σ (T j)
  visits : ∀ j x, vis L (T j) x ≤ V
  count : ∀ a b, tp a ≠ tp b → ∑ j, ecnt L (T j) a b = c (pairIdx a b)

/-- The vector that is constant on each pair of parts. -/
def Uv {m : ℕ} (c : Fin 3 → ℕ) : Lab m → Lab m → ℤ :=
  fun x y => if lp x = lp y then 0 else (c (pairIdx x.1 y.1) : ℤ)

def Real (σ : Ty → Ty → Bool) (m L : ℕ) [NeZero m] (D : Lab m → Lab m → ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℕ → Lab m),
    (∀ k, Per L (w k)) ∧ (∀ k i j, i < L → j < L → w k i = w k j → i = j) ∧
    (∀ k, Turning lp (lsig σ) (w k)) ∧
    ∀ g h, lp g ≠ lp h → ∑ k, (ecnt L (w k) g h : ℤ) = D g h

section real

variable {σ : Ty → Ty → Bool} {m L : ℕ} [NeZero m]

theorem Real.zero : Real σ m L (fun _ _ => 0) := by
  refine ⟨Empty, inferInstance, fun e => e.elim, fun k => k.elim, fun k => k.elim,
    fun k => k.elim, fun g h _ => ?_⟩
  simp

/-- Only the values on pairs of labels in different parts matter. -/
theorem Real.congr {D D' : Lab m → Lab m → ℤ} (h : Real σ m L D)
    (hD : ∀ x y, lp x ≠ lp y → D' x y = D x y) : Real σ m L D' := by
  obtain ⟨ι, hι, w, hper, hinj, hturn, hcount⟩ := h
  exact ⟨ι, hι, w, hper, hinj, hturn, fun g h hgh => (hcount g h hgh).trans (hD g h hgh).symm⟩

theorem Real.add {D D' : Lab m → Lab m → ℤ} (h : Real σ m L D) (h' : Real σ m L D') :
    Real σ m L (fun x y => D x y + D' x y) := by
  obtain ⟨ι, hι, w, hper, hinj, hturn, hcount⟩ := h
  obtain ⟨ι', hι', w', hper', hinj', hturn', hcount'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim w w', ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hper k
    · exact hper' k
  · rintro (k | k)
    · exact hinj k
    · exact hinj' k
  · rintro (k | k)
    · exact hturn k
    · exact hturn' k
  · intro g h hgh
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact congrArg₂ (· + ·) (hcount g h hgh) (hcount' g h hgh)

theorem Real.nsmul {D : Lab m → Lab m → ℤ} (h : Real σ m L D) (n : ℕ) :
    Real σ m L (fun x y => (n : ℤ) * D x y) := by
  induction n with
  | zero => exact Real.congr Real.zero (fun x y _ => by simp)
  | succ n ih =>
    exact Real.congr (Real.add ih h) (fun x y _ => by push_cast; ring)

theorem Real.sum {ι : Type} (s : Finset ι) (f : ι → Lab m → Lab m → ℤ)
    (h : ∀ i ∈ s, Real σ m L (f i)) : Real σ m L (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Real.congr Real.zero (fun x y _ => by simp)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact Real.congr (Real.add h1 h2) (fun x y _ => by rw [Finset.sum_insert ha])

theorem real_word (w : ℕ → Lab m) (hp : Per L w)
    (hi : ∀ i j, i < L → j < L → w i = w j → i = j) (ht : Turning lp (lsig σ) w) :
    Real σ m L (cntZ L w) := by
  refine ⟨Unit, inferInstance, fun _ => w, fun _ => hp, fun _ => hi, fun _ => ht, ?_⟩
  intro g h _
  simp [cntZ]

/-- A lift of a turning walk is a turning word. -/
theorem lift_turning {e : ℕ → Ty} {w : ℕ → Lab m} (hw : IsLift m L e w)
    (ht : Turning tp σ e) : Turning lp (lsig σ) w := by
  intro i
  have := ht i
  simp only [lp, lsig, hw.2.1]
  exact this

private theorem pk_sh_zero (x : Lab m) : sh (0 : ZMod m) 0 x = x := by
  have h : ∀ j : Fin 3, (![(0 : ZMod m), 0, 0] : Fin 3 → ZMod m) j = 0 := by
    intro j; fin_cases j <;> rfl
  simp only [sh, add_zero]
  rw [h, add_zero]

/-- The full packet built on a family of lifts of the walks of a uniform table. -/
private theorem pk_family {V n : ℕ} {c : Fin 3 → ℕ} (T : Fin n → ℕ → Ty)
    (hT : PTab σ L V c T) (u : Fin n → ℕ → Lab m) (hu : ∀ j, IsLift m L (T j) (u j)) :
    (∀ p : Fin n × (ZMod m × ZMod m), Per L (fun i => sh p.2.1 p.2.2 (u p.1 i))) ∧
    (∀ (p : Fin n × (ZMod m × ZMod m)) i j, i < L → j < L →
      sh p.2.1 p.2.2 (u p.1 i) = sh p.2.1 p.2.2 (u p.1 j) → i = j) ∧
    (∀ p : Fin n × (ZMod m × ZMod m),
      Turning lp (lsig σ) (fun i => sh p.2.1 p.2.2 (u p.1 i))) ∧
    ∀ g h : Lab m, lp g ≠ lp h →
      ∑ p : Fin n × (ZMod m × ZMod m),
        (ecnt L (fun i => sh p.2.1 p.2.2 (u p.1 i)) g h : ℤ) = Uv c g h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p i
    show sh p.2.1 p.2.2 (u p.1 (i + L)) = sh p.2.1 p.2.2 (u p.1 i)
    rw [(hu p.1).1 i]
  · intro p i j hi hj he
    exact (hu p.1).2.2 i j hi hj (sh_injective _ _ he)
  · intro p i
    have := (hT.turn p.1) i
    simp only [lp, lsig, sh_fst, (hu p.1).2.1]
    exact this
  · intro g h hgh
    rw [Fintype.sum_prod_type]
    have inner : ∀ j : Fin n, ∑ x : ZMod m × ZMod m,
        (ecnt L (fun i => sh x.1 x.2 (u j i)) g h : ℤ) = (ecnt L (T j) g.1 h.1 : ℤ) := by
      intro j
      rw [← Nat.cast_sum, translate_count L (u j) g h hgh]
      have : (fun i => (u j i).1) = T j := funext (hu j).2.1
      rw [this]
    simp only [inner]
    rw [← Nat.cast_sum, hT.count g.1 h.1 hgh]
    simp [Uv, hgh]

/-- A packet: all translates of one lift of every walk of the table. -/
theorem packet_real {V n : ℕ} {c : Fin 3 → ℕ} (T : Fin n → ℕ → Ty) (hT : PTab σ L V c T)
    (hV : V ≤ m) : Real σ m L (Uv c) := by
  have hu : ∀ j, IsLift m L (T j) (lift m L (T j)) := fun j =>
    ⟨lift_per m (hT.per j), fun i => lift_fst m L (T j) i,
      lift_inj (hT.per j) (fun x => (hT.visits j x).trans hV)⟩
  obtain ⟨h1, h2, h3, h4⟩ := pk_family T hT (fun j => lift m L (T j)) hu
  exact ⟨_, inferInstance, _, h1, h2, h3, h4⟩

/-- A packet that contains a given lift, with that one word left out. -/
theorem packet_minus {V n : ℕ} {c : Fin 3 → ℕ} (T : Fin n → ℕ → Ty) (hT : PTab σ L V c T)
    (hV : V ≤ m) (i₀ : Fin n) (w₀ : ℕ → Lab m) (hw : IsLift m L (T i₀) w₀) :
    Real σ m L (fun x y => Uv c x y - cntZ L w₀ x y) := by
  classical
  let u : Fin n → ℕ → Lab m := Function.update (fun j => lift m L (T j)) i₀ w₀
  have hu : ∀ j, IsLift m L (T j) (u j) := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [u, Function.update_self]
      exact hw
    · simp only [u, Function.update_of_ne hj]
      exact ⟨lift_per m (hT.per j), fun i => lift_fst m L (T j) i,
        lift_inj (hT.per j) (fun x => (hT.visits j x).trans hV)⟩
  obtain ⟨h1, h2, h3, h4⟩ := pk_family T hT u hu
  let a : Fin n × (ZMod m × ZMod m) := (i₀, (0, 0))
  have hwa : (fun i => sh a.2.1 a.2.2 (u a.1 i)) = w₀ := by
    funext i
    simp only [a, u, Function.update_self, pk_sh_zero]
  refine ⟨{p : Fin n × (ZMod m × ZMod m) // p ≠ a}, inferInstance,
    fun p i => sh p.1.2.1 p.1.2.2 (u p.1.1 i), fun p => h1 p.1, fun p => h2 p.1,
    fun p => h3 p.1, ?_⟩
  intro g h hgh
  have hs : ∑ p : {p : Fin n × (ZMod m × ZMod m) // p ≠ a},
      (ecnt L (fun i => sh p.1.2.1 p.1.2.2 (u p.1.1 i)) g h : ℤ) =
      ∑ p ∈ Finset.univ.erase a, (ecnt L (fun i => sh p.2.1 p.2.2 (u p.1 i)) g h : ℤ) :=
    (Finset.sum_subtype (Finset.univ.erase a) (p := fun p => p ≠ a) (fun p => by simp)
      (fun p : Fin n × (ZMod m × ZMod m) =>
        (ecnt L (fun i => sh p.2.1 p.2.2 (u p.1 i)) g h : ℤ))).symm
  have ha := Finset.add_sum_erase (Finset.univ : Finset (Fin n × (ZMod m × ZMod m)))
    (fun p : Fin n × (ZMod m × ZMod m) =>
      (ecnt L (fun i => sh p.2.1 p.2.2 (u p.1 i)) g h : ℤ)) (Finset.mem_univ a)
  rw [hs]
  have e4 := h4 g h hgh
  simp only [hwa] at ha
  simp only [cntZ]
  linarith

private theorem pk_pos (W : (ℕ → Lab m) → Prop)
    (hW : ∀ w, W w → Per L w ∧ (∀ i j, i < L → j < L → w i = w j → i = j) ∧
      Turning lp (lsig σ) w) :
    ∀ p : List (ℕ → Lab m), (∀ w ∈ p, W w) →
      Real σ m L (fun x y => (p.map fun w => cntZ L w x y).sum) := by
  intro p
  induction p with
  | nil => intro _; exact Real.congr Real.zero (fun x y _ => by simp)
  | cons w p ih =>
    intro hp
    obtain ⟨a1, a2, a3⟩ := hW w (hp w List.mem_cons_self)
    have r1 := real_word (σ := σ) w a1 a2 a3
    have r2 := ih (fun v hv => hp v (List.mem_cons_of_mem w hv))
    exact Real.congr (Real.add r1 r2) (fun x y _ => by simp)

/-- Section 5: `J` packets plus a signed sum of at most `J` lifts of walks of two tables
with the same packet vector is realised. -/
theorem realize {V n : ℕ} {c : Fin 3 → ℕ} (T₁ T₂ : Fin n → ℕ → Ty)
    (h₁ : PTab σ L V c T₁) (h₂ : PTab σ L V c T₂) (hV : V ≤ m) (J q : ℕ)
    (E : Lab m → Lab m → ℤ)
    (hG : Gen L (fun w => (∃ i, IsLift m L (T₁ i) w) ∨ ∃ i, IsLift m L (T₂ i) w) q E)
    (hq : q ≤ J) : Real σ m L (fun x y => (J : ℤ) * Uv c x y + E x y) := by
  obtain ⟨p, r, hp, hr, hlen, hE⟩ := hG
  let W : (ℕ → Lab m) → Prop :=
    fun w => (∃ i, IsLift m L (T₁ i) w) ∨ ∃ i, IsLift m L (T₂ i) w
  have hW : ∀ w, W w → Per L w ∧ (∀ i j, i < L → j < L → w i = w j → i = j) ∧
      Turning lp (lsig σ) w := by
    rintro w (⟨i, hw⟩ | ⟨i, hw⟩)
    · exact ⟨hw.1, hw.2.2, lift_turning hw (h₁.turn i)⟩
    · exact ⟨hw.1, hw.2.2, lift_turning hw (h₂.turn i)⟩
  have hpos := pk_pos W hW p hp
  have hneg : ∀ r : List (ℕ → Lab m), (∀ w ∈ r, W w) → ∀ K : ℕ, r.length ≤ K →
      Real σ m L (fun x y => (K : ℤ) * Uv c x y - (r.map fun w => cntZ L w x y).sum) := by
    intro r
    induction r with
    | nil =>
      intro _ K _
      exact Real.congr (Real.nsmul (packet_real T₁ h₁ hV) K) (fun x y _ => by simp)
    | cons w r ih =>
      intro hr K hK
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at hK; omega⟩
      have r1 := ih (fun v hv => hr v (List.mem_cons_of_mem w hv)) K'
        (by simp at hK; omega)
      have r2 : Real σ m L (fun x y => Uv c x y - cntZ L w x y) := by
        rcases hr w List.mem_cons_self with ⟨i, hw⟩ | ⟨i, hw⟩
        · exact packet_minus T₁ h₁ hV i w hw
        · exact packet_minus T₂ h₂ hV i w hw
      exact Real.congr (Real.add r1 r2) (fun x y _ => by simp; push_cast; ring)
  have hn := hneg r hr J (by omega)
  exact Real.congr (Real.add hpos hn) (fun x y _ => by rw [hE x y]; ring)

end real

end TripartiteOdd
