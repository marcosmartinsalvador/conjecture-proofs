import conjectures.robot_wall_lower_bound.Walk3

/-! The random content of a copy, the cost `J` that is charged to a copy, and robots that only know
what they have seen. -/

namespace WallLower

open Finset

/-- the randomness of one level: a finite probability space, and which small copies are there -/
structure TopLaw (T : ℕ) where
  Θ : Type
  [ft : Fintype Θ]
  w : Θ → ℝ
  w_nonneg : ∀ θ, 0 ≤ w θ
  w_sum : ∑ θ, w θ = 1
  on : Θ → Fin T → Bool → Bool
  surj : ∀ β : Fin T → Bool → Bool, ∃ θ, on θ = β

attribute [instance] TopLaw.ft

variable {T : ℕ} (Λ : TopLaw T)

/-- contents of a copy of level `l` -/
def Cnt : ℕ → Type
  | 0 => Unit
  | l + 1 => Λ.Θ × (Fin T × Bool → Cnt l)

noncomputable instance instFintypeCnt : (l : ℕ) → Fintype (Cnt Λ l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l + 1 =>
    haveI := instFintypeCnt l
    haveI := Classical.decEq (Fin T × Bool)
    inferInstanceAs (Fintype (Λ.Θ × (Fin T × Bool → Cnt Λ l)))

/-- their chances -/
noncomputable def wgt : (l : ℕ) → Cnt Λ l → ℝ
  | 0, _ => 1
  | l + 1, ω => Λ.w ω.1 * wt (fun _ : Fin T × Bool => wgt l) ω.2

lemma wgt_nonneg : ∀ (l : ℕ) (ω : Cnt Λ l), 0 ≤ wgt Λ l ω
  | 0, _ => zero_le_one
  | l + 1, ω => mul_nonneg (Λ.w_nonneg _) (wt_nonneg (fun _ v => wgt_nonneg l v) _)

/-- a content is the randomness of its highest level and the contents of the small copies -/
def cntE (l : ℕ) : Cnt Λ (l + 1) ≃ Λ.Θ × (Fin T × Bool → Cnt Λ l) := Equiv.refl _

variable {Λ} in
/-- put a content together -/
def mkC {l : ℕ} (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) : Cnt Λ (l + 1) := (θ, u)

lemma sum_cnt_succ (l : ℕ) (f : Cnt Λ (l + 1) → ℝ) :
    ∑ ω, f ω = ∑ θ, ∑ u : Fin T × Bool → Cnt Λ l, f (mkC θ u) := by
  rw [← Equiv.sum_comp (cntE Λ l).symm f, Fintype.sum_prod_type]
  rfl

lemma wgt_mk {l : ℕ} (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) :
    wgt Λ (l + 1) (mkC θ u) = Λ.w θ * wt (fun _ : Fin T × Bool => wgt Λ l) u := rfl

lemma wgt_sum : ∀ l : ℕ, ∑ ω, wgt Λ l ω = 1
  | 0 => by
    have : ∑ ω : Cnt Λ 0, wgt Λ 0 ω = ∑ _ω : Unit, (1 : ℝ) :=
      Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    rw [this]; simp
  | l + 1 => by
    rw [sum_cnt_succ]
    simp only [wgt_mk]
    simp_rw [← mul_sum]
    rw [sum_wt (fun _ => wgt_sum l)]
    simp [Λ.w_sum]

/-- length of a copy of level `l` -/
def qq (T : ℕ) : ℕ → ℤ
  | 0 => 1
  | l + 1 => qq T l * T

lemma qq_pos [NeZero T] : ∀ l, 0 < qq T l
  | 0 => one_pos
  | l + 1 => mul_pos (qq_pos l) (by exact_mod_cast NeZero.pos T)

lemma qq_eq : ∀ l, qq T l = (T : ℤ) ^ l
  | 0 => rfl
  | l + 1 => by rw [qq, qq_eq l, pow_succ]

/-- the coordinates of a leaf from level `l` on -/
def upr : ℕ → Str → Str
  | 0, a => a
  | l + 1, a => fun j => upr l a (j + 1)

lemma upr_apply : ∀ (l : ℕ) (a : Str) (j : ℕ), upr l a j = a (l + j)
  | 0, a, j => by simp [upr]
  | l + 1, a, j => by
    change upr l a (j + 1) = _
    rw [upr_apply l]; congr 1; omega

/-- the path as it is seen at level `l` -/
def pl : ℕ → (ℕ → ℤ × Str) → ℕ → ℤ × Str
  | 0, p => p
  | l + 1, p => tl (pl l p)

lemma pl_apply : ∀ (l : ℕ) (p : ℕ → ℤ × Str) (i : ℕ), pl l p i = ((p i).1, upr l (p i).2)
  | 0, p, i => rfl
  | l + 1, p, i => by simp only [pl, tl, pl_apply l p i, upr]

/-- the slot in which a copy lies -/
def slt [NeZero T] (z : ℤ) : Fin T :=
  ⟨(z % T).toNat, by
    have h : (0 : ℤ) < T := by exact_mod_cast NeZero.pos T
    have h1 := Int.emod_nonneg z h.ne'
    have h2 := Int.emod_lt_of_pos z h
    omega⟩

lemma slt_sbc [NeZero T] (k : ℤ) (t : Fin T) : slt (T := T) (k * T + (t : ℕ)) = t := by
  ext
  have h2 := t.2
  have h1 : (k * T + ((t : ℕ) : ℤ)) % T = ((t : ℕ) : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h2)
  simp only [slt, h1, Int.toNat_natCast]

lemma slt_spec [NeZero T] (z : ℤ) : z / T * T + ((slt (T := T) z : ℕ) : ℤ) = z := by
  have h : (0 : ℤ) < T := by exact_mod_cast NeZero.pos T
  have h1 := Int.emod_nonneg z h.ne'
  have h2 := Int.mul_ediv_add_emod z T
  simp only [slt]
  rw [Int.toNat_of_nonneg h1, mul_comm]; exact h2

/-- is there a pair of boxes between the corridors `z` and `z + 1` in the leaf `a`? -/
def blk [NeZero T] : (l : ℕ) → Cnt Λ l → ℤ → Str → Bool
  | 0, _, _, _ => true
  | l + 1, ω, z, a => Λ.on ω.1 (slt (z / qq T l)) (upr l a 0) &&
      blk l (ω.2 (slt (z / qq T l), upr l a 0)) z a

lemma blk_mk [NeZero T] {l : ℕ} (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) (z : ℤ) (a : Str) :
    blk Λ (l + 1) (mkC θ u) z a = (Λ.on θ (slt (z / qq T l)) (upr l a 0) &&
      blk Λ l (u (slt (z / qq T l), upr l a 0)) z a) := rfl

/-- the place between `z` and `z + 1` in the leaf `a` belongs to the copy `c` of level `l` -/
def Ein (T : ℕ) (l : ℕ) (c : Str × ℤ) (z : ℤ) (a : Str) : Prop := z / qq T l = c.2 ∧ upr l a = c.1

lemma ein_sub [NeZero T] {l : ℕ} {c : Str × ℤ} {z : ℤ} {a : Str} {t : Fin T} {σ : Bool} :
    Ein T l (sbc c t σ) z a ↔ Ein T (l + 1) c z a ∧ slt (z / qq T l) = t ∧ upr l a 0 = σ := by
  have hq := qq_pos (T := T) l
  have hT : (0 : ℤ) < T := by exact_mod_cast NeZero.pos T
  have e : z / qq T (l + 1) = z / qq T l / T := by
    rw [qq, Int.ediv_ediv_of_nonneg hq.le]
  unfold Ein sbc
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    have h3 := eq_cns.1 h2
    refine ⟨⟨?_, h3.2⟩, ?_, h3.1⟩
    · rw [h1, add_comm, Int.add_mul_ediv_right _ _ hT.ne',
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast t.2)]; simp
    · rw [h1, slt_sbc]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, eq_cns.2 ⟨h4, h2⟩⟩
    have := slt_spec (T := T) (z / qq T l)
    rw [h3, h1] at this
    exact this.symm

/-- a robot that is at one side of a place of a copy is in that copy -/
lemma inn_of_ein [NeZero T] {l : ℕ} {c : Str × ℤ} {z : ℤ} {p : ℕ → ℤ × Str} {i : ℕ}
    (h : Ein T l c z (p i).2) (hz : z = (p i).1 ∨ z = (p i).1 - 1) : inn (qq T l) (pl l p) c i := by
  have hq := qq_pos (T := T) l
  have h1 := Int.mul_ediv_add_emod z (qq T l)
  have h2 := Int.emod_nonneg z hq.ne'
  have h3 := Int.emod_lt_of_pos z hq
  rw [h.1] at h1
  have e : (c.2 + 1) * qq T l = qq T l * c.2 + qq T l := by ring
  have e' : c.2 * qq T l = qq T l * c.2 := by ring
  unfold inn
  rw [pl_apply, e, e']
  refine ⟨h.2, ?_, ?_⟩ <;> dsimp only <;> rcases hz with hz | hz <;> omega

open Classical in
/-- the part of the way that is charged to a copy -/
noncomputable def J (n : ℕ) (R₀ : ℝ) (D : ℕ → ℝ) : (l : ℕ) → Cnt Λ l → (ℕ → ℤ × Str) → Str × ℤ → ℝ
  | 0, _, p, c => if crs 1 n p c then R₀ else 0
  | l + 1, ω, p, c => D l / 2 * sch (qq T l) n (pl l p) c T +
      ∑ B : Fin T × Bool, if Λ.on ω.1 B.1 B.2 = true ∧ ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i
        then J n R₀ D l (ω.2 B) p (sbc c B.1 B.2) else 0

open Classical in
lemma J_mk (n : ℕ) (R₀ : ℝ) (D : ℕ → ℝ) {l : ℕ} (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l)
    (p : ℕ → ℤ × Str) (c : Str × ℤ) :
    J Λ n R₀ D (l + 1) (mkC θ u) p c = D l / 2 * sch (qq T l) n (pl l p) c T +
      ∑ B : Fin T × Bool, if Λ.on θ B.1 B.2 = true ∧ ∃ i ≤ n, opd (qq T l) (pl l p) c B.1 B.2 i
        then J Λ n R₀ D l (u B) p (sbc c B.1 B.2) else 0 := rfl

/-- the path is a walk between the corridors of all levels -/
def GoodP (T : ℕ) (p : ℕ → ℤ × Str) : Prop := ∀ l, Good (qq T l) (pl l p)

/-- what the robot has not seen has no influence on it -/
def NA {Ω : Type*} (h : Ω → ℤ → Str → Bool) (P : Ω → ℕ → ℤ × Str) : Prop :=
  ∀ ω ω' i, (∀ j < i, ∀ z, (z = (P ω j).1 ∨ z = (P ω j).1 - 1) →
    h ω z (P ω j).2 = h ω' z (P ω j).2) → ∀ j ≤ i, P ω j = P ω' j

open Classical in
/-- the statement of the induction: a copy of level `l` costs `R` on average, where a copy that is
abandoned counts `M` more -/
def Clm [NeZero T] (n : ℕ) (R₀ : ℝ) (D : ℕ → ℝ) (l : ℕ) (R M : ℝ) : Prop :=
  ∀ (c : Str × ℤ) (h : Cnt Λ l → ℤ → Str → Bool) (P : Cnt Λ l → ℕ → ℤ × Str),
    (∀ ω, GoodP T (P ω)) → NA h P →
    (∀ ω z a, Ein T l c z a → h ω z a = blk Λ l ω z a) →
    (∀ ω ω' z a, ¬ Ein T l c z a → h ω z a = h ω' z a) →
    (∀ ω, ∃ i ≤ n, opn1 (qq T l) (pl l (P ω)) c i) →
    R ≤ ∑ ω, wgt Λ l ω *
      (J Λ n R₀ D l ω (P ω) c + if crs (qq T l) n (pl l (P ω)) c then 0 else M)

lemma clm_zero [NeZero T] (n : ℕ) (R₀ : ℝ) (D : ℕ → ℝ) : Clm Λ n R₀ D 0 R₀ R₀ := by
  classical
  intro c h P _ _ _ _ _
  have : ∀ ω : Cnt Λ 0, wgt Λ 0 ω *
      (J Λ n R₀ D 0 ω (P ω) c + if crs (qq T 0) n (pl 0 (P ω)) c then 0 else R₀) = R₀ := by
    intro ω
    by_cases h : crs 1 n (P ω) c
    · have h' : crs (qq T 0) n (pl 0 (P ω)) c := h
      simp only [wgt, J, if_pos h, if_pos h']; ring
    · have h' : ¬ crs (qq T 0) n (pl 0 (P ω)) c := h
      simp only [wgt, J, if_neg h, if_neg h']; ring
  simp_rw [this]
  have h2 : ∑ _ω : Cnt Λ 0, R₀ = ∑ _ω : Unit, R₀ :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
  rw [h2]; simp

end WallLower
