import conjectures.queue_quadratic.Arena
import Mathlib.Tactic.Ring

namespace Packets

variable {X : Type} {k M H U b : ℕ}

/-- At most two indices per type can be first or last. -/
theorem middle {T : Type} [Fintype T] (x : Fin b → ℕ) (inj : Function.Injective x)
    (has : Fin b → T → Prop) (large : 2*Fintype.card T < b) :
    ∃ i, ∀ t, has i t → (∃ j, x j < x i ∧ has j t) ∧ (∃ j, x i < x j ∧ has j t) := by
  classical
  by_contra! h
  have bad : ∀ i, ∃ p : Bool × T, has i p.2 ∧
      ∀ j, has j p.2 → if p.1 then x i ≤ x j else x j ≤ x i := by
    intro i
    obtain ⟨t, hit, loss⟩ := h i
    by_cases earlier : ∃ j, x j < x i ∧ has j t
    · refine ⟨(false, t), hit, fun j hj => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_of_not_gt (fun he => loss earlier j he hj)
    · refine ⟨(true, t), hit, fun j hj => ?_⟩
      simp only [↓reduceIte]
      exact le_of_not_gt fun he => earlier ⟨j, he, hj⟩
  choose p hp using bad
  have hi : Function.Injective p := by
    intro i j eq
    have H := hp i
    rw [eq] at H
    have a1 := H.2 j (hp j).1
    have a2 := (hp j).2 i H.1
    apply inj
    split at a1 <;> split at a2 <;> first | contradiction | omega
  have := Fintype.card_le_of_injective p hi
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
  omega

structure Paint (a : Arena X k M H) (U : ℕ) where
  row : X → ℕ
  col : X → ℕ
  ri : Function.Injective row
  ci : Function.Injective col
  edge : X → X → Fin U → Prop
  hit : ∀ x y, x ∈ a.bag y → ∃ c, edge x y c
  mono : ∀ x y u v c, edge x y c → edge u v c → col y < col v → row x ≤ row u

variable {a : Arena X k M H}

theorem paint {q : ℕ} (h : Layout (fun x y => x ∈ a.bag y) q) :
    Nonempty (Paint a (2*q)) := by
  obtain ⟨p, f, inj, bound, hn⟩ := h
  let code (x y : X) := 2*f x y + if p (.inl x) < p (.inr y) then 1 else 0
  refine ⟨fun x => p (.inl x), fun y => p (.inr y),
    fun _ _ he => Sum.inl.inj (inj he), fun _ _ he => Sum.inr.inj (inj he),
    fun x y c => x ∈ a.bag y ∧ code x y = c.val, ?_, ?_⟩
  · intro x y he
    have := bound x y he
    exact ⟨⟨code x y, by unfold code; split <;> omega⟩, he, rfl⟩
  intro x y u v c h1 h2 hcol
  by_contra! hrow
  have eq := h1.2.trans h2.2.symm
  unfold code at eq
  split at eq <;> split at eq
  · exact hn u v x y h2.1 h1.1 (by omega) (by omega)
  · omega
  · omega
  · exact hn x y u v h1.1 h2.1 (by omega) (by omega)

namespace Paint
variable (o : Paint a U)

def span (Y : Set X) (x : X) (c : Fin U) : Set X :=
  {y | y ∈ Y ∧ (∃ l ∈ Y, o.edge x l c ∧ o.col l ≤ o.col y) ∧
               (∃ r ∈ Y, o.edge x r c ∧ o.col y ≤ o.col r)}

def inside (Y : Set X) (B : Finset X) (A : Set X) : Set X :=
  {w | w ∈ Y ∧ ∀ x ∈ B, ∀ y ∈ A, ∀ c, o.edge x y c → w ∈ o.span Y x c}

def exclusive (A : Set X) (x : X) (c : Fin U) : Prop :=
  ∀ y ∈ A, ∀ u, o.edge u y c → x = u

def fence (Y : Set X) (B : Finset X) (A : Set X) : Prop :=
  A ⊆ o.inside Y B A ∧ ∀ x ∈ B, ∀ y ∈ A, ∀ c, o.edge x y c → o.exclusive A x c

theorem weaken {Y Z A G : Set X} {B P : Finset X}
    (hy : Y ⊆ Z) (hb : B ⊆ P) (ha : A ⊆ G) :
    o.inside Y P G ⊆ o.inside Z B A := by
  rintro w ⟨hw,h⟩
  refine ⟨hy hw, ?_⟩
  intro x hx y hya c he
  obtain ⟨_,⟨l,hl,el,ll⟩,r,hr,er,lr⟩ := h x (hb hx) y (ha hya) c he
  exact ⟨hy hw,⟨l,hy hl,el,ll⟩,r,hy hr,er,lr⟩

private theorem before {s t : X} {c : Fin U} {v y : X}
    (dis : ∀ w, w ∈ a.below s → w ∈ a.below t → False)
    (lt : o.row s < o.row t)
    (hv : v ∈ o.span (a.below s) s c) (hy : y ∈ o.span (a.below t) t c) :
    o.col v < o.col y := by
  obtain ⟨r, hr, er, vr⟩ := hv.2.2
  obtain ⟨l, hl, el, ly⟩ := hy.2.1
  rcases lt_trichotomy (o.col r) (o.col l) with h|h|h
  · omega
  · exact (dis l (o.ci h ▸ hr) hl).elim
  · have := o.mono _ _ _ _ _ el er h
    omega

/-- All input rows are protected in every colour interval of one child. -/
theorem branch (large : 2*k*U^2 < M) (t : X) (ht : a.level t < H)
    (B : Finset X) (sub : B ⊆ a.bag t) (size : B.card < k) :
    ∃ v, a.level v = a.level t + 1 ∧ a.below v ⊆ a.below t ∧
      t ∉ a.below v ∧ v ∈ a.bag v ∧ B ⊆ a.bag v ∧
      ∀ c, o.fence (a.below t) B (o.span (a.below v) v c) := by
  classical
  obtain ⟨f,inj,dis,step⟩ := a.step t ht B sub size
  let T := ↥B × Fin U × Fin U
  let I (i : Fin M) := o.span (a.below (f i)) (f i)
  let has (i : Fin M) (p : T) := ∃ y ∈ I i p.2.1, o.edge p.1.val y p.2.2
  have many : 2*Fintype.card T < M := by
    simp only [T, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    rw [show 2*(B.card*(U*U)) = 2*B.card*U^2 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 size.le)) large
  obtain ⟨i,hi⟩ := middle _ (o.ri.comp inj) has many
  obtain ⟨hl,hs,hn,ho,hb⟩ := step i
  refine ⟨f i,hl,hs,hn,ho,hb,?_⟩
  intro c
  have br : ∀ x ∈ B, ∀ y ∈ I i c, ∀ d, o.edge x y d →
      ∃ l ∈ a.below t, ∃ r ∈ a.below t, o.edge x l d ∧ o.edge x r d ∧
        ∀ w ∈ I i c, o.col l < o.col w ∧ o.col w < o.col r := by
    intro x hx y hy d e
    obtain ⟨⟨j,hj,l,hjl,el⟩,⟨k',hk,r,hkr,er⟩⟩ :=
      hi (⟨x,hx⟩,c,d) ⟨y,hy,e⟩
    refine ⟨l,(step j).2.1 hjl.1,r,(step k').2.1 hkr.1,el,er,?_⟩
    intro w hw
    exact ⟨o.before (fun z hz hv => (ne_of_lt hj) (congrArg _ (dis j i z hz hv))) hj hjl hw,
      o.before (fun z hz hv => (ne_of_lt hk) (congrArg _ (dis i k' z hz hv))) hk hw hkr⟩
  constructor
  · intro w hw
    refine ⟨hs hw.1, ?_⟩
    intro x hx y hy d e
    obtain ⟨l,ll,r,rr,el,er,h⟩ := br x hx y hy d e
    exact ⟨hs hw.1, ⟨l,ll,el,(h w hw).1.le⟩, r,rr,er,(h w hw).2.le⟩
  intro x hx y hy d e w hw u eu
  obtain ⟨l,_,r,_,el,er,h⟩ := br x hx y hy d e
  exact o.ri (le_antisymm (o.mono _ _ _ _ _ el eu (h w hw).1)
    (o.mono _ _ _ _ _ eu er (h w hw).2))

end Paint
end Packets
