import Mathlib
import conjectures.tree_product_linear_growth.Partition

/-!
`PROOF.md` (T3), in the form used here: a step of a tree path is covered by at most `g`
members of a chain of strictly nested intervals of `𝒜`, because each covering interval puts a
vertex of its rung into the bag of one end of that step, and the rungs of strictly nested
intervals are disjoint.
-/

namespace TPLG

variable {L : ℕ} {𝒜 : Finset (ℕ × ℕ)} {g h : ℕ}

/-- Discrete intermediate value, increasing crossing. -/
theorem dIVT_up (F : ℕ → ℕ) (q : ℕ) : ∀ l : ℕ,
    (∀ i, i < l → F (i + 1) ≤ F i + 1 ∧ F i ≤ F (i + 1) + 1) →
    F 0 ≤ q → q < F l → ∃ i, i < l ∧ F i = q ∧ F (i + 1) = q + 1 := by
  intro l
  induction l with
  | zero => intro _ h0 h1; omega
  | succ l ih =>
    intro hs h0 h1
    by_cases hl : q < F l
    · obtain ⟨i, hi, h⟩ := ih (fun i hi => hs i (by omega)) h0 hl
      exact ⟨i, by omega, h⟩
    · have := hs l (by omega)
      exact ⟨l, by omega, by omega, by omega⟩

/-- Discrete intermediate value, decreasing crossing. -/
theorem dIVT_down (F : ℕ → ℕ) (q : ℕ) : ∀ l : ℕ,
    (∀ i, i < l → F (i + 1) ≤ F i + 1 ∧ F i ≤ F (i + 1) + 1) →
    F l ≤ q → q < F 0 → ∃ i, i < l ∧ F i = q + 1 ∧ F (i + 1) = q := by
  intro l
  induction l with
  | zero => intro _ h0 h1; omega
  | succ l ih =>
    intro hs h0 h1
    by_cases hl : F l ≤ q
    · obtain ⟨i, hi, h⟩ := ih (fun i hi => hs i (by omega)) hl h1
      exact ⟨i, by omega, h⟩
    · have := hs l (by omega)
      exact ⟨l, by omega, by omega, by omega⟩

/-- Both crossings: some step goes between `q` and `q + 1`. -/
theorem dIVT (F : ℕ → ℕ) (q l : ℕ)
    (hs : ∀ i, i < l → F (i + 1) ≤ F i + 1 ∧ F i ≤ F (i + 1) + 1)
    (hc : min (F 0) (F l) ≤ q ∧ q < max (F 0) (F l)) :
    ∃ i, i < l ∧ ∃ j, (j = i ∨ j = i + 1) ∧ F j = q + 1 ∧ F (i + 1) ≠ F i := by
  rcases le_total (F 0) (F l) with h | h
  · rw [min_eq_left h] at hc; rw [max_eq_right h] at hc
    obtain ⟨i, hi, h1, h2⟩ := dIVT_up F q l hs hc.1 hc.2
    exact ⟨i, hi, i + 1, Or.inr rfl, h2, by omega⟩
  · rw [min_eq_right h] at hc; rw [max_eq_left h] at hc
    obtain ⟨i, hi, h1, h2⟩ := dIVT_down F q l hs hc.1 hc.2
    exact ⟨i, hi, i, Or.inl rfl, h1, by omega⟩

/-- `pseq` at a base vertex `x ≤ L` is the projection of the node of that vertex. -/
theorem pseq_eq_of_base (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (x : ℕ)
    (hx : x ≤ L) (v : LVert L 𝒜) (hv : v.1 = .base x) :
    pseq tp y z x = proj tp.T y z (tp.f v).1 := by
  unfold pseq beta
  congr 3
  apply Subtype.ext
  simp [baseV, Nat.min_eq_left hx, hv]

/-- Each covering interval has a rung vertex whose node is the node of the path at position
`q + 1`. -/
theorem tp_chain_vertex (tp : TreePartition (ladder L 𝒜) g h) (y z : tp.W) (q : ℕ)
    (A : ℕ × ℕ) (hA𝒜 : A ∈ 𝒜) (hAL : A.1 + A.2 ≤ L) (hcov : Cov (pseq tp y z) A q) :
    ∃ v : LVert L 𝒜, (∃ j, j ≤ A.2 ∧ v.1 = rungRaw A.1 A.2 j) ∧
      proj tp.T y z (tp.f v).1 = q + 1 ∧ off tp.T y z (tp.f v).1 = 0 := by
  obtain ⟨a, l⟩ := A
  simp only at hAL hcov ⊢
  let vt : ℕ → LVert L 𝒜 := fun i =>
    ⟨rungRaw a l (min i l), rungRaw_valid L 𝒜 a l _ hA𝒜 hAL (Nat.min_le_right i l)⟩
  have hstep : ∀ i, i < l → (tp.f (vt i)).1 = (tp.f (vt (i + 1))).1 ∨
      tp.T.Adj (tp.f (vt i)).1 (tp.f (vt (i + 1))).1 := by
    intro i hi
    apply tp.adj
    show LV.adj (rungRaw a l (min i l)) (rungRaw a l (min (i + 1) l))
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact rungRaw_adj a l i hi
  let F : ℕ → ℕ := fun i => proj tp.T y z (tp.f (vt i)).1
  have hF0 : F 0 = pseq tp y z a := by
    refine (pseq_eq_of_base tp y z a (by omega) (vt 0) ?_).symm
    show rungRaw a l (min 0 l) = _
    simp [rungRaw_zero]
  have hFl : F l = pseq tp y z (a + l) := by
    refine (pseq_eq_of_base tp y z (a + l) hAL (vt l) ?_).symm
    show rungRaw a l (min l l) = _
    simp [rungRaw_last]
  have hs : ∀ i, i < l → F (i + 1) ≤ F i + 1 ∧ F i ≤ F (i + 1) + 1 :=
    fun i hi => (proj_off_step tp.isTree y z (hstep i hi)).1
  unfold Cov at hcov
  simp only at hcov
  rw [← hF0, ← hFl] at hcov
  obtain ⟨i, hi, j, hj, hFj, hne⟩ := dIVT F q l hs hcov
  have hoff := (proj_off_step tp.isTree y z (hstep i hi)).2.2 hne
  refine ⟨vt j, ⟨min j l, Nat.min_le_right j l, rfl⟩, hFj, ?_⟩
  rcases hj with rfl | rfl
  · exact hoff.1
  · exact hoff.2

theorem tp_chain (tp : TreePartition (ladder L 𝒜) g h) (hA : ∀ A ∈ 𝒜, A.1 + A.2 ≤ L)
    (y z : tp.W) (q : ℕ) (𝒞 : Finset (ℕ × ℕ)) (hsub : 𝒞 ⊆ 𝒜) (hch : NestedChain 𝒞)
    (hcov : ∀ A ∈ 𝒞, Cov (pseq tp y z) A q) : 𝒞.card ≤ g := by
  have key : ∀ A : 𝒞, ∃ v : LVert L 𝒜, (∃ j, j ≤ A.1.2 ∧ v.1 = rungRaw A.1.1 A.1.2 j) ∧
      proj tp.T y z (tp.f v).1 = q + 1 ∧ off tp.T y z (tp.f v).1 = 0 := fun A =>
    tp_chain_vertex tp y z q A.1 (hsub A.2) (hA _ (hsub A.2)) (hcov _ A.2)
  choose v hv using key
  let ψ : 𝒞 → Fin g := fun A => (tp.f (v A)).2
  have hψ : Function.Injective ψ := by
    intro A B hAB
    obtain ⟨⟨jA, hjA, hvA⟩, hpA, hoA⟩ := hv A
    obtain ⟨⟨jB, hjB, hvB⟩, hpB, hoB⟩ := hv B
    have h1 : (tp.f (v A)).1 = (tp.f (v B)).1 :=
      node_unique tp.isTree y z _ _ hoA hoB (hpA.trans hpB.symm)
    have h2 : v A = v B := tp.inj (Prod.ext h1 hAB)
    have h3 : rungRaw A.1.1 A.1.2 jA = rungRaw B.1.1 B.1.2 jB := by
      rw [← hvA, ← hvB, h2]
    by_contra hne
    have hne' : A.1 ≠ B.1 := fun e => hne (Subtype.ext e)
    rcases hch A.1 A.2 B.1 B.2 hne' with hs | hs
    · exact rungRaw_ne _ _ _ _ _ _ hjA hjB hs h3
    · exact rungRaw_ne _ _ _ _ _ _ hjB hjA hs h3.symm
  have := Fintype.card_le_of_injective ψ hψ
  simpa using this

end TPLG
