import conjectures.queue_paper.Theorem13
import conjectures.queue_paper.Theorem16
import conjectures.queue_paper.Mixed

/-! Theorem 1.1 and Corollary 1.2. -/

namespace QueuePaper

open SimpleGraph

/-! ### Subdivisions with paths of odd length -/

section
variable {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}

theorem mem_edges_getVert {a b : V'} (p : G'.Walk a b) (e : Sym2 V') (he : e ∈ p.edges) :
    ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, h'⟩ := ih he
      exact ⟨i + 1, by simpa using hi, by simpa using h'⟩

/-- If each edge of a bipartite graph is replaced by a path of odd length, then the result is
bipartite. -/
theorem Subdivision.isBipartite (S : Subdivision G G') (hG : G.IsBipartite)
    (odd : ∀ {v w : V} (h : G.Adj v w), S.len h % 2 = 1) : G'.IsBipartite := by
  classical
  obtain ⟨c⟩ := hG
  have valid : ∀ {v w : V}, G.Adj v w → (c v : ℕ) ≠ c w :=
    fun h he => c.valid h (Fin.ext he)
  -- `R x b`: the vertex `x` gets the colour `b` from some path
  let R : V' → ℕ → Prop := fun x b =>
    ∃ (v w : V) (h : G.Adj v w) (i : ℕ), i ≤ S.len h ∧ S.pt h i = x ∧ b = ((c v : ℕ) + i) % 2
  -- an end of a path gets the colour of the vertex of `G`
  have ends : ∀ {v w : V} (h : G.Adj v w) (i : ℕ), i ≤ S.len h → ∀ u, S.pt h i = S.emb u →
      ((c v : ℕ) + i) % 2 = c u := by
    intro v w h i hi u hu
    have h1 := valid h
    have h2 := (c v).2
    have h3 := (c w).2
    have h4 := odd h
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [S.pt_zero] at hu
      rw [← S.emb_injective hu]; omega
    rcases hi.lt_or_eq with lt | rfl
    · exact absurd ⟨u, hu.symm⟩ (S.interior_new h _ (S.pt_interior h h0 lt))
    · rw [S.pt_len] at hu
      rw [← S.emb_injective hu]; omega
  have inside : ∀ {v w : V} (h : G.Adj v w) (i : ℕ), i ≤ S.len h →
      (¬ ∃ u, S.pt h i = S.emb u) → 0 < i ∧ i < S.len h := by
    intro v w h i hi hu
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact absurd ⟨v, S.pt_zero h⟩ hu
      · exact h0
    · rcases hi.lt_or_eq with lt | rfl
      · exact lt
      · exact absurd ⟨w, S.pt_len h⟩ hu
  have unique : ∀ x b b', R x b → R x b' → b = b' := by
    rintro x _ _ ⟨v, w, h, i, hi, rfl, rfl⟩ ⟨v', w', h', j, hj, hx, rfl⟩
    by_cases hu : ∃ u, S.pt h i = S.emb u
    · obtain ⟨u, hu⟩ := hu
      rw [ends h i hi u hu, ends h' j hj u (hx.trans hu)]
    · have a := inside h i hi hu
      have b := inside h' j hj (by rwa [hx])
      have mem := S.pt_interior h' b.1 b.2
      rw [hx] at mem
      have e : s(v, w) = s(v', w') := by
        by_contra ne
        exact Set.disjoint_left.mp (S.interior_disjoint h h' ne) (S.pt_interior h a.1 a.2) mem
      have inj := (S.isPath h).getVert_injOn
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [inj (x₁ := j) (x₂ := i) hj hi hx]
      · have hl : S.len h' = S.len h := S.len_symm h
        have hx : S.pt h (S.len h - j) = S.pt h i := (S.pt_symm h j).symm.trans hx
        have := inj (x₁ := S.len h - j) (x₂ := i) (Nat.sub_le _ _) hi hx
        have h1 := valid h
        have h2 := (c v).2
        have h3 := (c w).2
        have h4 := odd h
        omega
  -- colour each vertex on some path accordingly, and all others arbitrarily
  let col : V' → Fin 2 := fun x =>
    if h : ∃ b, R x b then ⟨h.choose % 2, Nat.mod_lt _ (by decide)⟩ else 0
  have hcol : ∀ x b, R x b → (col x : ℕ) = b % 2 := by
    intro x b hb
    have h : ∃ b, R x b := ⟨b, hb⟩
    simp only [col, dite_eq_left h]
    rw [unique x _ _ h.choose_spec hb]
  refine ⟨Coloring.mk col fun {x y} hxy => ?_⟩
  obtain ⟨v, w, h, he⟩ := S.edge s(x, y) hxy
  obtain ⟨i, hi, he⟩ := mem_edges_getVert (S.path h) _ he
  have h1 := hcol (S.pt h i) _ ⟨v, w, h, i, Nat.le_of_lt hi, rfl, rfl⟩
  have h2 := hcol (S.pt h (i + 1)) _ ⟨v, w, h, i + 1, hi, rfl, rfl⟩
  have ne : col (S.pt h i) ≠ col (S.pt h (i + 1)) := by
    intro he
    rw [he] at h1
    omega
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne
  · exact ne.symm

end

/-! ### Theorem 1.1 -/

/-- The choice of `D` in the proof of Theorem 1.1. -/
theorem choose_D (q : ℕ) : ∃ D : ℕ, 1 ≤ D ∧ (q : ℝ) < 2 ^ ((D : ℤ) - 2) ∧
    (2 * q + 2 : ℝ) ^ (8 + 16 * Real.logb 2 D) ≤ 2 ^ ((D : ℤ) - 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := 2 * q + 2 with ha
  have ha2 : 2 ≤ a := by have : (0 : ℝ) ≤ q := by positivity
                         linarith
  set c := Real.logb 2 a with hc
  have hc1 : 1 ≤ c := by
    rw [hc, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using ha2
  have ac : (2 : ℝ) ^ c = a := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have small := (Real.isLittleO_log_id_atTop.def
    (show 0 < Real.log 2 / (32 * c) by positivity)).natCast_atTop
  obtain ⟨D, h1, h2⟩ := (small.and (Filter.eventually_ge_atTop (⌈16 * c + 4⌉₊ + 1))).exists
  have hD : 16 * c + 4 ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ D))
  have hD1 : 1 ≤ D := by omega
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hlog : 0 ≤ Real.logb 2 D := Real.logb_nonneg (by norm_num) hD0
  have h3 : 32 * c * Real.logb 2 D ≤ D := by
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD0),
      abs_of_nonneg (show (0 : ℝ) ≤ D by linarith)] at h1
    unfold Real.logb
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    rw [← mul_div_assoc, div_le_iff₀ hl2]
    linarith
  have h4 : a ^ (8 + 16 * Real.logb 2 D) ≤ 2 ^ ((D : ℤ) - 2) := by
    rw [← Real.rpow_intCast, ← ac, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith
  refine ⟨D, hD1, ?_, h4⟩
  have h5 : a ≤ a ^ (8 + 16 * Real.logb 2 D) := by
    conv_lhs => rw [← Real.rpow_one a]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have : (0 : ℝ) ≤ q := by positivity
  linarith

/-- **Theorem 1.1.** -/
theorem theorem_1_1 (q : ℕ) : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.IsBipartite ∧ stackNumber G ≤ 3 ∧ q < queueNumber G := by
  obtain ⟨D, hD, h1, h2⟩ := choose_D q
  obtain ⟨bip, tw, qn⟩ := theorem_1_3 hD
  by_cases hs : stackNumber (GD D) ≤ 3
  · exact ⟨_, inferInstance, GD D, bip, hs, by exact_mod_cast h1.trans_le qn⟩
  rw [not_le] at hs
  have sn : stackNumber (GD D) ≤ 4 * D ^ 4 := by
    have := theorem_1_5 (GD D) tw
    have : 0 < D ^ 4 := by positivity
    omega
  obtain ⟨V', fin, G', S, count, layout⟩ := theorem_1_6 (GD D) (by omega)
  generalize hs' : stackNumber (GD D) = s at hs sn count
  -- the number `t` of subdivision vertices on each edge
  have h3 : 2 ≤ Nat.clog 2 s := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
  have h4 : 2 ^ (Nat.clog 2 s - 1) < s := 
    Nat.pow_pred_clog_lt_self 2 (by omega)
  generalize Nat.clog 2 s = m at h3 h4 count
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : (2 * ((2 * m - 2 : ℕ) : ℝ)) ≤ 8 + 16 * Real.logb 2 D := by
    have h5 : ((2 : ℝ) ^ (m - 1)) ≤ 4 * D ^ 4 := by exact_mod_cast (h4.le.trans sn)
    have h6 : ((m - 1 : ℕ) : ℝ) ≤ Real.logb 2 (4 * D ^ 4) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact h5
    rw [Real.logb_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h6
    rw [show 2 * m - 2 = 2 * (m - 1) by omega]
    push_cast at h6 ⊢
    linarith
  refine ⟨V', fin, G', S.isBipartite bip fun h => ?_, ?_, ?_⟩
  · have := count h
    have pos := S.len_pos h
    unfold Subdivision.count at this
    unfold Subdivision.len at pos ⊢
    omega
  · exact stackNumber_le (by norm_num) layout
  · by_contra! hq
    have h5 := lemma_1_4 S (t := 2 * m - 2) (by omega) fun h => (count h).le
    have hq' : (queueNumber G' : ℝ) ≤ q := by exact_mod_cast hq
    have h6 : (2 * (queueNumber G' : ℝ) + 2) ^ (2 * (2 * m - 2)) ≤
        (2 * q + 2 : ℝ) ^ (8 + 16 * Real.logb 2 D) := by
      calc (2 * (queueNumber G' : ℝ) + 2) ^ (2 * (2 * m - 2))
          ≤ (2 * q + 2 : ℝ) ^ (2 * (2 * m - 2)) := by gcongr
        _ = (2 * q + 2 : ℝ) ^ (2 * ((2 * m - 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_le ?_ ht
            have : (0 : ℝ) ≤ q := by positivity
            linarith
    have h7 : (0 : ℝ) < 2 ^ ((D : ℤ) - 2) := by positivity
    linarith

/-- **Corollary 1.2.** -/
theorem corollary_1_2 (q : ℕ) : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    HasMixedLayout G 1 1 ∧ q < queueNumber G := by
  by_contra! h
  have equiv := mixed_equivalence.out 3 2
  obtain ⟨f, hf⟩ := equiv.mp ⟨q, fun V fin G hG => h V fin G hG⟩
  obtain ⟨V, fin, G, _, h1, h2⟩ := theorem_1_1 ((Finset.range 4).sup f)
  have h3 := hf V G
  have h4 : f (stackNumber G) ≤ (Finset.range 4).sup f :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  omega

end QueuePaper
