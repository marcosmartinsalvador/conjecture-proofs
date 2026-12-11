/-
Sanity theorems for `conjectures/tripartite_c5/Statement.lean`, written by an independent
checker of the statement (11 December 2026). They test that `HasC5Decomposition` means a
partition of the edges of K_{r,s,t} into 5-cycles and that the hypotheses of `Claim` are
the three Mahmoodian-Mirzakhani conditions. Rerun from the repository root:
  lake env lean conjectures/tripartite_c5/StatementSanity.lean
-/
import conjectures.tripartite_c5.Statement

namespace TripartiteC5Sanity
open TripartiteC5

/-- Helper: unique existence over a finite type, as a cardinality (makes it decidable). -/
theorem existsUnique_iff_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∃! a, P a) ↔ (Finset.univ.filter P).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu b, fun h => h ▸ ha⟩
  · rintro ⟨a, ha⟩
    have h : ∀ b, P b ↔ b = a := fun b => by
      have := congrArg (b ∈ ·) ha
      simpa using this
    exact ⟨a, (h a).2 rfl, fun b hb => (h b).1 hb⟩

/-- The three 5-cycles of K_{1,3,3}. -/
def cyc133 : Fin 3 → Fin 5 → V 1 3 3 := fun i j =>
  match j with
  | 0 => Sum.inl 0
  | 1 => Sum.inr (Sum.inl i)
  | 2 => Sum.inr (Sum.inr i)
  | 3 => Sum.inr (Sum.inl (i + 1))
  | 4 => Sum.inr (Sum.inr (i + 2))

/-- (a) The definition is met by a known true case: K_{1,3,3} with the three cycles
(A0, B_i, C_i, B_{i+1}, C_{i+2}), i = 0, 1, 2. -/
theorem decomp_133 : HasC5Decomposition 1 3 3 := by
  refine ⟨3, cyc133, by decide, by decide, ?_⟩
  simp only [existsUnique_iff_card_filter]
  decide


/-- Number of ordered pairs of vertices in different parts. -/
theorem card_crossPairs (r s t : ℕ) :
    Fintype.card {x : V r s t × V r s t // part x.1 ≠ part x.2} = 2 * (r * s + r * t + s * t) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp [Fintype.sum_sum_type, part]
  ring

/-- Helper on `Fin 5` arithmetic (`+` wraps modulo 5). -/
theorem fin5_succ_ne (i : Fin 5) : i ≠ i + 1 := by revert i; decide

/-- (b) Counting law: a decomposition into `n` cycles has `5 n = rs + rt + st` sides, so 5
divides the number of edges. Proof: (cycle, position, orientation) is in bijection with the
ordered pairs of vertices in different parts. Every edge is therefore used exactly once. -/
theorem card_law {r s t : ℕ} (h : HasC5Decomposition r s t) :
    5 ∣ r * s + r * t + s * t := by
  obtain ⟨n, c, hinj, hpart, huniq⟩ := h
  let f : Fin n × Fin 5 × Bool → {x : V r s t × V r s t // part x.1 ≠ part x.2} :=
    fun q => if q.2.2 then ⟨(c q.1 (q.2.1 + 1), c q.1 q.2.1), fun e => hpart q.1 q.2.1 e.symm⟩
      else ⟨(c q.1 q.2.1, c q.1 (q.2.1 + 1)), hpart q.1 q.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k, i, b⟩ ⟨k', i', b'⟩ hq
      have hs : s(c k i, c k (i + 1)) = s(c k' i', c k' (i' + 1)) := by
        cases b <;> cases b' <;> simp [f] at hq <;>
          simp [hq.1, hq.2, Sym2.eq_swap]
      obtain ⟨p, -, hp⟩ := huniq (c k i) (c k (i + 1)) (hpart k i)
      have e1 := hp (k, i) rfl
      have e2 := hp (k', i') hs.symm
      have hki : (k, i) = (k', i') := e1.trans e2.symm
      simp only [Prod.mk.injEq] at hki
      obtain ⟨rfl, rfl⟩ := hki
      have hne : c k i ≠ c k (i + 1) := fun e => fin5_succ_ne i (hinj k e)
      cases b <;> cases b' <;> simp_all [f]
    · rintro ⟨⟨u, v⟩, huv⟩
      obtain ⟨⟨k, i⟩, hp, -⟩ := huniq u v huv
      rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(k, i, false), by simp [f, h1, h2]⟩
      · exact ⟨(k, i, true), by simp [f, h1, h2]⟩
  have hc := Fintype.card_of_bijective hf
  rw [card_crossPairs] at hc
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  exact ⟨n, by omega⟩

/-- (c) Small negative cases, from the counting law. (1,1,3) has 7 edges: it fails divisibility
as well as the inequality. -/
theorem not_111 : ¬ HasC5Decomposition 1 1 1 := fun h => by have := card_law h; norm_num at this
theorem not_222 : ¬ HasC5Decomposition 2 2 2 := fun h => by have := card_law h; norm_num at this
theorem not_113 : ¬ HasC5Decomposition 1 1 3 := fun h => by have := card_law h; norm_num at this


theorem fin5_add4_ne (i : Fin 5) : i ≠ i + 4 := by revert i; decide
theorem fin5_add4_add1 (i : Fin 5) : i + 4 + 1 = i := by revert i; decide
theorem fin5_add1_add4 (i : Fin 5) : i + 1 + 4 = i := by revert i; decide

/-- Helper: two positions carrying the same side are the same position. -/
theorem side_index_unique {r s t n : ℕ} {c : Fin n → Fin 5 → V r s t}
    (hpart : ∀ k i, part (c k i) ≠ part (c k (i + 1)))
    (huniq : ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin 5, s(c p.1 p.2, c p.1 (p.2 + 1)) = s(u, v))
    {k k' : Fin n} {i i' : Fin 5}
    (h : s(c k i, c k (i + 1)) = s(c k' i', c k' (i' + 1))) : k = k' ∧ i = i' := by
  obtain ⟨p, -, hp⟩ := huniq (c k i) (c k (i + 1)) (hpart k i)
  have e := (hp (k, i) rfl).trans (hp (k', i') h.symm).symm
  simpa using e

/-- (d) Every vertex has even degree: its incident edges pair off along the cycles through it. -/
theorem degree_even {r s t : ℕ} (h : HasC5Decomposition r s t) (u : V r s t) :
    Even (Fintype.card {v : V r s t // part v ≠ part u}) := by
  obtain ⟨n, c, hinj, hpart, huniq⟩ := h
  let g : {p : Fin n × Fin 5 // c p.1 p.2 = u} × Bool → {v : V r s t // part v ≠ part u} :=
    fun q => if q.2 then ⟨c q.1.1.1 (q.1.1.2 + 4), fun e =>
        hpart q.1.1.1 (q.1.1.2 + 4) (by rw [fin5_add4_add1, q.1.2]; exact e)⟩
      else ⟨c q.1.1.1 (q.1.1.2 + 1), fun e => hpart q.1.1.1 q.1.1.2 (by rw [q.1.2]; exact e.symm)⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨⟨k, i⟩, hu⟩, b⟩ ⟨⟨⟨k', i'⟩, hu'⟩, b'⟩ hq
      simp only at hu hu'
      cases b <;> cases b' <;> simp only [g, Subtype.mk.injEq, Bool.false_eq_true, ↓reduceIte] at hq
      · have := side_index_unique hpart huniq (k := k) (k' := k') (i := i) (i' := i')
          (by rw [hu, hu', hq])
        obtain ⟨rfl, rfl⟩ := this; rfl
      · -- c k (i+1) = c k' (i'+4)
        have := side_index_unique hpart huniq (k := k) (k' := k') (i := i) (i' := i' + 4)
          (by rw [fin5_add4_add1, hu, hu', hq, Sym2.eq_swap])
        obtain ⟨rfl, rfl⟩ := this
        exact absurd (hinj k (hu.trans hu'.symm)) (fin5_add4_ne i').symm
      · have := side_index_unique hpart huniq (k := k) (k' := k') (i := i + 4) (i' := i')
          (by rw [fin5_add4_add1, hu, hu', hq, Sym2.eq_swap])
        obtain ⟨rfl, rfl⟩ := this
        exact absurd (hinj k (hu.trans hu'.symm)) (fin5_add4_ne i)
      · have := side_index_unique hpart huniq (k := k) (k' := k') (i := i + 4) (i' := i' + 4)
          (by rw [fin5_add4_add1, fin5_add4_add1, hu, hu', hq])
        obtain ⟨rfl, h2⟩ := this
        have : i = i' := by simpa using h2
        subst this; rfl
    · rintro ⟨v, hv⟩
      obtain ⟨⟨k, i⟩, hp, -⟩ := huniq u v (Ne.symm hv)
      rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(⟨(k, i), h1⟩, false), by simp [g, h2]⟩
      · refine ⟨(⟨(k, i + 1), h2⟩, true), ?_⟩
        simp only [g, ↓reduceIte, Subtype.mk.injEq]
        rw [fin5_add1_add4]; exact h1
  rw [← Fintype.card_of_bijective hg, Fintype.card_prod, Fintype.card_bool]
  exact ⟨_, (mul_two _)⟩

theorem card_ne_part_inl {r s t : ℕ} (a : Fin r) :
    Fintype.card {v : V r s t // part v ≠ part (Sum.inl a : V r s t)} = s + t := by
  rw [Fintype.card_subtype, Finset.card_filter]; simp [Fintype.sum_sum_type, part]
theorem card_ne_part_inm {r s t : ℕ} (a : Fin s) :
    Fintype.card {v : V r s t // part v ≠ part (Sum.inr (Sum.inl a) : V r s t)} = r + t := by
  rw [Fintype.card_subtype, Finset.card_filter]; simp [Fintype.sum_sum_type, part]
theorem card_ne_part_inr {r s t : ℕ} (a : Fin t) :
    Fintype.card {v : V r s t // part v ≠ part (Sum.inr (Sum.inr a) : V r s t)} = r + s := by
  rw [Fintype.card_subtype, Finset.card_filter]; simp [Fintype.sum_sum_type, part]

/-- (d) Parity law: condition (i) of the 1995 theorem. -/
theorem parity_law {r s t : ℕ} (h : HasC5Decomposition r s t) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) : r % 2 = s % 2 ∧ s % 2 = t % 2 := by
  have h1 := degree_even h (Sum.inl ⟨0, hr⟩)
  have h2 := degree_even h (Sum.inr (Sum.inl ⟨0, hs⟩))
  have h3 := degree_even h (Sum.inr (Sum.inr ⟨0, ht⟩))
  rw [card_ne_part_inl] at h1; rw [card_ne_part_inm] at h2; rw [card_ne_part_inr] at h3
  rw [Nat.even_iff] at h1 h2 h3
  omega

/-- On a 5-cycle, a proper colouring by parts 0, 1, 2 in which parts 0 and 1 are each used at
most once is impossible. -/
theorem pattern_impossible : ∀ q : Fin 5 → Fin 3, (∀ i, q i ≠ q (i + 1)) →
    (∀ i j, q i = q j → q i ≠ 2 → i = j) → False := by decide +kernel

/-- (c) K_{1,1,7} satisfies parity and divisibility (15 edges) and fails only the inequality;
it has no 5-cycle at all, so no decomposition: the definition respects condition (iii) here. -/
theorem not_117 : ¬ HasC5Decomposition 1 1 7 := by
  rintro ⟨n, c, hinj, hpart, huniq⟩
  obtain ⟨⟨k, _⟩, -, -⟩ := huniq (Sum.inl 0) (Sum.inr (Sum.inl 0)) (by decide)
  refine pattern_impossible (fun i => part (c k i)) (hpart k) ?_
  intro i j hij h2
  apply hinj k
  revert hij h2
  generalize c k i = x; generalize c k j = y
  revert x y; decide

/-- (e) The seven hypotheses of `Claim`, copied literally. -/
def Hyp (r s t : ℕ) : Prop :=
  0 < r ∧ r ≤ s ∧ s ≤ t ∧ r % 2 = s % 2 ∧ s % 2 = t % 2 ∧
    5 ∣ r * s + r * t + s * t ∧ t * (r + s) ≤ 4 * r * s

instance (r s t : ℕ) : Decidable (Hyp r s t) := by unfold Hyp; infer_instance

/-- `Hyp` is exactly the hypothesis list of `Claim`. -/
theorem claim_iff : Claim ↔ ∀ r s t, Hyp r s t → HasC5Decomposition r s t := by
  simp only [Claim, Hyp, and_imp]

/-- (e) Triples meeting every hypothesis: the hypotheses are neither contradictory nor vacuous. -/
theorem hyp_examples : Hyp 25 45 47 ∧ Hyp 3 5 5 ∧ Hyp 1 3 3 ∧ Hyp 2 2 4 := by decide

/-- (e) Triples failing exactly one hypothesis: (1,5,5) and (1,1,7) only the inequality,
(3,3,3) only divisibility, (3,4,4) only parity. -/
theorem hyp_counterexamples :
    (¬ Hyp 1 5 5 ∧ (5 * (1 + 5) > 4 * 1 * 5) ∧ 5 ∣ 1 * 5 + 1 * 5 + 5 * 5) ∧
    (¬ Hyp 1 1 7 ∧ (7 * (1 + 1) > 4 * 1 * 1) ∧ 5 ∣ 1 * 1 + 1 * 7 + 1 * 7) ∧
    (¬ Hyp 3 3 3 ∧ ¬ 5 ∣ 3 * 3 + 3 * 3 + 3 * 3 ∧ 3 * (3 + 3) ≤ 4 * 3 * 3) ∧
    (¬ Hyp 3 4 4 ∧ 3 % 2 ≠ 4 % 2 ∧ 5 ∣ 3 * 4 + 3 * 4 + 4 * 4 ∧ 4 * (3 + 4) ≤ 4 * 3 * 4) := by
  decide

end TripartiteC5Sanity

#print axioms TripartiteC5Sanity.decomp_133
#print axioms TripartiteC5Sanity.card_law
#print axioms TripartiteC5Sanity.not_111
#print axioms TripartiteC5Sanity.not_222
#print axioms TripartiteC5Sanity.not_113
#print axioms TripartiteC5Sanity.not_117
#print axioms TripartiteC5Sanity.degree_even
#print axioms TripartiteC5Sanity.parity_law
#print axioms TripartiteC5Sanity.claim_iff
#print axioms TripartiteC5Sanity.hyp_examples
#print axioms TripartiteC5Sanity.hyp_counterexamples
