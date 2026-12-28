import conjectures.queue_paper.Lemma38

/-! The choice of the path, Lemmas 3.7 and 3.8, inequality (3) and Theorem 2.3. -/

set_option linter.unusedSectionVars false

namespace QueuePaper

variable {D : ℕ} [LinearOrder (Left D)] [LinearOrder (Right D)] {κ : Type} [Fintype κ]
  [LinearOrder κ] (φ : Left D → Right D → κ)

/-- For fewer than `L / 2` colours, `|H_t| ≤ 1 + t C ≤ L² = 4^D`. -/
theorem card_historyFamily_le (hC : 2 * Fintype.card κ < L D) (p : P D) :
    (historyFamily φ p).card ≤ 4 ^ D := by
  have h1 := card_historyFamily (φ := φ) p
  have h2 : p.depth ≤ L D := Node.depth_le p.2.1
  have h3 : (4 : ℕ) ^ D = L D * L D := by unfold L; rw [← mul_pow]; norm_num
  rw [h3]
  nlinarith [Nat.mul_le_mul_right (Fintype.card κ) h2]

/-- **Lemma 3.8.** Two samples can be merged after step `t = depth p` such that, for every
`H ∈ H_t`, the density of `H` in the new sample is at most the average of its densities in the
two old samples plus `1 / (2 D)`. -/
theorem lemma_3_8 (hD : 1 ≤ D) (hC : 2 * Fintype.card κ < L D) (p : P D) (σ₁ σ₂ : Sample D) :
    ∃ σ : Sample D, (∀ i, σ i = σ₁ i ∨ σ i = σ₂ i) ∧ ∀ H ∈ historyFamily φ p,
      density σ H ≤ (density σ₁ H + density σ₂ H) / 2 + 1 / (2 * D) :=
  merge hD σ₁ σ₂ _ (card_historyFamily_le φ hC p)

/-! ### The samples that occur during the construction -/

/-- `Made φ p h J σ`: the sample `σ` of the set `J` of `2^h` steps occurs during the
construction of the path that ends at `p`. A sample is made from a single step, or by a merge
after some step `t` which satisfies Lemma 3.8. -/
inductive Made (p : P D) : ℕ → Finset ℕ → Sample D → Prop
  | single (t : ℕ) : Made p 0 {t} fun _ => t
  | merge {h : ℕ} {J₁ J₂ : Finset ℕ} {σ₁ σ₂ σ : Sample D} {t : ℕ} (h1 : 1 ≤ t)
      (ht : t ≤ p.depth) (m₁ : Made p h J₁ σ₁) (m₂ : Made p h J₂ σ₂) (disj : Disjoint J₁ J₂)
      (le₁ : ∀ i, σ₁ i ≤ t) (le₂ : ∀ i, σ₂ i ≤ t) (pick : ∀ i, σ i = σ₁ i ∨ σ i = σ₂ i)
      (dens : ∀ H ∈ historyFamily φ (p.up t),
        density σ H ≤ (density σ₁ H + density σ₂ H) / 2 + 1 / (2 * D)) :
      Made p (h + 1) (J₁ ∪ J₂) σ

variable {φ}

theorem Made.card {p : P D} {h : ℕ} {J : Finset ℕ} {σ : Sample D} (m : Made φ p h J σ) :
    J.card = 2 ^ h := by
  induction m with
  | single t => simp
  | merge _ _ _ _ disj _ _ _ _ i₁ i₂ => rw [Finset.card_union_of_disjoint disj, i₁, i₂]; ring

/-- The samples of the path to `p` are samples of the path to any node below `p`. -/
theorem Made.extend {p q : P D} (hpq : p.depth ≤ q.depth)
    (hup : ∀ t, 1 ≤ t → t ≤ p.depth → q.up t = p.up t) {h : ℕ} {J : Finset ℕ} {σ : Sample D}
    (m : Made φ p h J σ) : Made φ q h J σ := by
  induction m with
  | single t => exact .single t
  | merge h1 ht _ _ disj le₁ le₂ pick dens i₁ i₂ =>
    exact .merge h1 (ht.trans hpq) i₁ i₂ disj le₁ le₂ pick (by rwa [hup _ h1 ht])

theorem Made.const {p : P D} {J : Finset ℕ} {σ : Sample D} (m : Made φ p 0 J σ) :
    ∃ t, σ = fun _ => t := by
  cases m with
  | single t => exact ⟨t, rfl⟩

theorem density_single (hD : 1 ≤ D) (t : ℕ) (H : Finset ℕ) :
    density (D := D) (fun _ => t) H = if t ∈ H then 1 else 0 := by
  have hN : (0 : ℝ) < N D := by exact_mod_cast N_pos hD
  rw [density_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc, mul_div_cancel₀ _ hN.ne']
  rfl

/-- **Inequality (3).** -/
theorem inequality_3 (hD : 1 ≤ D) {p : P D} {H : Finset ℕ} (hH : H ∈ historyFamily φ p) {h : ℕ}
    {J : Finset ℕ} {σ : Sample D} (m : Made φ p h J σ) :
    density σ H ≤ ((H ∩ J).card : ℝ) / J.card + h / (2 * D) := by
  classical
  induction m with
  | single t =>
    rw [density_single hD]
    by_cases ht : t ∈ H
    · rw [ite_eq_left ht, Finset.inter_singleton_of_mem ht]; simp
    · rw [ite_eq_right ht, Finset.inter_singleton_of_notMem ht]; simp
  | @merge h J₁ J₂ σ₁ σ₂ σ t h1 ht m₁ m₂ disj le₁ le₂ pick dens i₁ i₂ =>
    -- all entries are at most `t`, so only `H ∩ {1, ..., t}` matters
    have cut : ∀ τ : Sample D, (∀ i, τ i ≤ t) → density τ (H.filter (· ≤ t)) = density τ H := by
      intro τ hτ
      unfold density
      congr 3
      ext i
      simp [hτ i]
    have leσ : ∀ i, σ i ≤ t := fun i => (pick i).elim (fun h => h ▸ le₁ i) fun h => h ▸ le₂ i
    have key := dens _ (lemma_3_5 hH h1 ht)
    rw [cut _ leσ, cut _ le₁, cut _ le₂] at key
    have c₁ := m₁.card
    have c₂ := m₂.card
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (disj.mono Finset.inter_subset_right Finset.inter_subset_right),
      Finset.card_union_of_disjoint disj]
    rw [c₁] at i₁
    rw [c₂] at i₂
    rw [c₁, c₂]
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    push_cast at i₁ i₂ ⊢
    have hp : (0 : ℝ) < 2 ^ h := by positivity
    calc density σ H ≤ (density σ₁ H + density σ₂ H) / 2 + 1 / (2 * D) := key
      _ ≤ ((((H ∩ J₁).card : ℝ) / 2 ^ h + h / (2 * D)) +
          (((H ∩ J₂).card : ℝ) / 2 ^ h + h / (2 * D))) / 2 + 1 / (2 * D) := by gcongr
      _ = _ := by field_simp; ring

/-! ### The list of samples -/

variable (φ)

/-- `State φ p t l`: after step `t` and the subsequent merges, `l` is the list of samples, the
last sample first, each given with its height (the exponent of its size). They are samples of
sets of consecutive steps that partition `{1, ..., t}`, of pairwise distinct sizes. -/
inductive State (p : P D) : ℕ → List (ℕ × Sample D) → Prop
  | nil : State p 0 []
  | cons {a : ℕ} {l : List (ℕ × Sample D)} {h : ℕ} {σ : Sample D} (s : State p a l)
      (lt : ∀ x ∈ l, h < x.1) (m : Made φ p h (Finset.Ioc a (a + 2 ^ h)) σ) :
      State p (a + 2 ^ h) ((h, σ) :: l)

variable {φ}

theorem State.extend {p q : P D} (hpq : p.depth ≤ q.depth)
    (hup : ∀ t, 1 ≤ t → t ≤ p.depth → q.up t = p.up t) {t : ℕ} {l : List (ℕ × Sample D)}
    (s : State φ p t l) : State φ q t l := by
  induction s with
  | nil => exact .nil
  | cons _ lt m ih => exact .cons ih lt (m.extend hpq hup)

theorem State.sum {p : P D} {t : ℕ} {l : List (ℕ × Sample D)} (s : State φ p t l) :
    t = ((l.map Prod.fst).map (2 ^ ·)).sum := by
  induction s with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem State.heights {p : P D} {t : ℕ} {l : List (ℕ × Sample D)} (s : State φ p t l) :
    (l.map Prod.fst).Pairwise (· < ·) := by
  induction s with
  | nil => simp
  | cons _ lt _ ih =>
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun h hh => ?_, ih⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    exact lt x hx

theorem State.made {p : P D} {t : ℕ} {l : List (ℕ × Sample D)} (s : State φ p t l) :
    ∀ x ∈ l, ∃ J, Made φ p x.1 J x.2 := by
  induction s with
  | nil => simp
  | cons _ _ m ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, m⟩
    · exact ih x hx

/-- Merging, while the last two samples have the same size. The new list has no new entries. -/
theorem State.push (hD : 1 ≤ D) (hC : 2 * Fintype.card κ < L D) {p : P D} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s ≤ p.depth) : ∀ (l : List (ℕ × Sample D)) (a h : ℕ) (σ : Sample D),
    State φ p a l → (∀ x ∈ l, h ≤ x.1) → Made φ p h (Finset.Ioc a (a + 2 ^ h)) σ →
    (∀ x ∈ l, ∀ i, x.2 i ∈ S) → (∀ i, σ i ∈ S) →
    ∃ l', State φ p (a + 2 ^ h) l' ∧ ∀ x ∈ l', ∀ i, x.2 i ∈ S := by
  intro l
  induction l with
  | nil =>
    intro a h σ s _ m _ hσ
    exact ⟨_, .cons s (by simp) m, by simpa using hσ⟩
  | cons x l ih =>
    intro a h σ s le m hl hσ
    rcases (le x (List.mem_cons_self ..)).lt_or_eq with lt | rfl
    · -- the new sample is smaller than all others
      refine ⟨_, .cons s (fun y hy => ?_) m, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact lt
        · exact lt.trans ((List.pairwise_cons.mp (List.map_cons ▸ s.heights)).1 _
            (List.mem_map_of_mem hy))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hσ
        · exact hl y hy
    · -- the last two samples have the same size
      cases s with
      | @cons a _ h σ₁ s lt m₁ =>
        have h₁ : ∀ i, σ₁ i ∈ S := hl _ (List.mem_cons_self ..)
        obtain ⟨σ', pick, dens⟩ := lemma_3_8 φ hD hC p σ₁ σ
        have e : a + 2 ^ h + 2 ^ h = a + 2 ^ (h + 1) := by rw [pow_succ]; omega
        have eJ : Finset.Ioc a (a + 2 ^ h) ∪ Finset.Ioc (a + 2 ^ h) (a + 2 ^ h + 2 ^ h) =
            Finset.Ioc a (a + 2 ^ (h + 1)) := by
          rw [← e]
          exact Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have m' : Made φ p (h + 1) (Finset.Ioc a (a + 2 ^ (h + 1))) σ' := by
          rw [← eJ]
          refine .merge p.depth_pos le_rfl m₁ m ?_ (fun i => hS _ (h₁ i)) (fun i => hS _ (hσ i))
            pick (by rwa [p.up_self])
          rw [Finset.disjoint_left]
          intro x hx hx'
          rw [Finset.mem_Ioc] at hx hx'
          omega
        simp only
        rw [e]
        exact ih a (h + 1) σ' s (fun y hy => lt y hy) m'
          (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          fun i => (pick i).elim (fun h => h ▸ h₁ i) fun h => h ▸ hσ i

/-- The steps that occur in some sample of the list. -/
def entries (l : List (ℕ × Sample D)) : Finset ℕ :=
  l.toFinset.biUnion fun x => Finset.univ.image x.2

theorem mem_entries {l : List (ℕ × Sample D)} {s : ℕ} :
    s ∈ entries l ↔ ∃ x ∈ l, ∃ i, x.2 i = s := by
  simp [entries]

/-- **Lemma 3.7**, the bound on the size of the next kept set. -/
theorem lemma_3_7 (hD : 1 ≤ D) {p : P D} {t : ℕ} (ht : t < L D) {l : List (ℕ × Sample D)}
    (s : State φ p t l) : (entries l).card + 1 ≤ k₀ D := by
  classical
  -- all heights are smaller than `D`
  have small : ∀ x ∈ l, x.1 < D := by
    intro x hx
    have h1 : 2 ^ x.1 ≤ t := by
      rw [s.sum]
      exact List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.mem_map_of_mem hx))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 ht)
  have nodup : (l.map Prod.fst).Nodup := s.heights.imp fun h => h.ne
  let w (h : ℕ) : ℕ := if h = 0 then 1 else N D
  have h1 : (entries l).card ≤ ∑ x ∈ l.toFinset, w x.1 := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨J, m⟩ := s.made x (List.mem_toFinset.mp hx)
    obtain ⟨h, σ⟩ := x
    simp only [w]
    split_ifs with h0
    · subst h0
      obtain ⟨t, rfl⟩ := m.const
      have : Finset.univ.image (fun _ : Fin (N D) => t) ⊆ {t} :=
        Finset.image_subset_iff.mpr fun _ _ => Finset.mem_singleton_self _
      exact Finset.card_le_card this
    · exact Finset.card_image_le.trans (by simp)
  have h2 : ∑ x ∈ l.toFinset, w x.1 ≤ ∑ h ∈ Finset.range D, w h := by
    rw [← Finset.sum_image (f := w) (g := Prod.fst) (s := l.toFinset) ?_]
    · refine Finset.sum_le_sum_of_subset fun h hh => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_range.mpr (small x (List.mem_toFinset.mp hx))
    · intro x hx y hy h
      exact List.inj_on_of_nodup_map nodup (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have h3 : ∑ h ∈ Finset.range (d + 1), w h = d * N (d + 1) + 1 := by
    rw [Finset.sum_range_succ']
    simp [w]
  have h4 : 3 ≤ N (d + 1) := by
    unfold N
    have : 0 < (d + 1) ^ 3 := by positivity
    omega
  have h5 : k₀ (d + 1) = d * N (d + 1) + N (d + 1) := by unfold k₀; ring
  omega

/-- After step `L`, one sample is left. -/
theorem State.last {p : P D} {l : List (ℕ × Sample D)} (s : State φ p (L D) l) :
    ∃ σ, l = [(D, σ)] ∧ Made φ p D (Finset.Icc 1 (L D)) σ := by
  have nodup : (l.map Prod.fst).Nodup := s.heights.imp fun h => h.ne
  have h1 : ∑ h ∈ (l.map Prod.fst).toFinset, 2 ^ h = ∑ h ∈ {D}, 2 ^ h := by
    rw [List.sum_toFinset _ nodup, Finset.sum_singleton]
    exact s.sum.symm
  have h2 := Finset.geomSum_injective le_rfl h1
  have h3 : l.map Prod.fst = [D] := by
    have mem : ∀ x, x ∈ l.map Prod.fst ↔ x = D := by
      intro x; rw [← List.mem_toFinset, h2, Finset.mem_singleton]
    exact List.perm_singleton.mp ((List.perm_ext_iff_of_nodup nodup (by simp)).mpr
      (by simpa using mem))
  obtain ⟨⟨h, σ⟩, rfl, hh⟩ := List.map_eq_singleton_iff.mp h3
  obtain rfl : h = D := hh
  refine ⟨σ, rfl, ?_⟩
  generalize ht : L h = t at s ⊢
  cases s with
  | cons s _ m =>
    cases s with
    | nil => exact m

/-! ### The path -/

/-- One step of the construction: the new node `q` at depth `t + 1`, the sample of `{t + 1}`, and
the merges. -/
theorem step (hD : 1 ≤ D) (hC : 2 * Fintype.card κ < L D) {q : P D} {t : ℕ}
    (hq : q.depth = t + 1) {l : List (ℕ × Sample D)} (s : State φ q t l)
    (hl : ∀ x ∈ l, ∀ i, x.2 i ∈ q.kept) :
    ∃ l', State φ q (t + 1) l' ∧ ∀ x ∈ l', ∀ i, x.2 i ∈ q.act := by
  have h := State.push hD hC (p := q) (S := q.act) (fun s hs => (q.act_bounds hs).2) l t 0
    (fun _ => t + 1) s (fun _ _ => Nat.zero_le _) (by
      have e : Finset.Ioc t (t + 2 ^ 0) = {t + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton, pow_zero]; omega
      rw [e]; exact .single _) (fun x hx i => q.kept_subset (hl x hx i))
      (fun _ => hq ▸ q.self_mem_act)
  simpa using h

/-- The construction of the path: for every step `t` there is a node `p_t` of depth `t`, such
that all nodes on the path to it are good, together with the list of samples after step `t`. By
Lemma 3.7, all entries of these samples lie in the active set of `p_t`. -/
theorem path_exists (hD : 1 ≤ D) (hC : 2 * Fintype.card κ < L D) (t : ℕ) (h1 : 1 ≤ t)
    (ht : t ≤ L D) : ∃ p : P D, p.depth = t ∧ AllGood φ p ∧
      ∃ l, State φ p t l ∧ ∀ x ∈ l, ∀ i, x.2 i ∈ p.act := by
  have hC' : Fintype.card κ < L D := by omega
  induction t, h1 using Nat.le_induction with
  | base =>
    have hL : 0 < L D := by unfold L; positivity
    obtain ⟨i, good⟩ := lemma_3_2 φ hC' (p := .root) trivial hL (K := ∅) (by simp) (by
      have : 0 < k₀ D := by unfold k₀; exact Nat.mul_pos hD (N_pos hD)
      rwa [Finset.card_empty, zero_add])
    generalize hq : childP (D := D) (p := .root) _ _ _ _ i = q at good
    have hd : q.depth = 1 := by rw [← hq]; rfl
    obtain ⟨l, h2, h3⟩ := step (φ := φ) hD hC (q := q) (t := 0) hd .nil (by simp)
    refine ⟨q, hd, fun s hs hs' => ?_, l, h2, h3⟩
    rw [q.up_of_ge (by omega), ← hq]; exact good
  | succ t h1 ih =>
    obtain ⟨p, hp, allgood, l, s, hl⟩ := ih (by omega)
    have sub : entries l ⊆ p.1.act := by
      intro x hx
      obtain ⟨y, hy, i, rfl⟩ := mem_entries.mp hx
      exact hl y hy i
    have hd : p.1.depth < L D := by change p.depth < L D; omega
    obtain ⟨i, good⟩ := lemma_3_2 φ hC' p.2.1 hd sub (lemma_3_7 hD (by omega) s)
    generalize hq : childP p.2.1 hd sub (lemma_3_7 hD (by omega) s) i = q at good
    have qd : q.depth = t + 1 := by
      have : q.depth = p.depth + 1 := by rw [← hq]; rfl
      omega
    have qk : q.kept = entries l := by rw [← hq]; rfl
    have qup : ∀ s, 1 ≤ s → s ≤ p.depth → q.up s = p.up s := by
      intro s hs hs'
      refine Subtype.ext ?_
      rw [P.up_val _ hs, P.up_val _ hs, ← hq]
      exact ite_eq_left hs'
    obtain ⟨l', h2, h3⟩ := step (φ := φ) hD hC qd (s.extend (by omega) qup) (by
      intro x hx i; rw [qk]; exact mem_entries.mpr ⟨x, hx, i, rfl⟩)
    refine ⟨q, qd, fun s hs hs' => ?_, l', h2, h3⟩
    rcases hs'.lt_or_eq with lt | rfl
    · rw [qup s hs (by omega)]; exact allgood s hs (by omega)
    · rw [q.up_self]; exact good

/-- The main step of the proof of Theorem 2.3: a monotone colouring has at least `L / 2`
colours. -/
theorem colours_ge (hD : 1 ≤ D) (mono : IsMonotone (Edge D) φ) : L D ≤ 2 * Fintype.card κ := by
  by_contra! hC
  have hL : 1 ≤ L D := by unfold L; exact Nat.one_le_two_pow
  obtain ⟨p, hp, good, l, s, hl⟩ := path_exists (φ := φ) hD hC (L D) hL le_rfl
  obtain ⟨σ, rfl, m⟩ := s.last
  obtain ⟨c, occ, sub⟩ := lemma_3_6 mono p good
  have hH : history φ p c ∈ historyFamily φ p :=
    mem_historyFamily.mpr (.inr ⟨p.depth, c, p.depth_pos, le_rfl, by rwa [p.up_self],
      by rw [p.up_self]⟩)
  -- the density of this history in the last sample is 1
  have one : density σ (history φ p c) = 1 := by
    have hN : (0 : ℝ) < N D := by exact_mod_cast N_pos hD
    unfold density
    rw [Finset.filter_true_of_mem fun i _ => sub (hl _ (List.mem_singleton_self _) i)]
    simp [hN.ne']
  have key := inequality_3 hD hH m
  rw [one, m.card] at key
  have h1 : ((history φ p c ∩ Finset.Icc 1 (L D)).card : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
      (lemma_3_4 mono p c good occ)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (D : ℝ) / (2 * D) = 1 / 2 := by field_simp
  have h3 : (2 * Fintype.card κ : ℝ) < 2 ^ D := by
    have : (2 * Fintype.card κ : ℕ) < 2 ^ D := hC
    exact_mod_cast this
  have h4 : ((history φ p c ∩ Finset.Icc 1 (L D)).card : ℝ) / 2 ^ D < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  rw [h2] at key
  push_cast at key
  linarith

end QueuePaper
