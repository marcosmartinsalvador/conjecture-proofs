import conjectures.berge_fulkerson_surfaces.NetBasic

/-!
# Removing a vertex of degree 2

The two edges at a vertex of degree 2 become one: the dart `q` moves to the vertex at the other end of
the edge of `p`, and that edge is removed.
-/

namespace BFS

open Finset Classical

variable {D V L : Type}

section
variable {S : Finset D} {a : D → D} {v : D → V} {lam : D → Sym2 L} {x : V} {p q : D}

/-- The live darts after the step. -/
noncomputable def cS (S : Finset D) (a : D → D) (p : D) : Finset D := (S.erase p).erase (a p)

/-- The vertices of the darts after the step. -/
noncomputable def cv (a : D → D) (v : D → V) (p q : D) : D → V := Function.update v q (v (a p))

theorem mem_cS {d : D} : d ∈ cS S a p ↔ d ≠ a p ∧ d ≠ p ∧ d ∈ S := by simp [cS]

structure Two (S : Finset D) (a : D → D) (v : D → V) (x : V) (p q : D) : Prop where
  pq : p ≠ q
  hs : star S v x = {p, q}
  apq : a p ≠ q

variable (N : Net S a v lam) (T : Two S a v x p q)
include N T

theorem Two.pS : p ∈ S ∧ v p = x := mem_star.mp (by rw [T.hs]; simp)
theorem Two.qS : q ∈ S ∧ v q = x := mem_star.mp (by rw [T.hs]; simp)
theorem Two.only {d : D} (hd : d ∈ S) (hv : v d = x) : d = p ∨ d = q := by
  have : d ∈ star S v x := mem_star.mpr ⟨hd, hv⟩
  rw [T.hs] at this
  simpa using this
theorem Two.apx : v (a p) ≠ x := by
  intro h
  rcases T.only N (N.mem _ (T.pS N).1) h with h | h
  · exact N.ne _ h
  · exact T.apq h
theorem Two.aqp : a q ≠ p := by
  intro h
  exact T.apq (by rw [← h, N.inv])
theorem Two.aqx : v (a q) ≠ x := by
  intro h
  rcases T.only N (N.mem _ (T.qS N).1) h with h | h
  · exact T.aqp N h
  · exact N.ne _ h

/-- At every vertex other than `x` the old darts are the new ones with `a p` in the place of `q`. -/
theorem star_c {y : V} (hy : y ≠ x) :
    star S v y = (star (cS S a p) (cv a v p q) y).image (Equiv.swap q (a p)) := by
  have hp := T.pS N
  have hq := T.qS N
  ext d
  simp only [mem_star, mem_image, mem_cS]
  constructor
  · rintro ⟨hd, hv⟩
    by_cases h : d = a p
    · refine ⟨q, ⟨⟨T.apq.symm, T.pq.symm, hq.1⟩, ?_⟩, ?_⟩
      · simp [cv, ← h, hv]
      · simp [h]
    · have hdq : d ≠ q := by rintro rfl; exact hy (hv.symm.trans hq.2)
      have hdp : d ≠ p := by rintro rfl; exact hy (hv.symm.trans hp.2)
      exact ⟨d, ⟨⟨h, hdp, hd⟩, by simp [cv, hdq, hv]⟩, Equiv.swap_apply_of_ne_of_ne hdq h⟩
  · rintro ⟨e, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    by_cases h : e = q
    · subst h
      simp only [cv, Function.update_self] at h4
      simp [N.mem _ hp.1, h4]
    · rw [Equiv.swap_apply_of_ne_of_ne h h1]
      simp only [cv, Function.update_of_ne h] at h4
      exact ⟨h3, h4⟩

theorem star_cx : star (cS S a p) (cv a v p q) x = ∅ := by
  ext d
  simp only [mem_star, mem_cS, notMem_empty, iff_false, not_and]
  rintro ⟨h1, h2, h3⟩ h4
  by_cases h : d = q
  · subst h
    simp only [cv, Function.update_self] at h4
    exact T.apx N h4
  · simp only [cv, Function.update_of_ne h] at h4
    rcases T.only N h3 h4 with h' | h'
    · exact h2 h'
    · exact h h'

theorem star_c_card {y : V} (hy : y ≠ x) :
    (star (cS S a p) (cv a v p q) y).card = (star S v y).card := by
  rw [star_c N T hy, card_image_of_injective _ (Equiv.injective _)]

theorem lam_pq : lam p = lam q := N.lam2 p q T.pq x T.hs

theorem lam_swap (d : D) : lam (Equiv.swap q (a p) d) = lam d := by
  have h : lam (a p) = lam q := by rw [N.lama p (T.pS N).1, lam_pq N T]
  by_cases h1 : d = q
  · subst h1; simp [h]
  · by_cases h2 : d = a p
    · subst h2; simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem net_c : Net (cS S a p) a (cv a v p q) lam where
  inv := N.inv
  ne := N.ne
  mem := by
    intro d hd
    rw [mem_cS] at hd ⊢
    refine ⟨fun h => hd.2.1 ?_, fun h => hd.1 ?_, N.mem _ hd.2.2⟩
    · rw [← N.inv d, h, N.inv]
    · rw [← h, N.inv]
  deg := by
    intro d hd
    have hne : cv a v p q d ≠ x := by
      intro h
      have : d ∈ star (cS S a p) (cv a v p q) x := mem_star.mpr ⟨hd, h⟩
      rw [star_cx N T] at this
      simp at this
    rw [star_c_card N T hne]
    have : 0 < (star S v (cv a v p q d)).card := by
      rw [← star_c_card N T hne]
      exact card_pos.mpr ⟨d, mem_star.mpr ⟨hd, rfl⟩⟩
    obtain ⟨e, he⟩ := card_pos.mp this
    rw [mem_star] at he
    rw [← he.2]
    exact N.deg e he.1
  lama := fun d hd => N.lama d (mem_cS.mp hd).2.2
  lam2 := by
    intro p1 q1 h1 y hs
    have hy : y ≠ x := by
      rintro rfl
      rw [star_cx N T] at hs
      exact absurd hs.symm (by simp)
    have := star_c N T hy
    rw [hs, image_insert, image_singleton] at this
    have := N.lam2 _ _ (fun h => h1 (Equiv.injective _ h)) y this
    rwa [lam_swap N T, lam_swap N T] at this
  lam3 := by
    intro p1 q1 r1 h1 h2 h3 y hs
    have hy : y ≠ x := by
      rintro rfl
      rw [star_cx N T] at hs
      exact absurd hs.symm (by simp)
    have := star_c N T hy
    rw [hs, image_insert, image_insert, image_singleton] at this
    have := N.lam3 _ _ _ (fun h => h1 (Equiv.injective _ h)) (fun h => h2 (Equiv.injective _ h))
      (fun h => h3 (Equiv.injective _ h)) y this
    rwa [lam_swap N T, lam_swap N T, lam_swap N T] at this

theorem con_c (C : Con S a v) : Con (cS S a p) a (cv a v p q) := by
  have hp := T.pS N
  have hq := T.qS N
  intro A h1 h2
  let A' : Set V := {y | if y = x then v (a p) ∈ A else y ∈ A}
  have key : ∀ d ∈ cS S a p, (v d ∈ A' ↔ cv a v p q d ∈ A) := by
    intro d hd
    rw [mem_cS] at hd
    by_cases h : d = q
    · subst h
      simp [A', cv, hq.2]
    · have : v d ≠ x := fun h' => (T.only N hd.2.2 h').elim hd.2.1 h
      simp [A', cv, this, h]
  have hsub : cut S a v A' ⊆ cut (cS S a p) a (cv a v p q) A := by
    intro d hd
    rw [mem_cut] at hd ⊢
    have hx : x ∈ A' ↔ v (a p) ∈ A := by simp [A']
    have hy : v (a p) ∈ A' ↔ v (a p) ∈ A := by simp [A', T.apx N]
    have hdS : d ∈ cS S a p := by
      rw [mem_cS]
      refine ⟨?_, ?_, hd.1⟩
      · rintro rfl
        rw [N.inv, hp.2, hx, hy] at hd
        exact hd.2.2 hd.2.1
      · rintro rfl
        rw [hp.2, hx, hy] at hd
        exact hd.2.2 hd.2.1
    refine ⟨hdS, (key d hdS).mp hd.2.1, ?_⟩
    rw [← key (a d) ((net_c N T).mem d hdS)]
    exact hd.2.2
  refine le_trans (C A' ?_ ?_) (card_le_card hsub)
  · obtain ⟨d, hd, h⟩ := h1
    exact ⟨d, (mem_cS.mp hd).2.2, (key d hd).mpr h⟩
  · obtain ⟨d, hd, h⟩ := h2
    exact ⟨d, (mem_cS.mp hd).2.2, fun h' => h ((key d hd).mp h')⟩

theorem used_c [Fintype L] : used (cS S a p) lam = used S lam := by
  ext l
  simp only [used, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, (mem_cS.mp hd).2.2, h⟩
  · rintro ⟨d, hd, h⟩
    have hqS : q ∈ cS S a p := mem_cS.mpr ⟨T.apq.symm, T.pq.symm, (T.qS N).1⟩
    by_cases h1 : d = p
    · subst h1
      exact ⟨q, hqS, by rwa [← lam_pq N T]⟩
    · by_cases h2 : d = a p
      · subst h2
        rw [N.lama p (T.pS N).1] at h
        exact ⟨q, hqS, by rwa [← lam_pq N T]⟩
      · exact ⟨d, mem_cS.mpr ⟨h2, h1, hd⟩, h⟩

theorem cub_c [Fintype V] : cub (cS S a p) (cv a v p q) = cub S v := by
  ext y
  simp only [cub, mem_filter, mem_univ, true_and]
  by_cases h : y = x
  · subst h
    rw [star_cx N T, T.hs, card_pair T.pq]
    simp
  · rw [star_c_card N T h]

theorem col_c (h : Colourable (cS S a p) a (cv a v p q)) : Colourable S a v := by
  have hp := T.pS N
  have hq := T.qS N
  have hqS : q ∈ cS S a p := mem_cS.mpr ⟨T.apq.symm, T.pq.symm, hq.1⟩
  obtain ⟨c, hc⟩ := h
  let c' : D → Finset (Fin 6) := fun d => if d = p ∨ d = a p then c q else c d
  have cq : c' q = c q := by simp [c']
  refine ⟨c', ?_, ?_, ?_⟩
  · intro d hd
    by_cases h : d = p ∨ d = a p
    · simp only [c', h, if_true]; exact hc.two q hqS
    · simp only [c', h, if_false]
      push_neg at h
      exact hc.two d (mem_cS.mpr ⟨h.2, h.1, hd⟩)
  · intro d hd
    by_cases h : d = p ∨ d = a p
    · have : a d = p ∨ a d = a p := by
        rcases h with h | h
        · right; rw [h]
        · left; rw [h, N.inv]
      simp only [c', h, this, if_true]
    · have : ¬ (a d = p ∨ a d = a p) := by
        push_neg at h ⊢
        exact ⟨fun h' => h.2 (by rw [← h', N.inv]), fun h' => h.1 (by rw [← N.inv d, h', N.inv])⟩
      simp only [c', h, this, if_false]
      push_neg at h
      exact hc.sym d (mem_cS.mpr ⟨h.2, h.1, hd⟩)
  · intro y _
    by_cases hy : y = x
    · subst hy
      rw [vok_two T.pq T.hs, cq]
      simp [c']
    · intro i
      have := hc.ok y trivial i
      rw [star_c_card N T hy] at this
      rw [← this, star_c N T hy, filter_image, card_image_of_injective _ (Equiv.injective _)]
      congr 2
      refine filter_congr fun d hd => ?_
      rw [mem_star, mem_cS] at hd
      by_cases h : d = q
      · subst h; simp [c']
      · rw [Equiv.swap_apply_of_ne_of_ne h hd.1.1]
        simp [c', hd.1.1, hd.1.2.1]

end

/-- When the two darts of a vertex of degree 2 are the ends of one edge, there is nothing else. -/
theorem col_circle {S : Finset D} {a : D → D} {v : D → V} {lam : D → Sym2 L} (N : Net S a v lam)
    (C : Con S a v) {x : V} {p q : D} (hpq : p ≠ q) (hs : star S v x = {p, q}) (h : a p = q) :
    Colourable S a v := by
  have hq : a q = p := by rw [← h, N.inv]
  have hall : ∀ d ∈ S, v d = x := by
    by_contra hne
    push_neg at hne
    obtain ⟨d, hd, hx⟩ := hne
    have hpS : p ∈ star S v x := by rw [hs]; simp
    rw [mem_star] at hpS
    have := C {x} ⟨p, hpS.1, by simpa using hpS.2⟩ ⟨d, hd, by simpa using hx⟩
    have h0 : cut S a v {x} = ∅ := by
      ext e
      simp only [mem_cut, Set.mem_singleton_iff, notMem_empty, iff_false, not_and, not_not]
      intro he hv
      have : e ∈ star S v x := mem_star.mpr ⟨he, hv⟩
      rw [hs] at this
      have hqS : q ∈ star S v x := by rw [hs]; simp
      rw [mem_star] at hqS
      rcases mem_insert.mp this with rfl | h'
      · rw [h]; exact hqS.2
      · rw [mem_singleton.mp h', hq]; exact hpS.2
    rw [h0] at this
    simp at this
  refine ⟨fun _ => {0, 1}, fun _ _ => rfl, fun _ _ => rfl, fun y _ => ?_⟩
  by_cases hy : y = x
  · subst hy
    rw [vok_two hpq hs]
  · have : star S v y = ∅ := by
      ext d
      simp only [mem_star, notMem_empty, iff_false, not_and]
      intro hd h'
      exact hy (h'.symm.trans (hall d hd))
    intro i
    rw [this]
    simp

/-- One step: a vertex of degree 2 can be removed. -/
theorem step_two [Fintype L] [Fintype V] {S : Finset D} {a : D → D} {v : D → V} {lam : D → Sym2 L}
    (N : Net S a v lam) (C : Con S a v) {x : V} (hx : (star S v x).card = 2) :
    Colourable S a v ∨ ∃ S' v', S'.card < S.card ∧ Net S' a v' lam ∧ Con S' a v' ∧
      used S' lam = used S lam ∧ cub S' v' = cub S v ∧ (Colourable S' a v' → Colourable S a v) := by
  obtain ⟨p, q, hpq, hs⟩ := star_card_two hx
  by_cases h : a p = q
  · exact Or.inl (col_circle N C hpq hs h)
  · have T : Two S a v x p q := ⟨hpq, hs, h⟩
    refine Or.inr ⟨cS S a p, cv a v p q, ?_, net_c N T, con_c N T C, used_c N T, cub_c N T, col_c N T⟩
    exact lt_of_le_of_lt (card_erase_le) (card_erase_lt_of_mem (T.pS N).1)

end BFS
