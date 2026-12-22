import conjectures.tree_drawing_area.Tri

/-! Section 6 of PROOF.md, geometric part: caterpillars drawn from left to right. -/

namespace TreeDrawingArea

variable {V : Type*}

/-- The path ends in `q` at the row `s`; everything else is off this row, or left of `q`. The sign `e`
says on which side of the row. -/
def EndAt (f : V → ℤ × ℤ) (K : Cat V) (q : V) (H : ℕ) : Prop :=
  ((f q).2 = 0 ∧ ∀ u ∈ vsP K, u ≠ q → 0 < (f u).2 ∨ (0 = (f u).2 ∧ (f u).1 < (f q).1)) ∨
  ((f q).2 = H ∧ ∀ u ∈ vsP K, u ≠ q → (f u).2 < H ∨ ((H : ℤ) = (f u).2 ∧ (f u).1 < (f q).1))

/-- the caterpillar `K` in `[0, c] × [0, H]`, first vertex at the origin -/
def PathOK (K : Cat V) (H c : ℕ) : Prop :=
  ∃ (f : V → ℤ × ℤ) (K0 : Cat V) (q : V × List (Tr V)), K = K0 ++ [q] ∧
    (∀ p ∈ K.head?, f p.1 = (0, 0)) ∧
    (∀ u ∈ vsP K, 0 ≤ (f u).1 ∧ (f u).1 ≤ c ∧ 0 ≤ (f u).2 ∧ (f u).2 ≤ H) ∧
    EndAt f K q.1 H ∧ Pl f (itP K)

/-- a whole tree in `[0, c] × [0, H]`, the root at the origin -/
def TreeOK (t : Tr V) (H c : ℕ) : Prop :=
  ∃ f : V → ℤ × ℤ, f t.root = (0, 0) ∧
    (∀ u ∈ vsT t, 0 ≤ (f u).1 ∧ (f u).1 ≤ c ∧ 0 ≤ (f u).2 ∧ (f u).2 ≤ H) ∧ Pl f (itT t)

theorem mem_vsP_of_mem {K : Cat V} {p : V × List (Tr V)} (h : p ∈ K) : p.1 ∈ vsP K := by
  induction K with
  | nil => simp at h
  | cons q K ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp [ih h]

theorem nodup_vsP_append {K K' : Cat V} (h : (vsP (K ++ K')).Nodup) :
    (vsP K).Nodup ∧ (vsP K').Nodup ∧ ∀ u ∈ vsP K, u ∉ vsP K' := by
  rw [vsP_append, List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun u hu hu' => h.2.2 u hu u hu' rfl⟩

/-- two drawings next to each other, joined along the row `0` -/
theorem append_core {K0 K' : Cat V} {q r : V × List (Tr V)}
    (hn : (vsP ((K0 ++ [q]) ++ r :: K')).Nodup) {f1 f2 : V → ℤ × ℤ} (c : ℤ)
    (p1 : Pl f1 (itP (K0 ++ [q]))) (p2 : Pl f2 (itP (r :: K')))
    (h1 : ∀ u ∈ vsP (K0 ++ [q]), (f1 u).1 ≤ c) (h2 : ∀ u ∈ vsP (r :: K'), c + 1 ≤ (f2 u).1)
    (hq : (f1 q.1).2 = 0) (hr : (f2 r.1).2 = 0)
    (e1 : ∀ u ∈ vsP (K0 ++ [q]), u ≠ q.1 → 0 < (f1 u).2 ∨ (0 = (f1 u).2 ∧ (f1 u).1 < (f1 q.1).1))
    (e2 : (∀ u ∈ vsP (r :: K'), (f2 r.1).1 ≤ (f2 u).1) ∨
      (∀ u ∈ vsP (r :: K'), u ≠ r.1 → 0 < (f2 u).2)) :
    ∃ f : V → ℤ × ℤ, (∀ u ∈ vsP (K0 ++ [q]), f u = f1 u) ∧ (∀ u ∈ vsP (r :: K'), f u = f2 u) ∧
      Pl f (itP ((K0 ++ [q]) ++ r :: K')) := by
  obtain ⟨_, _, n3⟩ := nodup_vsP_append hn
  obtain ⟨f, k1, k2⟩ := glue_fun (fun u => u ∈ vsP (K0 ++ [q])) (fun u => u ∈ vsP (r :: K')) f1 f2
    (fun u hu hu' => absurd hu' (n3 u hu))
  refine ⟨f, k1, k2, ?_⟩
  have hqm : q.1 ∈ vsP (K0 ++ [q]) := mem_vsP_of_mem (by simp)
  have hrm : r.1 ∈ vsP (r :: K') := mem_vsP_of_mem (by simp)
  rw [itP_append]
  refine Pl.addLink (A := fun u => u ∈ vsP (K0 ++ [q])) (A' := fun u => u ∈ vsP (r :: K')) c
    (p1.congr fun e he => ?_) (p2.congr fun e he => ?_) (fun e he => itP_ends _ e he)
    (fun e he => itP_ends _ e he) hqm (itP_head r K') ?_ ?_ ?_ ?_ ?_
  · have := itP_ends _ e he
    exact ⟨(k1 _ this.1).symm, (k1 _ this.2).symm⟩
  · have := itP_ends _ e he
    exact ⟨(k2 _ this.1).symm, (k2 _ this.2).symm⟩
  · rw [k1 _ hqm, k2 _ hrm, hq, hr]
  · intro u hu; rw [k1 u hu]; exact h1 u hu
  · intro u hu; rw [k2 u hu]; exact h2 u hu
  · intro u hu hne
    rw [k1 u hu, k1 _ hqm, hq]; exact e1 u hu hne
  · rcases e2 with e2 | e2
    · left; intro u hu; rw [k2 u hu, k2 _ hrm]; exact e2 u hu
    · right; intro u hu hne; rw [k2 u hu, k1 _ hqm, hq]; exact e2 u hu hne

/-- turning a drawing upside down -/
theorem EndAt.flip {f : V → ℤ × ℤ} {K : Cat V} {q : V} {H : ℕ} (h : EndAt f K q H) :
    EndAt (fun u => aff 1 0 0 (-1) 0 H (f u)) K q H := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    refine ⟨by simp only [aff]; omega, fun u hu hne => ?_⟩
    have := h2 u hu hne
    simp only [aff]; omega
  · left
    refine ⟨by simp only [aff]; omega, fun u hu hne => ?_⟩
    have := h2 u hu hne
    simp only [aff]; omega

/-- a drawing of the second part starts where the first one has ended -/
theorem PathOK.append {K1 K2 : Cat V} {H c1 c2 : ℕ} (hn : (vsP (K1 ++ K2)).Nodup)
    (h1 : PathOK K1 H c1) (h2 : PathOK K2 H c2) : PathOK (K1 ++ K2) H (c1 + c2 + 1) := by
  obtain ⟨f1, K0, q, rfl, s1, b1, e1, p1⟩ := h1
  obtain ⟨f2, K0', q', hK2, s2, b2, e2, p2⟩ := h2
  obtain ⟨r, K', rfl⟩ : ∃ r K', K2 = r :: K' := by
    rcases K2 with _ | ⟨r, K'⟩
    · simp at hK2
    · exact ⟨r, K', rfl⟩
  have s2' : f2 r.1 = (0, 0) := s2 r (by simp)
  have hq'm : q'.1 ∈ vsP (r :: K') := mem_vsP_of_mem (by rw [hK2]; simp)
  -- the case that the first part ends in the row `0`, with any start
  have key : ∀ g : V → ℤ × ℤ, Pl g (itP (K0 ++ [q])) →
      (∀ u ∈ vsP (K0 ++ [q]), 0 ≤ (g u).1 ∧ (g u).1 ≤ c1 ∧ 0 ≤ (g u).2 ∧ (g u).2 ≤ H) →
      ((g q.1).2 = 0 ∧ ∀ u ∈ vsP (K0 ++ [q]), u ≠ q.1 →
        0 < (g u).2 ∨ (0 = (g u).2 ∧ (g u).1 < (g q.1).1)) →
      ∃ f : V → ℤ × ℤ, (∀ u ∈ vsP (K0 ++ [q]), f u = g u) ∧
        (∀ u ∈ vsP ((K0 ++ [q]) ++ r :: K'),
          0 ≤ (f u).1 ∧ (f u).1 ≤ (c1 + c2 + 1 : ℕ) ∧ 0 ≤ (f u).2 ∧ (f u).2 ≤ H) ∧
        EndAt f ((K0 ++ [q]) ++ r :: K') q'.1 H ∧ Pl f (itP ((K0 ++ [q]) ++ r :: K')) := by
    intro g pg bg eg
    obtain ⟨f, k1, k2, k3⟩ := append_core hn (f1 := g)
      (f2 := fun u => aff 1 0 0 1 (c1 + 1) 0 (f2 u)) c1 pg (p2.map 1 0 0 1 (c1 + 1) 0 (by norm_num))
      (fun u hu => (bg u hu).2.1) (fun u hu => by have := b2 u hu; simp only [aff]; omega)
      eg.1 (by simp [aff, s2']) eg.2 (Or.inl fun u hu => by
        have := b2 u hu
        simp only [aff, s2']; omega)
    refine ⟨f, k1, ?_, ?_, k3⟩
    · intro u hu
      rw [vsP_append, List.mem_append] at hu
      push_cast
      rcases hu with hu | hu
      · have := bg u hu
        rw [k1 u hu]; refine ⟨by omega, by omega, by omega, by omega⟩
      · have := b2 u hu
        rw [k2 u hu]; simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩
    · have hq'0 := b2 _ hq'm
      rcases e2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · left
        refine ⟨by rw [k2 _ hq'm]; simp only [aff]; omega, fun u hu hne => ?_⟩
        rw [k2 _ hq'm]
        rw [vsP_append, List.mem_append] at hu
        rcases hu with hu | hu
        · have := bg u hu
          rw [k1 u hu]; simp only [aff]; omega
        · have := e4 u hu hne
          rw [k2 u hu]; simp only [aff]; omega
      · right
        refine ⟨by rw [k2 _ hq'm]; simp only [aff]; omega, fun u hu hne => ?_⟩
        rw [k2 _ hq'm]
        rw [vsP_append, List.mem_append] at hu
        rcases hu with hu | hu
        · have := bg u hu
          rw [k1 u hu]; simp only [aff]; omega
        · have := e4 u hu hne
          rw [k2 u hu]; simp only [aff]; omega
  have hlast : (K0 ++ [q]) ++ r :: K' = ((K0 ++ [q]) ++ K0') ++ [q'] := by
    rw [hK2]; simp
  have hstart : ∀ p ∈ ((K0 ++ [q]) ++ r :: K').head?, p ∈ (K0 ++ [q]).head? := by
    intro p hp
    cases K0 <;> simpa using hp
  have hstart' : ∀ p ∈ (K0 ++ [q]).head?, p.1 ∈ vsP (K0 ++ [q]) := fun p hp =>
    mem_vsP_of_mem (List.mem_of_mem_head? hp)
  rcases e1 with e1 | ⟨e1, e1'⟩
  · obtain ⟨f, k1, k2, k3, k4⟩ := key f1 p1 b1 e1
    refine ⟨f, _, q', hlast, fun p hp => ?_, k2, k3, k4⟩
    rw [k1 _ (hstart' p (hstart p hp))]; exact s1 p (hstart p hp)
  · obtain ⟨f, k1, k2, k3, k4⟩ := key (fun u => aff 1 0 0 (-1) 0 H (f1 u))
      (p1.map 1 0 0 (-1) 0 H (by norm_num))
      (fun u hu => by have := b1 u hu; simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩)
      ⟨by simp only [aff]; omega, fun u hu hne => by
        have := e1' u hu hne; simp only [aff]; omega⟩
    refine ⟨fun u => aff 1 0 0 (-1) 0 H (f u), _, q', hlast, fun p hp => ?_, ?_, k3.flip,
      k4.map 1 0 0 (-1) 0 H (by norm_num)⟩
    · show aff 1 0 0 (-1) 0 H (f p.1) = _
      rw [k1 _ (hstart' p (hstart p hp)), s1 p (hstart p hp)]; simp [aff]
    · intro u hu
      have := k2 u hu
      simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩

/-- one vertex -/
theorem PathOK.of_box {v : V} {F : List (Tr V)} {H c : ℕ} (h : BoxOK v F c H) :
    PathOK [(v, F)] H c := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨f, [], (v, F), rfl, by simpa using h1, ?_, Or.inl ⟨by simp [h1], ?_⟩, h3⟩
  · intro u hu
    simp only [vsP_cons, vsP_nil, List.append_nil, List.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [h1]; simp
    · have := h2 u hu; refine ⟨by omega, by omega, by omega, by omega⟩
  · intro u hu hne
    simp only [vsP_cons, vsP_nil, List.append_nil, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact absurd rfl hne
    · have := h2 u hu; omega

/-- a strip turned by a right angle, from one side to the other -/
theorem PathOK.of_chain {p : V × List (Tr V)} {K : Cat V} {z : V} {l : List (Tr V)} {H c : ℕ}
    (h : ChainOK p K z l H c) : PathOK (p :: K ++ [(z, l)]) H c := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun u => aff 0 1 1 0 0 0 (f u), p :: K, (z, l), rfl, by simp [aff, h1], ?_,
    Or.inr ⟨?_, ?_⟩, h5.map 0 1 1 0 0 0 (by norm_num)⟩
  · intro u hu
    have := h3 u hu
    simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩
  · rcases h2 with h2 | h2 <;> simp [aff, h2]
  · intro u hu hne
    have := h4 u hu hne
    simp only [aff]; omega

theorem PathOK.mono {K : Cat V} {H c c' : ℕ} (h : PathOK K H c) (hc : c ≤ c') : PathOK K H c' := by
  obtain ⟨f, K0, q, h1, h2, h3, h4, h5⟩ := h
  exact ⟨f, K0, q, h1, h2, fun u hu => by have := h3 u hu; omega, h4, h5⟩

/-- the last vertex is put at the right end -/
theorem ChainOK.of_path {p : V × List (Tr V)} {K : Cat V} {z : V} {l : List (Tr V)} {H c c' L : ℕ}
    (hn : (vsP (p :: K ++ [(z, l)])).Nodup) (h1 : PathOK (p :: K) H c) (h2 : BoxOK z l c' H)
    (hL : c + 1 + c' ≤ L) : ChainOK p K z l L H := by
  obtain ⟨f1, K0, q, hK, s1, b1, e1, p1⟩ := h1
  obtain ⟨f2, s2, b2, p2⟩ := h2
  have s1' : f1 p.1 = (0, 0) := s1 p (by simp)
  have hpm : p.1 ∈ vsP (K0 ++ [q]) := by rw [← hK]; exact mem_vsP_of_mem (by simp)
  have hzm : z ∈ vsP [(z, l)] := by simp
  rw [hK] at b1 e1 p1 hn
  have hv : ∀ u ∈ vsP [(z, l)], u = z ∨ u ∈ vsF l := fun u hu => by simpa using hu
  have key : ∀ g : V → ℤ × ℤ, Pl g (itP (K0 ++ [q])) →
      (∀ u ∈ vsP (K0 ++ [q]), 0 ≤ (g u).1 ∧ (g u).1 ≤ c ∧ 0 ≤ (g u).2 ∧ (g u).2 ≤ H) →
      ((g q.1).2 = 0 ∧ ∀ u ∈ vsP (K0 ++ [q]), u ≠ q.1 →
        0 < (g u).2 ∨ (0 = (g u).2 ∧ (g u).1 < (g q.1).1)) →
      ∃ f : V → ℤ × ℤ, f p.1 = g p.1 ∧ f z = ((L : ℤ), 0) ∧
        (∀ u ∈ vsP ((K0 ++ [q]) ++ [(z, l)]),
          0 ≤ (f u).1 ∧ (f u).1 ≤ L ∧ 0 ≤ (f u).2 ∧ (f u).2 ≤ H) ∧
        (∀ u ∈ vsP ((K0 ++ [q]) ++ [(z, l)]), u ≠ z → (f u).1 < L) ∧
        Pl f (itP ((K0 ++ [q]) ++ [(z, l)])) := by
    intro g pg bg eg
    have hf2 : ∀ u ∈ vsP [(z, l)], (c : ℤ) + 1 ≤ (aff (-1) 0 0 1 L 0 (f2 u)).1 ∧
        (aff (-1) 0 0 1 L 0 (f2 u)).1 ≤ L ∧ 0 ≤ (aff (-1) 0 0 1 L 0 (f2 u)).2 ∧
        (aff (-1) 0 0 1 L 0 (f2 u)).2 ≤ H ∧
        (u ≠ z → (aff (-1) 0 0 1 L 0 (f2 u)).1 < L ∧ 0 < (aff (-1) 0 0 1 L 0 (f2 u)).2) := by
      intro u hu
      rcases hv u hu with rfl | hu
      · simp only [aff, s2]
        refine ⟨by omega, by omega, by omega, by omega, fun h => absurd rfl h⟩
      · have := b2 u hu
        simp only [aff]
        refine ⟨by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
    obtain ⟨f, k1, k2, k3⟩ := append_core (r := (z, l)) (K' := []) hn (f1 := g)
      (f2 := fun u => aff (-1) 0 0 1 L 0 (f2 u)) c pg (p2.map (-1) 0 0 1 L 0 (by norm_num))
      (fun u hu => (bg u hu).2.1) (fun u hu => (hf2 u hu).1)
      eg.1 (by simp [aff, s2]) eg.2 (Or.inr fun u hu hne => ((hf2 u hu).2.2.2.2 hne).2)
    refine ⟨f, k1 _ hpm, by rw [k2 z hzm]; simp [aff, s2], ?_, ?_, k3⟩
    · intro u hu
      rw [vsP_append, List.mem_append] at hu
      rcases hu with hu | hu
      · have := bg u hu
        rw [k1 u hu]; refine ⟨by omega, by omega, by omega, by omega⟩
      · have := hf2 u hu
        rw [k2 u hu]; exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · intro u hu hne
      rw [vsP_append, List.mem_append] at hu
      rcases hu with hu | hu
      · have := bg u hu
        rw [k1 u hu]; omega
      · rw [k2 u hu]; exact ((hf2 u hu).2.2.2.2 hne).1
  unfold ChainOK
  rw [hK]
  rcases e1 with e1 | ⟨e1, e1'⟩
  · obtain ⟨f, k1, k2, k3, k4, k5⟩ := key f1 p1 b1 e1
    exact ⟨f, by rw [k1, s1'], Or.inl k2, k3, k4, k5⟩
  · obtain ⟨f, k1, k2, k3, k4, k5⟩ := key (fun u => aff 1 0 0 (-1) 0 H (f1 u))
      (p1.map 1 0 0 (-1) 0 H (by norm_num))
      (fun u hu => by have := b1 u hu; simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩)
      ⟨by simp only [aff]; omega, fun u hu hne => by
        have := e1' u hu hne; simp only [aff]; omega⟩
    refine ⟨fun u => aff 1 0 0 (-1) 0 H (f u), ?_, Or.inr ?_, ?_, ?_,
      k5.map 1 0 0 (-1) 0 H (by norm_num)⟩
    · simp only [k1, s1']; simp [aff]
    · simp only [k2]; simp [aff]
    · intro u hu
      have := k3 u hu
      simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩
    · intro u hu hne
      have := k4 u hu hne
      simp only [aff]; omega

/-- one more tree, right of everything, with its root in the row `1` -/
theorem BoxOK.add_tree {v : V} {F : List (Tr V)} {t : Tr V} {H c c' : ℕ}
    (hn : (v :: vsF (F ++ [t])).Nodup) (h1 : BoxOK v F c (H + 1)) (h2 : TreeOK t H c') :
    BoxOK v (F ++ [t]) (c + 1 + c') (H + 1) := by
  apply BoxOK.swap
  obtain ⟨n1, n2, n3⟩ := nodup_star_append hn
  obtain ⟨f1, s1, b1, p1⟩ := h1.swap
  obtain ⟨f2, s2, b2, p2⟩ := h2
  have hvt : v ∉ vsT t := by simpa using (List.nodup_cons.1 n2).1
  obtain ⟨g, e1, e2⟩ := glue_fun (fun u => u ∈ v :: vsF F) (fun u => u ∈ vsT t) f1
    (fun u => aff 0 1 1 0 1 (c + 1) (f2 u)) (by
      intro u hu hu'
      rcases List.mem_cons.1 hu with rfl | hu
      · exact absurd hu' hvt
      · exact absurd (by simpa using hu') (n3 u hu))
  have hga : g v = (0, 0) := by rw [e1 v (by simp), s1]
  have hgF : ∀ u ∈ vsF F, g u = f1 u := fun u hu => e1 u (List.mem_cons_of_mem _ hu)
  refine ⟨g, hga, ?_, ?_⟩
  · intro u hu
    rw [vsF_append, List.mem_append] at hu
    push_cast
    rcases hu with hu | hu
    · have := b1 u hu
      push_cast at this
      rw [hgF u hu]; refine ⟨by omega, by omega, by omega, by omega⟩
    · have hu' : u ∈ vsT t := by simpa using hu
      have := b2 u hu'
      rw [e2 u hu']; simp only [aff]; refine ⟨by omega, by omega, by omega, by omega⟩
  · refine Pl.addKid c (star_congr p1 (by rw [hga, s1]) fun u hu => (hgF u hu).symm) ?_
      (by rw [hga]; show (0 : ℤ) ≤ _; omega) ?_ ?_ ?_
    · refine (p2.map 0 1 1 0 1 (c + 1) (by norm_num)).congr fun e he => ?_
      have := itT_mem he
      exact ⟨(e2 _ this.1).symm, (e2 _ this.2).symm⟩
    · intro u hu
      rw [hga, hgF u hu]
      have := b1 u hu
      refine ⟨by show (0 : ℤ) + 1 ≤ _; omega, by omega⟩
    · intro u hu
      rw [hga, e2 u hu]
      have := b2 u hu
      simp only [aff]
      refine ⟨by omega, by omega⟩
    · rw [e2 _ (root_mem_vsT t), hga]
      simp [aff, s2]

theorem exists_max (t0 : Tr V) (l0 : List (Tr V)) :
    ∃ c ∈ t0 :: l0, ∀ s ∈ t0 :: l0, wT s ≤ wT c := by
  induction l0 with
  | nil => exact ⟨t0, by simp, by simp⟩
  | cons t l ih =>
    obtain ⟨c, h1, h2⟩ := ih
    rcases le_total (wT t) (wT c) with h | h
    · refine ⟨c, by simp at h1 ⊢; tauto, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h2 _ (by simp)
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact h
        · exact h2 _ (by simp [hs])
    · refine ⟨t, by simp, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact (h2 _ (by simp)).trans h
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact le_rfl
        · exact (h2 _ (by simp [hs])).trans h

/-- the heavy path of a tree -/
theorem heavy : ∀ (n : ℕ) (t : Tr V), wT t ≤ n → ∃ (p : V × List (Tr V)) (K : Cat V),
    p.1 = t.root ∧ itT t = itP (p :: K) ∧ (vsT t).Perm (vsP (p :: K)) ∧
    ∀ q ∈ p :: K, ∀ s ∈ q.2, 2 * wT s ≤ wT t := by
  classical
  intro n
  induction n with
  | zero => intro t h; have := wT_pos t; omega
  | succ n ih =>
    rintro ⟨a, l⟩ h
    rcases l with _ | ⟨t0, l0⟩
    · exact ⟨(a, []), [], rfl, by simp [itP], by simp, by simp⟩
    · obtain ⟨c, hc, hmax⟩ : ∃ c ∈ t0 :: l0, ∀ s ∈ t0 :: l0, wT s ≤ wT c := exists_max t0 l0
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hc
      have hp : (t0 :: l0).Perm (c :: (l1 ++ l2)) := by rw [hl]; exact List.perm_middle
      have hw : wF (t0 :: l0) = wT c + wF (l1 ++ l2) := by rw [wF_perm hp, wF_cons]
      rw [wT_node, hw] at h
      obtain ⟨p, K, h1, h2, h3, h4⟩ := ih c (by omega)
      refine ⟨(a, l1 ++ l2), p :: K, rfl, ?_, ?_, ?_⟩
      · rw [itT_node, star_perm hp]
        show _ = star a (l1 ++ l2) ∪ {(a, p.1)} ∪ itP (p :: K)
        rw [← h2, h1]
        ext e
        simp only [star, itE_cons, Set.mem_union, Set.mem_singleton_iff]
        tauto
      · rw [vsT_node, vsP_cons]
        refine List.Perm.cons a ((vsF_perm hp).trans ?_)
        rw [vsF_cons]
        exact (h3.append_right _).trans List.perm_append_comm
      · intro q hq s hs
        rw [wT_node, hw]
        rcases List.mem_cons.1 hq with rfl | hq
        · have k1 : wT s ≤ wF (l1 ++ l2) := wT_le_wF hs
          have k2 : wT s ≤ wT c := hmax s (hp.mem_iff.2 (List.mem_cons_of_mem _ hs))
          omega
        · have := h4 q hq s hs
          omega

end TreeDrawingArea
