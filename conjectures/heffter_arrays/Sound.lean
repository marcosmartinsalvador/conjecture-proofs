import conjectures.heffter_arrays.Defs

/-!
# Soundness of the finite certificates

A certificate (`Cert`) checks a table at five base points of the parameters. Row and column
sums are affine in the parameters, so they vanish everywhere; the labels are the labels of
the segments because the table uses each index once.
-/

namespace Heffter

/-- No blocks, no labels. -/
theorem Pieces.zero (k h : ℕ) : Pieces k h 0 0 0 := by
  refine ⟨[], [], rfl, rfl, by simp, by simp, by simp [labels]⟩

private theorem labels_append' (l1 l2 : List Block) :
    labels (l1 ++ l2) = labels l1 + labels l2 := by
  simp [labels]

/-- Two families of blocks together. -/
theorem Pieces.add {k h a b a' b' : ℕ} {M M' : Multiset ℕ}
    (h1 : Pieces k h a b M) (h2 : Pieces k h a' b' M') :
    Pieces k h (a + a') (b + b') (M + M') := by
  obtain ⟨t1, f1, ht1, hf1, bt1, bf1, l1⟩ := h1
  obtain ⟨t2, f2, ht2, hf2, bt2, bf2, l2⟩ := h2
  refine ⟨t1 ++ t2, f1 ++ f2, by simp [ht1, ht2], by simp [hf1, hf2], ?_, ?_, ?_⟩
  · intro B hB; rcases List.mem_append.1 hB with hB | hB
    · exact bt1 B hB
    · exact bt2 B hB
  · intro B hB; rcases List.mem_append.1 hB with hB | hB
    · exact bf1 B hB
    · exact bf2 B hB
  · rw [labels_append', labels_append', ← l1, ← l2]; abel

/-! ### Segment lists -/

private theorem specList_cons' (s : Seg) (rest : List Seg) (x y v z : ℕ) :
    specList (s :: rest) x y v z = List.range' (s.start x y v z) s.n ++ specList rest x y v z := by
  simp [specList, List.flatMap_cons]

private theorem specList_length' (spec : List Seg) (x y v z : ℕ) :
    (specList spec x y v z).length = specLen spec := by
  induction spec with
  | nil => simp [specList, specLen]
  | cons s rest ih =>
    rw [specList_cons', List.length_append, ih]; simp [specLen]

private theorem specList_coe' (spec : List Seg) (x y v z : ℕ) :
    ((specList spec x y v z : List ℕ) : Multiset ℕ) = specM spec x y v z := by
  induction spec with
  | nil => simp [specList, specM]
  | cons s rest ih =>
    rw [specList_cons', ← Multiset.coe_add, ih]; simp [specM, iv]

/-! ### Affine functions of the parameters -/

private def AffP (F : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ x y v z : ℕ, F x y v z = F 0 0 0 0 + x * (F 1 0 0 0 - F 0 0 0 0)
    + y * (F 0 1 0 0 - F 0 0 0 0) + v * (F 0 0 1 0 - F 0 0 0 0) + z * (F 0 0 0 1 - F 0 0 0 0)

private theorem AffP.const (c : ℤ) : AffP fun _ _ _ _ => c := by
  intro x y v z; ring

private theorem AffP.add {F G : ℕ → ℕ → ℕ → ℕ → ℤ} (hF : AffP F) (hG : AffP G) :
    AffP fun x y v z => F x y v z + G x y v z := by
  intro x y v z; beta_reduce; rw [hF x y v z, hG x y v z]; ring

private theorem AffP.cmul {F : ℕ → ℕ → ℕ → ℕ → ℤ} (c : ℤ) (hF : AffP F) :
    AffP fun x y v z => c * F x y v z := by
  intro x y v z; beta_reduce; rw [hF x y v z]; ring

private theorem AffP.zero {F : ℕ → ℕ → ℕ → ℕ → ℤ} (hF : AffP F)
    (h0 : ∀ pt ∈ basePts, F pt.1 pt.2.1 pt.2.2.1 pt.2.2.2 = 0) (x y v z : ℕ) :
    F x y v z = 0 := by
  have e0 := h0 (0, 0, 0, 0) (by simp [basePts])
  have e1 := h0 (1, 0, 0, 0) (by simp [basePts])
  have e2 := h0 (0, 1, 0, 0) (by simp [basePts])
  have e3 := h0 (0, 0, 1, 0) (by simp [basePts])
  have e4 := h0 (0, 0, 0, 1) (by simp [basePts])
  simp only at e0 e1 e2 e3 e4
  rw [hF x y v z, e0, e1, e2, e3, e4]; ring

private theorem AffP.sum {α : Type*} (l : List α) (F : α → ℕ → ℕ → ℕ → ℕ → ℤ)
    (hF : ∀ a ∈ l, AffP (F a)) : AffP fun x y v z => (l.map fun a => F a x y v z).sum := by
  induction l with
  | nil => simpa using AffP.const 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact AffP.add (hF a (by simp)) (ih fun b hb => hF b (by simp [hb]))

private theorem getD_specList_aff (spec : List Seg) (i : ℕ) :
    AffP fun x y v z => ((specList spec x y v z).getD i 0 : ℤ) := by
  induction spec generalizing i with
  | nil => simpa [specList] using AffP.const 0
  | cons s rest ih =>
    simp only [specList_cons']
    by_cases hi : i < s.n
    · have : ∀ x y v z, ((List.range' (s.start x y v z) s.n ++ specList rest x y v z).getD i 0 : ℤ)
          = (s.c + s.ax * x + s.ay * y + s.av * v + s.az * z + i : ℕ) := by
        intro x y v z
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
        simp [List.getElem?_range' hi, Seg.start]
      intro x y v z; simp only [this]; push_cast; ring
    · have : ∀ x y v z, ((List.range' (s.start x y v z) s.n ++ specList rest x y v z).getD i 0 : ℤ)
          = ((specList rest x y v z).getD (i - s.n) 0 : ℤ) := by
        intro x y v z
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
          List.getD_eq_getElem?_getD]
        simp
      intro x y v z; simp only [this]; exact ih (i - s.n) x y v z

private theorem ent_aff (spec : List Seg) (i : ℤ) :
    AffP fun x y v z => ent (specList spec x y v z) i := by
  unfold ent; exact AffP.cmul _ (getD_specList_aff spec _)

private theorem ent_zero' (L : List ℕ) : ent L 0 = 0 := by simp [ent]

private theorem getD_map_ent (L : List ℕ) (r : List ℤ) (j : ℕ) :
    (r.map (ent L)).getD j 0 = ent L (r.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[j]? <;> simp [ent_zero']

private theorem rowSum_aff (spec : List Seg) (r : List ℤ) :
    AffP fun x y v z => (r.map (ent (specList spec x y v z))).sum := by
  have := AffP.sum r (fun i x y v z => ent (specList spec x y v z) i) (fun i _ => ent_aff spec i)
  simpa using this

private theorem colSum_fill (t : Block) (L : List ℕ) (j : ℕ) :
    colSum (fill t L) j = (t.map fun r => ent L (r.getD j 0)).sum := by
  simp only [colSum, fill, List.map_map]
  congr 1; apply List.map_congr_left; intro r _; exact getD_map_ent L r j

private theorem colSum_aff (spec : List Seg) (t : Block) (j : ℕ) :
    AffP fun x y v z => colSum (fill t (specList spec x y v z)) j := by
  have := AffP.sum t (fun r x y v z => ent (specList spec x y v z) (r.getD j 0))
    (fun r _ => ent_aff spec _)
  simpa [colSum_fill] using this

private theorem isBlock_fill {m k : ℕ} (spec : List Seg) (t : Block)
    (h0 : ∀ pt ∈ basePts, IsBlock m k (fill t (specList spec pt.1 pt.2.1 pt.2.2.1 pt.2.2.2)))
    (x y v z : ℕ) : IsBlock m k (fill t (specList spec x y v z)) := by
  have hb := h0 (0, 0, 0, 0) (by simp [basePts])
  obtain ⟨hlen, hrows, -⟩ := hb
  refine ⟨by simpa [fill] using hlen, ?_, ?_⟩
  · intro r hr
    simp only [fill, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hl := (hrows (r0.map (ent (specList spec 0 0 0 0)))
      (by simp only [fill]; exact List.mem_map_of_mem hr0)).1
    refine ⟨by simpa using hl, ?_⟩
    exact AffP.zero (rowSum_aff spec r0)
      (fun pt hpt => ((h0 pt hpt).2.1 _ (by simp only [fill]; exact List.mem_map_of_mem hr0)).2)
      x y v z
  · intro j hj
    exact AffP.zero (colSum_aff spec t j) (fun pt hpt => (h0 pt hpt).2.2 j hj) x y v z

/-! ### Labels -/

private theorem labels_map_fill (ts : List Block) (L : List ℕ) :
    labels (ts.map fun t => fill t L) =
      ↑((ts.flatMap fun t => t.flatten).map fun i => (ent L i).natAbs) := by
  induction ts with
  | nil => simp [labels]
  | cons t ts ih =>
    rw [List.map_cons, show labels (fill t L :: ts.map fun t => fill t L) =
      labelsOf (fill t L) + labels (ts.map fun t => fill t L) by simp [labels], ih,
      List.flatMap_cons, List.map_append, ← Multiset.coe_add]
    congr 1
    simp [labelsOf, fill, List.map_flatten, Function.comp_def]

private theorem range'_map_getD (L : List ℕ) :
    (List.range' 1 L.length).map (fun n => L.getD (n - 1) 0) = L := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

private theorem labels_fill (tts fts : List Block) (spec : List Seg)
    (hp : ((tts ++ fts).flatMap fun t => t.flatten.map Int.natAbs).Perm
      (List.range' 1 (specLen spec))) (x y v z : ℕ) :
    labels (tts.map fun t => fill t (specList spec x y v z)) +
      labels (fts.map fun t => fill t (specList spec x y v z)) = specM spec x y v z := by
  set L := specList spec x y v z with hL
  rw [← labels_append', ← List.map_append, labels_map_fill, ← specList_coe', ← hL]
  apply Multiset.coe_eq_coe.2
  set I := (tts ++ fts).flatMap fun t => t.flatten
  have hp' : (I.map Int.natAbs).Perm (List.range' 1 L.length) := by
    rw [hL, specList_length']
    simpa [I, List.map_flatMap] using hp
  have hmap : I.map (fun i => (ent L i).natAbs) =
      (I.map Int.natAbs).map (fun n => L.getD (n - 1) 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hm : i.natAbs ∈ List.range' 1 L.length := hp'.subset (List.mem_map_of_mem hi)
    have hne : i ≠ 0 := by
      intro h0; subst h0; simp [List.mem_range'] at hm; omega
    simp [ent, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hne]
  rw [hmap]
  have := hp'.map (fun n => L.getD (n - 1) 0)
  rwa [range'_map_getD] at this

/-- A certificate gives, for all values of the parameters, blocks whose labels are exactly
the labels of the segments. -/
theorem Cert.pieces {k h : ℕ} {tts fts : List Block} {spec : List Seg}
    (hc : Cert k h tts fts spec) (x y v z : ℕ) :
    Pieces k h tts.length fts.length (specM spec x y v z) := by
  refine ⟨tts.map fun t => fill t (specList spec x y v z),
    fts.map fun t => fill t (specList spec x y v z), by simp, by simp, ?_, ?_,
    labels_fill tts fts spec hc.1 x y v z⟩
  · intro B hB
    simp only [List.mem_map] at hB
    obtain ⟨t, ht, rfl⟩ := hB
    exact isBlock_fill spec t (fun pt hpt => (hc.2 pt hpt).1 t ht) x y v z
  · intro B hB
    simp only [List.mem_map] at hB
    obtain ⟨t, ht, rfl⟩ := hB
    exact isBlock_fill spec t (fun pt hpt => (hc.2 pt hpt).2 t ht) x y v z

/-- A certificate with no tall table gives blocks of height four, whatever `h` is. -/
theorem Cert.pieces_four {k h' : ℕ} {fts : List Block} {spec : List Seg}
    (hc : Cert k h' [] fts spec) (h x y v z : ℕ) :
    Pieces k h 0 fts.length (specM spec x y v z) := by
  have hc' : Cert k h [] fts spec :=
    ⟨hc.1, fun pt hpt => ⟨by simp, (hc.2 pt hpt).2⟩⟩
  simpa using hc'.pieces x y v z

end Heffter
