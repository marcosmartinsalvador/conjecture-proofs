import conjectures.winter_cycles_six.Tree

/-!
# Symmetries of the chord model

A relabelling sends the vertices by `σ`, the chords by `cm` (red to red and blue to blue, or all
colours swapped) and turns some chords around. When it maps the chord graph of `π'` onto that of
`π`, valid configurations go to valid configurations, and lengths pull back.
-/

namespace WinterSix

/-! ## Lists that are permutations of `0, ..., n - 1` -/

/-- `l` lists `0, ..., n - 1` in some order. -/
def isPermN (n : ℕ) (l : List ℕ) : Bool :=
  Nat.beq l.length n && l.all (fun v => Nat.blt v n) && nodupN l

theorem isPermN_spec {n : ℕ} {l : List ℕ} (h : isPermN n l = true) :
    l.length = n ∧ (∀ v ∈ l, v < n) ∧ l.Nodup := by
  simp only [isPermN, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq,
    nodupN_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem getD_lt {n : ℕ} {l : List ℕ} (h : isPermN n l = true) {i : ℕ} (hi : i < n) :
    l.getD i 0 < n := by
  obtain ⟨h1, h2, _⟩ := isPermN_spec h
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h2 _ (List.getElem_mem _)

theorem getD_inj {n : ℕ} {l : List ℕ} (h : isPermN n l = true) {i j : ℕ} (hi : i < n)
    (hj : j < n) (he : l.getD i 0 = l.getD j 0) : i = j := by
  obtain ⟨h1, h2, h3⟩ := isPermN_spec h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
  exact (List.Nodup.getElem_inj_iff h3).mp he

/-- The image of `0, ..., n - 1` is all of `0, ..., n - 1`. -/
theorem perm_range_map {n : ℕ} {l : List ℕ} (h : isPermN n l = true) (f : ℕ → ℕ) :
    (((List.range n).map (fun i => l.getD i 0)).map f).sum = ((List.range n).map f).sum := by
  obtain ⟨h1, h2, h3⟩ := isPermN_spec h
  have hp : ((List.range n).map (fun i => l.getD i 0)).Perm (List.range n) := by
    apply List.Subperm.perm_of_length_le
    · apply List.Nodup.subperm
      · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
        intro i hi j hj he
        exact getD_inj h (List.mem_range.mp hi) (List.mem_range.mp hj) he
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        exact List.mem_range.mpr (getD_lt h (List.mem_range.mp hi))
    · simp
  exact (hp.map f).sum_eq

/-! ## Relabellings -/

/-- A relabelling: vertices by `σ`, chords by `cm`, with a turn bit `fl` per chord. -/
structure Relab where
  σ : List ℕ
  cm : List ℕ
  fl : List ℕ

instance : Inhabited Relab := ⟨⟨[], [], []⟩⟩

/-- The image of a dart. -/
def Relab.d (R : Relab) (δ : ℕ) : ℕ :=
  2 * R.cm.getD (δ / 2) 0 + (if R.fl.getD (δ / 2) 0 = δ % 2 then 0 else 1)

theorem Relab.d_div (R : Relab) (δ : ℕ) : R.d δ / 2 = R.cm.getD (δ / 2) 0 := by
  unfold Relab.d; split_ifs <;> omega

/-- The image of a configuration. -/
def Relab.cfg (R : Relab) (c : Cfg) : Cfg := ⟨c.z1.map R.d, c.z2.map R.d, c.a, c.f⟩

/-- Lengths pulled back. -/
def Relab.pull (R : Relab) (x : ℕ → ℕ) : ℕ → ℕ := fun e => x (R.cm.getD e 0)

/-- Red chords go to red and blue to blue, or all colours are swapped. -/
def colorOK (s : ℕ) (cm : List ℕ) : Bool :=
  (List.range s).all (fun e => Nat.blt (cm.getD e 0) s && Nat.ble s (cm.getD (s + e) 0)) ||
  (List.range s).all (fun e => Nat.ble s (cm.getD e 0) && Nat.blt (cm.getD (s + e) 0) s)

/-- The relabelling maps the chord graph of `π'` onto that of `π`. -/
def relabOK (s : ℕ) (π' π : List ℕ) (R : Relab) : Bool :=
  isPermN s π' && isPermN s π && isPermN s R.σ && isPermN (2 * s) R.cm && colorOK s R.cm &&
  (List.range (4 * s)).all (fun δ => Nat.beq (tl s π (R.d δ)) (R.σ.getD (tl s π' δ) 0) &&
    Nat.beq (hd s π (R.d δ)) (R.σ.getD (hd s π' δ) 0))

section
variable {s : ℕ} {π' π : List ℕ} {R : Relab} (h : relabOK s π' π R = true)
include h

theorem relabOK_spec : isPermN s π' = true ∧ isPermN s π = true ∧ isPermN s R.σ = true ∧
    isPermN (2 * s) R.cm = true ∧ colorOK s R.cm = true ∧
    ∀ δ < 4 * s, tl s π (R.d δ) = R.σ.getD (tl s π' δ) 0 ∧
      hd s π (R.d δ) = R.σ.getD (hd s π' δ) 0 := by
  simp only [relabOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem cm_lt {e : ℕ} (he : e < 2 * s) : R.cm.getD e 0 < 2 * s :=
  getD_lt (relabOK_spec h).2.2.2.1 he

theorem d_lt {δ : ℕ} (hδ : δ < 4 * s) : R.d δ < 4 * s := by
  have := cm_lt h (e := δ / 2) (by omega)
  unfold Relab.d; split_ifs <;> omega

end

theorem ends_lt {s : ℕ} {π : List ℕ} (hπ : isPermN s π = true) {e : ℕ} (he : e < 2 * s) :
    (ends s π e).1 < s ∧ (ends s π e).2 < s := by
  unfold ends
  split_ifs with h1
  · exact ⟨h1, Nat.mod_lt _ (by omega)⟩
  · exact ⟨getD_lt hπ (by omega), getD_lt hπ (Nat.mod_lt _ (by omega))⟩

theorem tl_lt {s : ℕ} {π : List ℕ} (hπ : isPermN s π = true) {δ : ℕ} (hδ : δ < 4 * s) :
    tl s π δ < s := by
  have := ends_lt hπ (e := δ / 2) (by omega)
  unfold tl; split_ifs <;> omega

theorem hd_lt {s : ℕ} {π : List ℕ} (hπ : isPermN s π = true) {δ : ℕ} (hδ : δ < 4 * s) :
    hd s π δ < s := by
  have := ends_lt hπ (e := δ / 2) (by omega)
  unfold hd; split_ifs <;> omega

/-! ## Transport of cycles and configurations -/

theorem isCyc_iff (s : ℕ) (π Z : List ℕ) : isCyc s π Z = true ↔ 2 ≤ Z.length ∧
    (∀ δ ∈ Z, δ < 4 * s) ∧ chainOK s π (tl s π (Z.headD 0)) Z = true ∧
    (Z.map (tl s π)).Nodup ∧ (Z.map (· / 2)).Nodup := by
  simp only [isCyc, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq, nodupN_iff,
    and_assoc]

theorem valid_iff (s : ℕ) (π : List ℕ) (c : Cfg) : valid s π c = true ↔
    isCyc s π c.z1 = true ∧ isCyc s π c.z2 = true ∧ 1 ≤ c.a ∧ c.a < c.z1.length ∧
    c.a < c.z2.length ∧ c.S = c.z2.drop (c.z2.length - c.a) ∧
    tl s π (c.z1.headD 0) = tl s π (c.z2.headD 0) ∧ 1 ≤ c.f ∧ c.f + c.a ≤ c.z1.length ∧
    (∀ δ ∈ c.F, δ / 2 ∉ c.z2.map (· / 2)) ∧ (∀ δ ∈ c.F.drop 1, tl s π δ ∉ c.z2.map (tl s π)) := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, eqN_iff,
    List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, memN_iff, and_assoc]

section
variable {s : ℕ} {π' π : List ℕ} {R : Relab} (h : relabOK s π' π R = true)
include h

theorem tl_d {δ : ℕ} (hδ : δ < 4 * s) : tl s π (R.d δ) = R.σ.getD (tl s π' δ) 0 :=
  ((relabOK_spec h).2.2.2.2.2 δ hδ).1

theorem hd_d {δ : ℕ} (hδ : δ < 4 * s) : hd s π (R.d δ) = R.σ.getD (hd s π' δ) 0 :=
  ((relabOK_spec h).2.2.2.2.2 δ hδ).2

theorem σ_inj {u v : ℕ} (hu : u < s) (hv : v < s) (he : R.σ.getD u 0 = R.σ.getD v 0) :
    u = v := getD_inj (relabOK_spec h).2.2.1 hu hv he

theorem cm_inj {e g : ℕ} (he : e < 2 * s) (hg : g < 2 * s)
    (heq : R.cm.getD e 0 = R.cm.getD g 0) : e = g :=
  getD_inj (relabOK_spec h).2.2.2.1 he hg heq

theorem chainOK_map (t0 : ℕ) : ∀ Z : List ℕ, (∀ δ ∈ Z, δ < 4 * s) →
    chainOK s π' t0 Z = true → chainOK s π (R.σ.getD t0 0) (Z.map R.d) = true
  | [], _, _ => rfl
  | [δ], hZ, hc => by
      simp only [chainOK, Nat.beq_eq] at hc
      simp only [List.map_cons, List.map_nil, chainOK, Nat.beq_eq]
      rw [hd_d h (hZ δ (by simp)), hc]
  | δ :: ε :: l, hZ, hc => by
      simp only [chainOK, Bool.and_eq_true, Nat.beq_eq] at hc
      simp only [List.map_cons, chainOK, Bool.and_eq_true, Nat.beq_eq]
      refine ⟨?_, ?_⟩
      · rw [hd_d h (hZ δ (by simp)), tl_d h (hZ ε (by simp)), hc.1]
      · have := chainOK_map t0 (ε :: l) (fun γ hγ => hZ γ (List.mem_cons_of_mem δ hγ)) hc.2
        simpa using this

theorem tails_map {Z : List ℕ} (hZ : ∀ δ ∈ Z, δ < 4 * s) :
    Z.map (fun δ => tl s π (R.d δ)) = (Z.map (tl s π')).map (fun v => R.σ.getD v 0) := by
  rw [List.map_map]
  exact List.map_congr_left (fun δ hδ => tl_d h (hZ δ hδ))

omit h in
theorem chords_map (Z : List ℕ) :
    Z.map (fun δ => R.d δ / 2) = (Z.map (· / 2)).map (fun e => R.cm.getD e 0) := by
  rw [List.map_map]
  exact List.map_congr_left (fun δ _ => R.d_div δ)

theorem isCyc_map {Z : List ℕ} (hZ : isCyc s π' Z = true) : isCyc s π (Z.map R.d) = true := by
  have hπ' := (relabOK_spec h).1
  rw [isCyc_iff] at hZ ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hZ
  obtain ⟨δ0, l, rfl⟩ : ∃ δ0 l, Z = δ0 :: l := by
    cases Z with
    | nil => simp at h1
    | cons a l => exact ⟨a, l, rfl⟩
  refine ⟨by simpa using h1, ?_, ?_, ?_, ?_⟩
  · intro δ' hδ'
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
    exact d_lt h (h2 δ hδ)
  · simp only [List.map_cons, List.headD_cons] at h3 ⊢
    rw [tl_d h (h2 δ0 (by simp))]
    exact chainOK_map h _ (δ0 :: l) h2 h3
  · rw [List.map_map, Function.comp_def, tails_map h h2]
    refine List.Nodup.map_on ?_ h4
    intro u hu v hv he
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hv
    exact σ_inj h (tl_lt hπ' (h2 δ hδ)) (tl_lt hπ' (h2 ε hε)) he
  · rw [List.map_map, Function.comp_def, chords_map]
    refine List.Nodup.map_on ?_ h5
    intro u hu v hv he
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hv
    have := h2 δ hδ; have := h2 ε hε
    exact cm_inj h (by omega) (by omega) he

theorem valid_map {c : Cfg} (hv : valid s π' c = true) : valid s π (R.cfg c) = true := by
  have hπ' := (relabOK_spec h).1
  have hc1 := (isCyc_iff s π' c.z1).mp (valid_iff s π' c |>.mp hv).1
  have hc2 := (isCyc_iff s π' c.z2).mp (valid_iff s π' c |>.mp hv).2.1
  rw [valid_iff] at hv ⊢
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := hv
  have eS : (R.cfg c).S = c.S.map R.d := by
    simp only [Cfg.S, Relab.cfg, List.map_drop, List.length_map]
  have eF : (R.cfg c).F = c.F.map R.d := by
    simp only [Cfg.F, Relab.cfg, List.map_take]
  have hhd : ∀ Z : List ℕ, 2 ≤ Z.length → tl s π ((Z.map R.d).headD 0) =
      R.σ.getD (tl s π' (Z.headD 0)) 0 ∨ ¬ (∀ δ ∈ Z, δ < 4 * s) := by
    intro Z hZ
    cases Z with
    | nil => simp at hZ
    | cons a l =>
      by_cases ha : ∀ δ ∈ a :: l, δ < 4 * s
      · left; simp only [List.map_cons, List.headD_cons]; exact tl_d h (ha a (by simp))
      · right; exact ha
  have hF : ∀ δ ∈ c.F, δ ∈ c.z1 := fun δ hδ => List.mem_of_mem_take hδ
  refine ⟨isCyc_map h v1, isCyc_map h v2, v3, by simpa [Relab.cfg] using v4,
    by simpa [Relab.cfg] using v5, ?_, ?_, v8, by simpa [Relab.cfg] using v9, ?_, ?_⟩
  · rw [eS, v6]; simp only [Relab.cfg, List.map_drop, List.length_map]
  · rcases hhd c.z1 hc1.1 with e1 | e1
    · rcases hhd c.z2 hc2.1 with e2 | e2
      · simp only [Relab.cfg]; rw [e1, e2, v7]
      · exact absurd hc2.2.1 e2
    · exact absurd hc1.2.1 e1
  · rw [eF]
    intro δ' hδ' hmem
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
    simp only [Relab.cfg, List.map_map, Function.comp_def] at hmem
    rw [chords_map] at hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp he
    rw [Relab.d_div] at heq
    have := hc1.2.1 δ (hF δ hδ); have := hc2.2.1 ε hε
    have := cm_inj h (by omega) (by omega) heq
    exact v10 δ hδ (List.mem_map.mpr ⟨ε, hε, this⟩)
  · rw [eF, ← List.map_drop]
    intro δ' hδ' hmem
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
    simp only [Relab.cfg, List.map_map, Function.comp_def] at hmem
    rw [tails_map h hc2.2.1] at hmem
    obtain ⟨v, hv', heq⟩ := List.mem_map.mp hmem
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hv'
    have hδ1 : δ ∈ c.z1 := hF δ (List.mem_of_mem_drop hδ)
    rw [tl_d h (hc1.2.1 δ hδ1)] at heq
    have := σ_inj h (tl_lt hπ' (hc2.2.1 ε hε)) (tl_lt hπ' (hc1.2.1 δ hδ1)) heq
    exact v11 δ hδ (List.mem_map.mpr ⟨ε, hε, this⟩)

end

/-! ## Transport of lengths -/

theorem sum_image (f g : ℕ → ℕ) (n m : ℕ) (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j)
    (himg : ∀ i < n, m ≤ g i ∧ g i < m + n) :
    ((List.range n).map (fun i => f (g i))).sum = ((List.range n).map (fun i => f (m + i))).sum := by
  have hp : ((List.range n).map g).Perm ((List.range n).map (m + ·)) := by
    apply List.Subperm.perm_of_length_le
    · apply List.Nodup.subperm
      · rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj he
        exact hinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) he
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have := himg i (List.mem_range.mp hi)
        exact List.mem_map.mpr ⟨g i - m, List.mem_range.mpr (by omega), by omega⟩
    · simp
  have := (hp.map f).sum_eq
  simpa [List.map_map, Function.comp_def] using this

theorem colorOK_spec {s : ℕ} {cm : List ℕ} (hc : colorOK s cm = true) :
    (∀ e < s, cm.getD e 0 < s ∧ s ≤ cm.getD (s + e) 0) ∨
    (∀ e < s, s ≤ cm.getD e 0 ∧ cm.getD (s + e) 0 < s) := by
  simp only [colorOK, Bool.or_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Nat.blt_eq, Nat.ble_eq] at hc
  exact hc

theorem tl_even (s : ℕ) (π : List ℕ) (e : ℕ) : tl s π (2 * e) = (ends s π e).1 := by
  unfold tl; rw [if_pos (by omega), show 2 * e / 2 = e by omega]

theorem tl_odd (s : ℕ) (π : List ℕ) (e : ℕ) : tl s π (2 * e + 1) = (ends s π e).2 := by
  unfold tl; rw [if_neg (by omega), show (2 * e + 1) / 2 = e by omega]

theorem hd_even (s : ℕ) (π : List ℕ) (e : ℕ) : hd s π (2 * e) = (ends s π e).2 := by
  unfold hd; rw [if_pos (by omega), show 2 * e / 2 = e by omega]

theorem hd_odd (s : ℕ) (π : List ℕ) (e : ℕ) : hd s π (2 * e + 1) = (ends s π e).1 := by
  unfold hd; rw [if_neg (by omega), show (2 * e + 1) / 2 = e by omega]

section
variable {s : ℕ} {π' π : List ℕ} {R : Relab} (h : relabOK s π' π R = true)
include h

omit h in
theorem len_map (x : ℕ → ℕ) (Z : List ℕ) : len x (Z.map R.d) = len (R.pull x) Z := by
  unfold len sumL Relab.pull
  simp only [List.map_map, Function.comp_def, Relab.d_div]

/-- Both colour sums of the pulled-back lengths are the colour sums of `x`, in some order. -/
theorem sums_pull (x : ℕ → ℕ) :
    (sumL (R.pull x) (List.range s) = sumL x (List.range s) ∧
      sumL (R.pull x) ((List.range s).map (s + ·)) = sumL x ((List.range s).map (s + ·))) ∨
    (sumL (R.pull x) (List.range s) = sumL x ((List.range s).map (s + ·)) ∧
      sumL (R.pull x) ((List.range s).map (s + ·)) = sumL x (List.range s)) := by
  have hinj1 : ∀ i < s, ∀ j < s, R.cm.getD i 0 = R.cm.getD j 0 → i = j :=
    fun i hi j hj he => cm_inj h (by omega) (by omega) he
  have hinj2 : ∀ i < s, ∀ j < s, R.cm.getD (s + i) 0 = R.cm.getD (s + j) 0 → i = j :=
    fun i hi j hj he => by have := cm_inj h (by omega) (by omega) he; omega
  have hlt : ∀ e < 2 * s, R.cm.getD e 0 < 2 * s := fun e he => cm_lt h he
  unfold sumL Relab.pull
  simp only [List.map_map, Function.comp_def]
  rcases colorOK_spec (relabOK_spec h).2.2.2.2.1 with hc | hc
  · left
    refine ⟨?_, ?_⟩
    · have := sum_image x (fun i => R.cm.getD i 0) s 0 hinj1
        (fun i hi => ⟨by omega, by have := (hc i hi).1; omega⟩)
      simpa using this
    · exact sum_image x (fun i => R.cm.getD (s + i) 0) s s hinj2
        (fun i hi => ⟨(hc i hi).2, by have := hlt (s + i) (by omega); omega⟩)
  · right
    refine ⟨?_, ?_⟩
    · exact sum_image x (fun i => R.cm.getD i 0) s s hinj1
        (fun i hi => ⟨(hc i hi).1, by have := hlt i (by omega); omega⟩)
    · have := sum_image x (fun i => R.cm.getD (s + i) 0) s 0 hinj2
        (fun i hi => ⟨by omega, by have := (hc i hi).2; omega⟩)
      simpa using this

theorem works_map (x : ℕ → ℕ) (hx : sumL x (List.range s) = sumL x ((List.range s).map (s + ·)))
    (c : Cfg) (hw : works s (R.pull x) c) : works s x (R.cfg c) := by
  have hL : sumL (R.pull x) (List.range s) = sumL x (List.range s) := by
    rcases sums_pull h x with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · rw [h1, hx]
  have e1 : len x (R.cfg c).z1 = len (R.pull x) c.z1 := len_map x c.z1
  have e2 : len x (R.cfg c).z2 = len (R.pull x) c.z2 := len_map x c.z2
  have e3 : len x (R.cfg c).S = len (R.pull x) c.S := by
    rw [show (R.cfg c).S = c.S.map R.d by
      simp only [Cfg.S, Relab.cfg, List.map_drop, List.length_map], len_map]
  have e4 : len x (R.cfg c).F = len (R.pull x) c.F := by
    rw [show (R.cfg c).F = c.F.map R.d by simp only [Cfg.F, Relab.cfg, List.map_take], len_map]
  unfold works at hw ⊢
  dsimp only at hw ⊢
  rw [e1, e2, e3, e4, ← hL]
  exact hw

theorem ends_cm {e : ℕ} (he : e < 2 * s) :
    ends s π (R.cm.getD e 0) =
      (R.σ.getD (ends s π' e).1 0, R.σ.getD (ends s π' e).2 0) ∨
    ends s π (R.cm.getD e 0) =
      (R.σ.getD (ends s π' e).2 0, R.σ.getD (ends s π' e).1 0) := by
  have h1 := tl_d h (δ := 2 * e) (by omega)
  have h2 := hd_d h (δ := 2 * e) (by omega)
  rw [tl_even s π' e] at h1
  rw [hd_even s π' e] at h2
  have e1 : 2 * e / 2 = e := by omega
  have e2 : 2 * e % 2 = 0 := by omega
  by_cases hf : R.fl.getD e 0 = 0
  · have hd' : R.d (2 * e) = 2 * R.cm.getD e 0 := by
      unfold Relab.d; rw [e1, e2, if_pos hf, Nat.add_zero]
    rw [hd', tl_even] at h1
    rw [hd', hd_even] at h2
    left; exact Prod.ext h1 h2
  · have hd' : R.d (2 * e) = 2 * R.cm.getD e 0 + 1 := by
      unfold Relab.d; rw [e1, e2, if_neg hf]
    rw [hd', tl_odd] at h1
    rw [hd', hd_odd] at h2
    right; exact Prod.ext h2 h1

theorem parallel_cm {e g : ℕ} (he : e < 2 * s) (hg : g < 2 * s) (hp : parallel s π' e g) :
    parallel s π (R.cm.getD e 0) (R.cm.getD g 0) := by
  unfold parallel at hp ⊢
  rcases ends_cm h he with h1 | h1 <;> rcases ends_cm h hg with h2 | h2 <;>
    rcases hp with hp | hp <;> rw [h1, h2, hp] <;> simp [Prod.swap]

theorem admissible_pull (x : ℕ → ℕ) (hx : admissible s π x) : admissible s π' (R.pull x) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨fun e he => hx1 _ (cm_lt h he), ?_, ?_⟩
  · rcases sums_pull h x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hx2]
    · rw [h1, h2, hx2]
  · intro e he j hj hp
    have hpar := parallel_cm h (by omega) (by omega) hp
    unfold Relab.pull
    rcases colorOK_spec (relabOK_spec h).2.2.2.2.1 with hc | hc
    · have := hc e he; have := hc j hj
      have h2s := cm_lt h (e := s + j) (by omega)
      have := hx3 (R.cm.getD e 0) (hc e he).1 (R.cm.getD (s + j) 0 - s) (by omega)
        (by rwa [show s + (R.cm.getD (s + j) 0 - s) = R.cm.getD (s + j) 0 by omega])
      rwa [show s + (R.cm.getD (s + j) 0 - s) = R.cm.getD (s + j) 0 by omega] at this
    · have he2 := cm_lt h (e := e) (by omega)
      have hp' : parallel s π (R.cm.getD (s + j) 0) (s + (R.cm.getD e 0 - s)) := by
        rw [show s + (R.cm.getD e 0 - s) = R.cm.getD e 0 by have := (hc e he).1; omega]
        unfold parallel at hpar ⊢
        rcases hpar with hq | hq
        · left; exact hq.symm
        · right; rw [hq]; simp
      have := hx3 (R.cm.getD (s + j) 0) (hc j hj).2 (R.cm.getD e 0 - s) (by omega) hp'
      rw [show s + (R.cm.getD e 0 - s) = R.cm.getD e 0 by have := (hc e he).1; omega] at this
      omega

end

end WinterSix
