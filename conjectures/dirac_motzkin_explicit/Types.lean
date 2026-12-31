import conjectures.dirac_motzkin_explicit.Cubic

/-! The three kinds of cubics through the fifteen points, and uniqueness. -/

namespace DME

lemma Van.rot {F : V → ℝ} {a b c : ℤ → V} (h : Van F a b c) : Van F b c a :=
  fun i hi => ⟨(h i hi).2.1, (h i hi).2.2, (h i hi).1⟩

lemma lin_ne_zero {m : V} (hm : m ≠ 0) : lin m ≠ 0 := by
  intro h
  obtain ⟨w, hw⟩ := lin_ne hm
  rw [h] at hw; simp at hw

lemma linmul_mem (l m : V) : (fun v => lin l v * lin m v) ∈ M 2 :=
  M_cast (a := 1 + 1) (by norm_num) (mul_mem (lin_mem l) (lin_mem m))

/-- a product of two lines that vanishes at three points of a line -/
lemma one_of_two {m n x y z : V} (hxy : cr x y ≠ 0) (hyz : cr y z ≠ 0) (hzx : cr z x ≠ 0) (hc : D x y z = 0)
    (q1 : lin m x * lin n x = 0) (q2 : lin m y * lin n y = 0) (q3 : lin m z * lin n z = 0) :
    (lin m x = 0 ∧ lin m y = 0 ∧ lin m z = 0) ∨ (lin n x = 0 ∧ lin n y = 0 ∧ lin n z = 0) := by
  have L1 : ∀ p : V, lin p x = 0 → lin p y = 0 → lin p z = 0 := fun p p1 p2 =>
    lin_line hxy p1 p2 _ hc
  have L2 : ∀ p : V, lin p y = 0 → lin p z = 0 → lin p x = 0 := fun p p1 p2 =>
    lin_line hyz p1 p2 _ (by rw [D_rot]; exact hc)
  have L3 : ∀ p : V, lin p z = 0 → lin p x = 0 → lin p y = 0 := fun p p1 p2 =>
    lin_line hzx p1 p2 _ (by rw [D_rot, D_rot]; exact hc)
  rcases mul_eq_zero.mp q1 with q1 | q1 <;> rcases mul_eq_zero.mp q2 with q2 | q2 <;>
    rcases mul_eq_zero.mp q3 with q3 | q3
  · exact Or.inl ⟨q1, q2, q3⟩
  · exact Or.inl ⟨q1, q2, L1 m q1 q2⟩
  · exact Or.inl ⟨q1, L3 m q3 q1, q3⟩
  · exact Or.inr ⟨L2 n q2 q3, q2, q3⟩
  · exact Or.inl ⟨L2 m q2 q3, q2, q3⟩
  · exact Or.inr ⟨q1, L3 n q3 q1, q3⟩
  · exact Or.inr ⟨q1, q2, L1 n q1 q2⟩
  · exact Or.inr ⟨q1, q2, q3⟩

section
variable {a b c : ℤ → V} (h : Hex a b c) {F Q : V → ℝ} {l : V} (hl : l ≠ 0) (hQ : Q ∈ M 2) (F0 : F ≠ 0)
  (e : ∀ v, F v = lin l v * Q v) (hv : Van F a b c)
include h hl hQ F0 e hv

lemma Hex.some_on {i j k : ℤ} (hi : R i) (hj : R j) (hk : R k) (s : i + j + k = 0)
    (h1 : lin l (a i) ≠ 0) (h2 : lin l (b j) ≠ 0) (h3 : lin l (c k) ≠ 0) : False := by
  have Q0 : Q ≠ 0 := by rintro rfl; apply F0; funext v; rw [e]; simp
  have q : ∀ v, lin l v ≠ 0 → F v = 0 → Q v = 0 := fun v hv hF => by
    rw [e] at hF; exact (mul_eq_zero.mp hF).resolve_left hv
  have q1 := q _ h1 (hv i hi).1
  have q2 := q _ h2 (hv j hj).2.1
  have q3 := q _ h3 (hv k hk).2.2
  by_cases hn : NoLine Q
  · exact no_line_on_conic hQ hn (h.ab i j hi hj) (cr_ne_swap (h.ca k i hk hi)) (h.bc j k hj hk)
      (h.col i j k hi hj hk s) q1 q2 q3
  · obtain ⟨m, n, hm, hn, e'⟩ := not_noLine hQ Q0 hn
    rw [e'] at q1 q2 q3
    rcases one_of_two (h.ab i j hi hj) (h.bc j k hj hk) (h.ca k i hk hi) (h.col i j k hi hj hk s) q1 q2 q3
      with ⟨x1, x2, -⟩ | ⟨x1, x2, -⟩
    · exact h.no_factor hm (linmul_mem l n) F0 (fun v => by rw [e, e']; ring) hv hi hj hk s x1 x2
    · exact h.no_factor hn (linmul_mem l m) F0 (fun v => by rw [e, e']; ring) hv hi hj hk s x1 x2

/-- if one `a` is on the line then all `a` are, and nothing else -/
lemma Hex.fam (h0 : lin l (a 0) = 0) : ∀ i, R i → lin l (a i) = 0 ∧ lin l (b i) ≠ 0 ∧ lin l (c i) ≠ 0 := by
  have r0 : R 0 := by unfold R; omega
  have hb : ∀ i, R i → lin l (b i) ≠ 0 := fun i hi h1 =>
    h.no_factor hl hQ F0 e hv r0 hi (R_neg hi) (by omega) h0 h1
  have hc : ∀ i, R i → lin l (c i) ≠ 0 := fun i hi h1 =>
    h.rot.rot.no_factor hl hQ F0 e hv.rot.rot hi r0 (R_neg hi) (by omega) h1 h0
  intro i hi
  refine ⟨?_, hb i hi, hc i hi⟩
  by_contra h1
  exact h.some_on hl hQ F0 e hv hi (R_neg hi) r0 (by omega) h1 (hb _ (R_neg hi)) (hc _ r0)

end

/-- the `a` are on the line and not on the conic, the others on the conic and not on the line -/
def Fam (l : V) (Q : V → ℝ) (a b c : ℤ → V) : Prop := ∀ i, R i →
  (lin l (a i) = 0 ∧ Q (a i) ≠ 0) ∧ (lin l (b i) ≠ 0 ∧ Q (b i) = 0) ∧ (lin l (c i) ≠ 0 ∧ Q (c i) = 0)

/-- a line and a conic -/
structure Kind2 (F : V → ℝ) (l : V) (Q : V → ℝ) : Prop where
  l0 : l ≠ 0
  Q2 : Q ∈ M 2
  nl : NoLine Q
  e : ∀ v, F v = lin l v * Q v

/-- three lines with the three families -/
structure Kind3 (F : V → ℝ) (l m n : V) (a b c : ℤ → V) : Prop where
  l0 : l ≠ 0
  m0 : m ≠ 0
  n0 : n ≠ 0
  e : ∀ v, F v = lin l v * (lin m v * lin n v)
  fa : ∀ i, R i → lin l (a i) = 0 ∧ lin m (a i) ≠ 0 ∧ lin n (a i) ≠ 0
  fb : ∀ i, R i → lin l (b i) ≠ 0 ∧ lin m (b i) = 0 ∧ lin n (b i) ≠ 0
  fc : ∀ i, R i → lin l (c i) ≠ 0 ∧ lin m (c i) ≠ 0 ∧ lin n (c i) = 0

lemma Hex.fam2 {a b c : ℤ → V} (h : Hex a b c) {F Q : V → ℝ} {l : V} (F0 : F ≠ 0) (hv : Van F a b c)
    (k : Kind2 F l Q) (h0 : lin l (a 0) = 0) : Fam l Q a b c := by
  have f := h.fam k.l0 k.Q2 F0 k.e hv h0
  have r0 : R 0 := by unfold R; omega
  have q : ∀ v, lin l v ≠ 0 → F v = 0 → Q v = 0 := fun v hv hF => by
    rw [k.e] at hF; exact (mul_eq_zero.mp hF).resolve_left hv
  have qb : ∀ i, R i → Q (b i) = 0 := fun i hi => q _ (f i hi).2.1 (hv i hi).2.1
  have qc : ∀ i, R i → Q (c i) = 0 := fun i hi => q _ (f i hi).2.2 (hv i hi).2.2
  intro i hi
  refine ⟨⟨(f i hi).1, fun h1 => ?_⟩, ⟨(f i hi).2.1, qb i hi⟩, ⟨(f i hi).2.2, qc i hi⟩⟩
  exact no_line_on_conic k.Q2 k.nl (h.ab i _ hi (R_neg hi)) (cr_ne_swap (h.ca 0 i r0 hi))
    (h.bc _ 0 (R_neg hi) r0) (h.col i _ 0 hi (R_neg hi) r0 (by omega)) h1 (qb _ (R_neg hi)) (qc _ r0)

/-- **The three kinds.** -/
theorem Hex.kinds {a b c : ℤ → V} (h : Hex a b c) {F : V → ℝ} (hF : F ∈ M 3) (F0 : F ≠ 0)
    (hv : Van F a b c) : NoLine F ∨
      (∃ l Q, Kind2 F l Q ∧ (Fam l Q a b c ∨ Fam l Q b c a ∨ Fam l Q c a b)) ∨
      (∃ l m n, Kind3 F l m n a b c) := by
  by_cases hn : NoLine F
  · exact Or.inl hn
  right
  have r0 : R 0 := by unfold R; omega
  unfold NoLine at hn
  push Not at hn
  obtain ⟨l, hl, hl'⟩ := hn
  obtain ⟨Q, hQ, e⟩ := lin_dvd hl (d := 2) hF hl'
  have Q0 : Q ≠ 0 := by rintro rfl; apply F0; funext v; rw [e]; simp
  -- for every linear factor one of the three middle points is on it
  have one : ∀ (l : V) (Q : V → ℝ), Q ∈ M 2 → (∀ v, F v = lin l v * Q v) →
      lin l (a 0) = 0 ∨ lin l (b 0) = 0 ∨ lin l (c 0) = 0 := by
    intro l Q hQ e
    by_contra hc
    push Not at hc
    have hl : l ≠ 0 := by rintro rfl; apply hc.1; simp [lin]
    exact h.some_on hl hQ F0 e hv r0 r0 r0 (by omega) hc.1 hc.2.1 hc.2.2
  by_cases hn : NoLine Q
  · left
    have k : Kind2 F l Q := ⟨hl, hQ, hn, e⟩
    refine ⟨l, Q, k, ?_⟩
    rcases one l Q hQ e with h1 | h1 | h1
    · exact Or.inl (h.fam2 F0 hv k h1)
    · exact Or.inr (Or.inl (h.rot.fam2 F0 hv.rot k h1))
    · exact Or.inr (Or.inr (h.rot.rot.fam2 F0 hv.rot.rot k h1))
  · right
    obtain ⟨m, n, hm, hn, e'⟩ := not_noLine hQ Q0 hn
    have el : ∀ v, F v = lin l v * (lin m v * lin n v) := fun v => by rw [e, e']
    have em : ∀ v, F v = lin m v * (lin l v * lin n v) := fun v => by rw [e, e']; ring
    have en : ∀ v, F v = lin n v * (lin l v * lin m v) := fun v => by rw [e, e']; ring
    have ol := one l _ (linmul_mem m n) el
    have om := one m _ (linmul_mem l n) em
    have on := one n _ (linmul_mem l m) en
    have fa : ∀ (p : V) (Q : V → ℝ), p ≠ 0 → Q ∈ M 2 → (∀ v, F v = lin p v * Q v) → lin p (a 0) = 0 →
        ∀ i, R i → lin p (a i) = 0 ∧ lin p (b i) ≠ 0 ∧ lin p (c i) ≠ 0 :=
      fun p Q hp hQ e h0 => h.fam hp hQ F0 e hv h0
    have fb : ∀ (p : V) (Q : V → ℝ), p ≠ 0 → Q ∈ M 2 → (∀ v, F v = lin p v * Q v) → lin p (b 0) = 0 →
        ∀ i, R i → lin p (b i) = 0 ∧ lin p (c i) ≠ 0 ∧ lin p (a i) ≠ 0 :=
      fun p Q hp hQ e h0 => h.rot.fam hp hQ F0 e hv.rot h0
    have fc : ∀ (p : V) (Q : V → ℝ), p ≠ 0 → Q ∈ M 2 → (∀ v, F v = lin p v * Q v) → lin p (c 0) = 0 →
        ∀ i, R i → lin p (c i) = 0 ∧ lin p (a i) ≠ 0 ∧ lin p (b i) ≠ 0 :=
      fun p Q hp hQ e h0 => h.rot.rot.fam hp hQ F0 e hv.rot.rot h0
    -- every middle point is on one of the lines
    have ona : lin l (a 0) = 0 ∨ lin m (a 0) = 0 ∨ lin n (a 0) = 0 := by
      have := (hv 0 r0).1; rw [el] at this; simpa [mul_eq_zero] using this
    have onb : lin l (b 0) = 0 ∨ lin m (b 0) = 0 ∨ lin n (b 0) = 0 := by
      have := (hv 0 r0).2.1; rw [el] at this; simpa [mul_eq_zero] using this
    have onc : lin l (c 0) = 0 ∨ lin m (c 0) = 0 ∨ lin n (c 0) = 0 := by
      have := (hv 0 r0).2.2; rw [el] at this; simpa [mul_eq_zero] using this
    have mk : ∀ p q r : V, p ≠ 0 → q ≠ 0 → r ≠ 0 → (∀ v, F v = lin p v * (lin q v * lin r v)) →
        lin p (a 0) = 0 → lin q (b 0) = 0 → lin r (c 0) = 0 → ∃ l m n, Kind3 F l m n a b c := by
      intro p q r hp hq hr e1 h1 h2 h3
      have A := fa p _ hp (linmul_mem q r) e1 h1
      have B := fb q _ hq (linmul_mem p r) (fun v => by rw [e1]; ring) h2
      have C := fc r _ hr (linmul_mem p q) (fun v => by rw [e1]; ring) h3
      exact ⟨p, q, r, hp, hq, hr, e1, fun i hi => ⟨(A i hi).1, (B i hi).2.2, (C i hi).2.1⟩,
        fun i hi => ⟨(A i hi).2.1, (B i hi).1, (C i hi).2.2⟩,
        fun i hi => ⟨(A i hi).2.2, (B i hi).2.1, (C i hi).1⟩⟩
    rcases ol with h1 | h1 | h1
    · have L := fa l _ hl (linmul_mem m n) el h1 0 r0
      rcases om with h2 | h2 | h2
      · have L' := fa m _ hm (linmul_mem l n) em h2 0 r0
        exfalso
        rcases on with h3 | h3 | h3
        · have L'' := fa n _ hn (linmul_mem l m) en h3 0 r0
          rcases onb with h | h | h
          exacts [L.2.1 h, L'.2.1 h, L''.2.1 h]
        · have L'' := fb n _ hn (linmul_mem l m) en h3 0 r0
          rcases onc with h | h | h
          exacts [L.2.2 h, L'.2.2 h, L''.2.1 h]
        · have L'' := fc n _ hn (linmul_mem l m) en h3 0 r0
          rcases onb with h | h | h
          exacts [L.2.1 h, L'.2.1 h, L''.2.2 h]
      · have L' := fb m _ hm (linmul_mem l n) em h2 0 r0
        exact mk l m n hl hm hn el h1 h2 (by
          rcases onc with h | h | h
          exacts [absurd h L.2.2, absurd h L'.2.1, h])
      · have L' := fc m _ hm (linmul_mem l n) em h2 0 r0
        exact mk l n m hl hn hm (fun v => by rw [el]; ring) h1 (by
          rcases onb with h | h | h
          exacts [absurd h L.2.1, absurd h L'.2.2, h]) h2
    · have L := fb l _ hl (linmul_mem m n) el h1 0 r0
      rcases om with h2 | h2 | h2
      · have L' := fa m _ hm (linmul_mem l n) em h2 0 r0
        exact mk m l n hm hl hn em h2 h1 (by
          rcases onc with h | h | h
          exacts [absurd h L.2.1, absurd h L'.2.2, h])
      · have L' := fb m _ hm (linmul_mem l n) em h2 0 r0
        exfalso
        rcases on with h3 | h3 | h3
        · have L'' := fa n _ hn (linmul_mem l m) en h3 0 r0
          rcases onc with h | h | h
          exacts [L.2.1 h, L'.2.1 h, L''.2.2 h]
        · have L'' := fb n _ hn (linmul_mem l m) en h3 0 r0
          rcases onc with h | h | h
          exacts [L.2.1 h, L'.2.1 h, L''.2.1 h]
        · have L'' := fc n _ hn (linmul_mem l m) en h3 0 r0
          rcases ona with h | h | h
          exacts [L.2.2 h, L'.2.2 h, L''.2.1 h]
      · have L' := fc m _ hm (linmul_mem l n) em h2 0 r0
        exact mk n l m hn hl hm (fun v => by rw [el]; ring) (by
          rcases ona with h | h | h
          exacts [absurd h L.2.2, absurd h L'.2.1, h]) h1 h2
    · have L := fc l _ hl (linmul_mem m n) el h1 0 r0
      rcases om with h2 | h2 | h2
      · have L' := fa m _ hm (linmul_mem l n) em h2 0 r0
        exact mk m n l hm hn hl (fun v => by rw [el]; ring) h2 (by
          rcases onb with h | h | h
          exacts [absurd h L.2.2, absurd h L'.2.1, h]) h1
      · have L' := fb m _ hm (linmul_mem l n) em h2 0 r0
        exact mk n m l hn hm hl (fun v => by rw [el]; ring) (by
          rcases ona with h | h | h
          exacts [absurd h L.2.1, absurd h L'.2.2, h]) h2 h1
      · have L' := fc m _ hm (linmul_mem l n) em h2 0 r0
        exfalso
        rcases on with h3 | h3 | h3
        · have L'' := fa n _ hn (linmul_mem l m) en h3 0 r0
          rcases onb with h | h | h
          exacts [L.2.2 h, L'.2.2 h, L''.2.1 h]
        · have L'' := fb n _ hn (linmul_mem l m) en h3 0 r0
          rcases ona with h | h | h
          exacts [L.2.1 h, L'.2.1 h, L''.2.2 h]
        · have L'' := fc n _ hn (linmul_mem l m) en h3 0 r0
          rcases ona with h | h | h
          exacts [L.2.1 h, L'.2.1 h, L''.2.1 h]

lemma prop_of_zeros {l m : V} (hl : l ≠ 0) {x y : V} (hxy : cr x y ≠ 0) (lx : lin l x = 0) (ly : lin l y = 0)
    (mx : lin m x = 0) (my : lin m y = 0) : ∃ c : ℝ, m = c • l := by
  obtain ⟨w, hw⟩ := lin_ne hl
  refine ⟨lin m w, lin_ext (fun v => ?_)⟩
  have := two_zeros hl hxy lx ly mx my (v - lin l v • w) (by rw [lin_sub, lin_smul, hw]; ring)
  rw [lin_sub, lin_smul] at this
  have e : lin (lin m w • l) v = lin m w * lin l v := by simp [lin]; ring
  rw [e]; linarith

/-- ten of the points as a set -/
lemma Hex.ten {a b c : ℤ → V} (h : Hex a b c) : ∃ T : Finset V, Indep T ∧ T.card = 10 ∧
    ∀ t ∈ T, ∃ i, R i ∧ (t = a i ∨ t = b i) := by
  classical
  have mem : ∀ i, i ∈ Finset.Icc (-2:ℤ) 2 ↔ R i := fun i => by unfold R; simp
  have ia : Set.InjOn a (Finset.Icc (-2:ℤ) 2 : Finset ℤ) := by
    intro i hi j hj hij
    by_contra hne
    exact h.aa i j ((mem i).mp hi) ((mem j).mp hj) hne (by rw [hij]; exact cr_self _)
  have ib : Set.InjOn b (Finset.Icc (-2:ℤ) 2 : Finset ℤ) := by
    intro i hi j hj hij
    by_contra hne
    exact h.bb i j ((mem i).mp hi) ((mem j).mp hj) hne (by rw [hij]; exact cr_self _)
  have hd : Disjoint ((Finset.Icc (-2:ℤ) 2).image a) ((Finset.Icc (-2:ℤ) 2).image b) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
    exact h.ab i j ((mem i).mp hi) ((mem j).mp hj) (by rw [hij]; exact cr_self _)
  refine ⟨(Finset.Icc (-2:ℤ) 2).image a ∪ (Finset.Icc (-2:ℤ) 2).image b, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy <;>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy <;>
      rw [mem] at hi hj
    · exact h.aa i j hi hj (fun e => hxy (by rw [e]))
    · exact h.ab i j hi hj
    · exact cr_ne_swap (h.ab j i hj hi)
    · exact h.bb i j hi hj (fun e => hxy (by rw [e]))
  · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn ia, Finset.card_image_of_injOn ib]
    decide
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht <;>
      exact ⟨i, (mem i).mp hi, by simp⟩

lemma Hex.uniq2 {a b c : ℤ → V} (h : Hex a b c) {F G Q : V → ℝ} {l : V} (hG : G ∈ M 3)
    (k : Kind2 F l Q) (f : Fam l Q a b c) (hv : Van G a b c) : ∃ c : ℝ, G = c • F := by
  classical
  obtain ⟨T, hT, h10, ht⟩ := h.rot.ten
  obtain ⟨g1, g2, g3, hP, s, hs, hinj⟩ := params k.Q2 k.nl hT (by omega) (by
    intro t h1
    obtain ⟨i, hi, rfl | rfl⟩ := ht t h1
    · exact (f i hi).2.1.2
    · exact (f i hi).2.2.2)
  have z := conic_zeros hG g1 g2 g3 (T.image s) (by rw [Finset.card_image_of_injOn hinj]; omega) (by
    intro r hr
    obtain ⟨t, h1, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨c, hc, e⟩ := hs t h1
    have h0 : G t = 0 := by
      obtain ⟨i, hi, rfl | rfl⟩ := ht t h1
      · exact (hv i hi).2.1
      · exact (hv i hi).2.2
    rw [e, homog hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hc))
  obtain ⟨m, hm⟩ := conic_dvd3 k.Q2 k.nl hP hG z
  have r0 : R 0 := by unfold R; omega
  have r1 : R 1 := by unfold R; omega
  have z' : ∀ i, R i → lin m (a i) = 0 := by
    intro i hi
    have := (hv i hi).1
    rw [hm] at this
    exact (mul_eq_zero.mp this).resolve_left (f i hi).1.2
  obtain ⟨c, hc⟩ := prop_of_zeros k.l0 (h.aa 0 1 r0 r1 (by norm_num)) (f 0 r0).1.1 (f 1 r1).1.1 (z' 0 r0)
    (z' 1 r1)
  refine ⟨c, ?_⟩
  funext v
  have e : lin (c • l) v = c * lin l v := by simp [lin]; ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hm, k.e, hc, e]; ring

/-- **Uniqueness of the cubic.** -/
theorem Hex.uniq {a b c : ℤ → V} (h : Hex a b c) {F G : V → ℝ} (hF : F ∈ M 3) (F0 : F ≠ 0) (hG : G ∈ M 3)
    (hv : Van F a b c) (hv' : Van G a b c) : ∃ c : ℝ, G = c • F := by
  rcases h.kinds hF F0 hv with hn | ⟨l, Q, k, f⟩ | ⟨l, m, n, k⟩
  · by_contra hc
    push Not at hc
    obtain ⟨T, hT, h10, ht⟩ := h.ten
    have := cub_cub_le hF hG hn hc hT (fun t h1 => by
      obtain ⟨i, hi, rfl | rfl⟩ := ht t h1
      · exact (hv i hi).1
      · exact (hv i hi).2.1) (fun t h1 => by
      obtain ⟨i, hi, rfl | rfl⟩ := ht t h1
      · exact (hv' i hi).1
      · exact (hv' i hi).2.1)
    omega
  · rcases f with f | f | f
    · exact h.uniq2 hG k f hv'
    · exact h.rot.uniq2 hG k f hv'.rot
    · exact h.rot.rot.uniq2 hG k f hv'.rot.rot
  · have r0 : R 0 := by unfold R; omega
    have r1 : R 1 := by unfold R; omega
    have r2 : R 2 := by unfold R; omega
    have r3 : R (-1) := by unfold R; omega
    -- the first line
    have D3 : ∀ {p : V} (hp : p ≠ 0) {d : ℤ → V} (hd : ∀ i, R i → lin p (d i) = 0) (i j k), R i → R j →
        R k → D (d i) (d j) (d k) = 0 := fun hp d hd i j k hi hj hk =>
      D_of_lin hp (hd i hi) (hd j hj) (hd k hk)
    obtain ⟨Q, hQ, e1⟩ := lin_dvd k.l0 (d := 2) hG (fun v hv => by
      have da := D3 k.l0 (fun i hi => (k.fa i hi).1)
      exact cub_line hG (h.aa 0 1 r0 r1 (by norm_num)) (h.aa 0 2 r0 r2 (by norm_num))
        (h.aa 1 2 r1 r2 (by norm_num)) (h.aa 0 (-1) r0 r3 (by norm_num)) (h.aa 1 (-1) r1 r3 (by norm_num))
        (h.aa 2 (-1) r2 r3 (by norm_num)) (da _ _ _ r0 r1 r2) (da _ _ _ r0 r1 r3) (hv' _ r0).1
        (hv' _ r1).1 (hv' _ r2).1 (hv' _ r3).1 v (D_of_lin k.l0 (k.fa 0 r0).1 (k.fa 1 r1).1 hv))
    have Qb : ∀ i, R i → Q (b i) = 0 := fun i hi => by
      have := (hv' i hi).2.1; rw [e1] at this
      exact (mul_eq_zero.mp this).resolve_left (k.fb i hi).1
    have Qc : ∀ i, R i → Q (c i) = 0 := fun i hi => by
      have := (hv' i hi).2.2; rw [e1] at this
      exact (mul_eq_zero.mp this).resolve_left (k.fc i hi).1
    obtain ⟨N, hN, e2⟩ := lin_dvd k.m0 (d := 1) hQ (fun v hv => by
      have db := D3 k.m0 (fun i hi => (k.fb i hi).2.1)
      exact quad_line hQ (h.bb 0 1 r0 r1 (by norm_num)) (h.bb 0 2 r0 r2 (by norm_num))
        (h.bb 1 2 r1 r2 (by norm_num)) (db _ _ _ r0 r1 r2) (Qb _ r0) (Qb _ r1) (Qb _ r2) v
        (D_of_lin k.m0 (k.fb 0 r0).2.1 (k.fb 1 r1).2.1 hv))
    obtain ⟨n', rfl⟩ := lin_of_mem hN
    have nc : ∀ i, R i → lin n' (c i) = 0 := fun i hi => by
      have := Qc i hi; rw [e2] at this
      exact (mul_eq_zero.mp this).resolve_left (k.fc i hi).2.1
    obtain ⟨t, ht⟩ := prop_of_zeros k.n0 (h.cc 0 1 r0 r1 (by norm_num)) (k.fc 0 r0).2.2 (k.fc 1 r1).2.2
      (nc 0 r0) (nc 1 r1)
    refine ⟨t, ?_⟩
    funext v
    have e : lin (t • n) v = t * lin n v := by simp [lin]; ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e1, e2, k.e, ht, e]; ring

end DME
