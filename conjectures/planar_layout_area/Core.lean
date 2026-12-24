import conjectures.planar_layout_area.Seq2
import conjectures.planar_layout_area.Itm

/-! A rectangle is replaced by the small parts around its densest spot and one train. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} {F : Finset Rct} {L η nm : ℝ}

/-- the smallest rectangle with half of the weight -/
theorem spot {μ : Cell → ℝ} {R : Rct} (oR : R.Ok) {t : ℝ} (ht : t = ∑ x ∈ R.cells, μ x) (t0 : 0 ≤ t) :
    ∃ Z : Rct, Z.Ok ∧ Z.cells ⊆ R.cells ∧ t / 2 ≤ ∑ x ∈ Z.cells, μ x ∧ ∀ S : Rct, S.Ok → S.cells ⊆ R.cells → S.cells.card < Z.cells.card → ∑ x ∈ S.cells, μ x < t / 2 := by
  have h : ∃ n, ∃ Z : Rct, Z.Ok ∧ Z.cells ⊆ R.cells ∧ t / 2 ≤ ∑ x ∈ Z.cells, μ x ∧ Z.cells.card = n := ⟨_, R, oR, Finset.Subset.refl _, by linarith, rfl⟩
  obtain ⟨Z, z1, z2, z3, z4⟩ := Nat.find_spec h
  refine ⟨Z, z1, z2, z3, fun S s1 s2 s3 => ?_⟩
  by_contra hh
  exact Nat.find_min h (z4 ▸ s3) ⟨S, s1, s2, not_lt.1 hh, rfl⟩

/-- the chain around `Z` and small parts of the last rectangle -/
structure Jp (P : Pic G C0) (R Z : Rct) (p : Cell) (k : ℕ) (T S : ℕ → Rct) (F : Finset Rct) : Prop where
  H : Chn P R Z p k T S
  z4 : 4 ≤ Z.lg
  f1 : Part (T k).cells F
  f2 : ∀ Q ∈ F, Q.Ok ∧ Q.cells.card < Z.cells.card
  f3 : ∑ Q ∈ F, ((P.X Q.cells : ℝ) + 1) ≤ P.X (T k).cells + 5 * 10 ^ 6 * C0 * (P.s (T k).cells / (T k).lg + 1)
  ak : (T k).ar ≤ 1728 * Z.ar

theorem jp_ex (hC : 1 ≤ C0) (oR : R.Ok) (oZ : Z.Ok) (hZ : Z.cells ⊆ R.cells) (hA : 300 ≤ Z.ar) : ∃ p k T S F, Jp P R Z p k T S F := by
  obtain ⟨z1, z2, z3⟩ := Rct.lg_ar oZ
  have z4 : 17 ≤ Z.lg := abs_le_of_sq_le_sq' (by linarith) z3.le |>.2
  obtain ⟨p, k, T, S, H⟩ := chn_ex (P := P) (by linarith) oR oZ hZ (by linarith)
  obtain ⟨ok, -, -⟩ := H.ok k le_rfl
  obtain ⟨k1, k2, k3⟩ := Rct.lg_ar ok
  have hl := H.last
  have ak : (T k).ar ≤ 1728 * Z.ar := by
    have : (T k).lg ^ 2 ≤ (24 * Z.lg) ^ 2 := by gcongr
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(Z.ar / 2) := ⟨_, rfl⟩
  have τ2 : τ ^ 2 = Z.ar / 2 := by rw [hτ]; exact Real.sq_sqrt (by linarith)
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have τ12 : 12 ≤ τ := abs_le_of_sq_le_sq' (by linarith) τ0 |>.2
  obtain ⟨F, f1, f2, f3, f4⟩ := fine (P := P) (by linarith) τ12 (T := T k) ⟨ok.hx, ok.hy⟩ (Or.inl ok)
  refine ⟨p, k, T, S, F, H, by linarith, f1, fun Q hQ => ⟨(f2 Q hQ).2, ?_⟩, ?_, ak⟩
  · have h1 := (f2 Q hQ).1
    have h2 := Rct.card_cells (f2 Q hQ).2
    have h3 := Rct.card_cells oZ
    have : (Q.cells.card : ℝ) < Z.cells.card := by rw [h2, h3]; linarith
    exact_mod_cast this
  · have c1 : (F.card : ℝ) ≤ 10368 := by
      refine f4.trans (max_le (by norm_num) ?_)
      rw [τ2, div_le_iff₀ (by linarith)]; linarith
    have s0 := P.s_nonneg (T k).cells
    have h1 : (T k).lg ≤ 59 * τ := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      have : (T k).lg ^ 2 ≤ (24 * Z.lg) ^ 2 := by gcongr
      rw [mul_pow, τ2]; linarith
    obtain ⟨a, ha⟩ : ∃ a, a = P.s (T k).cells / (T k).lg := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have h2 : P.s (T k).cells / τ ≤ 59 * a := by
      rw [ha, div_le_iff₀ (by linarith)]
      have : P.s (T k).cells = P.s (T k).cells / (T k).lg * (T k).lg := by field_simp
      calc P.s (T k).cells = P.s (T k).cells / (T k).lg * (T k).lg := this
        _ ≤ P.s (T k).cells / (T k).lg * (59 * τ) := by gcongr
        _ = _ := by ring
    rw [← ha, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h3 : C0 * (4 * P.s (T k).cells / τ + 1) ≤ C0 * (236 * a + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have : 4 * P.s (T k).cells / τ = 4 * (P.s (T k).cells / τ) := by ring
      rw [this]; linarith
    have h4 : 0 ≤ C0 * (236 * a + 1) := by positivity
    have c0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    have h0 : 0 ≤ C0 * (4 * P.s (T k).cells / τ + 1) := by positivity
    have h5 : 2 * ((F.card : ℝ) - 1) * (C0 * (4 * P.s (T k).cells / τ + 1)) ≤ 2 * 10368 * (C0 * (236 * a + 1)) := by
      calc _ ≤ 2 * (F.card : ℝ) * (C0 * (4 * P.s (T k).cells / τ + 1)) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have h6 : 0 ≤ C0 * a := by positivity
    linarith

namespace Jp

variable (J : Jp P R Z p k T S F)
include J

theorem ok : R.Ok := by have := (J.H.ok 0 (Nat.zero_le _)).1; rwa [J.H.t0] at this

theorem Fsub {Q : Rct} (hQ : Q ∈ F) : Q.cells ⊆ (T k).cells ∧ Q.cells ⊆ R.cells := by
  have h1 := J.f1.sub hQ
  have h2 := J.H.mono (Nat.zero_le k) le_rfl
  rw [J.H.t0] at h2
  exact ⟨h1, h1.trans h2⟩

theorem un : cl S 0 k ∪ (T k).cells = R.cells := by rw [J.H.cl_un (Nat.zero_le k) le_rfl, J.H.t0]

theorem sum (f : Cell → ℝ) : ∑ t ∈ Finset.Ico 0 k, ∑ x ∈ (S t).cells, f x + ∑ x ∈ (T k).cells, f x = ∑ x ∈ R.cells, f x := by
  rw [← J.un, Finset.sum_union (J.H.cl_dj le_rfl)]
  congr 1
  refine (Finset.sum_biUnion fun t ht t' ht' hne => ?_).symm
  exact J.H.dj (Finset.mem_Ico.1 (Finset.mem_coe.1 ht)).2 (Finset.mem_Ico.1 (Finset.mem_coe.1 ht')).2 hne

omit J in
/-- the train -/
def jtr (P : Pic G C0) (R : Rct) (k : ℕ) (T S : ℕ → Rct) (L η nm : ℝ) : Trn where
  S := S
  e t := |η / √L * ∑ s ∈ Finset.Ico (t - 20) (t + 1), rr P R T L nm s|
  e0 _ := abs_nonneg _
  i := 0
  j := k

theorem e_eq (h0 : 0 ≤ η) {t : ℕ} (ht : t < k) : (jtr P R k T S L η nm).e t = η / √L * ∑ s ∈ Finset.Ico (t - 20) (t + 1), rr P R T L nm s := by
  refine abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun s hs => J.H.rr_nonneg ?_))
  have := (Finset.mem_Ico.1 hs).2; omega

/-- the reserves of the train are small -/
theorem e_sum (h0 : 0 ≤ η) (hL : 1 ≤ L) (hm : 0 ≤ nm) : 0 ≤ ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t ∧ √L * ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t ≤ 21 * η * (6 * (P.s R.cells * √(nm / R.ar)) + 24 * (√L * en P R T S 0 k)) := by
  refine ⟨Finset.sum_nonneg fun t _ => (jtr P R k T S L η nm).e0 t, ?_⟩
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have h1 : ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t = η / √L * ∑ t ∈ Finset.Ico 0 k, ∑ s ∈ Finset.Ico (t - 20) (t + 1), rr P R T L nm s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => J.e_eq h0 (Finset.mem_Ico.1 ht).2
  -- `rr` is only known to be nonnegative up to `k`
  let f : ℕ → ℝ := fun s => if s ≤ k then rr P R T L nm s else 0
  have f0 : ∀ s, 0 ≤ f s := fun s => by
    change 0 ≤ if s ≤ k then rr P R T L nm s else 0
    split_ifs with h
    · exact J.H.rr_nonneg h
    · exact le_rfl
  have h2 : ∑ t ∈ Finset.Ico 0 k, ∑ s ∈ Finset.Ico (t - 20) (t + 1), rr P R T L nm s = ∑ t ∈ Finset.range k, ∑ s ∈ Finset.Ico (t - 20) (t + 1), f s := by
    rw [Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
    have := (Finset.mem_Ico.1 hs).2; have := (Finset.mem_Ico.1 ht).2
    exact (if_pos (by omega)).symm
  have h3 : ∑ s ∈ Finset.range (k + 1), f s = ∑ s ∈ Finset.range (k + 1), rr P R T L nm s :=
    Finset.sum_congr rfl fun s hs => if_pos (by have := Finset.mem_range.1 hs; omega)
  have h4 := window f0 k
  rw [h3, ← h2] at h4
  have h5 := J.H.rr_sum (L := L) (nm := nm) hm
  rw [h1]
  calc _ = η * ∑ t ∈ Finset.Ico 0 k, ∑ s ∈ Finset.Ico (t - 20) (t + 1), rr P R T L nm s := by field_simp
    _ ≤ η * (21 * (6 * (P.s R.cells * √(nm / R.ar)) + 24 * (√L * en P R T S 0 k))) := by gcongr; linarith
    _ = _ := by ring

/-- **The train is good.** -/
theorem tr_ok (hC : 1 ≤ C0) (h0 : 0 < η) (h1 : η ≤ 1) (hL : 1 ≤ L) (hk : 0 < k) (hs : (jtr P R k T S L η nm).sz P ≤ nm) (hs' : L ≤ nm) {ζ : ℝ} (hζ : ζ = 1053 * C0 / η) : (jtr P R k T S L η nm).Ok P L ζ := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  refine ⟨hk, fun t _ ht => (J.H.cen t ht).ok2, fun t t' _ ht _ ht' hne => J.H.dj ht ht' hne, fun t _ ht => ?_⟩
  refine ⟨2 * ∑ s ∈ Finset.Ico (t - 20) (t + 1), (P.bt (S s).cells (T (s + 1)).cells : ℝ), by positivity, fun a b _ ha hb hb' => ?_, fun x hx hx' => ?_⟩
  · have := J.H.brk J.z4 ha hb hb'
    change (P.X (cl S a t) : ℝ) + P.X (S t).cells + P.X (cl S (t + 1) b) ≤ P.X (cl S a b) + _
    exact_mod_cast this
  · have w := J.H.win_rr hC hL (a := t - 20) (b := t + 1) (by change t < k at ht; omega) (by omega) hx (hx'.trans (max_le hs hs'))
    rw [J.e_eq h0.le ht]
    obtain ⟨E, hE⟩ : ∃ E, E = ∑ s ∈ Finset.Ico (t - 20) (t + 1), rr P R T L nm s := ⟨_, rfl⟩
    have E0 : 0 ≤ E := by rw [hE]; exact Finset.sum_nonneg fun s hs => J.H.rr_nonneg (by have := (Finset.mem_Ico.1 hs).2; change t < k at ht; omega)
    rw [← hE] at w ⊢
    have x0 : 0 ≤ x := by linarith
    have qx : √x ≤ x / √L := by
      rw [le_div_iff₀ r0]
      have h1 : √L ≤ √x := Real.sqrt_le_sqrt hx
      have h2 : √x * √x = x := Real.mul_self_sqrt x0
      nlinarith [Real.sqrt_nonneg x]
    have e1 : √L * (η / √L * E) = η * E := by field_simp
    have y0 : 0 ≤ x / √L := by positivity
    rw [e1, hζ]
    have e2 : 1053 * C0 / η * (η * E + x / √L) = 1053 * C0 * E + 1053 * C0 / η * (x / √L) := by field_simp
    have e3 : 1053 * C0 ≤ 1053 * C0 / η := by rw [le_div_iff₀ h0]; nlinarith
    have e4 : 1053 * C0 * (x / √L) ≤ 1053 * C0 / η * (x / √L) := by gcongr
    rw [e2]
    have e5 : 0 ≤ C0 * E := by positivity
    have e6 : x / √L ≤ C0 * (x / √L) := le_mul_of_one_le_left y0 hC
    linarith

/-- the new wires -/
theorem wires : (P.X (cl S 0 k) : ℝ) + ∑ Q ∈ F, ((P.X Q.cells : ℝ) + 1) ≤ P.X R.cells + (2 * ∑ s ∈ Finset.Ico (k - 20) k, (P.bt (S s).cells (T (s + 1)).cells : ℝ) + 5 * 10 ^ 6 * C0 * (P.s (T k).cells / (T k).lg + 1)) := by
  have h1 := P.X_two (J.H.cl_dj (a := 0) le_rfl)
  rw [J.un] at h1
  have h2 := J.H.bt_le J.z4 (a := 0) le_rfl
  have h3 : (P.X (cl S 0 k) : ℝ) + P.X (T k).cells ≤ P.X R.cells + 2 * ∑ s ∈ Finset.Ico (k - 20) k, (P.bt (S s).cells (T (s + 1)).cells : ℝ) := by
    exact_mod_cast (by omega : P.X (cl S 0 k) + P.X (T k).cells ≤ P.X R.cells + 2 * ∑ s ∈ Finset.Ico (k - 20) k, P.bt (S s).cells (T (s + 1)).cells)
  linarith [J.f3]

/-- **The new wires against the numbers of the chain.** -/
theorem wires_num (hC : 1 ≤ C0) (hL : 1 ≤ L) (hn : L ≤ nm) :
    (2 * ∑ s ∈ Finset.Ico (k - 20) k, (P.bt (S s).cells (T (s + 1)).cells : ℝ) + 5 * 10 ^ 6 * C0 * (P.s (T k).cells / (T k).lg + 1) + 1) * √nm ≤
      10 ^ 9 * C0 * (P.s R.cells * √(nm / R.ar) + √L * en P R T S 0 k + nm / √L) := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have hm : 0 ≤ nm := by linarith
  have w := J.H.win_rr hC hL (a := k - 20) (b := k) le_rfl (by omega) hn le_rfl
  have w2 := Chn.line_rr (T := T) (t := k) (P := P) (R := R) (J.H.ok k le_rfl).1 hL hm le_rfl J.H.dn_nonneg
  have w3 := J.H.rr_sum (L := L) (nm := nm) hm
  have w4 : ∑ s ∈ Finset.Ico (k - 20) k, rr P R T L nm s + rr P R T L nm k ≤ ∑ s ∈ Finset.range (k + 1), rr P R T L nm s := by
    rw [Finset.sum_range_succ]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s hs _ => J.H.rr_nonneg ?_) le_rfl
    · exact Finset.mem_range.2 (Finset.mem_Ico.1 hs).2
    · exact (Finset.mem_range.1 hs).le
  have g0 := J.H.rr_nonneg (L := L) (nm := nm) (le_refl k)
  have g1 : 0 ≤ ∑ s ∈ Finset.Ico (k - 20) k, rr P R T L nm s := Finset.sum_nonneg fun s hs => J.H.rr_nonneg (Finset.mem_Ico.1 hs).2.le
  have qx : √nm ≤ nm / √L := by
    rw [le_div_iff₀ r0]
    have h1 : √L ≤ √nm := Real.sqrt_le_sqrt hn
    have h2 : √nm * √nm = nm := Real.mul_self_sqrt hm
    nlinarith [Real.sqrt_nonneg (nm)]
  obtain ⟨y, hy⟩ : ∃ y, y = nm / √L := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = P.s R.cells * √(nm / R.ar) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = √L * en P R T S 0 k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ s ∈ Finset.Ico (k - 20) k, rr P R T L nm s := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = rr P R T L nm k := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; have := P.s_nonneg R.cells; positivity
  have e0 : 0 ≤ e := by rw [he]; have := J.H.en_nonneg; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at w w2 qx ⊢
  rw [← hb, ← he] at w3 ⊢
  rw [← hu] at w w4 g1; rw [← hv] at w2 w4 g0
  have k1 : C0 * (P.s (T k).cells / (T k).lg * √nm) ≤ C0 * (v + y) := by gcongr
  have k2 : C0 * √nm ≤ C0 * y := by gcongr
  have k3 : y ≤ C0 * y := le_mul_of_one_le_left y0 hC
  have k4 : C0 * (u + v) ≤ C0 * (6 * b + 24 * e) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k5 : 0 ≤ C0 * u := by positivity
  have k6 : 0 ≤ C0 * v := by positivity
  have k7 : 0 ≤ C0 * b := by positivity
  have k8 : 0 ≤ C0 * e := by positivity
  have k9 : 0 ≤ C0 * y := by positivity
  linarith

end Jp

end PlanarLayout
