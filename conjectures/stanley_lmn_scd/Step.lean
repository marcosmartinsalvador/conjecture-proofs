import conjectures.stanley_lmn_scd.Slice

/-!
# One more row: the accounting
-/

namespace StanleyLmn

open Finset

/-- at least three equal rows, all the others at the ceiling -/
def Zs (q v : ℕ) (y : Fin q → ℕ) : Prop :=
  ∃ r b : ℕ, 3 ≤ r ∧ r ≤ q ∧ y = fun a => if a.val < r then b else v

theorem sum_zs (q v r b : ℕ) (hr : r ≤ q) :
    (∑ a : Fin q, if a.val < r then b else v) = r * b + (q - r) * v := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then b else v) q, sum_ite, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul]
  have h1 : (range q).filter (· < r) = range r := by ext x; simp; omega
  have h2 := card_filter_add_card_filter_not (s := range q) (· < r)
  rw [h1, card_range, card_range] at h2
  rw [h1, card_range]
  congr 2; omega

theorem zs_card {q v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    (hZ : ∀ y ∈ A, Zs q v y) : #A ≤ q := by
  classical
  choose! r b h3 hq hy using hZ
  have : #A ≤ #(Icc 1 q) := by
    refine card_le_card_of_injOn r (fun y h => mem_coe.2 (mem_Icc.2 ⟨by have := h3 y h; omega, hq y h⟩)) ?_
    intro y h y' h' e
    have s1 := (mem_srt.1 (hA h)).2.1
    have s2 := (mem_srt.1 (hA h')).2.1
    rw [hy y h, sum_zs _ _ _ _ (hq y h)] at s1
    rw [hy y' h', sum_zs _ _ _ _ (hq y' h'), ← e] at s2
    have s3 : r y * b y + (q - r y) * v = r y * b y' + (q - r y) * v := by
      have := s1.trans s2.symm; exact_mod_cast this
    have s4 : b y = b y' := Nat.eq_of_mul_eq_mul_left (by have := h3 y h; omega) (Nat.add_right_cancel s3)
    rw [hy y h, hy y' h', e, s4]
  simpa using this

theorem zs_vals {q v : ℕ} {y : Fin q → ℕ} {k : ℤ} (hy : y ∈ srt v q k) (hk : k < q * v)
    (hZ : Zs q v y) : ∃ r b : ℕ, 3 ≤ r ∧ r ≤ q ∧ b < v ∧ (∀ a : Fin q, a.val < r → y a = b) ∧
      ∀ a : Fin q, ¬ a.val < r → y a = v := by
  obtain ⟨r, b, h3, hq, rfl⟩ := hZ
  refine ⟨r, b, h3, hq, ?_, fun a ha => by simp only [ite_eq_left ha],
    fun a ha => by simp only [ite_eq_right ha]⟩
  obtain ⟨s2, s1, -⟩ := mem_srt.1 hy
  have s2 := s2 ⟨0, by omega⟩
  simp only at s2
  rw [ite_eq_left (by omega)] at s2
  refine lt_of_le_of_ne s2 fun e => ?_
  rw [sum_zs _ _ _ _ hq, e] at s1
  have : (r * v + (q - r) * v : ℕ) = q * v := by rw [← add_mul]; congr 1; omega
  rw [this] at s1
  push_cast at s1; omega

theorem zs_nonneg {q v : ℕ} {k : ℤ} {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    (hk : k < q * v) (hZ : ∀ y ∈ A, Zs q v y) : #A ≤ #(upS v q k A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · simp
  have hq0 : 3 ≤ q := by obtain ⟨r, b, h1, h2, -⟩ := hZ y0 hy0; omega
  choose! r b h3 hq hb hv hv' using fun y (h : y ∈ A) => zs_vals (hA h) hk (hZ y h)
  let i : (Fin q → ℕ) → Fin q := fun y => ⟨min (r y - 1) (q - 1), by omega⟩
  have hi : ∀ y ∈ A, (i y).val = r y - 1 := by
    intro y h; have := h3 y h; have := hq y h
    change min (r y - 1) (q - 1) = r y - 1; omega
  refine card_le_card_of_injOn (fun y => ad y (i y)) (fun y h => ?_) ?_
  · have a1 := h3 y h; have a2 := hi y h
    refine ad_mem_upS hA h (fun c hc => ?_) ?_
    · have : ¬ c.val < r y := by have := Fin.lt_def.1 hc; omega
      rw [hv y h (i y) (by omega), hv' y h c this]; exact hb y h
    · rw [hv y h (i y) (by omega)]; exact hb y h
  · have key : ∀ y ∈ A, ∀ y' ∈ A, ad y (i y) = ad y' (i y') → ¬ r y < r y' := by
      intro y h y' h' e hlt
      have a1 := h3 y h; have a2 := hi y h; have a1' := h3 y' h'; have a2' := hi y' h'
      have e0 := congrFun e ⟨0, by omega⟩
      rw [ad_ne _ (by intro h; have := Fin.val_eq_of_eq h; simp at this; omega),
        ad_ne _ (by intro h; have := Fin.val_eq_of_eq h; simp at this; omega),
        hv y h _ (by simp; omega), hv y' h' _ (by simp; omega)] at e0
      have e1 := congrFun e (i y)
      rw [ad_self, ad_ne _ (by intro h; have := Fin.val_eq_of_eq h; omega),
        hv y h _ (by omega), hv y' h' _ (by omega)] at e1
      omega
    intro y h y' h' e
    have h1 := key y h y' h' e
    have h2 := key y' h' y h e.symm
    have h4 : i y = i y' := Fin.ext (by rw [hi y h, hi y' h']; omega)
    have h5 : dn (ad y (i y)) (i y) = dn (ad y' (i y')) (i y') := by
      have e' : ad y (i y) = ad y' (i y') := e
      rw [e', h4]
    rwa [dn_ad, dn_ad] at h5

/-- a covered member of the special family in slice `f`, covered from slice `f + 1` -/
theorem zs_next {q f : ℕ} {k : ℤ} (hk : k + q ≤ (q + 1) * f) {w : Fin q → ℕ}
    (hw : w ∈ srt f q (k - f)) {B : Finset (Fin q → ℕ)}
    (hB : B ⊆ srt (f + 1) q (k - (f + 1 : ℕ))) (hZ : ∀ y ∈ B, Zs q (f + 1) y)
    (hwB : w ∈ upS (f + 1) q (k - (f + 1 : ℕ)) B) (hZw : Zs q f w) : False := by
  obtain ⟨-, -, a, ha, hyB⟩ := (mem_upS hB).1 hwB
  have hq3 : 3 ≤ q := by obtain ⟨r, b, h1, h2, -⟩ := hZw; omega
  obtain ⟨r, b, h3, hq, hb, hv, hv'⟩ := zs_vals hw (by push_cast; nlinarith) hZw
  obtain ⟨s, c, h3', hq', hc, hu, hu'⟩ := zs_vals (hB hyB) (by push_cast; nlinarith) (hZ _ hyB)
  have e : ad (dn w a) a = w := ad_dn ha.1
  have hs : s = q := by
    by_contra hne
    have := hu' ⟨q - 1, by omega⟩ (by simp; omega)
    have h1 : dn w a ⟨q - 1, by omega⟩ ≤ w ⟨q - 1, by omega⟩ := by
      have := le_ad (dn w a) a ⟨q - 1, by omega⟩
      rwa [e] at this
    have h2 := (mem_srt.1 hw).1 ⟨q - 1, by omega⟩
    omega
  subst hs
  have h4 : ∀ x, dn w a x = c := fun x => hu x x.2
  have h5 : ∑ x, w x = s * c + 1 := by
    rw [← e, sum_ad]; congr 1
    rw [sum_congr rfl fun x _ => h4 x]; simp
  have h6 := (mem_srt.1 hw).2.1
  rw [h5] at h6
  -- the last entry
  have h7 : w a = c + 1 := by rw [← e, ad_self, h4]
  have h8 : ∀ x, x ≠ a → w x = c := fun x hx => by rw [← e, ad_ne _ hx, h4]
  have h9 : (if a.val < r then b else f) = c + 1 := by
    rw [← h7]; split_ifs with h
    · exact (hv a h).symm
    · exact (hv' a h).symm
  have h10 : ∃ x : Fin s, x ≠ a ∧ x.val < r := by
    by_cases h : a.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by have := Fin.val_eq_of_eq h'; simp at this; omega, by simp; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by have := Fin.val_eq_of_eq h'; simp at this; omega, by simp; omega⟩
  obtain ⟨x, hx1, hx2⟩ := h10
  have h11 : b = c := by rw [← hv x hx2, h8 x hx1]
  split_ifs at h9 with h
  · omega
  · subst h9
    push_cast at h6 hk
    nlinarith

theorem sum_shift (g : ℕ → ℝ) {t v : ℕ} (htv : t ≤ v) :
    ∑ f ∈ Icc t v, g f = g t + ∑ f ∈ Ico t v, g (f + 1) := by
  have e : Icc t v = Ico t (v + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e, sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_add' g t v 1]

theorem sum_split (g : ℕ → ℝ) {t v : ℕ} (htv : t ≤ v) :
    ∑ f ∈ Icc t v, g f = ∑ f ∈ Ico t v, g f + g v := by
  have e : Icc t v = Ico t (v + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e, sum_Ico_succ_top htv]

/-- bookkeeping along the slices: `S` surplus of a slice, `L` what is won between two slices -/
theorem account {t v : ℕ} (htv : t ≤ v) {S L : ℕ → ℝ} {E : ℕ → Prop} {J C n : ℝ} (hC : 0 ≤ C)
    (hJ : C ≤ J) (hJn : J ≤ n) (hL : ∀ f, 0 ≤ L f)
    (h1 : ∀ f ∈ Icc t v, J ≤ S f ∨ -C ≤ S f) (h2 : ∀ f ∈ Icc t v, E f → 0 ≤ S f)
    (h3 : ∀ f ∈ Ico t v, ¬ E f → J ≤ S f ∨ n ≤ L f ∨ J ≤ S (f + 1)) :
    -C ≤ ∑ f ∈ Icc t v, S f + ∑ f ∈ Ico t v, L f ∧
      ((∀ f ∈ Ico t v, E f) ∧ ¬ J ≤ S v ∨
        J - 2 * C ≤ ∑ f ∈ Icc t v, S f + ∑ f ∈ Ico t v, L f) := by
  classical
  set c : ℕ → ℝ := fun f => if J ≤ S f then C else 0 with hc
  have hc0 : ∀ f, 0 ≤ c f := fun f => by simp only [hc]; split_ifs <;> linarith
  have hcC : ∀ f, c f ≤ C := fun f => by simp only [hc]; split_ifs <;> linarith
  have hcg : ∀ f, J ≤ S f → c f = C := fun f h => by simp only [hc]; rw [ite_eq_left h]
  have hcb : ∀ f, ¬ J ≤ S f → c f = 0 := fun f h => by simp only [hc]; rw [ite_eq_right h]
  set U : ℕ → ℝ := fun f => S f - c f + L f + c (f + 1) with hU
  have e : ∑ f ∈ Icc t v, S f + ∑ f ∈ Ico t v, L f
      = ∑ f ∈ Ico t v, U f + (S v - c v) + c t := by
    have a1 := sum_split S htv
    have a2 := sum_split c htv
    have a3 := sum_shift c htv
    simp only [hU, sum_add_distrib, sum_sub_distrib]
    linarith
  have hU0 : ∀ f ∈ Ico t v, 0 ≤ U f := by
    intro f hf
    have hf' : f ∈ Icc t v := mem_Icc.2 ⟨(mem_Ico.1 hf).1, (mem_Ico.1 hf).2.le⟩
    simp only [hU]
    have := hc0 (f + 1); have := hL f; have := hcC f
    by_cases hg : J ≤ S f
    · linarith
    rw [hcb f hg]
    by_cases hE : E f
    · linarith [h2 f hf' hE]
    have a1 : -C ≤ S f := (h1 f hf').resolve_left hg
    rcases h3 f hf hE with h | h | h
    · exact absurd h hg
    · linarith
    · rw [hcg _ h]; linarith
  have hv : v ∈ Icc t v := mem_Icc.2 ⟨htv, le_rfl⟩
  have hSv : -C ≤ S v - c v := by
    by_cases hg : J ≤ S v
    · rw [hcg v hg]; linarith
    · rw [hcb v hg]; linarith [(h1 v hv).resolve_left hg]
  have hs := sum_nonneg hU0
  refine ⟨by rw [e]; linarith [hc0 t], ?_⟩
  by_cases hgv : J ≤ S v
  · right; rw [e, hcg v hgv]; linarith [hc0 t]
  by_cases hall : ∀ f ∈ Ico t v, E f
  · exact Or.inl ⟨hall, hgv⟩
  right
  push Not at hall
  obtain ⟨f, hf, hE⟩ := hall
  have hf' : f ∈ Icc t v := mem_Icc.2 ⟨(mem_Ico.1 hf).1, (mem_Ico.1 hf).2.le⟩
  have key : ∃ g ∈ Ico t v, J - C ≤ U g := by
    have b1 := hc0 (f + 1); have b2 := hL f; have b3 := hcC f
    by_cases hg : J ≤ S f
    · exact ⟨f, hf, by simp only [hU]; linarith⟩
    have a1 : -C ≤ S f := (h1 f hf').resolve_left hg
    rcases h3 f hf hE with h | h | h
    · exact absurd h hg
    · refine ⟨f, hf, ?_⟩
      simp only [hU]; rw [hcb f hg]; linarith
    · have hne : f + 1 ≠ v := fun h' => hgv (by rw [← h']; exact h)
      refine ⟨f + 1, mem_Ico.2 ⟨by have := (mem_Ico.1 hf).1; omega,
        by have := (mem_Ico.1 hf).2; omega⟩, ?_⟩
      simp only [hU]
      have := hc0 (f + 1 + 1); have := hL (f + 1); have := hcC (f + 1)
      linarith
  obtain ⟨g, hg, hUg⟩ := key
  have := single_le_sum hU0 hg
  rw [e]; linarith [hc0 t]

theorem cst_card {q v : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k)
    (hc : Cst A) : #A ≤ 1 := by
  rw [card_le_one]
  intro y hy y' hy'
  obtain ⟨b, rfl⟩ := hc y hy
  obtain ⟨b', rfl⟩ := hc y' hy'
  have h1 := (mem_srt.1 (hA hy)).2.1
  have h2 := (mem_srt.1 (hA hy')).2.1
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  have h3 : (q + 1) * b = (q + 1) * b' := by exact_mod_cast h1.trans h2.symm
  rw [Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) h3]

theorem step1 {q v t : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k)
    (hq : 2 ≤ q) (ht : 1 ≤ t) (htv : t ≤ v) (hlev : k + 2 * (q + 1) ≤ (q + 1) * t)
    {n β B J : ℝ} (hB : 0 ≤ B) (hβ : β ≤ B) (hJ : B * (q + 1) ≤ J) (hJn : J ≤ n)
    (hbox : Cst (lowT A t) ∨ β * #(lowT A t) + J
      ≤ n * ((#(upS (t - 1) (q + 1) k (lowT A t)) : ℝ) - #(lowT A t)))
    (hsl : ∀ f ∈ Icc t v, (∀ w ∈ tsl A f, Zs q f w) ∨ β * #(tsl A f) + J
      ≤ n * ((#(upS f q (k - f) (tsl A f)) : ℝ) - #(tsl A f))) :
    (∀ y ∈ A, Zs (q + 1) v y) ∨
      β * #A + (J - 3 * (B * (q + 1))) ≤ n * ((#(upS v (q + 1) k A) : ℝ) - #A) := by
  classical
  set C := B * ((q : ℝ) + 1) with hCdef
  have hC : 0 ≤ C := by positivity
  have hn : 0 ≤ n := by linarith
  set S : ℕ → ℝ := fun f => n * ((#(upS f q (k - f) (tsl A f)) : ℝ) - #(tsl A f)) - β * #(tsl A f)
    with hS
  set L : ℕ → ℝ := fun f => n * (ls k A f : ℝ) with hL
  have hff : ∀ f, t ≤ f → k + 2 * (q + 1) ≤ (q + 1) * f := by
    intro f hf
    have : (t : ℤ) ≤ f := by exact_mod_cast hf
    nlinarith
  have hBm : ∀ x : ℝ, 0 ≤ x → x ≤ q + 1 → β * x ≤ C := by
    intro x h0 h1
    calc β * x ≤ B * x := mul_le_mul_of_nonneg_right hβ h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hB
  have hZS : ∀ f ∈ Icc t v, (∀ w ∈ tsl A f, Zs q f w) → -C ≤ S f := by
    intro f hf hZ
    have hk := hff f (mem_Icc.1 hf).1
    have a1 : (#(tsl A f) : ℝ) ≤ #(upS f q (k - f) (tsl A f)) := by
      exact_mod_cast zs_nonneg (tsl_srt hA f) (by push_cast; nlinarith) hZ
    have a2 : (#(tsl A f) : ℝ) ≤ q := by exact_mod_cast zs_card (tsl_srt hA f) hZ
    have a3 := hBm _ (Nat.cast_nonneg (#(tsl A f))) (by linarith)
    have a4 := mul_nonneg hn (sub_nonneg.2 a1)
    simp only [hS]; linarith
  obtain ⟨T1, T2⟩ := account htv (S := S) (L := L) (E := fun f => tsl A f = ∅) (n := n) hC hJ hJn
    (fun f => by simp only [hL]; positivity)
    (fun f hf => by
      rcases hsl f hf with h | h
      · exact Or.inr (hZS f hf h)
      · left; simp only [hS]; linarith)
    (fun f _ hE => by
      have hu : upS f q (k - f) (∅ : Finset (Fin q → ℕ)) = ∅ := by simp [upS]
      have hE' : tsl A f = ∅ := hE
      simp only [hS, hE', hu]; simp)
    (fun f hf hE => by
      obtain ⟨hf1, hf2⟩ := mem_Ico.1 hf
      rcases hsl f (mem_Icc.2 ⟨hf1, hf2.le⟩) with h | h
      swap
      · left; simp only [hS]; linarith
      rcases hsl (f + 1) (mem_Icc.2 ⟨by omega, hf2⟩) with h' | h'
      swap
      · right; right; simp only [hS]; push_cast at h' ⊢; linarith
      right; left
      have a1 : 1 ≤ ls k A f := by
        rw [ls, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
        intro hsub
        obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hE
        have := hff f hf1
        exact zs_next (by linarith) (tsl_srt hA f hw) (tsl_srt hA (f + 1)) h' (hsub hw) (h w hw)
      have a2 : (1 : ℝ) ≤ ls k A f := by exact_mod_cast a1
      simp only [hL]; nlinarith)
  -- the box
  set X : ℝ := n * ((#(upS (t - 1) (q + 1) k (lowT A t)) : ℝ) - #(lowT A t)) - β * #(lowT A t) with hX
  have tot : X + (∑ f ∈ Icc t v, S f + ∑ f ∈ Ico t v, L f)
      ≤ n * ((#(upS v (q + 1) k A) : ℝ) - #A) - β * #A := by
    have a1 : (#(upS (t - 1) (q + 1) k (lowT A t)) : ℝ) + ∑ f ∈ Icc t v, (#(upS f q (k - f) (tsl A f)) : ℝ)
      + ∑ f ∈ Ico t v, (ls k A f : ℝ) ≤ #(upS v (q + 1) k A) := by exact_mod_cast slice_ineq hA ht htv
    have a2 : (#A : ℝ) = #(lowT A t) + ∑ f ∈ Icc t v, (#(tsl A f) : ℝ) := by
      exact_mod_cast card_cut hA t
    have a3 := mul_le_mul_of_nonneg_left a1 hn
    have a4 : ∑ f ∈ Icc t v, S f = n * ∑ f ∈ Icc t v, (#(upS f q (k - f) (tsl A f)) : ℝ)
        - n * ∑ f ∈ Icc t v, (#(tsl A f) : ℝ) - β * ∑ f ∈ Icc t v, (#(tsl A f) : ℝ) := by
      simp only [hS, mul_sum, ← sum_sub_distrib, mul_sub]
    have a5 : ∑ f ∈ Ico t v, L f = n * ∑ f ∈ Ico t v, (ls k A f : ℝ) := by
      simp only [hL, mul_sum]
    rw [a4, a5, hX, a2]
    linarith
  have hlow : lowT A t ⊆ srt (t - 1) (q + 1) k := lowT_srt hA
  rcases hbox with hb | hb
  · -- constant box
    have a1 : (#(lowT A t) : ℝ) ≤ #(upS (t - 1) (q + 1) k (lowT A t)) := by
      refine Nat.cast_le.2 (cst_nonneg hlow ?_ hb)
      push_cast [ht]; linarith
    have a2 : (#(lowT A t) : ℝ) ≤ 1 := by exact_mod_cast cst_card hlow hb
    have a3 : -C ≤ X := by
      have := hBm _ (Nat.cast_nonneg (#(lowT A t))) (by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)])
      have := mul_nonneg hn (sub_nonneg.2 a1)
      rw [hX]; linarith
    rcases T2 with ⟨T2, T3⟩ | T2
    · left
      have hZv : ∀ w ∈ tsl A v, Zs q v w := by
        rcases hsl v (mem_Icc.2 ⟨htv, le_rfl⟩) with h | h
        · exact h
        · exact absurd (by simp only [hS]; linarith) T3
      intro y hy
      by_cases h1 : y (Fin.last q) < t
      · obtain ⟨b, rfl⟩ := hb y (mem_filter.2 ⟨hy, h1⟩)
        exact ⟨q + 1, b, by omega, le_rfl, by funext a; rw [ite_eq_left a.2]⟩
      have hyv := (mem_srt.1 (hA hy)).1 (Fin.last q)
      have h2 : (fun a : Fin q => y a.castSucc) ∈ tsl A (y (Fin.last q)) := by
        rw [mem_tsl, put_eq]; exact hy
      have h3 : y (Fin.last q) = v := by
        by_contra hne
        have := T2 (y (Fin.last q)) (mem_Ico.2 ⟨not_lt.1 h1, lt_of_le_of_ne hyv hne⟩)
        rw [this] at h2; exact absurd h2 (notMem_empty _)
      rw [h3] at h2
      obtain ⟨r, b, h4, h5, h6⟩ := hZv _ h2
      refine ⟨r, b, h4, by omega, ?_⟩
      funext a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [h3, ite_eq_right]; simp; omega
      · have := congrFun h6 a
        simpa using this
    · right; linarith
  · right
    have a3 : J ≤ X := by rw [hX]; linarith
    linarith

theorem step2 {q v t : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k)
    (ht : 1 ≤ t) (htv : t ≤ v) {n β : ℝ} (hn : 0 ≤ n)
    (hbox : β * #(lowT A t) ≤ n * ((#(upS (t - 1) (q + 1) k (lowT A t)) : ℝ) - #(lowT A t)))
    (hsl : ∀ f ∈ Icc t v, β * #(tsl A f) ≤ n * ((#(upS f q (k - f) (tsl A f)) : ℝ) - #(tsl A f))) :
    β * #A ≤ n * ((#(upS v (q + 1) k A) : ℝ) - #A) := by
  have a1 : (#(upS (t - 1) (q + 1) k (lowT A t)) : ℝ) + ∑ f ∈ Icc t v, (#(upS f q (k - f) (tsl A f)) : ℝ)
    + ∑ f ∈ Ico t v, (ls k A f : ℝ) ≤ #(upS v (q + 1) k A) := by exact_mod_cast slice_ineq hA ht htv
  have a2 : (#A : ℝ) = #(lowT A t) + ∑ f ∈ Icc t v, (#(tsl A f) : ℝ) := by
    exact_mod_cast card_cut hA t
  have a0 : (0 : ℝ) ≤ ∑ f ∈ Ico t v, (ls k A f : ℝ) := by positivity
  have a3 := mul_le_mul_of_nonneg_left (show (#(upS (t - 1) (q + 1) k (lowT A t)) : ℝ)
    + ∑ f ∈ Icc t v, (#(upS f q (k - f) (tsl A f)) : ℝ) ≤ #(upS v (q + 1) k A) by linarith) hn
  have a4 := sum_le_sum hsl
  simp only [mul_sub, sum_sub_distrib, ← mul_sum] at a4 hbox ⊢
  rw [a2]
  linarith

end StanleyLmn
