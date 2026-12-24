import conjectures.simple_symmetric_venn.Sweep

/-! The curves of a sweep form a simple symmetric Venn diagram. -/

open Set Bornology Complex Topology Filter

namespace SymmVenn
namespace Sweep
variable {n m : ℕ} (W : Sweep n m)

/-- `S` is exactly the set of the curves around the points just between, at time `t`. -/
def Sep (S : Set (ZMod n)) (t : ℝ) : Prop := ∀ i ∈ S, ∀ j ∉ S, W.h j t < W.h i t

lemma sep_iff (S : Set (ZMod n)) (t : ℝ) : W.Sep S t ↔
    (Int.fract t ≤ 1 / 2 → ∀ i ∈ S, ∀ j ∉ S, W.R ⌊t⌋ j < W.R ⌊t⌋ i) ∧
    (1 / 2 ≤ Int.fract t → ∀ i ∈ S, ∀ j ∉ S, W.R (⌊t⌋ + 1) j < W.R (⌊t⌋ + 1) i) := by
  have hne : ∀ i ∈ S, ∀ j ∉ S, i ≠ j := by rintro i hi j hj rfl; exact hj hi
  constructor
  · intro H
    exact ⟨fun h i hi j hj => ((W.lt_iff (hne i hi j hj) t).1 (H i hi j hj)).1 h,
      fun h i hi j hj => ((W.lt_iff (hne i hi j hj) t).1 (H i hi j hj)).2 h⟩
  · rintro ⟨h1, h2⟩ i hi j hj
    exact (W.lt_iff (hne i hi j hj) t).2 ⟨fun h => h1 h i hi j hj, fun h => h2 h i hi j hj⟩

/-- The times at which `S` is around form one interval, up to whole turns. -/
lemma sep_interval (hnm : 0 < n * m) {S : Set (ZMod n)} (h1 : S.Nonempty) (h2 : S ≠ univ) :
    ∃ a b : ℝ, a < b ∧ (∀ t ∈ Ioo a b, W.Sep S t) ∧
      ∀ t, W.Sep S t → ∃ k : ℤ, t + k * (n * m : ℕ) ∈ Ioo a b := by
  obtain ⟨a, b, hab, hbN, hU⟩ := W.reg S h1 h2
  have hN : (0:ℤ) < (n * m : ℕ) := by exact_mod_cast hnm
  generalize hNN : ((n * m : ℕ) : ℤ) = N at *
  have hNr : ((n * m : ℕ) : ℝ) = (N : ℝ) := by rw [← hNN]; simp
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  refine ⟨a - 1/2, b + 1/2, by linarith, ?_, ?_⟩
  · rintro t ⟨h3, h4⟩
    rw [W.sep_iff]
    have hf := Int.floor_add_fract t
    have hs0 := Int.fract_nonneg t
    have hs1 := Int.fract_lt_one t
    constructor
    · intro h
      refine (hU ⌊t⌋).2 ⟨0, ?_, ?_⟩
      · have : (a:ℝ) < ⌊t⌋ + 1 := by linarith
        have : a < ⌊t⌋ + 1 := by exact_mod_cast this
        omega
      · have : (⌊t⌋:ℝ) < b + 1 := by linarith
        have : ⌊t⌋ < b + 1 := by exact_mod_cast this
        omega
    · intro h
      refine (hU (⌊t⌋ + 1)).2 ⟨0, ?_, ?_⟩
      · have : (a:ℝ) < ⌊t⌋ + 1 + 1 := by linarith
        have : a < ⌊t⌋ + 1 + 1 := by exact_mod_cast this
        omega
      · have : (⌊t⌋:ℝ) + 1 < b + 1 := by linarith
        have : ⌊t⌋ + 1 < b + 1 := by exact_mod_cast this
        omega
  · intro t ht
    rw [W.sep_iff] at ht
    have hf := Int.floor_add_fract t
    have hs0 := Int.fract_nonneg t
    have hs1 := Int.fract_lt_one t
    rw [hNr]
    obtain ⟨ht1, ht2⟩ := ht
    rcases lt_trichotomy (Int.fract t) (1/2) with h | h | h
    · obtain ⟨k, k1, k2⟩ := (hU _).1 (ht1 h.le)
      have k1' : (a:ℝ) + k * N ≤ ⌊t⌋ := by exact_mod_cast k1
      have k2' : (⌊t⌋:ℝ) ≤ b + k * N := by exact_mod_cast k2
      refine ⟨-k, ?_, ?_⟩ <;> push_cast <;> linarith
    · obtain ⟨k, k1, k2⟩ := (hU _).1 (ht1 h.le)
      obtain ⟨k', k3, k4⟩ := (hU _).1 (ht2 h.ge)
      have hkk : k' = k := by
        rcases lt_trichotomy k' k with h5 | h5 | h5
        · have : (k' + 1) * N ≤ k * N := mul_le_mul_of_nonneg_right (by omega) hN.le
          nlinarith
        · exact h5
        · have : (k + 1) * N ≤ k' * N := mul_le_mul_of_nonneg_right (by omega) hN.le
          nlinarith
      subst hkk
      have k1' : (a:ℝ) + k' * N ≤ ⌊t⌋ := by exact_mod_cast k1
      have k2' : (⌊t⌋:ℝ) + 1 ≤ b + k' * N := by exact_mod_cast k4
      refine ⟨-k', ?_, ?_⟩ <;> push_cast <;> linarith
    · obtain ⟨k, k1, k2⟩ := (hU _).1 (ht2 h.le)
      have k1' : (a:ℝ) + k * N ≤ ⌊t⌋ + 1 := by exact_mod_cast k1
      have k2' : (⌊t⌋:ℝ) + 1 ≤ b + k * N := by exact_mod_cast k2
      refine ⟨-k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- The curve number `i`. -/
noncomputable def curve (i : ZMod n) : Set ℂ := star (n * m : ℕ) (W.h i)

lemma isConnected_between (hnm : 0 < n * m) [NeZero n] (S : Set (ZMod n)) :
    IsConnected {z : ℂ | ∀ i, (i ∈ S → z ∈ inn (n * m : ℕ) (W.h i)) ∧ (i ∉ S → z ∈ out (n * m : ℕ) (W.h i))} := by
  classical
  set T : ℝ := ((n * m : ℕ) : ℝ) with hT
  have hT0 : 0 < T := by rw [hT]; exact_mod_cast hnm
  have hg : ∀ i, Good T (W.h i) := W.good
  have hsup : ∀ s : Finset (ZMod n), (hs : s.Nonempty) → Good T (fun t => s.sup' hs fun i => W.h i t) := by
    intro s hs
    refine ⟨fun t => ?_, ?_, fun t => ?_⟩
    · obtain ⟨i, hi⟩ := hs
      exact ((hg i).pos t).trans_le (Finset.le_sup' (fun i => W.h i t) hi)
    · exact Continuous.finset_sup'_apply hs fun i _ => (hg i).cont
    · simp only [fun i => (hg i).per t]
  have hinf : ∀ s : Finset (ZMod n), (hs : s.Nonempty) → Good T (fun t => s.inf' hs fun i => W.h i t) := by
    intro s hs
    refine ⟨fun t => ?_, ?_, fun t => ?_⟩
    · rw [Finset.lt_inf'_iff]; exact fun i _ => (hg i).pos t
    · exact Continuous.finset_inf'_apply hs fun i _ => (hg i).cont
    · simp only [fun i => (hg i).per t]
  by_cases h1 : S.Nonempty
  · by_cases h2 : S = univ
    · -- inside all curves
      have hu : (Finset.univ : Finset (ZMod n)).Nonempty := ⟨0, Finset.mem_univ _⟩
      have key : {z : ℂ | ∀ i, (i ∈ S → z ∈ inn T (W.h i)) ∧ (i ∉ S → z ∈ out T (W.h i))} =
          inn T (fun t => Finset.univ.inf' hu fun i => W.h i t) := by
        ext z
        obtain ⟨s, t, hs, rfl⟩ := exists_polar hT0.ne' z
        rw [mem_inn hT0.ne' (hinf _ hu) hs, Finset.lt_inf'_iff]
        subst h2
        simp only [mem_ofPred_eq, mem_univ, true_implies, not_true, false_implies, and_true, Finset.mem_univ]
        exact forall_congr' fun i => mem_inn hT0.ne' (hg i) hs
      rw [key]
      exact ⟨⟨0, 0, 0, le_rfl, (hinf _ hu).pos 0, by simp⟩, isPreconnected_inn (hinf _ hu)⟩
    · -- the general case
      obtain ⟨a, b, hab, hJ, hJ'⟩ := W.sep_interval hnm h1 h2
      have hs1 : (Finset.univ.filter (· ∈ S)).Nonempty := by
        obtain ⟨i, hi⟩ := h1; exact ⟨i, by simpa using hi⟩
      have hs2 : (Finset.univ.filter (· ∉ S)).Nonempty := by
        obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem S).1 h2; exact ⟨i, by simpa using hi⟩
      have G1 := hinf _ hs1
      have G2 := hsup _ hs2
      set hi := fun t => (Finset.univ.filter (· ∈ S)).inf' hs1 fun i => W.h i t with hhi
      set lo := fun t => (Finset.univ.filter (· ∉ S)).sup' hs2 fun i => W.h i t with hlo
      have key : {z : ℂ | ∀ i, (i ∈ S → z ∈ inn T (W.h i)) ∧ (i ∉ S → z ∈ out T (W.h i))} =
          (fun p : ℝ × ℝ => (((1 - p.2) * lo p.1 + p.2 * hi p.1 : ℝ) : ℂ) * e T p.1) '' (Ioo a b ×ˢ Ioo 0 1) := by
        ext z
        constructor
        · intro hz
          obtain ⟨s, t, hs, rfl⟩ := exists_polar hT0.ne' z
          have h3 : ∀ i ∈ S, s < W.h i t := fun i hi => (mem_inn hT0.ne' (hg i) hs).1 ((hz i).1 hi)
          have h4 : ∀ i ∉ S, W.h i t < s := fun i hi => (mem_out hT0.ne' (hg i) hs).1 ((hz i).2 hi)
          obtain ⟨k, hk⟩ := hJ' t fun i hi j hj => (h4 j hj).trans (h3 i hi)
          have h5 : s < hi t := by
            rw [hhi]; simp only [Finset.lt_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]; exact h3
          have h6 : lo t < s := by
            rw [hlo]; simp only [Finset.sup'_lt_iff, Finset.mem_filter, Finset.mem_univ, true_and]; exact h4
          have h7 : 0 < hi t - lo t := by linarith
          refine ⟨(t + k * T, (s - lo t) / (hi t - lo t)), ⟨hk, ?_, ?_⟩, ?_⟩
          · exact div_pos (by linarith) h7
          · rw [div_lt_one h7]; linarith
          · simp only [G1.per_int, G2.per_int, e_add_int hT0.ne']
            congr 2
            field_simp
            ring
        · rintro ⟨⟨t, σ⟩, ⟨ht, h3, h4⟩, rfl⟩
          have h5 := hJ t ht
          have h6 : lo t < hi t := by
            rw [hhi, hlo]
            simp only [Finset.lt_inf'_iff, Finset.sup'_lt_iff, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun i hi j hj => h5 i hi j hj
          have h7 : lo t < (1 - σ) * lo t + σ * hi t := by nlinarith
          have h8 : (1 - σ) * lo t + σ * hi t < hi t := by nlinarith
          have h9 := (G2.pos t).trans h7
          intro i
          constructor
          · intro hi'
            refine (mem_inn hT0.ne' (hg i) h9.le).2 (h8.trans_le ?_)
            exact Finset.inf'_le (fun i => W.h i t) (by simpa using hi')
          · intro hi'
            refine (mem_out hT0.ne' (hg i) h9.le).2 (lt_of_le_of_lt ?_ h7)
            exact Finset.le_sup' (fun i => W.h i t) (by simpa using hi')
      rw [key]
      refine IsConnected.image ?_ _ (Continuous.continuousOn ?_)
      · exact (isConnected_Ioo hab).prod (isConnected_Ioo zero_lt_one)
      · have c1 := G1.cont
        have c2 := G2.cont
        exact (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_snd).mul
          (c2.comp continuous_fst)).add (continuous_snd.mul (c1.comp continuous_fst)))).mul
          (continuous_e.comp continuous_fst)
  · -- outside all curves
    have hu : (Finset.univ : Finset (ZMod n)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have key : {z : ℂ | ∀ i, (i ∈ S → z ∈ inn T (W.h i)) ∧ (i ∉ S → z ∈ out T (W.h i))} =
        out T (fun t => Finset.univ.sup' hu fun i => W.h i t) := by
      ext z
      obtain ⟨s, t, hs, rfl⟩ := exists_polar hT0.ne' z
      rw [mem_out hT0.ne' (hsup _ hu) hs, Finset.sup'_lt_iff]
      rw [not_nonempty_iff_eq_empty] at h1
      subst h1
      simp only [mem_ofPred_eq, mem_empty_iff_false, false_implies, not_false_iff, true_implies, true_and,
        Finset.mem_univ]
      exact forall_congr' fun i => mem_out hT0.ne' (hg i) hs
    rw [key]
    exact ⟨⟨_, _, 0, lt_add_one _, rfl⟩, isPreconnected_out (hsup _ hu)⟩

lemma finite_inter (hnm : 0 < n * m) {i j : ZMod n} (hij : i ≠ j) : (W.curve i ∩ W.curve j).Finite := by
  have hT0 : (0:ℝ) < (n * m : ℕ) := by exact_mod_cast hnm
  refine ((Set.finite_Icc (0:ℤ) (n * m : ℕ)).image
    fun k : ℤ => (W.h i (k + 1/2) : ℂ) * e (n * m : ℕ) (k + 1/2)).subset ?_
  rintro z ⟨⟨t, rfl⟩, h2⟩
  have h3 := (mem_star hT0.ne' (W.good j) ((W.good i).pos t).le).1 h2
  obtain ⟨t', ht', k, hk⟩ := exists_mem_Icc hT0 t
  have h4 : W.h i t' = W.h j t' := by rw [hk, (W.good i).per_int, (W.good j).per_int, h3]
  have h5 := (W.of_eq hij h4).1
  have h6 : t' = ⌊t'⌋ + 1/2 := by rw [← h5]; exact (Int.floor_add_fract t').symm
  refine ⟨⌊t'⌋, ⟨Int.floor_nonneg.2 ht'.1, ?_⟩, ?_⟩
  · have : (⌊t'⌋:ℝ) ≤ (n * m : ℕ) := (Int.floor_le t').trans ht'.2
    exact_mod_cast this
  · simp only
    rw [← h6, hk, (W.good i).per_int, e_add_int hT0.ne']

lemma crossing (hnm : 0 < n * m) {i j : ZMod n} (hij : i ≠ j) {z : ℂ} (hz : z ∈ W.curve i ∩ W.curve j) :
    z ∈ closure (inn (n * m : ℕ) (W.h i) ∩ inn (n * m : ℕ) (W.h j)) ∧
    z ∈ closure (inn (n * m : ℕ) (W.h i) ∩ out (n * m : ℕ) (W.h j)) ∧
    z ∈ closure (out (n * m : ℕ) (W.h i) ∩ inn (n * m : ℕ) (W.h j)) ∧
    z ∈ closure (out (n * m : ℕ) (W.h i) ∩ out (n * m : ℕ) (W.h j)) := by
  have hT0 : (0:ℝ) < (n * m : ℕ) := by exact_mod_cast hnm
  obtain ⟨⟨t, rfl⟩, h2⟩ := hz
  have h3 := (mem_star hT0.ne' (W.good j) ((W.good i).pos t).le).1 h2
  obtain ⟨h4, h5⟩ := W.of_eq hij h3
  have hf := Int.floor_add_fract t
  have gi := W.good i
  have gj := W.good j
  -- a path through the point, and where it is on one side
  have path : ∀ (A : Set ℂ) (r u : ℝ → ℝ), Continuous r → Continuous u → r 0 = W.h i t → u 0 = t →
      (∀ᶠ ε in 𝓝[>] (0:ℝ), (r ε : ℂ) * e (n * m : ℕ) (u ε) ∈ A) →
      (W.h i t : ℂ) * e (n * m : ℕ) t ∈ closure A := by
    intro A r u hr hu h0 h0' hA
    have hc : Continuous fun ε => (r ε : ℂ) * e (n * m : ℕ) (u ε) :=
      (Complex.continuous_ofReal.comp hr).mul (continuous_e.comp hu)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [h0, h0'] at this
    exact mem_closure_of_tendsto this hA
  -- just after and just before the meeting time
  have after : ∀ ε ∈ Ioo (0:ℝ) (1/2), (W.h j (t + ε) < W.h i (t + ε) ↔ W.R (⌊t⌋ + 1) j < W.R (⌊t⌋ + 1) i) ∧
      (W.h i (t + ε) < W.h j (t + ε) ↔ W.R (⌊t⌋ + 1) i < W.R (⌊t⌋ + 1) j) := by
    rintro ε ⟨e0, e1⟩
    have f1 : ⌊t + ε⌋ = ⌊t⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have f2 : Int.fract (t + ε) = 1/2 + ε := by rw [Int.fract, f1]; linarith
    rw [W.lt_iff hij, W.lt_iff hij.symm, f1, f2]
    have g1 : ¬ (1/2 + ε ≤ 1/2) := by linarith
    have g2 : (1:ℝ)/2 ≤ 1/2 + ε := by linarith
    simp only [g1, g2, false_implies, true_and, true_implies, and_self]
  have before : ∀ ε ∈ Ioo (0:ℝ) (1/2), (W.h j (t - ε) < W.h i (t - ε) ↔ W.R ⌊t⌋ j < W.R ⌊t⌋ i) ∧
      (W.h i (t - ε) < W.h j (t - ε) ↔ W.R ⌊t⌋ i < W.R ⌊t⌋ j) := by
    rintro ε ⟨e0, e1⟩
    have f1 : ⌊t - ε⌋ = ⌊t⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have f2 : Int.fract (t - ε) = 1/2 - ε := by rw [Int.fract, f1]; linarith
    rw [W.lt_iff hij, W.lt_iff hij.symm, f1, f2]
    have g1 : ¬ ((1:ℝ)/2 ≤ 1/2 - ε) := by linarith
    have g2 : (1:ℝ)/2 - ε ≤ 1/2 := by linarith
    simp only [g1, g2, false_implies, and_true, true_implies, and_self]
  have small : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo (0:ℝ) δ := fun δ hδ => Ioo_mem_nhdsGT hδ
  have hmid : ∀ x y : ℝ, x < y → x < (x + y) / 2 ∧ (x + y) / 2 < y := fun x y h => ⟨by linarith, by linarith⟩
  have ne1 : W.R ⌊t⌋ i ≠ W.R ⌊t⌋ j := fun h => hij (W.inj _ h)
  -- in one of the two directions `i` is above, in the other one `j`
  have two : ∃ u v : ℝ → ℝ, Continuous u ∧ Continuous v ∧ u 0 = t ∧ v 0 = t ∧
      (∀ ε ∈ Ioo (0:ℝ) (1/2), W.h j (u ε) < W.h i (u ε)) ∧ (∀ ε ∈ Ioo (0:ℝ) (1/2), W.h i (v ε) < W.h j (v ε)) := by
    rcases lt_or_gt_of_ne ne1 with h | h
    · have h' : W.R (⌊t⌋ + 1) j < W.R (⌊t⌋ + 1) i := by
        have ne2 : W.R (⌊t⌋ + 1) i ≠ W.R (⌊t⌋ + 1) j := fun h => hij (W.inj _ h)
        omega
      exact ⟨fun ε => t + ε, fun ε => t - ε, by fun_prop, by fun_prop, by simp, by simp,
        fun ε hε => (after ε hε).1.2 h', fun ε hε => (before ε hε).2.2 h⟩
    · have h' := h5.1 h
      exact ⟨fun ε => t - ε, fun ε => t + ε, by fun_prop, by fun_prop, by simp, by simp,
        fun ε hε => (before ε hε).1.2 h, fun ε hε => (after ε hε).2.2 h'⟩
  obtain ⟨u, v, hu, hv, u0, v0, Hu, Hv⟩ := two
  have hp := gi.pos t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine path _ (fun ε => W.h i t - ε) (fun _ => t) (by fun_prop) continuous_const (by simp) rfl ?_
    filter_upwards [small _ hp] with ε hε
    have : 0 ≤ W.h i t - ε := by linarith [hε.2]
    exact ⟨(mem_inn hT0.ne' gi this).2 (by linarith [hε.1]), (mem_inn hT0.ne' gj this).2 (by linarith [hε.1])⟩
  · refine path _ (fun ε => (W.h j (u ε) + W.h i (u ε)) / 2) u
      (((gj.cont.comp hu).add (gi.cont.comp hu)).div_const 2) hu (by simp only [u0]; linarith) u0 ?_
    filter_upwards [small (1/2) (by norm_num)] with ε hε
    obtain ⟨m1, m2⟩ := hmid _ _ (Hu ε hε)
    have : 0 ≤ (W.h j (u ε) + W.h i (u ε)) / 2 := by linarith [gi.pos (u ε), gj.pos (u ε)]
    exact ⟨(mem_inn hT0.ne' gi this).2 m2, (mem_out hT0.ne' gj this).2 m1⟩
  · refine path _ (fun ε => (W.h i (v ε) + W.h j (v ε)) / 2) v
      (((gi.cont.comp hv).add (gj.cont.comp hv)).div_const 2) hv (by simp only [v0]; linarith) v0 ?_
    filter_upwards [small (1/2) (by norm_num)] with ε hε
    obtain ⟨m1, m2⟩ := hmid _ _ (Hv ε hε)
    have : 0 ≤ (W.h i (v ε) + W.h j (v ε)) / 2 := by linarith [gi.pos (v ε), gj.pos (v ε)]
    exact ⟨(mem_out hT0.ne' gi this).2 m1, (mem_inn hT0.ne' gj this).2 m2⟩
  · refine path _ (fun ε => W.h i t + ε) (fun _ => t) (by fun_prop) continuous_const (by simp) rfl ?_
    filter_upwards [small 1 one_pos] with ε hε
    have : 0 ≤ W.h i t + ε := by linarith [hε.1]
    exact ⟨(mem_out hT0.ne' gi this).2 (by linarith [hε.1]), (mem_out hT0.ne' gj this).2 (by linarith [hε.1])⟩

/-- The rotated copies of curve 0 are the curves of the sweep. -/
lemma rotations_eq (hnm : 0 < n * m) (i : Fin n) :
    rotations n (W.curve 0) i = W.curve ((i : ℕ) : ZMod n) := by
  have hn : (n:ℝ) ≠ 0 := by have := Nat.pos_of_mul_pos_right hnm; positivity
  have hm : (m:ℝ) ≠ 0 := by have := Nat.pos_of_mul_pos_left hnm; positivity
  have hrot : Complex.exp (2 * Real.pi * Complex.I * ((i : ℕ) : ℂ) / n) = e (n * m : ℕ) ((i : ℕ) * m) := by
    unfold e
    congr 1
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    push_cast
    field_simp
  have key : ∀ t, W.h ((i : ℕ) : ZMod n) (t + (i : ℕ) * m) = W.h 0 t := by
    intro t
    have := W.h_shift_nat 0 t i
    rwa [zero_add] at this
  unfold rotations curve star
  rw [hrot, ← range_comp]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t + (i : ℕ) * m, ?_⟩
    simp only [Function.comp, key, e_add]
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨t - (i : ℕ) * m, ?_⟩
    have := key (t - (i : ℕ) * m)
    rw [sub_add_cancel] at this
    simp only [Function.comp, this]
    have h2 := e_add (T := (n * m : ℕ)) (t - (i : ℕ) * m) ((i : ℕ) * m)
    rw [sub_add_cancel] at h2
    rw [h2]; ring

include W in
/-- **A sweep gives a simple symmetric Venn diagram.** -/
theorem diagram (hnm : 0 < n * m) :
    ∃ C₀ : Set ℂ, IsVennDiagram (rotations n C₀) ∧ IsSimple (rotations n C₀) := by
  have hn : 0 < n := Nat.pos_of_mul_pos_right hnm
  have : NeZero n := ⟨hn.ne'⟩
  have hT0 : (0:ℝ) < (n * m : ℕ) := by exact_mod_cast hnm
  have hr := W.rotations_eq hnm
  have hin : ∀ i, inside (W.curve i) = inn (n * m : ℕ) (W.h i) := fun i => inside_star hT0 (W.good i)
  have hout : ∀ i, outside (W.curve i) = out (n * m : ℕ) (W.h i) := fun i => outside_star hT0 (W.good i)
  have hinj : Function.Injective fun i : Fin n => ((i : ℕ) : ZMod n) := by
    intro i j h
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
    exact Fin.ext this
  refine ⟨W.curve 0, ⟨fun i => ?_, fun i j hij => ?_, fun S => ?_⟩, ⟨fun i j k hij hjk hik => ?_, fun i j hij z hz => ?_⟩⟩
  · rw [hr]; exact star_isSimpleClosedCurve hT0 (W.good _)
  · rw [hr, hr]; exact W.finite_inter hnm (hinj.ne hij)
  · have hsurj : ∀ x : ZMod n, ∃ i : Fin n, ((i : ℕ) : ZMod n) = x :=
      fun x => ⟨⟨x.val, x.val_lt⟩, by simp⟩
    convert W.isConnected_between hnm ((fun i : Fin n => ((i : ℕ) : ZMod n)) '' S) using 1
    ext z
    simp only [region, mem_ofPred_eq, hr, hin, hout]
    constructor
    · intro h x
      obtain ⟨i, rfl⟩ := hsurj x
      have := h i
      rwa [← hinj.mem_set_image (s := S)] at this
    · intro h i
      have := h ((i : ℕ) : ZMod n)
      rwa [hinj.mem_set_image (s := S) (a := i)] at this
  · rw [hr, hr, hr]
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨⟨t, rfl⟩, h2⟩, h3⟩
    have g1 := (mem_star hT0.ne' (W.good _) ((W.good _).pos t).le).1 h2
    have g2 := (mem_star hT0.ne' (W.good _) ((W.good _).pos t).le).1 h3
    exact W.not_three (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik) g1 (g1.symm.trans g2)
  · rw [hr, hr] at hz ⊢
    rw [hin, hin, hout, hout]
    exact W.crossing hnm (hinj.ne hij) hz

end Sweep
end SymmVenn
