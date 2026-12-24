import conjectures.meir_moser_squares.Assign
import conjectures.meir_moser_squares.Bins

/-!
The assignment lemma for one stage, with the groups of labels hidden: the labels of the bins from `q` to `q' - 1` are
shared among rows `x`, each of which wants `m x` labels, uniformly from the bins `u x` to `v x - 1`.
-/

namespace MeirMoser

open Finset

/-- The group of a label: its bin, and which 512 labels of the bin. The last group takes what is left over. -/
noncomputable def gr (n : ℕ) : ℕ × ℕ :=
  (bin (1 / (n : ℝ)), min ((n - L (bin (1 / (n : ℝ)))) / 512) ((L (bin (1 / (n : ℝ)) + 1) - L (bin (1 / (n : ℝ)))) / 512 - 1))

/-- Groups of 512 to 1023 labels inside each bin. -/
theorem groups {q q' : ℕ} (hq : 2 ^ 15 ≤ q) : (∀ n ∈ Ico (L q) (L q'), q ≤ (gr n).1 ∧ (gr n).1 < q' ∧ L (gr n).1 ≤ n ∧ n < L ((gr n).1 + 1)) ∧
    ∀ n ∈ Ico (L q) (L q'), 512 ≤ #{m ∈ Ico (L q) (L q') | gr m = gr n} ∧ #{m ∈ Ico (L q) (L q') | gr m = gr n} ≤ 2 ^ 10 := by
  have hbin : ∀ n ∈ Ico (L q) (L q'), q ≤ (gr n).1 ∧ (gr n).1 < q' ∧ L (gr n).1 ≤ n ∧ n < L ((gr n).1 + 1) := fun n hn => by
    rw [mem_Ico] at hn
    have hn1 : 1 ≤ n := (L_pos (by omega)).trans hn.1
    have hq' : q < q' := by by_contra h; exact absurd (hn.1.trans_lt hn.2) (not_lt.2 (L_mono (not_lt.1 h)))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp : (0 : ℝ) < 1 / n := by positivity
    have hq0 : 1 ≤ q := by omega
    have h1 := (le_bin hp hq0).2 ((L_le hq0 hn1).1 hn.1)
    exact ⟨h1, (bin_lt hp (by omega)).2 ((lt_L (by omega) hn1).1 hn.2), (L_le (hq0.trans h1) hn1).2 (le_b_bin hp (hq0.trans h1)),
      (lt_L (Nat.le_add_left 1 _) hn1).2 (b_bin_lt hp)⟩
  refine ⟨hbin, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hbin n hn
  obtain ⟨k, hk⟩ : ∃ k, k = (gr n).1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (gr n).2 := ⟨_, rfl⟩
  have hgn : gr n = (k, a) := by rw [hk, ha]
  rw [hgn] at h1 h2 h3 h4 ⊢
  simp only at h1 h2 h3 h4
  have hN : L k + 512 ≤ L (k + 1) := by
    have : k ^ 3 + 4096 * 1000 ≤ (k + 1) ^ 3 := by nlinarith
    unfold L; omega
  have hkq : L (k + 1) ≤ L q' := L_mono (by omega)
  have hqk : L q ≤ L k := L_mono h1
  have hbk : ∀ m, L k ≤ m → m < L (k + 1) → bin (1 / (m : ℝ)) = k := fun m => bin_label (by omega)
  have ha' : a = min ((n - L k) / 512) ((L (k + 1) - L k) / 512 - 1) := by
    rw [ha, gr, hbk n h3 h4]
  constructor
  · have hs : Ico (L k + 512 * a) (L k + 512 * a + 512) ⊆ {m ∈ Ico (L q) (L q') | gr m = (k, a)} := by
      intro m hm
      rw [mem_Ico] at hm
      have c := hbk m (by omega) (by omega)
      rw [mem_filter, mem_Ico, gr, c]
      refine ⟨by omega, Prod.ext rfl ?_⟩
      simp only; omega
    have := card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  · have hs : {m ∈ Ico (L q) (L q') | gr m = (k, a)} ⊆ Ico (L k + 512 * a) (L k + 512 * a + 1024) := by
      intro m hm
      obtain ⟨m1, m2⟩ := mem_filter.1 hm
      obtain ⟨-, -, c3, c4⟩ := hbin m m1
      rw [m2] at c3 c4
      simp only at c3 c4
      have e2 := congrArg Prod.snd m2
      rw [gr, hbk m c3 c4] at e2
      simp only at e2
      rw [mem_Ico]; omega
    have := card_le_card hs
    rw [Nat.card_Ico] at this
    omega

theorem sum_groups {Λ Γ : Type*} [Fintype Λ] [Fintype Γ] [DecidableEq Γ] (γ : Λ → Γ) (g : Γ → ℝ) (f : Λ → ℝ) :
    ∑ c, g c * (#{n | γ n = c} : ℝ) * avg {n | γ n = c} f = ∑ n, g (γ n) * f n := by
  rw [← sum_fiberwise univ γ fun n => g (γ n) * f n]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_assoc, card_mul_avg, mul_sum]
  exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]

theorem elim_sum {J Λ : Type*} [Fintype J] (τ : J → Option Λ) (hinj : ∀ i j n, τ i = some n → τ j = some n → i = j)
    (F : Finset Λ) (hF : ∀ n, n ∈ F ↔ ∃ i, τ i = some n) :
    #F ≤ Fintype.card J ∧ ((∀ i, τ i ≠ none) → #F = Fintype.card J) ∧
      ∀ (A : ℝ) (B : Λ → ℝ), ∑ i, (τ i).elim A B = ((Fintype.card J : ℝ) - #F) * A + ∑ n ∈ F, B n := by
  classical
  have h1 : ∀ B : Λ → ℝ, ∑ i, (τ i).elim 0 B = ∑ n ∈ F, B n := fun B => by
    have e : ∀ i, (τ i).elim 0 B = ∑ n ∈ F, if τ i = some n then B n else 0 := fun i => by
      rcases h : τ i with _ | n
      · simp
      · rw [sum_eq_single n]
        · simp
        · intro m _ hm; exact ite_eq_right (fun h => hm (Option.some.inj h).symm)
        · intro hn; exact absurd ((hF n).2 ⟨i, h⟩) hn
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨i, hi⟩ := (hF n).1 hn
    rw [sum_eq_single i]
    · rw [ite_eq_left hi]
    · intro j _ hj; exact ite_eq_right (fun h => hj (hinj j i n h hi))
    · intro h; exact absurd (mem_univ i) h
  have h2 : #F = #{i | τ i ≠ none} := by
    have := h1 fun _ => 1
    have e : ∀ i, (τ i).elim (0 : ℝ) (fun _ => 1) = if τ i ≠ none then 1 else 0 := fun i => by
      rcases h : τ i with _ | n <;> simp
    simp only [e, sum_boole, sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  have h3 : #{i | τ i ≠ none} + #{i | ¬ τ i ≠ none} = Fintype.card J := by
    rw [card_filter_add_card_filter_not, card_univ]
  refine ⟨by omega, fun h => ?_, fun A B => ?_⟩
  · rw [h2, filter_true_of_mem fun i _ => h i, card_univ]
  · have e : ∀ i, (τ i).elim A B = (if ¬ τ i ≠ none then 1 else 0) * A + (τ i).elim 0 B := fun i => by
      rcases h : τ i with _ | n <;> simp
    simp only [e, sum_add_distrib, h1, ← sum_mul, sum_boole]
    rw [← h3, h2]; push_cast; ring

/-- **Sharing out the labels of one stage.** -/
theorem share {q q' : ℕ} (hq : 2 ^ 15 ≤ q) {I ι : Type*} [Fintype I] (m u v : I → ℕ)
    (hu : ∀ x, q ≤ u x) (hu' : ∀ x, u x ≤ q') (huv : ∀ x, L (u x) < L (v x))
    (cap : ∀ n ∈ Ico (L q) (L q'), ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then (m x : ℝ) / ((L (v x) - L (u x) : ℕ) : ℝ) else 0) ≤ 0.992)
    {t : ℝ} (ht : 0 < t) (V : I → ℕ → ι → ℝ) (Vd : I → ι → ℝ) (U : ℕ → ℕ → ι → ℝ)
    (hV : ∀ x, ∀ n ∈ Ico (L q) (L q'), ∀ s : Finset ι, ∑ i ∈ s, |V x n i| ≤ t) (hVd : ∀ x, ∀ s : Finset ι, ∑ i ∈ s, |Vd x i| ≤ t)
    (hU : ∀ n ∈ Ico (L q) (L q'), ∀ d < 16, ∀ s : Finset ι, ∑ i ∈ s, |U n d i| ≤ t) :
    ∃ (F : I → Finset ℕ) (h : ℕ → ℕ), (∀ x, F x ⊆ Ico (L (u x)) (min (L (v x)) (L q'))) ∧ (Pairwise fun x y => Disjoint (F x) (F y)) ∧
      (∀ x, #(F x) ≤ m x) ∧ (∀ x, L (v x) ≤ L q' → #(F x) = m x) ∧ (∀ n, h n < 16) ∧
      ∀ i, |(∑ x, (((m x : ℝ) - #(F x)) * Vd x i + ∑ n ∈ F x, V x n i) +
            ∑ n ∈ Ico (L q) (L q') with ∀ x, n ∉ F x, U n (h n) i) -
          (∑ x, (m x : ℝ) / ((L (v x) - L (u x) : ℕ) : ℝ) *
              (((L (v x) - L q' : ℕ) : ℝ) * Vd x i + ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), V x n i) +
            ∑ n ∈ Ico (L q) (L q'), (1 - ∑ x, (if L (u x) ≤ n ∧ n < L (v x) then (m x : ℝ) / ((L (v x) - L (u x) : ℕ) : ℝ) else 0)) *
              ((∑ d ∈ range 16, U n d i) / 16))| ≤ 50 * t := by
  classical
  obtain ⟨hγ, hcard⟩ := groups (q := q) (q' := q') hq
  set Λ0 := Ico (L q) (L q') with hΛ0
  let Γ := {c // c ∈ Λ0.image gr}
  let Λ := {n // n ∈ Λ0}
  let γ : Λ → Γ := fun n => ⟨gr n, mem_image_of_mem _ n.2⟩
  let P := Σ x : I, Fin (m x)
  let D : I → ℝ := fun x => ((L (v x) - L (u x) : ℕ) : ℝ)
  have hD : ∀ x, 0 < D x := fun x => by simp only [D]; exact_mod_cast Nat.sub_pos_of_lt (huv x)
  -- a whole bin is inside or outside the window of a row
  let In : I → ℕ → Prop := fun x n => L (u x) ≤ n ∧ n < L (v x)
  have hIn : ∀ x, ∀ n ∈ Λ0, In x n ↔ (L (u x) ≤ L (gr n).1 ∧ L ((gr n).1 + 1) ≤ L (v x)) := fun x n hn => by
    obtain ⟨h1, h2, h3, h4⟩ := hγ n hn
    constructor
    · rintro ⟨a1, a2⟩
      constructor
      · refine L_mono ?_
        by_contra hc; exact absurd (a1.trans_lt (h4.trans_le (L_mono (by omega)))) (lt_irrefl _)
      · refine L_mono ?_
        by_contra hc; exact absurd (a2.trans_le ((L_mono (by omega : v x ≤ (gr n).1)).trans h3)) (lt_irrefl _)
    · rintro ⟨a1, a2⟩; exact ⟨by omega, by omega⟩
  let InG : I → Γ → Prop := fun x c => L (u x) ≤ L c.1.1 ∧ L (c.1.1 + 1) ≤ L (v x)
  have hcardΓ : ∀ c : Γ, 512 ≤ #{n : Λ | γ n = c} ∧ #{n : Λ | γ n = c} ≤ 2 ^ 10 := fun c => by
    obtain ⟨c, hc⟩ := c
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hc
    have : #{a : Λ | γ a = ⟨gr n, hc⟩} = #{a ∈ Λ0 | gr a = gr n} := by
      refine card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ b _ h => Subtype.ext h) (fun a ha => ?_)
      · have := (mem_filter.1 ha).2
        exact mem_filter.2 ⟨a.2, congrArg Subtype.val this⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 ha
        exact ⟨⟨a, h1⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext h2⟩, rfl⟩
    rw [this]; exact hcard n hn
  have hInG : ∀ x (n : Λ), InG x (γ n) ↔ In x n.1 := fun x n => (hIn x n.1 n.2).symm
  have hIco : ∀ x, {n ∈ Λ0 | In x n} = Ico (L (u x)) (min (L (v x)) (L q')) := fun x => by
    ext n
    have := L_mono (hu x)
    simp only [hΛ0, mem_filter, mem_Ico, In, lt_min_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2.1, h2.2, h1.2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h3⟩, h1, h2⟩
  have key : ∀ x (f : ℕ → ℝ), ∑ c, (if InG x c then (#{n : Λ | γ n = c} : ℝ) / D x else 0) * avg {n : Λ | γ n = c} (fun n => f n.1) =
      1 / D x * ∑ n ∈ Ico (L (u x)) (min (L (v x)) (L q')), f n := fun x f => by
    have e : ∀ c, (if InG x c then (#{n : Λ | γ n = c} : ℝ) / D x else 0) = (if InG x c then 1 / D x else 0) * (#{n : Λ | γ n = c} : ℝ) :=
      fun c => by split_ifs <;> ring
    simp only [e]
    rw [sum_groups γ (fun c => if InG x c then 1 / D x else 0) (fun n : Λ => f n.1), ← hIco, sum_filter, mul_sum]
    rw [← sum_coe_sort Λ0]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : In x n.1
    · rw [ite_eq_left h, ite_eq_left ((hInG x n).2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h2 => h ((hInG x n).1 h2))]; ring
  have havg1 : ∀ c, avg {n : Λ | γ n = c} (fun _ => (1 : ℝ)) = 1 := fun c => by
    have : (0 : ℝ) < (#{n : Λ | γ n = c} : ℝ) := by exact_mod_cast (by omega : 0 < 512).trans_le (hcardΓ c).1
    rw [avg, sum_const, nsmul_eq_mul, mul_one, div_self this.ne']
  let p : P → Option Γ → ℝ := fun a o => o.elim (((L (v a.1) - L q' : ℕ) : ℝ) / D a.1)
    fun c => if InG a.1 c then (#{n : Λ | γ n = c} : ℝ) / D a.1 else 0
  obtain ⟨σ, h, hinj, hpos, hmain⟩ := assignment (P := P) (Λ := Λ) (ι := ι) (Γ := Γ) γ t ht (fun a n i => V a.1 n.1 i) (fun a i => Vd a.1 i)
    (fun n d i => U n.1 d.1 i) (fun a n s => hV a.1 n.1 n.2 s) (fun a s => hVd a.1 s) (fun n d s => hU n.1 n.2 d.1 d.2 s) p
    (fun a o => by
      have := hD a.1
      rcases o with _ | c
      · simp only [p, Option.elim]; positivity
      · simp only [p, Option.elim]; split_ifs <;> positivity)
    (fun a => by
      have h1 := key a.1 fun _ => 1
      simp only [havg1, mul_one, sum_const, nsmul_eq_mul, Nat.card_Ico] at h1
      rw [Fintype.sum_option]
      simp only [p, Option.elim]
      rw [h1]
      have h2 := hD a.1
      have h3 : D a.1 = ((L (v a.1) - L q' : ℕ) : ℝ) + ((min (L (v a.1)) (L q') - L (u a.1) : ℕ) : ℝ) := by
        have := L_mono (hu' a.1); have := huv a.1
        simp only [D]; norm_cast; omega
      rw [one_div_mul_eq_div, ← add_div, ← h3, div_self h2.ne'])
    10 (fun c => by
      obtain ⟨h1, -⟩ := hcardΓ c
      have h1' : (512 : ℝ) ≤ #{n : Λ | γ n = c} := by exact_mod_cast h1
      obtain ⟨n, hn⟩ := card_pos.1 (show 0 < #{n : Λ | γ n = c} by omega)
      have hn := (mem_filter.1 hn).2
      have h2 := cap n.1 n.2
      have h3 : ∑ a : P, p a (some c) = #{n : Λ | γ n = c} * ∑ x, (if L (u x) ≤ n.1 ∧ n.1 < L (v x) then (m x : ℝ) / D x else 0) := by
        rw [Fintype.sum_sigma, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [p, Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have := hInG x n
        rw [hn] at this
        by_cases h : In x n.1
        · rw [ite_eq_left (this.2 h), ite_eq_left h]; ring
        · rw [ite_eq_right (fun h2 => h (this.1 h2)), ite_eq_right h]; ring
      rw [h3]
      nlinarith) (fun c => (hcardΓ c).2)
  let F' : I → Finset Λ := fun x => {n | ∃ i, σ ⟨x, i⟩ = some n}
  have hE := fun x => elim_sum (fun i : Fin (m x) => σ ⟨x, i⟩) (fun i j n h1 h2 => by
    have h3 : (⟨x, i⟩ : P) = ⟨x, j⟩ := hinj _ _ _ h1 h2
    exact eq_of_heq (Sigma.mk.inj_iff.1 h3).2) (F' x) (fun n => by simp [F'])
  simp only [Fintype.card_fin] at hE
  let F : I → Finset ℕ := fun x => (F' x).map ⟨Subtype.val, Subtype.val_injective⟩
  have hFc : ∀ x, #(F x) = #(F' x) := fun x => card_map _
  have hmem : ∀ x n, n ∈ F x ↔ ∃ (hn : n ∈ Λ0) (i : Fin (m x)), σ ⟨x, i⟩ = some ⟨n, hn⟩ := fun x n => by
    simp only [F, F', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ⟨i, hi⟩, rfl⟩; exact ⟨a.2, i, hi⟩
    · rintro ⟨hn, i, hi⟩; exact ⟨⟨n, hn⟩, ⟨i, hi⟩, rfl⟩
  refine ⟨F, fun n => if hn : n ∈ Λ0 then (h ⟨n, hn⟩).1 else 0, fun x n hn => ?_, fun x y hxy => ?_, fun x => ?_, fun x hx => ?_,
    fun n => ?_, fun i => ?_⟩
  · obtain ⟨hn0, i, hi⟩ := (hmem x n).1 hn
    have h1 := hpos ⟨x, i⟩
    rw [hi] at h1
    simp only [p, Option.map, Option.elim] at h1
    rw [← hIco, mem_filter]
    refine ⟨hn0, ?_⟩
    by_contra hc
    rw [ite_eq_right (fun h2 => hc ((hInG x ⟨n, hn0⟩).1 h2))] at h1
    exact lt_irrefl _ h1
  · show Disjoint (F x) (F y)
    rw [disjoint_left]
    intro n h1 h2
    obtain ⟨hn, i, hi⟩ := (hmem x n).1 h1
    obtain ⟨hn', j, hj⟩ := (hmem y n).1 h2
    exact hxy (congrArg Sigma.fst (hinj _ _ _ hi hj))
  · rw [hFc]; exact (hE x).1
  · rw [hFc]
    refine (hE x).2.1 fun i hi => ?_
    have h1 := hpos ⟨x, i⟩
    rw [hi] at h1
    simp only [p, Option.map, Option.elim] at h1
    rw [Nat.sub_eq_zero_of_le hx] at h1
    simp at h1
  · dsimp only
    split_ifs
    · exact (h _).2
    · norm_num
  · refine le_of_eq_of_le (congrArg abs ?_) ((hmain i).trans_eq (by norm_num))
    congr 1
    · congr 1
      · rw [Fintype.sum_sigma]
        refine sum_congr rfl fun x _ => ?_
        show _ = ∑ y : Fin (m x), (σ ⟨x, y⟩).elim (Vd x i) fun n => V x n.1 i
        rw [(hE x).2.2, hFc]
        congr 1
        simp only [F, sum_map, Function.Embedding.coeFn_mk]
        rfl
      · rw [sum_filter, sum_filter, ← sum_coe_sort Λ0]
        refine sum_congr rfl fun n _ => ?_
        have h1 : (∀ x, n.1 ∉ F x) ↔ ∀ a : P, σ a ≠ some n := by
          constructor
          · intro h1 a ha; exact h1 a.1 ((hmem _ _).2 ⟨n.2, a.2, ha⟩)
          · intro h1 x hx
            obtain ⟨_, i, hi⟩ := (hmem _ _).1 hx
            exact h1 _ hi
        by_cases hc : ∀ x, n.1 ∉ F x
        · rw [ite_eq_left hc, ite_eq_left (h1.1 hc)]; dsimp only; rw [dite_eq_left n.2]
        · rw [ite_eq_right hc, ite_eq_right (fun h2 => hc (h1.2 h2))]
    · congr 1
      · rw [Fintype.sum_sigma]
        refine sum_congr rfl fun x _ => ?_
        simp only [p, Option.elim]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, key x fun n => V x n i]
        simp only [D]; ring
      · have e1 : ∀ c, (∑ a : P, p a (some c)) = (∑ x, if InG x c then (m x : ℝ) / D x else 0) * #{n : Λ | γ n = c} := fun c => by
          rw [Fintype.sum_sigma, sum_mul]
          refine sum_congr rfl fun x _ => ?_
          simp only [p, Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          split_ifs <;> ring
        have e2 : ∀ c, ((#{n : Λ | γ n = c} : ℝ) - ∑ a : P, p a (some c)) * avg {n : Λ | γ n = c} (fun n => avg univ fun d : Fin 16 => U n.1 d.1 i) =
            (1 - ∑ x, if InG x c then (m x : ℝ) / D x else 0) * (#{n : Λ | γ n = c} : ℝ) *
              avg {n : Λ | γ n = c} (fun n => avg univ fun d : Fin 16 => U n.1 d.1 i) := fun c => by rw [e1]; ring
        simp only [e2]
        rw [sum_groups γ (fun c => 1 - ∑ x, if InG x c then (m x : ℝ) / D x else 0) (fun n : Λ => avg univ fun d : Fin 16 => U n.1 d.1 i),
          ← sum_coe_sort Λ0]
        refine sum_congr rfl fun n _ => ?_
        congr 1
        · congr 1
          refine sum_congr rfl fun x _ => ?_
          by_cases h : In x n.1
          · rw [ite_eq_left h, ite_eq_left ((hInG x n).2 h)]
          · rw [ite_eq_right h, ite_eq_right (fun h2 => h ((hInG x n).1 h2))]

end MeirMoser
