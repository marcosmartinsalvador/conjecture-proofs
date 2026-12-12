import conjectures.queue_by_stack.Ent2

/-!
# Entropy toolkit, part 3: bounds by the number of values, and guessing by the mode

* `condEnt_le_avg_logb_nvals`: `H(W | Z) ≤ E_x log₂ (number of values of W on the Z-fibre)`.
* `condEnt_le_logb`, `ent_le_logb_card`: the uniform versions.
* `exists_mode_guess`: a function of `V` guesses `M` except on a set of measure
  `≤ ln 2 · H(M | V)`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2

noncomputable section

namespace Ent3

variable {m : ℕ}

/-- The number of values that `W` takes on the `Z`-fibre of `x`. -/
def nvals {α β : Type} [DecidableEq α] [DecidableEq β] (W : Pt m → α) (Z : Pt m → β)
    (x : Pt m) : ℕ :=
  ((univ.filter fun y => Z y = Z x).image W).card

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private theorem two_pow_pos' : (0 : ℝ) < 2 ^ m := by positivity

private theorem nvals_eq_of_eq (W : Pt m → α) (Z : Pt m → β) {x y : Pt m} (h : Z y = Z x) :
    nvals W Z y = nvals W Z x := by
  unfold nvals; rw [h]

/-- On a finite set, `∑_y 1 / |W-class of y| = |W(S)|`. -/
private theorem sum_inv_card_class (S : Finset (Pt m)) (W : Pt m → α) :
    ∑ y ∈ S, (1 : ℝ) / ((S.filter fun z => W z = W y).card : ℝ) = ((S.image W).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := S.image W)
    (fun y hy => mem_image_of_mem W hy)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hc : ∀ y ∈ S.filter (fun y => W y = w),
      (1 : ℝ) / ((S.filter fun z => W z = W y).card : ℝ) =
        1 / ((S.filter fun z => W z = w).card : ℝ) := by
    intro y hy; rw [(mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl hc, sum_const, nsmul_eq_mul]
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
  have hpos : 0 < (S.filter fun z => W z = W y).card := card_pos.2 ⟨y, mem_filter.2 ⟨hy, rfl⟩⟩
  have : ((S.filter fun z => W z = W y).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
  simp

private theorem fibreCard_pr_eq_class (W : Pt m → α) (Z : Pt m → β) {x y : Pt m}
    (h : Z y = Z x) :
    fibreCard (pr W Z) y =
      ((univ.filter fun z => Z z = Z x).filter fun z => W z = W y).card := by
  rw [fibreCard_pr, filter_filter]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, h]
  tauto

theorem one_le_nvals (W : Pt m → α) (Z : Pt m → β) (x : Pt m) : 1 ≤ nvals W Z x := by
  unfold nvals
  exact card_pos.2 ⟨W x, mem_image_of_mem W (by simp)⟩

/-- `∑_x n_Z(x) / (n_{WZ}(x) · nvals(x)) = 2^m`. -/
private theorem sum_ratio (W : Pt m → α) (Z : Pt m → β) :
    ∑ x, (fibreCard Z x : ℝ) / ((fibreCard (pr W Z) x : ℝ) * (nvals W Z x : ℝ)) = 2 ^ m := by
  rw [← sum_fibre_div Z]
  have hx : ∀ x, (∑ y ∈ univ.filter (fun y => Z y = Z x),
      (fibreCard Z y : ℝ) / ((fibreCard (pr W Z) y : ℝ) * (nvals W Z y : ℝ))) /
        (fibreCard Z x : ℝ) = 1 := by
    intro x
    have hc : ∀ y ∈ univ.filter (fun y => Z y = Z x),
        (fibreCard Z y : ℝ) / ((fibreCard (pr W Z) y : ℝ) * (nvals W Z y : ℝ)) =
          (fibreCard Z x : ℝ) / (nvals W Z x : ℝ) *
            (1 / (((univ.filter fun z => Z z = Z x).filter fun z => W z = W y).card : ℝ)) := by
      intro y hy
      have hy' : Z y = Z x := (mem_filter.1 hy).2
      rw [fibreCard_eq_of_eq Z hy', nvals_eq_of_eq W Z hy', fibreCard_pr_eq_class W Z hy']
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_inv_card_class]
    have h1 : (nvals W Z x : ℝ) ≠ 0 := by
      have := one_le_nvals W Z x; positivity
    have h2 : (fibreCard Z x : ℝ) ≠ 0 := by exact_mod_cast (fibreCard_pos Z x).ne'
    have h3 : (((univ.filter fun y => Z y = Z x).image W).card : ℝ) = nvals W Z x := rfl
    rw [h3]
    field_simp
  rw [Finset.sum_congr rfl fun x _ => hx x, sum_const, card_univ_Pt]
  simp

/-- Concavity of the logarithm on each fibre (Gibbs). -/
theorem condEnt_le_avg_logb_nvals (W : Pt m → α) (Z : Pt m → β) :
    condEnt W Z ≤ (∑ x, Real.logb 2 (nvals W Z x : ℝ)) / 2 ^ m := by
  rw [condEnt_eq_sum]
  refine div_le_div_of_nonneg_right ?_ two_pow_pos'.le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : ∀ x, Real.logb 2 ((fibreCard Z x : ℝ) / (fibreCard (pr W Z) x : ℝ)) ≤
      Real.logb 2 (nvals W Z x : ℝ) +
        ((fibreCard Z x : ℝ) / ((fibreCard (pr W Z) x : ℝ) * (nvals W Z x : ℝ)) - 1) /
          Real.log 2 := by
    intro x
    have h1 : (0 : ℝ) < nvals W Z x := by
      have := one_le_nvals W Z x; exact_mod_cast this
    have h2 : (0 : ℝ) < fibreCard Z x := by exact_mod_cast fibreCard_pos Z x
    have h3 : (0 : ℝ) < fibreCard (pr W Z) x := by exact_mod_cast fibreCard_pos (pr W Z) x
    set t := (fibreCard Z x : ℝ) / ((fibreCard (pr W Z) x : ℝ) * (nvals W Z x : ℝ)) with ht
    have htpos : 0 < t := by positivity
    have he : (fibreCard Z x : ℝ) / (fibreCard (pr W Z) x : ℝ) = (nvals W Z x : ℝ) * t := by
      rw [ht]; field_simp
    rw [he, Real.logb_mul h1.ne' htpos.ne']
    gcongr
    unfold Real.logb
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos htpos) hl2.le
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, sum_ratio, sum_const,
    card_univ_Pt]
  simp

theorem condEnt_le_logb (W : Pt m → α) (Z : Pt m → β) (N : ℕ) (h : ∀ x, nvals W Z x ≤ N) :
    condEnt W Z ≤ Real.logb 2 (N : ℝ) := by
  refine (condEnt_le_avg_logb_nvals W Z).trans ?_
  rw [div_le_iff₀ two_pow_pos']
  have hpt : ∀ x, Real.logb 2 (nvals W Z x : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    intro x
    have h1 : (0 : ℝ) < nvals W Z x := by
      have := one_le_nvals W Z x; exact_mod_cast this
    exact Real.logb_le_logb_of_le (by norm_num) h1 (by exact_mod_cast h x)
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [sum_const, card_univ_Pt]
  simp [mul_comm]

private theorem ent_const : ent (fun _ : Pt m => ()) = 0 := by
  unfold ent
  have : ∀ x : Pt m, (fibreCard (fun _ : Pt m => ()) x : ℝ) = 2 ^ m := by
    intro x
    unfold fibreCard
    rw [filter_true_of_mem (fun _ _ => rfl), card_univ_Pt]; simp
  simp [this]

theorem ent_le_logb_card (W : Pt m → α) : ent W ≤ Real.logb 2 ((univ.image W).card : ℝ) := by
  have he : ent W = condEnt W (fun _ : Pt m => ()) := by
    unfold condEnt
    rw [ent_const, sub_zero]
    exact ent_congr _ _ fun x y => by simp [pr]
  rw [he]
  refine condEnt_le_logb W _ _ fun x => ?_
  unfold nvals
  simp

/-- A labelling with values in `Fin K` has conditional entropy at most `log₂ K`. -/
theorem condEnt_fin_le {K : ℕ} (W : Pt m → Fin K) (Z : Pt m → β) :
    condEnt W Z ≤ Real.logb 2 (K : ℝ) := by
  refine condEnt_le_logb W Z K fun x => ?_
  unfold nvals
  calc _ ≤ (univ : Finset (Fin K)).card := card_le_univ _
    _ = K := by simp

/-- A point of the fibre `{V = b}` whose `M`-value is most frequent there. -/
private def modePt (M : Pt m → α) (V : Pt m → β) (b : β) : Pt m :=
  if h : (univ.filter fun y => V y = b).Nonempty then
    Classical.choose (exists_max_image (univ.filter fun y => V y = b)
      (fun y => (univ.filter fun z => M z = M y ∧ V z = b).card) h)
  else 0

private theorem modePt_spec (M : Pt m → α) (V : Pt m → β) (x : Pt m) :
    ∀ y, V y = V x →
      (univ.filter fun z => M z = M y ∧ V z = V x).card ≤
        (univ.filter fun z => M z = M (modePt M V (V x)) ∧ V z = V x).card := by
  have h : (univ.filter fun y => V y = V x).Nonempty := ⟨x, by simp⟩
  unfold modePt
  simp only [h, ↓reduceDIte]
  obtain ⟨_, h2⟩ := Classical.choose_spec (exists_max_image _
    (fun y => (univ.filter fun z => M z = M y ∧ V z = V x).card) h)
  exact fun y hy => h2 y (by simp [hy])

/-- Guessing `M` by its mode on each fibre of `V` errs on a set of measure at most
`ln 2 · H(M | V)`. -/
theorem exists_mode_guess (M : Pt m → α) (V : Pt m → β) :
    ∃ g : Pt m → α, (∀ x y, V x = V y → g x = g y) ∧
      ((univ.filter fun x => M x ≠ g x).card : ℝ) / 2 ^ m ≤ Real.log 2 * condEnt M V := by
  refine ⟨fun x => M (modePt M V (V x)), fun x y h => by simp only [h], ?_⟩
  set g : Pt m → α := fun x => M (modePt M V (V x)) with hg
  have hpt : ∀ x, (∑ y ∈ univ.filter (fun y => V y = V x),
      (if M y ≠ g y then (1 : ℝ) else 0)) / (fibreCard V x : ℝ) ≤
        Real.log ((fibreCard V x : ℝ) / (fibreCard (pr M V) x : ℝ)) := by
    intro x
    have hn : (0 : ℝ) < fibreCard V x := by exact_mod_cast fibreCard_pos V x
    have hsum : ∑ y ∈ univ.filter (fun y => V y = V x), (if M y ≠ g y then (1 : ℝ) else 0) =
        (fibreCard V x : ℝ) - ((univ.filter fun z => M z = g x ∧ V z = V x).card : ℝ) := by
      have e : ∀ y ∈ univ.filter (fun y => V y = V x),
          (if M y ≠ g y then (1 : ℝ) else 0) = 1 - (if M y = g x then 1 else 0) := by
        intro y hy
        have : g y = g x := by simp only [hg, (mem_filter.1 hy).2]
        rw [this]
        split_ifs <;> simp_all
      rw [sum_congr rfl e, sum_sub_distrib, sum_boole, filter_filter, sum_const, nsmul_eq_mul,
        mul_one]
      have hf : (univ.filter fun y => V y = V x ∧ M y = g x) =
          univ.filter fun z => M z = g x ∧ V z = V x := by
        ext z; simp [and_comm]
      rw [hf]; rfl
    rw [hsum]
    set a : ℝ := ((univ.filter fun z => M z = g x ∧ V z = V x).card : ℝ) with ha
    have hb : (fibreCard (pr M V) x : ℝ) ≤ a := by
      rw [ha, fibreCard_pr]
      exact_mod_cast modePt_spec M V x x rfl
    have hb0 : (0 : ℝ) < fibreCard (pr M V) x := by exact_mod_cast fibreCard_pos (pr M V) x
    have ha0 : 0 < a := lt_of_lt_of_le hb0 hb
    have h1 : ((fibreCard V x : ℝ) - a) / (fibreCard V x : ℝ) ≤
        Real.log ((fibreCard V x : ℝ) / a) := by
      have hl := Real.log_le_sub_one_of_pos (div_pos ha0 hn)
      have hi : Real.log ((fibreCard V x : ℝ) / a) = - Real.log (a / (fibreCard V x : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hi]
      have : ((fibreCard V x : ℝ) - a) / (fibreCard V x : ℝ) = 1 - a / (fibreCard V x : ℝ) := by
        field_simp
      rw [this]
      linarith
    refine h1.trans (Real.log_le_log (div_pos hn ha0) ?_)
    exact div_le_div_of_nonneg_left hn.le hb0 hb
  have hcard : ((univ.filter fun x => M x ≠ g x).card : ℝ) =
      ∑ x, (if M x ≠ g x then (1 : ℝ) else 0) := by
    rw [sum_boole]
  rw [hcard, ← sum_fibre_div V, condEnt_eq_sum, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ two_pow_pos'.le
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => (hpt x).trans (le_of_eq ?_)
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold Real.logb
  field_simp

end Ent3

end

end QueueByStack.Analysis
