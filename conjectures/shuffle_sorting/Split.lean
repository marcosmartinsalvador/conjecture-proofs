import conjectures.shuffle_sorting.Polar
import conjectures.shuffle_sorting.Count
import conjectures.shuffle_sorting.Net

/-! Gadget B: two rounds split a bag in equal parts, nearly right for every input. -/

namespace ShuffleSort

open Finset

/-- Sort a finite type by a function, large values first. -/
lemma exists_rank {A : Type*} [Fintype A] {m : ℕ} (hm : Fintype.card A = m) (f : A → ℕ) :
    ∃ r : A ≃ Fin m, ∀ a b, r a ≤ r b → f b ≤ f a := by
  let e0 : A ≃ Fin m := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕᵒᵈ := fun i => OrderDual.toDual (f (e0.symm i))
  refine ⟨e0.trans (Tuple.sort g).symm, fun a b h => ?_⟩
  have := Tuple.monotone_sort g h
  simpa [g] using this

/-- The places of a butterfly, in an order that is right for all the densities `c / B` at the same time. -/
lemma exists_places (h B L : ℕ) (hB : 0 < B) (hBL : B * L = 2 ^ h) :
    ∃ r : V h ≃ Fin (2 ^ h), ∀ c ≤ B, ∑ v ∈ ({v | c * L ≤ (r v : ℕ)} : Finset (V h)), Q h (c / B : ℝ) v ≤ √3 ^ h := by
  classical
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨r, hr⟩ := exists_rank (A := V h) (m := 2 ^ h) (by simp) (fun v => #{c ∈ range (B + 1) | 1 / 2 ≤ Q h ((c : ℕ) / B : ℝ) v})
  refine ⟨r, fun c hc => ?_⟩
  set p : ℝ := c / B with hp
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [hp, div_le_one hBR]; exact_mod_cast hc⟩
  set A : Finset (V h) := {v | 1 / 2 ≤ Q h p v} with hA
  set U : Finset (V h) := {v | c * L ≤ (r v : ℕ)} with hU
  -- `A` is an initial segment
  have hinit : ∀ a b, r a ≤ r b → b ∈ A → a ∈ A := by
    intro a b hab hb
    simp only [hA, mem_filter, mem_univ, true_and] at hb ⊢
    by_contra hcon
    have h1 := hr a b hab
    have mono : ∀ (v : V h) (c1 c2 : ℕ), c1 ≤ c2 → c2 ≤ B → Q h ((c1 : ℕ) / B : ℝ) v ≤ Q h ((c2 : ℕ) / B : ℝ) v := by
      intro v c1 c2 h12 h2
      refine Q_mono h (by positivity) ?_ ?_ v
      · rw [div_le_one hBR]; exact_mod_cast h2
      · exact div_le_div_of_nonneg_right (by exact_mod_cast h12) hBR.le
    have h2 : #{c ∈ range (B + 1) | 1 / 2 ≤ Q h ((c : ℕ) / B : ℝ) a} ≤ #(Ioc c B) := by
      refine card_le_card fun x hx => ?_
      simp only [mem_filter, mem_range, mem_Ioc] at hx ⊢
      refine ⟨?_, by omega⟩
      by_contra hle
      exact hcon (hx.2.trans (mono a x c (by omega) hc))
    have h3 : #(Icc c B) ≤ #{c ∈ range (B + 1) | 1 / 2 ≤ Q h ((c : ℕ) / B : ℝ) b} := by
      refine card_le_card fun x hx => ?_
      simp only [mem_filter, mem_range, mem_Icc] at hx ⊢
      exact ⟨by omega, hb.trans (mono b c x hx.1 hx.2)⟩
    simp only [Nat.card_Ioc, Nat.card_Icc] at h2 h3
    omega
  have hUc : #Uᶜ = c * L := by
    have h1 : c * L ≤ 2 ^ h := by rw [← hBL]; exact Nat.mul_le_mul_right _ hc
    have h2 : #Uᶜ = #({i : Fin (2 ^ h) | (i : ℕ) < c * L} : Finset _) := by
      refine card_equiv r fun v => ?_
      simp [hU]
    rw [h2, Fin.card_filter_val_lt]
    exact min_eq_right h1
  have hpow : (c : ℝ) * L = 2 ^ h * p := by
    have : (B : ℝ) * L = 2 ^ h := by exact_mod_cast hBL
    rw [hp, ← this]; field_simp
  set H := ∑ v, hh (Q h p v) with hH
  have hHle : H ≤ √3 ^ h / 2 := by
    refine (sum_hh h hp1).trans ?_
    have := mul_le_mul_of_nonneg_left (hh_le_half (q := p)) (show 0 ≤ √3 ^ h by positivity)
    linarith
  have hpos : ∀ q, 0 ≤ hh q := fun q => Real.sqrt_nonneg _
  have hQ := fun v => Q_mem h hp1 v
  have hsum := sum_Q h p
  rw [← sum_add_sum_compl A] at hsum
  have hH2 := sum_add_sum_compl A (fun v => hh (Q h p v))
  rw [← hH] at hH2
  have a1 : ∑ v ∈ A, (1 - Q h p v) ≤ ∑ v ∈ A, hh (Q h p v) := by
    refine sum_le_sum fun v hv => ?_
    simp only [hA, mem_filter, mem_univ, true_and] at hv
    rw [← hh_symm]
    exact le_hh (by linarith [(hQ v).2]) (by linarith)
  have a2 : ∑ v ∈ Aᶜ, Q h p v ≤ ∑ v ∈ Aᶜ, hh (Q h p v) := by
    refine sum_le_sum fun v hv => ?_
    simp only [hA, compl_filter, mem_filter, mem_univ, true_and, not_le] at hv
    exact le_hh (hQ v).1 hv.le
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at a1
  have a3 : 0 ≤ ∑ v ∈ Aᶜ, Q h p v := sum_nonneg fun v _ => (hQ v).1
  have a4 : (#A : ℝ) - 2 ^ h * p ≤ ∑ v ∈ A, hh (Q h p v) := by linarith
  have a5 : (#(U ∩ A) : ℝ) ≤ ∑ v ∈ A, hh (Q h p v) := by
    rcases (U ∩ A).eq_empty_or_nonempty with he | ⟨b, hb⟩
    · rw [he]; simpa using sum_nonneg fun v _ => hpos _
    · rw [mem_inter] at hb
      have h1 : Uᶜ ⊆ A := by
        intro a ha
        refine hinit a b ?_ hb.2
        have h2 := hb.1
        simp only [hU, compl_filter, mem_filter, mem_univ, true_and, not_le] at ha h2
        exact Fin.le_def.2 (by omega)
      have h2 : #(U ∩ A) + #Uᶜ = #A := by
        rw [← card_inter_add_card_sdiff A U, inter_comm A U]
        congr 2
        ext v
        simp only [mem_compl, mem_sdiff]
        exact ⟨fun h => ⟨h1 (mem_compl.2 h), h⟩, fun h => h.2⟩
      have h3 : (#(U ∩ A) : ℝ) + #Uᶜ = #A := by exact_mod_cast h2
      rw [hUc] at h3
      push_cast at h3
      linarith
  calc ∑ v ∈ U, Q h p v = ∑ v ∈ U ∩ A, Q h p v + ∑ v ∈ U \ A, Q h p v := (sum_inter_add_sum_sdiff U A _).symm
    _ ≤ #(U ∩ A) + ∑ v ∈ Aᶜ, Q h p v := by
        refine add_le_add ?_ ?_
        · refine (sum_le_card_nsmul _ _ 1 fun v _ => (hQ v).2).trans (by simp)
        · refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => (hQ v).1
          rw [mem_sdiff] at hv; exact mem_compl.2 hv.2
    _ ≤ √3 ^ h := by
        have h5 : 0 ≤ ∑ v ∈ Aᶜ, hh (Q h p v) := sum_nonneg fun v _ => hpos _
        linarith

lemma two_rpow_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (2 : ℝ) ^ t ≤ 1 + t := by
  have h := (convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log 2)) (by linarith : (0 : ℝ) ≤ 1 - t) h0 (by ring))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (show (0 : ℝ) < 2 by norm_num)] at h
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  linarith

lemma one_add_le_two_rpow {t : ℝ} (h0 : 0 ≤ t) : 1 + t ≤ (2 : ℝ) ^ (2 * t) := by
  have h1 : 1 + t ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
  refine h1.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  have : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

/-- The butterfly in each cube is a round, and gives monotone contents. -/
lemma basic_cubes (I : Type) [Fintype I] (K : ℕ) :
    Basic K (fun (x : I × V K → Bool) p => bf K (fun u => x (p.1, u)) p.2) :=
  Basic.of_prod (g := K) (J := I) le_rfl (by simp) (Equiv.refl _) (Equiv.refl _) fun _ _ => rfl

lemma cubes_mem (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) (x : I × V K → Bool) :
    (fun p : I × V K => bf K (fun u => x (p.1, u)) p.2) ∈ monoc I K := by
  simp only [monoc, mem_filter, mem_univ, true_and]
  intro i u v huv h
  have := bf_monotone K (fun u => x (i, u)) huv
  have h' : bf K (fun u => x (i, u)) v = false := h
  rw [h'] at this
  exact Bool.eq_false_of_le_false this

/-- Gadget B, with its numerical condition. -/
theorem split_exists (I : Type) [Fintype I] [DecidableEq I] (K h B L : ℕ) (hB : 0 < B) (hBL : B * L = 2 ^ h) (hhK : h ≤ K)
    (hI : 0 < Fintype.card I)
    (hnum : ((B : ℝ) + 1) * #(monoc I K) * (Fintype.card I * 2 ^ K + 1) < 2 ^ ((√3 / 2) ^ h * (Fintype.card I * 2 ^ (K - h) : ℝ))) :
    ∃ F : (I × V K → Bool) → I × V K → Bool, Net K 2 F ∧ ∃ part : I × V K → ℕ, (∀ w, part w < B) ∧
      (∀ a < B, #{w | part w = a} * B = Fintype.card I * 2 ^ K) ∧
      ∀ c ≤ B, ∀ x, zr x * B = c * (Fintype.card I * 2 ^ K) →
        (#{w | F x w = false ∧ c ≤ part w} : ℝ) ≤ 3 * (√3 / 2) ^ h * (Fintype.card I * 2 ^ K) := by
  classical
  obtain ⟨r, hr⟩ := exists_places h B L hB hBL
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, Nat.mul_zero] at hBL
      exact absurd hBL.symm (by positivity)
    · exact h0
  let J := I × V (K - h)
  let T := J × V h
  have hcJ : Fintype.card J = Fintype.card I * 2 ^ (K - h) := by simp [J]
  have hpow : 2 ^ (K - h) * 2 ^ h = 2 ^ K := by rw [← pow_add]; congr 1; omega
  have hcT : Fintype.card T = Fintype.card I * 2 ^ K := by
    simp only [T, Fintype.card_prod, hcJ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [mul_assoc, hpow]
  have hcP : Fintype.card (I × V K) = Fintype.card T := by rw [hcT]; simp
  have hTpos : 0 < Fintype.card T := by rw [hcT]; positivity
  set ζ : ℝ := (√3 / 2) ^ h with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  let U : ℕ → Finset (V h) := fun c => {v | c * L ≤ (r v : ℕ)}
  -- wrong zeros in a group, as a fraction
  let X : ℕ → (V h → Bool) → ℝ := fun c z => (#{v ∈ U c | bf h z v = false} : ℝ) / 2 ^ h
  let f : ℕ → (T → Bool) → ℝ := fun c y => ∏ j : J, (2 : ℝ) ^ X c (fun v => y (j, v))
  have hf0 : ∀ c y, 0 ≤ f c y := fun c y => prod_nonneg fun j _ => by positivity
  have hX0 : ∀ c z, 0 ≤ X c z := fun c z => by positivity
  have hX1 : ∀ c z, X c z ≤ 1 := fun c z => by
    rw [div_le_one (by positivity)]
    have : #{v ∈ U c | bf h z v = false} ≤ 2 ^ h := (card_le_univ _).trans (by simp)
    exact_mod_cast this
  have hgroup : ∀ c ≤ B, ∑ z : V h → Bool, mu (c / B : ℝ) z * (2 : ℝ) ^ X c z ≤ 1 + ζ := by
    intro c hc
    have hBR : (0 : ℝ) < B := by exact_mod_cast hB
    have hp0 : (0 : ℝ) ≤ c / B := by positivity
    have hp1 : (c / B : ℝ) ≤ 1 := by rw [div_le_one hBR]; exact_mod_cast hc
    calc _ ≤ ∑ z : V h → Bool, mu (c / B : ℝ) z * (1 + X c z) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (two_rpow_le (hX0 c z) (hX1 c z)) (mu_nonneg hp0 hp1 z)
      _ = 1 + (∑ v ∈ U c, Q h (c / B : ℝ) v) / 2 ^ h := by
          simp only [mul_add, mul_one, sum_add_distrib, sum_mu]
          congr 1
          have : ∀ z : V h → Bool, X c z = (∑ v ∈ U c, if bf h z v = false then (1 : ℝ) else 0) / 2 ^ h := by
            intro z; simp only [X]; congr 1; rw [card_filter]; push_cast; rfl
          simp only [this, mul_div_assoc', ← sum_div, mul_sum]
          rw [sum_comm]
          congr 1
          exact sum_congr rfl fun v _ => sum_mu_bf h _ v
      _ ≤ 1 + ζ := by
          have := div_le_div_of_nonneg_right (hr c hc) (show (0 : ℝ) ≤ 2 ^ h by positivity)
          rw [hζ, div_pow]
          linarith
  -- the average over the relabellings
  let bad : ℕ → (I × V K → Bool) → Finset ((I × V K) ≃ T) := fun c y =>
    {e | 3 * ζ * Fintype.card J < ∑ j : J, X c (fun v => y (e.symm (j, v)))}
  have hbad : ∀ c ≤ B, ∀ y : I × V K → Bool, zr y * B = c * (Fintype.card I * 2 ^ K) →
      (#(bad c y) : ℝ) * 2 ^ (ζ * Fintype.card J) ≤ Fintype.card ((I × V K) ≃ T) * (Fintype.card T + 1) := by
    intro c hc y hy
    have h1 := avg_le y hcP hTpos (f c) (hf0 c)
    have hp : (zr y / Fintype.card T : ℝ) = c / B := by
      rw [hcT, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hy
    have e1 : ∑ y, mu (c / B : ℝ) y * f c y = (∑ z : V h → Bool, mu (c / B : ℝ) z * (2 : ℝ) ^ X c z) ^ Fintype.card J :=
      sum_mu_prod (J := J) (A := V h) (c / B : ℝ) (fun z => (2 : ℝ) ^ X c z)
    rw [hp, e1] at h1
    have h2 : (∑ z : V h → Bool, mu (c / B : ℝ) z * (2 : ℝ) ^ X c z) ^ Fintype.card J ≤ 2 ^ (2 * ζ * Fintype.card J) := by
      calc _ ≤ (1 + ζ) ^ Fintype.card J := pow_le_pow_left₀ (sum_nonneg fun z _ => mul_nonneg (mu_nonneg (by positivity) (by
              rw [div_le_one (by exact_mod_cast hB)]; exact_mod_cast hc) z) (by positivity)) (hgroup c hc) _
        _ ≤ ((2 : ℝ) ^ (2 * ζ)) ^ Fintype.card J := pow_le_pow_left₀ (by positivity) (one_add_le_two_rpow hζ0) _
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (#(bad c y) : ℝ) * 2 ^ (3 * ζ * Fintype.card J) ≤ ∑ e : (I × V K) ≃ T, f c (y ∘ e.symm) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum (bad c y) (fun e => f c (y ∘ e.symm)) _ fun e he => ?_).trans
        (sum_le_univ_sum_of_nonneg fun e => hf0 _ _)
      simp only [bad, mem_filter, mem_univ, true_and] at he
      simp only [f]
      rw [← Real.rpow_sum_of_pos (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he.le
    have h4 : (2 : ℝ) ^ (3 * ζ * Fintype.card J) = 2 ^ (ζ * Fintype.card J) * 2 ^ (2 * ζ * Fintype.card J) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h5 : (#(bad c y) : ℝ) * 2 ^ (ζ * Fintype.card J) * 2 ^ (2 * ζ * Fintype.card J) ≤
        Fintype.card ((I × V K) ≃ T) * (Fintype.card T + 1) * 2 ^ (2 * ζ * Fintype.card J) := by
      calc _ = (#(bad c y) : ℝ) * 2 ^ (3 * ζ * Fintype.card J) := by rw [h4]; ring
        _ ≤ _ := h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    exact le_of_mul_le_mul_right h5 (by positivity)
  -- one relabelling is good for all
  obtain ⟨e, he⟩ : ∃ e : (I × V K) ≃ T, ∀ c ≤ B, ∀ y ∈ monoc I K, zr y * B = c * (Fintype.card I * 2 ^ K) → e ∉ bad c y := by
    by_contra hcon
    push Not at hcon
    let S := ((range (B + 1)) ×ˢ (monoc I K)).filter fun q => zr q.2 * B = q.1 * (Fintype.card I * 2 ^ K)
    have h1 : (univ : Finset ((I × V K) ≃ T)) ⊆ S.biUnion fun q => bad q.1 q.2 := by
      intro e _
      obtain ⟨c, hc, y, hy, h, h'⟩ := hcon e
      rw [mem_biUnion]
      exact ⟨(c, y), by simp only [S, mem_filter, mem_product, mem_range]; exact ⟨⟨by omega, hy⟩, h⟩, h'⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    rw [card_univ] at h2
    have h3 : (Fintype.card ((I × V K) ≃ T) : ℝ) * 2 ^ (ζ * Fintype.card J) ≤
        #S * (Fintype.card ((I × V K) ≃ T) * (Fintype.card T + 1)) := by
      calc _ ≤ (∑ q ∈ S, (#(bad q.1 q.2) : ℝ)) * 2 ^ (ζ * Fintype.card J) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity)
        _ = ∑ q ∈ S, (#(bad q.1 q.2) : ℝ) * 2 ^ (ζ * Fintype.card J) := sum_mul _ _ _
        _ ≤ ∑ _q ∈ S, (Fintype.card ((I × V K) ≃ T) * (Fintype.card T + 1) : ℝ) := sum_le_sum fun q hq => by
            simp only [S, mem_filter, mem_product, mem_range] at hq
            exact hbad q.1 (by omega) q.2 hq.2
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h4 : (#S : ℝ) ≤ (B + 1) * #(monoc I K) := by
      have : #S ≤ (B + 1) * #(monoc I K) := (card_filter_le _ _).trans (by rw [card_product, card_range])
      exact_mod_cast this
    have hE : (0 : ℝ) < Fintype.card ((I × V K) ≃ T) := by
      have : Nonempty ((I × V K) ≃ T) := ⟨Fintype.equivOfCardEq hcP⟩
      exact_mod_cast Fintype.card_pos
    have h5 : (2 : ℝ) ^ (ζ * Fintype.card J) ≤ #S * (Fintype.card T + 1) := by
      refine le_of_mul_le_mul_left ?_ hE
      calc _ ≤ _ := h3
        _ = _ := by ring
    have h6 : (#S : ℝ) * (Fintype.card T + 1) ≤ (B + 1) * #(monoc I K) * (Fintype.card T + 1) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h7 := (h5.trans h6)
    rw [hcT, hcJ] at h7
    push_cast at h7
    exact absurd (h7.trans_lt hnum) (lt_irrefl _)
  -- the two rounds
  let G1 : (I × V K → Bool) → I × V K → Bool := fun x p => bf K (fun u => x (p.1, u)) p.2
  let G2 : (I × V K → Bool) → I × V K → Bool := fun x p => bf h (fun u => x (e.symm ((e p).1, u))) (e p).2
  have hG2 : Basic K G2 := Basic.of_prod (g := h) (J := J) hhK (by rw [hcJ]; exact dvd_mul_left _ _) e e fun _ _ => rfl
  refine ⟨G2 ∘ G1, (basic_cubes I K).net.comp hG2.net, fun p => (r (e p).2 : ℕ) / L, fun p => ?_, fun a ha => ?_, fun c hc x hx => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hL, hBL]; exact (r (e p).2).2
  · have h1 : #{p : I × V K | (r (e p).2 : ℕ) / L = a} = Fintype.card J * L := by
      have h2 : #{p : I × V K | (r (e p).2 : ℕ) / L = a} = #((univ : Finset J) ×ˢ ({i : Fin (2 ^ h) | (i : ℕ) / L = a} : Finset _)) := by
        refine card_equiv (e.trans (Equiv.prodCongr (Equiv.refl J) r)) fun p => ?_
        simp only [mem_filter, mem_univ, true_and, mem_product]
        exact Iff.rfl
      rw [h2, card_product, card_univ]
      congr 1
      have h3 : #({i : Fin (2 ^ h) | (i : ℕ) / L = a} : Finset _) = #(Ico (a * L) (a * L + L)) := by
        refine card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ hij => Fin.ext hij) (fun b hb => ?_)
        · simp only [mem_filter, mem_univ, true_and] at hi
          rw [mem_Ico, ← hi]
          exact ⟨Nat.div_mul_le_self _ _, by have := Nat.lt_div_mul_add hL (a := (i : ℕ)); omega⟩
        · rw [mem_Ico] at hb
          have hlt : b < 2 ^ h := by
            rw [← hBL]
            have : (a + 1) * L ≤ B * L := Nat.mul_le_mul_right _ ha
            rw [add_mul, one_mul] at this
            omega
          refine ⟨⟨b, hlt⟩, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          rw [Nat.div_eq_iff hL]
          constructor <;> omega
      rw [h3, Nat.card_Ico]; omega
    rw [h1, hcJ, mul_assoc, mul_comm L B, hBL, mul_assoc, hpow]
  · have hy := he c hc (G1 x) (cubes_mem I K x) (by rw [(basic_cubes I K).zr x]; exact hx)
    simp only [bad, mem_filter, mem_univ, true_and, not_lt] at hy
    have h1 : (#{p : I × V K | (G2 ∘ G1) x p = false ∧ c ≤ (r (e p).2 : ℕ) / L} : ℝ) =
        (∑ j : J, X c (fun v => G1 x (e.symm (j, v)))) * 2 ^ h := by
      simp only [X]
      rw [← sum_div, div_mul_cancel₀ _ (by positivity)]
      have h2 : #{p : I × V K | (G2 ∘ G1) x p = false ∧ c ≤ (r (e p).2 : ℕ) / L} =
          #({t : J × V h | bf h (fun v => G1 x (e.symm (t.1, v))) t.2 = false ∧ t.2 ∈ U c} : Finset _) := by
        refine card_equiv e fun p => ?_
        simp only [mem_filter, mem_univ, true_and, U]
        rw [Nat.le_div_iff_mul_le hL]
        rfl
      rw [h2, card_filter, Fintype.sum_prod_type]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      rw [card_filter]
      push_cast
      rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ U c)]
      simp only [filter_mem_eq_inter, univ_inter]
      rw [sum_congr rfl (g := fun v => if bf h (fun v => G1 x (e.symm (j, v))) v = false then (1 : ℝ) else 0)
        (fun v hv => by simp [hv])]
      rw [sum_eq_zero (s := filter (fun v => v ∉ U c) univ) (fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv; simp [hv]), add_zero]
    rw [h1]
    calc _ ≤ 3 * ζ * Fintype.card J * 2 ^ h := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = 3 * ζ * (Fintype.card I * (2 ^ (K - h) * 2 ^ h : ℕ)) := by rw [hcJ]; push_cast; ring
      _ = _ := by rw [hpow]; push_cast; ring

end ShuffleSort
