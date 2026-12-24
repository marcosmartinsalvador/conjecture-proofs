import conjectures.hibbard_deletion_coin.Sym

/-! One walker has no drift, up to a constant and to what is known about the keys. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- If a function has mean zero for fresh keys, it is small when little is known. -/
lemma fill {G : (Fin n → Fin M) → ℝ} {x : ℤ} (hfull : cav (full x) G = 0) {β : ℝ}
    (h : ∀ A : Fin n → Finset (Fin M), (∀ i, (A i).Nonempty) → A (slot n x) = {lev n M x} →
      D {slot n x} A ≤ 2 → |cav A G| ≤ β) (k : ℕ) :
    ∀ A : Fin n → Finset (Fin M), (∀ i, (A i).Nonempty) → A (slot n x) = {lev n M x} →
      D {slot n x} A ≤ 1 → (univ.filter fun i => i ≠ slot n x ∧ A i ≠ univ).card ≤ k →
      |cav A G| ≤ 2 * β * D {slot n x} A := by
  have hM := M_pos' (M := M)
  have base : ∀ A : Fin n → Finset (Fin M), A (slot n x) = {lev n M x} →
      (∀ i, i ≠ slot n x → A i = univ) → |cav A G| ≤ 2 * β * D {slot n x} A := by
    intro A hx hA
    have h1 : A = full x := by
      funext i
      unfold full
      by_cases hi : i = slot n x
      · subst hi; simpa using hx
      · rw [update_of_ne hi]; exact hA i hi
    have h2 : D {slot n x} A = 0 := by
      unfold D
      refine sum_eq_zero fun i hi => ?_
      rw [mem_compl, mem_singleton] at hi
      unfold cj
      rw [hA i hi]; simp [hM.ne']
    rw [h1, hfull, ← h1, h2]; simp
  induction k with
  | zero =>
    intro A _ hx _ hk
    refine base A hx fun i hi => ?_
    by_contra hc
    have h0 := card_eq_zero.1 (Nat.le_zero.1 hk)
    have h1 : i ∈ (univ.filter fun i => i ≠ slot n x ∧ A i ≠ univ) := by simp [hi, hc]
    rw [h0] at h1
    simp at h1
  | succ k ih =>
    intro A hne hx hD hk
    by_cases hall : ∀ i, i ≠ slot n x → A i = univ
    · exact base A hx hall
    push Not at hall
    obtain ⟨i, hi, hA⟩ := hall
    have hiS : i ∉ ({slot n x} : Finset (Fin n)) := by simpa using hi
    set A1 := update A i univ with hA1
    have hs := cav_split (A := A1) (i := i) (by simp [hA1]) (B := A i) (by simp [hA1]) G
    have e1 : update A1 i (A i) = A := by simp [hA1]
    have e2 : A1 i = univ := by simp [hA1]
    rw [e1, e2, card_univ, Fintype.card_fin] at hs
    set A2 := update A1 i (univ \ A i) with hA2
    have hA2' : A2 = update A i (univ \ A i) := by simp [hA2, hA1]
    have hc1 : (univ \ A i).Nonempty := by
      rw [sdiff_nonempty]; intro hh; exact hA (univ_subset_iff.1 hh)
    have hcard : ((univ \ A i).card : ℝ) = M - (A i).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub]
      exact (card_le_univ _).trans_eq (Fintype.card_fin M)
    rw [hcard] at hs
    have hc0 := cj_nonneg A i
    have hc2 := cj_le_one A i
    have hc3 : ((A i).card : ℝ) = M * (1 - cj A i) := by unfold cj; field_simp; ring
    rw [hc3] at hs
    have hs' : cav A1 G = (1 - cj A i) * cav A G + cj A i * cav A2 G := by
      have : (M : ℝ) * cav A1 G = M * ((1 - cj A i) * cav A G + cj A i * cav A2 G) := by
        rw [hs]; ring
      exact mul_left_cancel₀ hM.ne' this
    have hD1 : D {slot n x} A1 = D {slot n x} A - cj A i := D_univ A hiS
    have hD2 : D {slot n x} A2 ≤ 2 := by
      rw [hA2', D_update A _ hiS]
      have : (0 : ℝ) ≤ ((univ \ A i).card : ℝ) / M := by positivity
      linarith
    have n1 : ∀ k, (A1 k).Nonempty := by
      intro k; by_cases hk : k = i
      · subst hk; simp [hA1]
      · simpa [hA1, hk] using hne k
    have n2 : ∀ k, (A2 k).Nonempty := by
      intro k; by_cases hk : k = i
      · subst hk; simpa [hA2'] using hc1
      · simpa [hA2', hk] using hne k
    have x1 : A1 (slot n x) = {lev n M x} := by rw [hA1, update_of_ne hi.symm]; exact hx
    have x2 : A2 (slot n x) = {lev n M x} := by rw [hA2', update_of_ne hi.symm]; exact hx
    have hc : (univ.filter fun k => k ≠ slot n x ∧ A1 k ≠ univ).card ≤ k := by
      have h3 : (univ.filter fun k => k ≠ slot n x ∧ A1 k ≠ univ) ⊂
          (univ.filter fun k => k ≠ slot n x ∧ A k ≠ univ) := by
        rw [ssubset_iff_of_subset]
        · exact ⟨i, by simp [hi, hA], by simp [hA1]⟩
        · intro k
          simp only [mem_filter, mem_univ, true_and]
          rintro ⟨h4, h5⟩
          refine ⟨h4, ?_⟩
          by_cases hk : k = i
          · subst hk; exact hA
          · simpa [hA1, hk] using h5
      have := card_lt_card h3
      omega
    have b1 := ih A1 n1 x1 (by linarith) hc
    have b2 := h A2 n2 x2 hD2
    have b3 := h A hne hx (by linarith)
    rw [hD1] at b1
    have b4 : cav A G = cav A1 G + cj A i * cav A G - cj A i * cav A2 G := by rw [hs']; ring
    rw [abs_le] at b1 b2 b3 ⊢
    have c1 := mul_le_mul_of_nonneg_left b2.1 hc0
    have c2 := mul_le_mul_of_nonneg_left b2.2 hc0
    have c3 := mul_le_mul_of_nonneg_left b3.1 hc0
    have c4 := mul_le_mul_of_nonneg_left b3.2 hc0
    constructor <;> nlinarith

/-- The bound for the drift. -/
noncomputable def gg (t : ℝ) : ℝ := 1000000 + 12.5 * t - 100 / (t + 1 / 5000)

lemma gg_mono {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) : gg t ≤ gg u := by
  unfold gg
  have : 100 / (u + 1 / 5000) ≤ 100 / (t + 1 / 5000) := by gcongr
  linarith

lemma gg_low {t : ℝ} (ht : 0 ≤ t) : 500000 ≤ gg t := by
  have := gg_mono le_rfl ht
  have h : gg 0 = 500000 := by unfold gg; norm_num
  linarith

lemma gg_le {t : ℝ} (ht : 0 ≤ t) : gg t ≤ 1000000 + 12.5 * t := by
  unfold gg
  have : 0 ≤ 100 / (t + 1 / 5000) := by positivity
  linarith

/-- A tangent from above. -/
lemma gg_tangent {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) :
    gg t ≤ 1000000 + 12.5 * t - 200 / m + 100 * (t + 1 / 5000) / m ^ 2 := by
  unfold gg
  have h1 : 0 < t + 1 / 5000 := by positivity
  have h2 : 100 / (t + 1 / 5000) - 200 / m + 100 * (t + 1 / 5000) / m ^ 2 =
      100 * (m - (t + 1 / 5000)) ^ 2 / ((t + 1 / 5000) * m ^ 2) := by
    field_simp; ring
  have h3 : 0 ≤ 100 * (m - (t + 1 / 5000)) ^ 2 / ((t + 1 / 5000) * m ^ 2) := by positivity
  linarith

lemma gg_sub {d c : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    gg (d - c) ≤ gg d - c * (12.5 + 100 / (d + 1 / 5000) ^ 2) := by
  have h := gg_tangent (t := d - c) (m := d + 1 / 5000) (by linarith) (by linarith)
  have h1 : 0 < d + 1 / 5000 := by linarith
  have h2 : 1000000 + 12.5 * (d - c) - 200 / (d + 1 / 5000) +
      100 * (d - c + 1 / 5000) / (d + 1 / 5000) ^ 2 =
      gg d - c * (12.5 + 100 / (d + 1 / 5000) ^ 2) := by
    unfold gg
    set q := d + 1 / 5000 with hq
    have e : d - c + 1 / 5000 = q - c := by rw [hq]; ring
    rw [e]
    field_simp
    ring
  linarith

/-- The bound after a hop. -/
noncomputable def hh (d : ℝ) : ℝ := 3 + 2 * d + 1000000 + 12.5 * (d + 1) - 100 / (d + 1 + 1 / 5000)

lemma hh_key {d : ℝ} (hd : 1 / 32 ≤ d) :
    hh d - d * (12.5 + 100 / (d + 1 / 5000) ^ 2) ≤ gg d := by
  unfold hh gg
  have h1 : 0 < d + 1 / 5000 := by linarith
  set p := 1 / (d + 1 / 5000) with hp
  have hp0 : 0 < p := by positivity
  have e1 : 100 / (d + 1 / 5000) = 100 * p := by rw [hp]; ring
  have e2 : d * (12.5 + 100 / (d + 1 / 5000) ^ 2) = 12.5 * d + 100 * p - p ^ 2 / 50 := by
    rw [hp]; field_simp; ring
  rw [e1, e2]
  have h2 : 0 ≤ 100 / (d + 1 + 1 / 5000) := by positivity
  by_cases h3 : d ≤ 1
  · have h4 : (49 : ℝ) ≤ 100 / (d + 1 + 1 / 5000) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h5 : p ≤ 32 := by rw [hp, div_le_iff₀ h1]; linarith
    nlinarith
  · push Not at h3
    have h5 : p ≤ 1 := by rw [hp, div_le_iff₀ h1]; linarith
    have h6 : p ^ 2 ≤ 1 := by nlinarith
    by_cases h7 : d ≤ 2
    · have h4 : (33 : ℝ) ≤ 100 / (d + 1 + 1 / 5000) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    · linarith

lemma unit_inj (s : Unit → Walker) : Injective fun a => slot n (s a).loc :=
  fun _ _ _ => rfl

lemma slots_unit (s : Unit → Walker) : slots n s = {slot n (s ()).loc} := by
  ext j; rw [mem_slots, mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩

/-- The bound for a hop of the walker. -/
lemma hop_bound (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool)
    {B : (Fin n → Finset (Fin M)) → (Unit → Walker) → ℝ}
    (hB : ∀ A s, Ok A s → |B A s - (s ()).loc / M| ≤ gg (DD A s))
    {A : Fin n → Finset (Fin M)} {s : Unit → Walker} (h : Ok A s) (b : Bool) :
    |hopE (s ()).loc b A (fun A' z => B (update A' (slot n (s ()).loc) univ)
      (mv out (slot n (s ()).loc) (sg b * z) s)) - (s ()).loc / M| ≤ hh (DD A s) := by
  have hM := M_pos' (M := M)
  have hd := DD_nonneg A s
  set d := DD A s with hdef
  set x := (s ()).loc with hx
  set m := d + 1 + 1 / 5000 with hm
  have hm0 : 0 < m := by linarith
  have hlin := fun r : ℝ => hopE_lin (α := r + (1 + 1000000 - 200 / m + 100 * (1 / 5000) / m ^ 2))
    (β := 2 + 12.5 + 100 / m ^ 2) (by positivity) x b (slots n s) A
  have hval : ∀ r : ℝ, r + (1 + 1000000 - 200 / m + 100 * (1 / 5000) / m ^ 2) +
      (2 + 12.5 + 100 / m ^ 2) * (d + 1) = r + hh d := by
    intro r
    have e : 100 * (1 / 5000) / m ^ 2 + 100 / m ^ 2 * (d + 1) = 100 / m := by
      have : d + 1 = m - 1 / 5000 := by rw [hm]; ring
      rw [this]; field_simp; ring
    have e2 : 200 / m = 2 * (100 / m) := by ring
    unfold hh
    rw [← hm]
    linear_combination e - e2
  have hleaf : ∀ A' z, Leaf x b A A' z →
      |B (update A' (slot n x) univ) (mv out (slot n x) (sg b * z) s) - x / M| ≤
      (1 + 1000000 - 200 / m + 100 * (1 / 5000) / m ^ 2) +
        (2 + 12.5 + 100 / m ^ 2) * D (insert (slot n (x + sg b * z)) (slots n s)) A' := by
    intro A' z hl
    have h1 := hB _ _ (h.hop out (a := ()) hl)
    have h2 := DD_hop h out (a := ()) hl
    rw [← hx] at h1 h2
    set t := D (insert (slot n (x + sg b * z)) (slots n s)) A' with ht
    have ht0 : 0 ≤ t := D_nonneg _ _
    have h3 := gg_mono (DD_nonneg _ _) h2
    have h4 := gg_tangent ht0 hm0
    have hS : 2 * (insert (slot n (x + sg b * z)) (slots n s)).card ≤ n := by
      have h8 := card_insert_le (slot n (x + sg b * z)) (slots n s)
      have h9 := card_slots_le (n := n) s
      simp only [Fintype.card_unit] at h9
      omega
    have h5 := hl.dist_le hnM hS
    rw [← ht] at h5
    have h6 : (((mv out (slot n x) (sg b * z) s) ()).loc : ℝ) / M = x / M + sg b * (z / M) := by
      simp only [mv, ← hx, if_true, Walker.go]
      push_cast; ring
    rw [h6] at h1
    have h7 : (0 : ℝ) ≤ z / M := by positivity
    have h8 : |(sg b : ℝ) * (z / M)| = z / M := by
      rw [abs_mul, abs_of_nonneg h7]
      have : |(sg b : ℝ)| = 1 := by cases b <;> simp [sg]
      rw [this, one_mul]
    have h9 : 100 * (t + 1 / 5000) / m ^ 2 = 100 * (1 / 5000) / m ^ 2 + 100 / m ^ 2 * t := by ring
    have h10 := abs_le.1 h1
    have h11 := abs_le.1 h8.le
    rw [abs_le]
    constructor <;> linarith
  have h12 : hopE x b A (fun A' z => B (update A' (slot n x) univ)
      (mv out (slot n x) (sg b * z) s)) ≤ x / M + hh d := by
    refine (hopE_mono (by omega) h.ne (h.occ ()) (fun A' z hl => ?_)).trans
      ((hlin (x / M)).trans (hval _).le)
    have := (abs_le.1 (hleaf A' z hl)).2
    linarith
  have h13 : hopE x b A (fun A' z => (-1) * B (update A' (slot n x) univ)
      (mv out (slot n x) (sg b * z) s)) ≤ -(x / M) + hh d := by
    refine (hopE_mono (by omega) h.ne (h.occ ()) (fun A' z hl => ?_)).trans
      ((hlin (-(x / M))).trans (hval _).le)
    have := (abs_le.1 (hleaf A' z hl)).1
    linarith
  rw [hopE_mul] at h13
  rw [abs_le]
  constructor <;> linarith

/-- **One walker has no drift**, up to a constant and to what is known about the keys. -/
lemma drift_aux (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : Unit → Walker), Ok A s →
      |E out w locF A s - (s ()).loc / M| ≤ gg (DD A s) := by
  have hn0 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  induction w with
  | zero =>
    intro A s h
    have h1 : E out 0 (locF (n := n) (M := M)) A s = (s ()).loc / M := by
      rw [E_zero]; exact cav_const h.ne _
    have := gg_low (DD_nonneg A s)
    rw [h1, sub_self, abs_zero]; linarith
  | succ w ih =>
    intro A s h
    set x := (s ()).loc with hx
    set d := DD A s with hd
    have hd0 : 0 ≤ d := DD_nonneg A s
    set S := slots n s with hS
    have hSx : S = {slot n x} := slots_unit s
    have hcard : (Sᶜ.card : ℝ) = n - 1 := by
      rw [card_compl, hSx, card_singleton, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
    have hsum : ∑ i ∈ Sᶜ, cj A i = d := rfl
    set B := E out w (locF (n := n) (M := M)) with hB
    have hop : ∀ b, _ := fun b => hop_bound hn hnM out ih h b
    rw [← hx, ← hd] at hop
    have key : ∀ u : Fin n → ℝ, (∀ j ∈ Sᶜ, |B (update A j univ) s - x / M| ≤ u j) →
        |E out (w + 1) locF A s - x / M| ≤ (∑ j ∈ Sᶜ, u j + hh d) / n := by
      intro u hu
      rw [E_succ (by omega) out w _ h, T_eq out _ A (unit_inj s), Fintype.sum_unique]
      have e : (∑ j ∈ (slots n s)ᶜ, B (update A j univ) s + hop2 out B A s default) / n - x / M =
          (∑ j ∈ Sᶜ, (B (update A j univ) s - x / M) + (hop2 out B A s default - x / M)) / n := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
        field_simp
        ring
      rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
      gcongr
      refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum hu)) ?_)
      have h1 := abs_le.1 (hop true)
      have h2 := abs_le.1 (hop false)
      unfold hop2
      rw [Fintype.sum_bool, abs_le]
      change _ ≤ (hopE x true A _ + hopE x false A _) / 2 - x / M ∧
        (hopE x true A _ + hopE x false A _) / 2 - x / M ≤ _
      constructor <;> linarith
    have hfresh : ∀ j ∈ Sᶜ, |B (update A j univ) s - x / M| ≤ gg (d - cj A j) := by
      intro j hj
      rw [mem_compl] at hj
      have h1 := ih _ s (h.fresh fun hh => hj (mem_slots.2 hh))
      rwa [DD_fresh hj] at h1
    have hcle : ∀ j ∈ Sᶜ, cj A j ≤ d := by
      intro j hj
      rw [← hsum]
      exact single_le_sum (f := fun i => cj A i) (fun i _ => cj_nonneg A i) hj
    rcases le_or_gt (1 / 32) d with hd1 | hd1
    · refine (key _ fun j hj => (hfresh j hj).trans (gg_sub (cj_nonneg A j) (hcle j hj))).trans ?_
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← sum_mul, hsum,
        div_le_iff₀ (by linarith)]
      have := hh_key hd1
      linarith
    · have hG : cav (full x) (fun c => ((Q out)^[w] (locF (n := n) (M := M))) c s - x / M) = 0 := by
        have h1 := E_full (n := n) (M := M) (by omega) out w s
        have h2 : ∀ i, (full (n := n) (M := M) x i).Nonempty := by
          intro i; unfold full
          by_cases hi : i = slot n x
          · subst hi; simp
          · simp [hi]
        rw [cav_sub, cav_const h2]
        unfold E at h1
        rw [← hx] at h1
        rw [h1, sub_self]
      have hG2 : ∀ A : Fin n → Finset (Fin M), (∀ i, (A i).Nonempty) →
          cav A (fun c => ((Q out)^[w] (locF (n := n) (M := M))) c s - x / M) =
            B A s - x / M := by
        intro A hA
        rw [cav_sub, cav_const hA]; rfl
      have hok : ∀ A : Fin n → Finset (Fin M), (∀ i, (A i).Nonempty) →
          A (slot n x) = {lev n M x} → Ok A s := fun A h1 h2 => ⟨h1, fun _ => h2⟩
      have hf := fill hG (β := 1000025) (by
        intro A' h1 h2 h3
        rw [hG2 A' h1]
        refine (ih A' s (hok A' h1 h2)).trans ?_
        have h4 : DD A' s ≤ 2 := by unfold DD; rw [slots_unit]; exact h3
        have := gg_le (DD_nonneg A' s)
        linarith)
      have hfresh2 : ∀ j ∈ Sᶜ, |B (update A j univ) s - x / M| ≤ 2 * 1000025 * (1 / 32) := by
        intro j hj
        rw [mem_compl] at hj
        have h1 := h.fresh (fun hh => hj (mem_slots.2 hh))
        have h2 : D {slot n x} (update A j univ) = d - cj A j := by
          have := DD_fresh (A := A) hj
          unfold DD at this
          rw [slots_unit] at this
          rw [this, hd]; unfold DD; rw [slots_unit]
        have h3 := cj_nonneg A j
        have h4 := hf _ _ h1.ne (h1.occ ()) (by rw [h2]; linarith) le_rfl
        rw [hG2 _ h1.ne, h2] at h4
        refine h4.trans ?_
        nlinarith
      refine (key _ hfresh2).trans ?_
      rw [sum_const, nsmul_eq_mul, hcard, div_le_iff₀ (by linarith)]
      have h5 := gg_low hd0
      have h6 : hh d ≤ 1000100 := by
        unfold hh
        have : 0 ≤ 100 / (d + 1 + 1 / 5000) := by positivity
        linarith
      nlinarith

lemma drift (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Unit → Walker} (h : Ok A s) :
    |E out w locF A s - (s ()).loc / M| ≤ 1000000 * (1 + DD A s) := by
  have h1 := gg_le (DD_nonneg A s)
  have h2 := DD_nonneg A s
  exact (drift_aux hn hnM out w A s h).trans (by linarith)

end Coin
