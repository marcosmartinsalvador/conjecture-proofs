import conjectures.hibbard_deletion_coin.Life

/-! What is known about the free slots does not count much in a sum over ages. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The distance of the outer walkers, plus one. -/
noncomputable def zz (M : ℕ) (s : Fin 3 → Walker) : ℝ := 1 + (((s 2).loc : ℝ) - (s 0).loc) / M

lemma Tr.zz_ge {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : 1 ≤ zz M s := by
  have h1 : ((s 0).loc : ℝ) ≤ (s 2).loc := by exact_mod_cast h.l01.trans h.l12
  unfold zz
  have := div_nonneg (by linarith : 0 ≤ ((s 2).loc : ℝ) - (s 0).loc) (Nat.cast_nonneg M)
  linarith

/-- `lyap` for a gain and a cost. -/
lemma lyap_split (hn : 2 ≤ n) (W : ℕ) (o : Way)
    (B g1 g2 : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ)
    (hB : ∀ t A s, Tr A s → Al n s → 0 ≤ B t A s)
    (h : ∀ t < W, ∀ A s, Tr A s → Al n s →
      T (o.at t) (fun A s => al n s * B (t + 1) A s) A s ≤ B t A s - g1 t A s + g2 t A s)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    SS o W g1 A s ≤ al n s * B 0 A s + SS o W g2 A s := by
  have h1 := lyap hn W o B (fun t A s => g1 t A s + (-1) * g2 t A s)
    (fun t ht A s h' ha => (h t ht A s h' ha).trans (by linarith)) A s hs
  rw [SS_add, SS_mul] at h1
  have h2 := T_iter_class hn (tr_closed (n := n) (M := M) o) W (B := fun _ _ => 0)
    (B' := fun A s => al n s * B W A s) (fun A s h' => by
      by_cases ha : Al n s
      · rw [al_one ha, one_mul]; exact hB W A s h' ha
      · rw [al_zero ha, zero_mul]) A s hs
  rw [T_iter_const] at h2
  linarith

/-- To leave out the end of the sum. -/
lemma T_al_le (hn : 2 ≤ n) (o : Way) {B : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ}
    (hB : ∀ A s, Tr A s → 0 ≤ B A s) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker}
    (hs : Tr A s) : T o (fun A s => al n s * B A s) A s ≤ T o B A s :=
  T_class hn (tr_closed o) (fun A s h => by
    have h1 := hB A s h
    have h2 := al_le (n := n) s
    nlinarith) hs

lemma SS_exp (hn : 2 ≤ n) (W : ℕ) (o : Way) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    SS o W (fun _ A s => Real.exp (θ * DD A s)) A s ≤
      n * Real.exp (θ * DD A s) + Kr 3 * SS o W (fun _ _ _ => 1) A s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := lyap_split hn W o (fun _ A s => n * Real.exp (θ * DD A s))
    (fun _ A s => Real.exp (θ * DD A s)) (fun _ _ _ => Kr 3 * 1) (fun _ _ _ _ _ => by positivity)
    (fun t _ A s h _ => by
      refine (T_al_le hn _ (B := fun A s => n * Real.exp (θ * DD A s))
        (fun _ _ _ => by positivity) h).trans ?_
      rw [T_mul]
      have h3 := mul_le_mul_of_nonneg_left (T_exp hn (o.at t) h0 h1 h.ok) hn0.le
      refine h3.trans (le_of_eq ?_)
      rw [mul_add, mul_div_cancel₀ _ hn0.ne', Fintype.card_fin]
      ring) hs
  rw [SS_mul] at h2
  refine h2.trans (add_le_add_left ?_ _)
  have := al_le (n := n) s
  have h4 : 0 ≤ (n : ℝ) * Real.exp (θ * DD A s) := by positivity
  nlinarith

lemma zz_hop (hn : 8 ≤ n) (hnM : n ≤ M) (o : ℤ → Bool) {A A' : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} {a : Fin 3} {b : Bool} {z : ℕ} (hl : Leaf (s a).loc b A A' z) :
    |zz M (mv o (slot n (s a).loc) (sg b * z) s) - zz M s| ≤
      2 * (1 + 2 * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') := by
  have h1 := hop_way hnM (by simpa using hn) hl o 0
  have h2 := hop_way hnM (by simpa using hn) hl o 2
  unfold zz
  rw [sub_div, sub_div]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The distance with a weight. -/
lemma T_zz_exp {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (hn : 8 ≤ n) (hnM : n ≤ M) (o : Way)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    T o (fun A s => zz M s * Real.exp (κ * DD A s)) A s ≤ zz M s * Real.exp (κ * DD A s) +
      (zz M s * (K3 3 1 - Real.exp (κ * DD A s)) +
        24 * (1 + 1 / κ) * Real.exp (2 * κ * DD A s)) / n := by
  have hz := hs.zz_ge
  have h2 := T_le_exp (B := fun A s => zz M s * Real.exp (κ * DD A s)) (θ := κ) (θ' := 2 * κ)
    (by omega) o h0.le (by linarith) (by positivity) (by linarith) hs.ok (a := 0) (C := zz M s)
    (κ := 1) (C' := 4 * (1 + 1 / κ)) (by linarith) le_rfl (by positivity)
    (fun j hj => by rw [DD_fresh hj, zero_add]) (fun a b A' z hl => by
      have h3 := zz_hop hn hnM o hl
      have h4 := DD_hop hs.ok o hl
      set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' with hd
      have hd0 : 0 ≤ d := D_nonneg _ _
      have h5 := one_add_le_fx h0 hd0
      have h6 : Real.exp (κ * DD (update A' (slot n (s a).loc) univ)
          (mv o (slot n (s a).loc) (sg b * z) s)) ≤ Real.exp (κ * d) := by
        have := mul_le_mul_of_nonneg_left h4 h0.le
        gcongr
      have h7 : zz M (mv o (slot n (s a).loc) (sg b * z) s) ≤
          zz M s + 4 * ((1 + 1 / κ) * Real.exp (κ * d)) := by
        have := (abs_le.1 h3).2; linarith
      have h8 : Real.exp (2 * κ * d) = Real.exp (κ * d) * Real.exp (κ * d) := by
        rw [← Real.exp_add]; ring_nf
      have h9 : 0 ≤ zz M s + 4 * ((1 + 1 / κ) * Real.exp (κ * d)) := by positivity
      calc _ ≤ (zz M s + 4 * ((1 + 1 / κ) * Real.exp (κ * d))) * Real.exp (κ * d) :=
            mul_le_mul h7 h6 (Real.exp_pos _).le h9
        _ = _ := by rw [h8]; ring)
  refine h2.trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  push_cast
  ring

lemma SS_zz_exp {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (hn : 8 ≤ n) (hnM : n ≤ M) (W : ℕ) (o : Way)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    SS o W (fun _ A s => zz M s * Real.exp (κ * DD A s)) A s ≤
      n * (zz M s * Real.exp (κ * DD A s)) + (K3 3 1 * SS o W (fun _ _ s => zz M s) A s +
        24 * (1 + 1 / κ) * SS o W (fun _ A s => Real.exp (2 * κ * DD A s)) A s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := lyap_split (by omega) W o (fun _ A s => n * (zz M s * Real.exp (κ * DD A s)))
    (fun _ A s => zz M s * Real.exp (κ * DD A s)) (fun t A s => (fun _ _ s => K3 3 1 * zz M s) t A s +
      (fun _ A s => 24 * (1 + 1 / κ) * Real.exp (2 * κ * DD A s)) t A s)
    (fun _ A s h _ => by have := h.zz_ge; positivity)
    (fun t _ A s h _ => by
      refine (T_al_le (by omega) _ (B := fun A s => n * (zz M s * Real.exp (κ * DD A s)))
        (fun _ _ h => by have := h.zz_ge; positivity) h).trans ?_
      rw [T_mul]
      have h3 := mul_le_mul_of_nonneg_left (T_zz_exp h0 h1 hn hnM (o.at t) h) hn0.le
      refine h3.trans (le_of_eq ?_)
      rw [mul_add, mul_div_cancel₀ _ hn0.ne']
      ring) hs
  rw [SS_add, SS_mul, SS_mul] at h2
  refine h2.trans (add_le_add_left ?_ _)
  have := al_le (n := n) s
  have h4 : 0 ≤ (n : ℝ) * (zz M s * Real.exp (κ * DD A s)) := by
    have := hs.zz_ge; positivity
  nlinarith

/-! ### The squares -/

lemma FF_le_DD {ι : Type*} [Fintype ι] (A : Fin n → Finset (Fin M)) (s : ι → Walker) :
    FF A s ≤ DD A s := by
  refine sum_le_sum fun j _ => ?_
  have h1 := cj_nonneg A j
  have h2 := cj_le_one A j
  nlinarith

lemma FF_fresh {ι : Type*} [Fintype ι] {A : Fin n → Finset (Fin M)} {s : ι → Walker} {j : Fin n}
    (hj : j ∉ slots n s) : FF (update A j univ) s = FF A s - cj A j ^ 2 := by
  unfold FF
  rw [← add_sum_erase _ _ (mem_compl.2 hj), ← add_sum_erase _ (fun j => cj A j ^ 2) (mem_compl.2 hj),
    cj_univ]
  have : ∑ x ∈ (slots n s)ᶜ.erase j, cj (update A j univ) x ^ 2 =
      ∑ x ∈ (slots n s)ᶜ.erase j, cj A x ^ 2 :=
    sum_congr rfl fun k hk => by rw [cj_update_ne A _ (ne_of_mem_erase hk)]
  rw [this]; ring

lemma FF_hop {ι : Type*} [Fintype ι] (hnM : n ≤ M) (hι : 2 * (Fintype.card ι + 1) ≤ n)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (out : ℤ → Bool)
    {a : ι} {b : Bool} {A' : Fin n → Finset (Fin M)} {z : ℕ} (hl : Leaf' (s a).loc b A A' z) :
    FF (update A' (slot n (s a).loc) univ) (mv out (slot n (s a).loc) (sg b * z) s) ≤
      FF A s + 4 * (1 + D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') *
        D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' / n := by
  have hM := M_pos' (M := M)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set j := slot n (s a).loc with hj
  set jl := slot n ((s a).loc + sg b * z) with hjl
  set d := D (insert jl (slots n s)) A' with hd
  have hd0 : 0 ≤ d := D_nonneg _ _
  have h1 : FF (update A' j univ) (mv out j (sg b * z) s) ≤ ∑ i ∈ (insert jl (slots n s))ᶜ, cj A' i ^ 2 := by
    have h1 : FF (update A' j univ) (mv out j (sg b * z) s) =
        ∑ i ∈ (slots n (mv out j (sg b * z) s))ᶜ.erase j, cj A' i ^ 2 := by
      unfold FF
      by_cases hm : j ∈ (slots n (mv out j (sg b * z) s))ᶜ
      · rw [← add_sum_erase _ _ hm, cj_univ]
        rw [zero_pow (by norm_num), zero_add]
        exact sum_congr rfl fun k hk => by rw [cj_update_ne A' _ (ne_of_mem_erase hk)]
      · rw [erase_eq_of_notMem hm]
        exact sum_congr rfl fun k hk => by rw [cj_update_ne A' _ (ne_of_mem_of_not_mem hk hm)]
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => sq_nonneg _
    intro i hi
    rw [mem_erase, mem_compl] at hi
    rw [mem_compl, mem_insert, not_or]
    obtain ⟨h2, h3⟩ := hi
    constructor
    · rintro rfl
      apply h3
      rw [mem_slots]
      refine ⟨a, ?_⟩
      simp [mv, Walker.go, ← hj, ← hjl]
    · intro h4
      apply h3
      rw [mem_slots] at h4 ⊢
      obtain ⟨a', ha'⟩ := h4
      refine ⟨a', ?_⟩
      have : slot n (s a').loc ≠ j := by rw [ha']; exact h2
      simp only [mv, ite_eq_right this]
      exact ha'
  have h2 : ∀ i ∈ (insert jl (slots n s))ᶜ, cj A' i ^ 2 ≤ cj A i ^ 2 + 4 * (1 + d) / n * cj A' i := by
    intro i hi
    rw [mem_compl, mem_insert, not_or] at hi
    have h3 := hl.card_le hi.1
    have h4 := cj_nonneg A i
    have h5 : cj A i ≤ cj A' i := cj_mono (hl.sub i)
    have h6 : cj A' i - cj A i = ((A i \ A' i).card : ℝ) / M := by
      unfold cj
      rw [card_sdiff_of_subset (hl.sub i), Nat.cast_sub (card_le_card (hl.sub i))]
      ring
    have h7 : ((A i \ A' i).card : ℝ) / M ≤ 2 * (1 + d) / n := by
      have h8 := hop_len hnM hι hl.toLeaf
      change (z : ℝ) / M ≤ 1 + 2 * d at h8
      have h9 : ((A i \ A' i).card : ℝ) ≤ z / n + 1 := by
        refine (Nat.cast_le.2 h3).trans ?_
        push_cast
        have : ((z / n : ℕ) : ℝ) ≤ z / n := Nat.cast_div_le
        linarith
      have h10 : (1 : ℝ) / M ≤ 1 / n := by
        have : (n : ℝ) ≤ M := by exact_mod_cast hnM
        gcongr
      calc ((A i \ A' i).card : ℝ) / M ≤ (z / n + 1) / M := by gcongr
        _ = z / M * (1 / n) + 1 / M := by field_simp
        _ ≤ (1 + 2 * d) * (1 / n) + 1 / n := by gcongr
        _ = _ := by ring
    have h8 : cj A' i ≤ cj A i + 2 * (1 + d) / n := by linarith
    have h9 : 0 ≤ cj A' i := cj_nonneg _ _
    have h11 : 4 * (1 + d) / (n : ℝ) = 2 * (2 * (1 + d) / n) := by ring
    rw [h11]
    nlinarith
  refine h1.trans ((sum_le_sum h2).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  change _ + 4 * (1 + d) / n * d ≤ _
  have h3 : ∑ i ∈ (insert jl (slots n s))ᶜ, cj A i ^ 2 ≤ FF A s :=
    sum_le_sum_of_subset_of_nonneg (compl_subset_compl.2 (subset_insert _ _)) fun _ _ _ => sq_nonneg _
  have h4 : 4 * (1 + d) / (n : ℝ) * d = 4 * (1 + d) * d / n := by ring
  linarith

/-- Arithmetic for the next lemma. -/
lemma zz_FF_aux {Z F Z' F' k e m : ℝ} (hZ : 1 ≤ Z) (hF' : 0 ≤ F') (hm : 1 ≤ m)
    (hy1 : 1 ≤ k * e) (h8 : Z' ≤ Z + 4 * (k * e)) (h9 : F' ≤ F + 4 * (k * e) ^ 2 / m)
    (h10 : F ≤ k * e) :
    Z' * F' ≤ Z * F + (4 * k ^ 2 / m * Z * e ^ 2 + 20 * k ^ 3 * e ^ 3) := by
  set y := k * e with hy
  have hm0 : 0 < m := by linarith
  have h11 : 4 * y ^ 2 / m ≤ 4 * y ^ 2 := div_le_self (by positivity) hm
  have h12 : 4 * y * (F + 4 * y ^ 2 / m) ≤ 20 * y ^ 3 := by
    have h13 : F + 4 * y ^ 2 / m ≤ 5 * y ^ 2 := by nlinarith
    calc _ ≤ 4 * y * (5 * y ^ 2) := by gcongr
      _ = _ := by ring
  have e4 : 20 * y ^ 3 = 20 * k ^ 3 * e ^ 3 := by rw [hy]; ring
  calc _ ≤ (Z + 4 * y) * (F + 4 * y ^ 2 / m) := mul_le_mul h8 h9 hF' (by positivity)
    _ = Z * F + (4 * k ^ 2 / m * Z * e ^ 2 + 4 * y * (F + 4 * y ^ 2 / m)) := by rw [hy]; ring
    _ ≤ _ := by linarith

lemma T_zz_FF {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) (hn : 8 ≤ n) (hnM : n ≤ M) (o : Way)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    T o (fun A s => zz M s * FF A s) A s ≤ zz M s * FF A s + (- (zz M s * FF A s) +
      (24 * (1 + 1 / κ) ^ 2 / n * (zz M s * Real.exp (2 * κ * DD A s)) +
        120 * (1 + 1 / κ) ^ 3 * Real.exp (3 * κ * DD A s))) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hz := hs.zz_ge
  have hF := FF_nonneg A s
  set k := 1 + 1 / κ with hk
  have hk1 : 1 ≤ k := by rw [hk]; have : 0 < 1 / κ := by positivity
                         linarith
  set v := zz M s * FF A s + (4 * k ^ 2 / n * zz M s * (2 * Real.exp (2 * κ * DD A s)) +
    20 * k ^ 3 * (2 * Real.exp (3 * κ * DD A s))) with hv
  refine (T_le (u := fun j => zz M s * FF A s - zz M s * cj A j ^ 2) (v := v) o
    (fun j hj => by rw [FF_fresh hj]; linarith) fun a => ?_).trans ?_
  · refine o.sum_le fun b => ?_
    refine (hopE_mono' (G := fun A' z => zz M s * FF A s +
      (4 * k ^ 2 / n * zz M s * Real.exp (2 * κ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A') +
        20 * k ^ 3 * Real.exp (3 * κ * D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A')))
      (by omega) hs.ok.ne (hs.ok.occ a) fun A' z hl => ?_).trans ?_
    · have h3 := (abs_le.1 (zz_hop hn hnM o hl.toLeaf)).2
      have h4 := FF_hop hnM (by simpa using hn) o hl
      have h5 : DD A s ≤ _ := hl.toLeaf.D_ge (slots n s)
      have h6 := FF_le_DD A s
      set d := D (insert (slot n ((s a).loc + sg b * z)) (slots n s)) A' with hd
      have hd0 : 0 ≤ d := D_nonneg _ _
      set e := Real.exp (κ * d) with he
      have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
      have h7 : 1 + d ≤ k * e := one_add_le_fx h0 hd0
      have e2 : Real.exp (2 * κ * d) = e ^ 2 := by rw [he, ← Real.exp_nat_mul]; push_cast; ring_nf
      have e3 : Real.exp (3 * κ * d) = e ^ 3 := by rw [he, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [e2, e3]
      have hk0 : 0 ≤ k := by linarith
      clear_value e k d
      clear hv
      refine zz_FF_aux hz (FF_nonneg _ _) hn1 (by linarith) (by linarith) (h4.trans ?_) (by linarith)
      have : 4 * (1 + d) * d ≤ 4 * (k * e) ^ 2 := by nlinarith
      gcongr
    · rw [hopE_add, hopE_const, hopE_add, hopE_mul, hopE_mul, hv]
      have h3 := hopE_exp (θ := 2 * κ) (by positivity) (by linarith) (s a).loc b (slots n s) A
      have h4 := hopE_exp (θ := 3 * κ) (by positivity) (by linarith) (s a).loc b (slots n s) A
      have h5 : 0 ≤ 4 * k ^ 2 / n * zz M s := by positivity
      have h6 : 0 ≤ 20 * k ^ 3 := by positivity
      have h7 := mul_le_mul_of_nonneg_left h3 h5
      have h8 := mul_le_mul_of_nonneg_left h4 h6
      unfold DD
      linarith
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl_slots, ← mul_sum]
    change ((n - ((slots n s).card : ℝ)) * (zz M s * FF A s) - zz M s * FF A s + _) / _ ≤ _
    have h3 : ((slots n s).card : ℝ) ≤ 3 := by exact_mod_cast card_slots_le s
    have e : zz M s * FF A s + (- (zz M s * FF A s) +
      (24 * k ^ 2 / n * (zz M s * Real.exp (2 * κ * DD A s)) +
        120 * k ^ 3 * Real.exp (3 * κ * DD A s))) / n = (n * (zz M s * FF A s) + (- (zz M s * FF A s) +
      (24 * k ^ 2 / n * (zz M s * Real.exp (2 * κ * DD A s)) +
        120 * k ^ 3 * Real.exp (3 * κ * DD A s)))) / n := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    set q := 4 * k ^ 2 / n * zz M s * (2 * Real.exp (2 * κ * DD A s)) +
      20 * k ^ 3 * (2 * Real.exp (3 * κ * DD A s)) with hq
    have hq0 : 0 ≤ q := by positivity
    have h4 : ((slots n s).card : ℝ) * q ≤ 3 * q := by gcongr
    have h5 : 3 * q = 24 * k ^ 2 / n * (zz M s * Real.exp (2 * κ * DD A s)) +
        120 * k ^ 3 * Real.exp (3 * κ * DD A s) := by rw [hq]; ring
    rw [hv]
    linarith

lemma SS_zz_FF {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) (hn : 8 ≤ n) (hnM : n ≤ M) (W : ℕ) (o : Way)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    SS o W (fun _ A s => zz M s * FF A s) A s ≤ n * (zz M s * FF A s) +
      (24 * (1 + 1 / κ) ^ 2 / n * SS o W (fun _ A s => zz M s * Real.exp (2 * κ * DD A s)) A s +
        120 * (1 + 1 / κ) ^ 3 * SS o W (fun _ A s => Real.exp (3 * κ * DD A s)) A s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := lyap_split (by omega) W o (fun _ A s => n * (zz M s * FF A s))
    (fun _ A s => zz M s * FF A s) (fun t A s =>
      (fun _ A s => 24 * (1 + 1 / κ) ^ 2 / n * (zz M s * Real.exp (2 * κ * DD A s))) t A s +
      (fun _ A s => 120 * (1 + 1 / κ) ^ 3 * Real.exp (3 * κ * DD A s)) t A s)
    (fun _ A s h _ => by have := h.zz_ge; have := FF_nonneg A s; positivity)
    (fun t _ A s h _ => by
      refine (T_al_le (by omega) _ (B := fun A s => n * (zz M s * FF A s))
        (fun A s h => by have := h.zz_ge; have := FF_nonneg A s; positivity) h).trans ?_
      rw [T_mul]
      have h3 := mul_le_mul_of_nonneg_left (T_zz_FF h0 h1 hn hnM (o.at t) h) hn0.le
      refine h3.trans (le_of_eq ?_)
      rw [mul_add, mul_div_cancel₀ _ hn0.ne']
      ring) hs
  rw [SS_add, SS_mul, SS_mul] at h2
  refine h2.trans (add_le_add_left ?_ _)
  have := al_le (n := n) s
  have h4 : 0 ≤ (n : ℝ) * (zz M s * FF A s) := by
    have := hs.zz_ge; have := FF_nonneg A s; positivity
  nlinarith

end

end Coin
