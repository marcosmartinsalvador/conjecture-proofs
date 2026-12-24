import conjectures.hibbard_deletion_coin.Occup

/-! One update changes the expected later place of `V` by little: its variance is of order `1/n`,
and the true rule differs from the fair one only at contacts. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma pow_le_fx {θ : ℝ} (h0 : 0 < θ) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    (1 + d) ^ (k + 1) ≤ (1 + (k + 1) / θ) ^ (k + 1) * Real.exp (θ * d) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 := one_add_le_fx (θ := θ / (k + 1)) (by positivity) hd
  have h2 : (1 + d) ^ (k + 1) ≤ ((1 + 1 / (θ / (k + 1))) * Real.exp (θ / (k + 1) * d)) ^ (k + 1) :=
    pow_le_pow_left₀ (by linarith) h1 _
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  · congr 1; field_simp
  · push_cast; field_simp

/-- A fresh key changes an average only by the part of the key that was known. -/
lemma refresh {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin n → Fin M) → ℝ} {s : ι → Walker}
    {x K : ℝ} (hK : 0 ≤ K) (h : ∀ A : Fin n → Finset (Fin M), Ok A s → |cav A G - x| ≤ K * (2 + DD A s))
    {A : Fin n → Finset (Fin M)} (hA : Ok A s) {j : Fin n} (hj : j ∉ slots n s) :
    |cav (update A j univ) G - cav A G| ≤ cj A j * (K * (5 + 2 * DD A s)) := by
  have hM := M_pos' (M := M)
  have hc0 := cj_nonneg A j
  have hc2 := cj_le_one A j
  have hD := DD_nonneg A s
  by_cases hu : A j = univ
  · have : update A j univ = A := by rw [← hu]; simp
    rw [this, sub_self, abs_zero]; positivity
  have hj' : ¬ ∃ a, slot n (s a).loc = j := fun h => hj (mem_slots.2 h)
  set A1 := update A j univ with hA1
  have hs := cav_split (A := A1) (i := j) (by simp [hA1]) (B := A j) (by simp [hA1]) G
  have e1 : update A1 j (A j) = A := by simp [hA1]
  have e2 : A1 j = univ := by simp [hA1]
  rw [e1, e2, card_univ, Fintype.card_fin] at hs
  have hA2' : update A1 j (univ \ A j) = update A j (univ \ A j) := by simp [hA1]
  rw [hA2'] at hs
  set A2 := update A j (univ \ A j) with hA2
  have hc1 : (univ \ A j).Nonempty := by
    rw [sdiff_nonempty]; intro hh; exact hu (univ_subset_iff.1 hh)
  have hcard : ((univ \ A j).card : ℝ) = M - (A j).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub]
    exact (card_le_univ _).trans_eq (Fintype.card_fin M)
  rw [hcard] at hs
  have hc3 : ((A j).card : ℝ) = M * (1 - cj A j) := by unfold cj; field_simp; ring
  rw [hc3] at hs
  have hs' : cav A1 G = (1 - cj A j) * cav A G + cj A j * cav A2 G := by
    have : (M : ℝ) * cav A1 G = M * ((1 - cj A j) * cav A G + cj A j * cav A2 G) := by
      rw [hs]; ring
    exact mul_left_cancel₀ hM.ne' this
  have ho : Ok A2 s := by
    refine ⟨fun i => ?_, fun a => ?_⟩
    · by_cases hi : i = j
      · subst hi; simpa [hA2] using hc1
      · rw [hA2, update_of_ne hi]; exact hA.ne i
    · rw [hA2, update_of_ne (fun hh => hj' ⟨a, hh⟩)]; exact hA.occ a
  have hD2 : DD A2 s ≤ DD A s + 1 := by
    unfold DD
    rw [hA2, D_update A _ hj]
    have : (0 : ℝ) ≤ ((univ \ A j).card : ℝ) / M := by positivity
    linarith
  have h1 := h A hA
  have h2 := h A2 ho
  have h3 : cav A1 G - cav A G = cj A j * (cav A2 G - cav A G) := by rw [hs']; ring
  rw [h3, abs_mul, abs_of_nonneg hc0]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have h4 : K * (2 + DD A2 s) ≤ K * (3 + DD A s) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith

/-- The expected place of `V` after `r` fair updates. -/
noncomputable def XX (out : ℤ → Bool) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) :
    ℝ := E out r (fun _ s => ((s 1).loc : ℝ) / M) A s

lemma XX_zero {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : Ok A s) (out : ℤ → Bool) :
    XX out 0 A s = (s 1).loc / M := by
  unfold XX; rw [E_zero, cav_const h.ne]

lemma XX_near (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : Ok A s) :
    |XX out r A s - (s 1).loc / M| ≤ 1000000 * (2 + DD A s) := by
  have h1 := drift hn hnM out r (h.comp fun _ : Unit => (1 : Fin 2))
  have h2 : E out r locF A (s ∘ fun _ : Unit => (1 : Fin 2)) = XX out r A s :=
    (E_comp out r locF (fun _ : Unit => (1 : Fin 2)) A s).symm
  rw [h2] at h1
  have h3 : DD A (s ∘ fun _ : Unit => (1 : Fin 2)) ≤ DD A s + 1 := by
    unfold DD
    have h4 : slots n (s ∘ fun _ : Unit => (1 : Fin 2)) ⊆ slots n s := by
      intro j hj; obtain ⟨a, ha⟩ := mem_slots.1 hj; exact mem_slots.2 ⟨1, ha⟩
    have h5 := D_split _ _ h4 A
    have h6 : ((slots n s).card : ℝ) ≤ 2 := by
      have := card_slots_le (n := n) s
      simp only [Fintype.card_fin] at this; exact_mod_cast this
    have h7 : (1 : ℝ) ≤ (slots n (s ∘ fun _ : Unit => (1 : Fin 2))).card := by
      have : 0 < (slots n (s ∘ fun _ : Unit => (1 : Fin 2))).card :=
        card_pos.2 ⟨_, mem_slots.2 ⟨(), rfl⟩⟩
      exact_mod_cast this
    linarith
  refine h1.trans ?_
  linarith

/-- The way of a walker in one update. -/
lemma way_g {ι : Type*} [Fintype ι] [DecidableEq ι] {A A3 : Fin n → Finset (Fin M)} (hn : 2 * (Fintype.card ι + 3) ≤ n) (hnM : n ≤ M) (tr : Bool)
    (out : ℤ → Bool) {u v : ι} (e : Bool) {s : ι → Walker} (hw : Wf s) (a : ι) (b : Bool)
    {zp zm zv : ℕ} (hl : L3 (s a).loc (s v).loc e A A3 zp zm zv) (i : ι) :
    let s' := stt tr out u v e (slot n (s a).loc) b zp zm zv s
    |((s' i).loc : ℝ) / M - (s i).loc / M| ≤ 1 + 2 * D3 A3 s (s a).loc (s v).loc e zp zm zv ∧
    (s' i).rest = (if (s i).live then (s' i).loc else (s i).rest) := by
  intro s'
  have hM := M_pos' (M := M)
  obtain ⟨h2, h3, h4⟩ := hl.len (s := s) hnM hn
  have h0 := D3_nonneg A3 s (s a).loc (s v).loc e zp zm zv
  have key : ∀ (b' : Bool) (z : ℕ), (z : ℝ) / M ≤ 1 + 2 * D3 A3 s (s a).loc (s v).loc e zp zm zv →
      |((((s i).loc + sg b' * z : ℤ) : ℝ)) / M - (s i).loc / M| ≤
        1 + 2 * D3 A3 s (s a).loc (s v).loc e zp zm zv := by
    intro b' z hz
    push_cast
    rw [add_div, add_sub_cancel_left, mul_div_assoc, abs_mul, abs_sg, one_mul, abs_of_nonneg
      (by positivity)]
    exact hz
  rcases stt_cases tr out u v e (slot n (s a).loc) b zp zm zv s i with
    ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, -, -, -, -, h1⟩
  · change s' i = s i at h1
    rw [h1, sub_self, abs_zero]
    refine ⟨by linarith, ?_⟩
    split_ifs with h5
    · exact hw i h5
    · rfl
  · change s' i = _ at h1
    rw [h1]; exact ⟨key e zp h2, rfl⟩
  · change s' i = _ at h1
    rw [h1]; exact ⟨key (!e) zm h3, rfl⟩
  · change s' i = _ at h1
    rw [h1]; exact ⟨key e zv h4, rfl⟩

/-- The variance of `F` in one update of the true rule. -/
noncomputable def vr (out : ℤ → Bool) (e : Bool)
    (F : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  TT 1 1 true out 0 1 e (fun A s => F A s ^ 2) A s - TT 1 1 true out 0 1 e F A s ^ 2

lemma vr_eq (out : ℤ → Bool) (e : Bool)
    (F : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) (q : ℝ) :
    TT 1 1 true out 0 1 e (fun A s => (F A s - q) ^ 2) A s =
      vr out e F A s + (TT 1 1 true out 0 1 e F A s - q) ^ 2 := by
  have h1 : (fun (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) => (F A s - q) ^ 2) =
      fun A s => (fun A s => F A s ^ 2) A s + (fun A s => (-(2 * q)) * F A s + (fun _ _ => q ^ 2) A s) A s := by
    funext A s; ring
  rw [h1, TT_add, TT_add, TT_mul, TT_const]
  unfold vr; ring

lemma vr_nonneg (hn : 3 ≤ n) (out : ℤ → Bool) {e : Bool}
    (F : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) : 0 ≤ vr out e F A s := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  obtain ⟨q, hq⟩ : ∃ q, q = TT 1 1 true out 0 1 e F A s := ⟨_, rfl⟩
  have h1 := vr_eq out e F A s q
  rw [← hq, sub_self] at h1
  have h2 : 0 ≤ TT 1 1 true out 0 1 e (fun A s => (F A s - q) ^ 2) A s :=
    TT_nonneg (by omega) zero_le_one zero_le_one hcl (fun _ _ _ => sq_nonneg _) h
  rw [h1] at h2
  linarith

/-- The difference of the later places, against what is known after the update. -/
lemma XX_step (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℕ) {e : Bool} (tr tr' : Bool)
    {A A3 : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) (a : Fin 2) (b : Bool)
    {zp zm zv : ℕ} (hl : L3 (s a).loc (s 1).loc e A A3 zp zm zv) :
    |XX out r (update A3 (slot n (s a).loc) univ) (stt tr out 0 1 e (slot n (s a).loc) b zp zm zv s)
      - XX out r A s| ≤ 10 ^ 8 * (1 + D3 A3 s (s a).loc (s 1).loc e zp zm zv) ∧
    |XX out r (update A3 (slot n (s a).loc) univ) (stt tr out 0 1 e (slot n (s a).loc) b zp zm zv s)
      - XX out r (update A3 (slot n (s a).loc) univ)
        (stt tr' out 0 1 e (slot n (s a).loc) b zp zm zv s)| ≤
      10 ^ 8 * (1 + D3 A3 s (s a).loc (s 1).loc e zp zm zv) := by
  have h0 := D3_nonneg A3 s (s a).loc (s 1).loc e zp zm zv
  have h1 := fun t => XX_near hn hnM out r (h.ok.stt (by omega) t out (u := 0) b hl)
  have h2 := fun t => (way_g (u := 0) (by simp; omega) hnM t out e h.wf a b hl 1).1
  have h3 := fun t => (DD_stt (A3 := A3) h.ok t out 0 1 a e b zp zm zv).2
  have h4 := XX_near hn hnM out r h.ok
  have h5 := DD_le_after h.ok tr out 0 1 a e b zp zm zv hl
  have h1a := h1 tr; have h1b := h1 tr'; have h2a := h2 tr; have h2b := h2 tr'
  have h3a := h3 tr; have h3b := h3 tr'
  clear h1 h2 h3
  simp only [abs_le] at *
  constructor <;> constructor <;> linarith [h1a.1, h1a.2, h1b.1, h1b.2, h2a.1, h2a.2, h2b.1, h2b.2,
    h4.1, h4.2]

/-- The constant of the variance. -/
noncomputable def Cvr (θ : ℝ) : ℝ := (10 ^ 13 + 10 ^ 18) * (1 + 3 / θ) ^ 3

set_option maxHeartbeats 1000000 in
/-- **One update changes the expected later place by little.** -/
lemma vr_XX (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℕ) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1 / 2) {e : Bool} {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker}
    (h : PC 0 1 e A s) : vr out e (XX out r) A s ≤ Cvr θ * fx θ A s / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : 2 ≤ n := by omega
  have hD := DD_nonneg A s
  have h2 := vr_eq out e (XX (n := n) (M := M) out r) A s (XX out r A s)
  have h3 : vr out e (XX out r) A s ≤
      TT 1 1 true out 0 1 e (fun A' s' => (XX out r A' s' - XX out r A s) ^ 2) A s := by
    rw [h2]; linarith [sq_nonneg (TT 1 1 true out 0 1 e (XX out r) A s - XX out r A s)]
  refine h3.trans ?_
  set K : ℝ := (1 + 3 / θ) ^ 3 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by have : 0 ≤ 3 / θ := by positivity
                                      linarith)
  have hp3 : ∀ {d : ℝ}, 0 ≤ d → (1 + d) ^ 3 ≤ K * Real.exp (θ * d) := by
    intro d hd
    have := pow_le_fx h0 hd 2
    norm_num at this
    exact this
  have h4 : ∀ {d : ℝ}, 0 ≤ d → (1 + d) ^ 2 ≤ K * Real.exp (θ * d) := by
    intro d hd
    refine le_trans ?_ (hp3 hd)
    nlinarith [sq_nonneg (1 + d)]
  refine (TT_le (κ0 := 1) (κ1 := 1)
    (w := fun j => cj A j * (25 * 10 ^ 12 * (1 + DD A s) ^ 2)) (x := 8 * 10 ^ 16 * K * fx θ A s)
    ?_ ?_).trans ?_
  · intro j hj
    have h5 := refresh (G := fun c => ((Q out)^[r] fun _ s => ((s 1).loc : ℝ) / M) c s) (s := s)
      (x := (s 1).loc / M) (K := 1000000) (by norm_num)
      (fun A' hA' => XX_near hn hnM out r hA') h.ok hj
    change |XX out r (update A j univ) s - XX out r A s| ≤ _ at h5
    have hc0 := cj_nonneg A j
    have hc1 := cj_le_one A j
    have h6 : (XX out r (update A j univ) s - XX out r A s) ^ 2 ≤
        (cj A j * (1000000 * (5 + 2 * DD A s))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [one_mul]
    refine h6.trans ?_
    have h7 : (1000000 * (5 + 2 * DD A s)) ^ 2 ≤ 25 * 10 ^ 12 * (1 + DD A s) ^ 2 := by nlinarith
    calc (cj A j * (1000000 * (5 + 2 * DD A s))) ^ 2
        = cj A j * (cj A j * (1000000 * (5 + 2 * DD A s)) ^ 2) := by ring
      _ ≤ cj A j * (1 * (25 * 10 ^ 12 * (1 + DD A s) ^ 2)) := by gcongr
      _ = _ := by ring
  · intro a
    have h5 := rv_exp h0.le h1 hn2 (s := s) (x := (s a).loc) (y := (s 1).loc) (e := e) h.ok.ne
      (h.ok.occ a)
    have h6 : rv (s a).loc (s 1).loc e A (fun A3 zp zm zv =>
        10 ^ 16 * K * Real.exp (θ * D3 A3 s (s a).loc (s 1).loc e zp zm zv)) ≤
        8 * 10 ^ 16 * K * fx θ A s := by
      rw [rv_mul]
      have : 0 ≤ 10 ^ 16 * K := by positivity
      have := mul_le_mul_of_nonneg_left h5 this
      unfold fx; linarith
    refine le_trans (rv_mono hn2 h.ok.ne (h.ok.occ a) (h.ok.occ 1) fun A3 zp zm zv hl => ?_) h6
    have h7 := fun b => (XX_step hn hnM out r true true h a b hl).1
    have hd := D3_nonneg A3 s (s a).loc (s 1).loc e zp zm zv
    have h8 := h4 hd
    have h9 : ∀ b, (XX out r (update A3 (slot n (s a).loc) univ)
        (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) - XX out r A s) ^ 2 ≤
        10 ^ 16 * K * Real.exp (θ * D3 A3 s (s a).loc (s 1).loc e zp zm zv) := by
      intro b
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (h7 b) 2).trans ?_
      rw [mul_pow]
      linarith
    simp only [ite_self, one_mul]
    rw [Fintype.sum_bool]
    linarith [h9 true, h9 false]
  · rw [← sum_mul]
    have h5 : ∑ i ∈ (slots n s)ᶜ, cj A i = DD A s := rfl
    rw [h5]
    have h6 : ((slots n s).card : ℝ) ≤ 2 := by
      have := card_slots_le (n := n) s
      simp only [Fintype.card_fin] at this; exact_mod_cast this
    have h7 := hp3 hD
    have h8 : DD A s * (25 * 10 ^ 12 * (1 + DD A s) ^ 2) ≤ 25 * 10 ^ 12 * (1 + DD A s) ^ 3 := by
      nlinarith [sq_nonneg (1 + DD A s)]
    have h9 : 0 ≤ 8 * 10 ^ 16 * K * fx θ A s := by have := fx_pos θ A s; positivity
    have h10 : 0 ≤ K * fx θ A s := by have := fx_pos θ A s; positivity
    have h11 : K * Real.exp (θ * DD A s) = K * fx θ A s := rfl
    unfold Cvr
    rw [← hK]
    gcongr
    nlinarith

end Coin
