import conjectures.queue_by_stack.Step10
import conjectures.queue_by_stack.Blueprint

/-!
# Section 4, instance facts: the labellings `A, P, U, V, F` and `(A, D), (P, D), (U, D)`

Nesting, sizes of classes, and numbers of values, from
`Constraints` (the graph half of the written proof, constraint 2) and the arithmetic of prefixes.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace S4a2

open Step10

/-- `n / 2^(m-k) = n / 2^(m-j) / 2^(j-k)` for `k ≤ j ≤ m`. -/
private theorem div_pow_split (n : ℕ) {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ m) :
    n / 2 ^ (m - k) = n / 2 ^ (m - j) / 2 ^ (j - k) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- A class of `Y_j` has at most `2^(m-j)` points. -/
private theorem card_Yb_fibre_le (Y : Pt m → ℕ) (hY : Function.Injective Y) (j : ℕ)
    (x : Pt m) : (univ.filter fun y => Yb Y j y = Yb Y j x).card ≤ 2 ^ (m - j) := by
  set M := 2 ^ (m - j) with hM
  set q := Yb Y j x
  have hMpos : 0 < M := by positivity
  have h := Finset.card_le_card_of_injOn (s := univ.filter fun y => Yb Y j y = q)
    (t := Finset.Ico (q * M) (q * M + M)) Y
    (by
      intro y hy
      have hq' : Yb Y j y = q := by simpa using hy
      have hq : Y y / M = q := hq'
      rw [coe_Ico, Set.mem_Ico, ← hq]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hMpos⟩)
    (fun a _ b _ hab => hY hab)
  simpa using h

/-- Copied from `S3c1`: `(s - y).val = (s.val + (2^m - y.val)) mod 2^m`. -/
private theorem val_refl (s y : Pt m) :
    (refl s y).val = (s.val + (2 ^ m - y.val)) % 2 ^ m := by
  have hy : y.val ≤ 2 ^ m := (ZMod.val_lt y).le
  have : refl s y = (((s.val + (2 ^ m - y.val)) : ℕ) : Pt m) := by
    unfold refl
    rw [Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  rw [this, ZMod.val_natCast]

private theorem Xb_refl {a : ℕ} (ha : a ≤ m) (s y : Pt m) :
    Xb a (refl s y) = (s.val + (2 ^ m - y.val)) / 2 ^ (m - a) % 2 ^ a := by
  have hn : 2 ^ (m - a) * 2 ^ a = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel ha]
  have h := Nat.mod_mul_right_div_self (s.val + (2 ^ m - y.val)) (2 ^ (m - a)) (2 ^ a)
  rw [hn] at h
  unfold Xb
  rw [val_refl, h]

private theorem div_sub_cases {σ i W : ℕ} (hW : 0 < W) (hi : i < W) (hiσ : i ≤ σ) :
    (σ - i) / W = σ / W ∨ (σ - i) / W = σ / W - 1 := by
  have h1 : (σ - i) / W ≤ σ / W := Nat.div_le_div_right (Nat.sub_le _ _)
  have h2 : σ / W ≤ (σ - i) / W + 1 := by
    rw [← Nat.add_div_right _ hW]
    exact Nat.div_le_div_right (by omega)
  generalize (σ - i) / W = p at *
  generalize σ / W = q at *
  omega

private theorem fibre_val {a : ℕ} (ha : a ≤ m) (s x y : Pt m)
    (hy : Xb a y = Xb a x) {w σ : ℕ} (hw_def : w = 2 ^ (m - a))
    (hσ : σ = s.val + (2 ^ m - x.val / w * w)) :
    y.val % w < w ∧ y.val % w ≤ σ ∧
      Xb a (refl s y) = (σ - y.val % w) / 2 ^ (m - a) % 2 ^ a := by
  subst hσ hw_def
  set w := 2 ^ (m - a)
  have hw : 0 < w := by positivity
  have hyv : y.val / w = x.val / w := hy
  have hylt : y.val < 2 ^ m := ZMod.val_lt y
  have hdec := Nat.div_add_mod y.val w
  rw [hyv] at hdec
  refine ⟨Nat.mod_lt _ hw, ?_, ?_⟩
  · have : x.val / w * w = w * (x.val / w) := Nat.mul_comm _ _
    omega
  · rw [Xb_refl ha]
    congr 2
    have : x.val / w * w = w * (x.val / w) := Nat.mul_comm _ _
    omega

theorem Yb_mono (Y : Pt m → ℕ) (j : ℕ) {x y : Pt m} (h : Y x ≤ Y y) : Yb Y j x ≤ Yb Y j y := by
  unfold Yb
  exact Nat.div_le_div_right h

theorem nested_A (Y : Pt m → ℕ) (a j : ℕ) : Nested Y (labA (m := m) a) (labAY Y a j) := by
  refine ⟨fun x y h => ?_, fun x y z hW hV h1 h2 => ?_⟩
  · simp only [labAY, labA, Prod.mk.injEq] at h ⊢
    exact h.1
  · simp only [labAY, labA, Prod.mk.injEq] at hW hV ⊢
    refine ⟨hW, le_antisymm ?_ (Yb_mono Y j h1)⟩
    rw [hV.2]
    exact Yb_mono Y j h2

theorem nested_AD {K : ℕ} (Y : Pt m → ℕ) (a j : ℕ) (s : Pt m) (Cs : Pt m → Fin K) :
    Nested Y (labAD a s Cs) (labAYD Y a j s Cs) := by
  refine ⟨fun x y h => ?_, fun x y z hW hV h1 h2 => ?_⟩
  · simp only [labAYD, labAD, labAY, labD, Prod.mk.injEq] at h ⊢
    exact ⟨h.1.1, h.2⟩
  · simp only [labAYD, labAD, labAY, labD, Prod.mk.injEq] at hW hV ⊢
    refine ⟨⟨hW.1, le_antisymm ?_ (Yb_mono Y j h1)⟩, hW.2⟩
    rw [hV.1.2]
    exact Yb_mono Y j h2

/-- A finer prefix level determines a coarser one. -/
theorem labAY_refine (Y : Pt m → ℕ) (a : ℕ) {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ m)
    {x y : Pt m} (h : labAY Y a j' x = labAY Y a j' y) : labAY Y a j x = labAY Y a j y := by
  simp only [labAY, Prod.mk.injEq] at h ⊢
  refine ⟨h.1, ?_⟩
  unfold Yb at h ⊢
  rw [div_pow_split (Y x) hjj' hj', div_pow_split (Y y) hjj' hj', h.2]

theorem labAYD_refine {K : ℕ} (Y : Pt m → ℕ) (a : ℕ) {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ m)
    (s : Pt m) (Cs : Pt m → Fin K) {x y : Pt m}
    (h : labAYD Y a j' s Cs x = labAYD Y a j' s Cs y) :
    labAYD Y a j s Cs x = labAYD Y a j s Cs y := by
  simp only [labAYD, Prod.mk.injEq] at h ⊢
  exact ⟨labAY_refine Y a hjj' hj' h.1, h.2⟩

/-- A class of `(X_a, Y_j)` lies in one class of `Y_j`, which has `2^(m-j)` ranks. -/
theorem fibreCard_labAY_le (Y : Pt m → ℕ) (hY : Function.Injective Y) (a j : ℕ) (x : Pt m) :
    fibreCard (labAY Y a j) x ≤ 2 ^ (m - j) := by
  refine le_trans (Finset.card_le_card ?_) (card_Yb_fibre_le Y hY j x)
  intro y hy
  simp only [mem_filter, mem_univ, true_and, labAY, Prod.mk.injEq] at hy ⊢
  exact hy.2

theorem fibreCard_labAYD_le {K : ℕ} (Y : Pt m → ℕ) (hY : Function.Injective Y) (a j : ℕ)
    (s : Pt m) (Cs : Pt m → Fin K) (x : Pt m) :
    fibreCard (labAYD Y a j s Cs) x ≤ 2 ^ (m - j) := by
  refine le_trans (Finset.card_le_card ?_) (card_Yb_fibre_le Y hY j x)
  intro y hy
  simp only [mem_filter, mem_univ, true_and, labAYD, labAY, Prod.mk.injEq] at hy ⊢
  exact hy.1.2

theorem card_image_labA_le (a : ℕ) (ha : a ≤ m) :
    (univ.image (labA (m := m) a)).card ≤ 2 ^ a := by
  have hsub : univ.image (labA (m := m) a) ⊆ range (2 ^ a) := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨x, rfl⟩ := hv
    rw [mem_range]
    unfold labA Xb
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le ha]
    exact ZMod.val_lt x
  exact (card_le_card hsub).trans (by simp)

/-- Constraint 2 of section 2: `(X_j, Y_j)` takes at most `2 K 2^j` values, and
`(X_a, Y_j)` is a function of it. -/
theorem card_image_labAY_le {K : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin K} (hC : QueueByStack.Constraints m K S Y C)
    (a j : ℕ) (haj : a ≤ j) (hj : j ≤ m) :
    (univ.image (labAY Y a j)).card ≤ 2 * K * 2 ^ j := by
  have heq : univ.image (labAY Y a j) =
      (univ.image fun x : Pt m => (x.val / 2 ^ (m - j), Y x / 2 ^ (m - j))).image
        (fun p : ℕ × ℕ => (p.1 / 2 ^ (j - a), p.2)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp, labAY, Xb, Yb]
    rw [div_pow_split x.val haj hj]
  rw [heq]
  exact (Finset.card_image_le).trans (hC.support j hj)

/-- On a class of `X_a` (an aligned arc of `2^(m-a)` residues), `X_a ∘ R_s` takes at most two
values. -/
theorem refl_two (a : ℕ) (ha : a ≤ m) (s x : Pt m) :
    ((univ.filter fun y => Xb a y = Xb a x).image fun y => Xb a (refl s y)).card ≤ 2 := by
  set w := 2 ^ (m - a) with hw_def
  set σ := s.val + (2 ^ m - x.val / w * w) with hσ
  have hW : 0 < w := by positivity
  have hsub : ((univ.filter fun y => Xb a y = Xb a x).image fun y => Xb a (refl s y)) ⊆
      {σ / w % 2 ^ a, (σ / w - 1) % 2 ^ a} := by
    intro v hv
    simp only [mem_image, mem_filter, mem_univ, true_and] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨h1, h2, h3⟩ := fibre_val ha s x y hy hw_def hσ
    rw [h3]
    rcases div_sub_cases hW h1 h2 with h | h <;> rw [h] <;> simp
  exact (card_le_card hsub).trans (card_insert_le _ _)

theorem card_image_labAYD_le {K : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin K} (hC : QueueByStack.Constraints m K S Y C)
    (a j : ℕ) (haj : a ≤ j) (hj : j ≤ m) (s : Pt m) (Cs : Pt m → Fin K) :
    (univ.image (labAYD Y a j s Cs)).card ≤ 2 * K * 2 ^ j * (2 * K) := by
  have ha : a ≤ m := haj.trans hj
  set T : ℕ × ℕ → Finset ℕ := fun p =>
    (univ.filter fun y : Pt m => Xb a y = p.1).image fun y => Xb a (refl s y) with hT
  have hsub : univ.image (labAYD Y a j s Cs) ⊆
      (univ.image (labAY Y a j)).biUnion fun p => ({p} : Finset (ℕ × ℕ)) ×ˢ ((univ : Finset (Fin K)) ×ˢ T p) := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨x, rfl⟩ := hv
    rw [mem_biUnion]
    refine ⟨labAY Y a j x, mem_image_of_mem _ (mem_univ _), ?_⟩
    simp only [labAYD, labD, mem_product, mem_singleton, mem_univ, true_and, hT, mem_image,
      mem_filter]
    exact ⟨x, rfl, rfl⟩
  have hTcard : ∀ p ∈ univ.image (labAY Y a j),
      (({p} : Finset (ℕ × ℕ)) ×ˢ ((univ : Finset (Fin K)) ×ˢ T p)).card ≤ 2 * K := by
    intro p hp
    simp only [mem_image, mem_univ, true_and] at hp
    obtain ⟨x, rfl⟩ := hp
    rw [card_product, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
    have h2 : (T (labAY Y a j x)).card ≤ 2 := refl_two a ha s x
    calc K * (T (labAY Y a j x)).card ≤ K * 2 := Nat.mul_le_mul_left _ h2
      _ = 2 * K := Nat.mul_comm _ _
  calc (univ.image (labAYD Y a j s Cs)).card
      ≤ ((univ.image (labAY Y a j)).biUnion
          fun p => ({p} : Finset (ℕ × ℕ)) ×ˢ ((univ : Finset (Fin K)) ×ˢ T p)).card := card_le_card hsub
    _ ≤ ∑ p ∈ univ.image (labAY Y a j), (({p} : Finset (ℕ × ℕ)) ×ˢ ((univ : Finset (Fin K)) ×ˢ T p)).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ univ.image (labAY Y a j), 2 * K := sum_le_sum hTcard
    _ = (univ.image (labAY Y a j)).card * (2 * K) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * K * 2 ^ j * (2 * K) :=
        Nat.mul_le_mul_right _ (card_image_labAY_le hC a j haj hj)

end S4a2

end

end QueueByStack.Analysis
