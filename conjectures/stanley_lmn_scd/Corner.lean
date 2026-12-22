import conjectures.stanley_lmn_scd.Fill

/-!
# The tokens fill the corner, all even matchings stay available
-/

namespace StanleyLmn

open Finset

variable {f : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the data of the filling: places `δ` in the corner, waiting places `w` -/
structure Dat (f Z H1 H2 : ℕ) (δ w : ι → Fin (f + 2) → ℕ) : Prop where
  inj : Function.Injective δ
  mono : ∀ o, Monotone (δ o)
  down : ∀ o y, Monotone y → y ≤ δ o → ∃ o', δ o' = y
  le : ∀ o a, δ o a ≤ Z
  winj : Function.Injective w
  wmono : ∀ o, Monotone (w o)
  w0 : ∀ o, w o 0 = Z + 1
  w1 : ∀ o o', w o 1 = w o' 1 → o = o'
  ws2 : ∀ o, w o (s2 f) = H2
  wsL : ∀ o, w o (sL f) = H1
  h12 : H2 + 2 ≤ H1
  hZ : Z + 1 < H1

theorem sum_lt_of {t y : Fin (f + 2) → ℕ} (h : ∀ a, t a ≤ y a) {b : Fin (f + 2)} (hb : t b < y b) :
    ∑ a, t a < ∑ a, y a := sum_lt_sum (fun a _ => h a) ⟨b, mem_univ _, hb⟩

/-- the configuration with `t` already filled -/
def et (δ w : ι → Fin (f + 2) → ℕ) (t : Finset ι) : ι → Fin (f + 2) → ℕ := fun o => if o ∈ t then δ o else w o

theorem fill_step {Z H1 H2 : ℕ} {δ w : ι → Fin (f + 2) → ℕ} (hD : Dat f Z H1 H2 δ w) (hf : 2 ≤ f)
    {t : Finset ι} {o : ι} (ho : o ∉ t) (h1 : ∀ x ∈ t, ∑ a, δ x a ≤ ∑ a, δ o a)
    (h2 : ∀ x ∈ t, ∀ y, y ∉ t → ∑ a, δ x a ≤ ∑ a, δ y a)
    {S : Set (Equiv.Perm ι)} (hS : S.Nonempty) {y : Fin (f + 2) → ℕ} {j : Fin (f + 2)}
    (hy : Bt (δ o) (w o) y j) (hj : δ o j < y j)
    (hG : Gd (Function.update (et δ w t) o y) (Function.update (et δ w t) o y) S) :
    Gd (Function.update (et δ w t) o (dn y j)) (Function.update (et δ w t) o (dn y j)) S := by
  have hzw : ∀ x x' a, δ x a < w x' a := fun x x' a => by
    have b1 := hD.le x a
    have b2 := hD.wmono x' (Fin.zero_le a)
    rw [hD.w0] at b2; omega
  have hle : ∀ a, δ o a ≤ y a := by
    intro a
    rcases lt_trichotomy a j with h | h | h
    · exact (hy.1 a h).ge
    · rw [h]; exact hj.le
    · rw [hy.2.1 a h]; exact (hzw _ _ _).le
  have hy' : Bt (δ o) (w o) (dn y j) j := by
    refine ⟨fun k hk => by rw [dn_ne _ hk.ne]; exact hy.1 k hk, fun k hk => by rw [dn_ne _ hk.ne']; exact hy.2.1 k hk,
      by rw [dn_self]; omega, by rw [dn_self]; have := hy.2.2.2; omega⟩
  have hle' : ∀ a, δ o a ≤ dn y j a := by
    intro a
    rcases lt_trichotomy a j with h | h | h
    · exact (hy'.1 a h).ge
    · rw [h]; exact hy'.2.2.1
    · rw [hy'.2.1 a h]; exact (hzw _ _ _).le
  have hydn : dn y j ≤ y := by
    intro a
    by_cases h : a = j
    · rw [h, dn_self]; exact Nat.sub_le _ _
    · rw [dn_ne _ h]
  have hsum : ∑ a, y a = (∑ a, dn y j a) + 1 := by
    rw [← sum_ad (dn y j) j, ad_dn (by omega)]
  have ym : Monotone y := bt_mono (fun k => (hzw _ _ k).le) (hD.mono o) (hD.wmono o) hy
  have ym' : Monotone (dn y j) := bt_mono (fun k => (hzw _ _ k).le) (hD.mono o) (hD.wmono o) hy'
  -- values
  have lt0 : (0 : Fin (f + 2)) < s2 f := show 0 < f by omega
  have lt0L : (0 : Fin (f + 2)) < sL f := lt0.trans s2_lt
  have ys2 : y (s2 f) ≤ H2 := by
    rcases lt_trichotomy (s2 f) j with h | h | h
    · rw [hy.1 _ h, ← hD.ws2 o]; exact (hzw _ _ _).le
    · rw [h]; have := hy.2.2.2; rw [← h, hD.ws2] at this; rw [← h]; exact this
    · rw [hy.2.1 _ h, hD.ws2]
  have ysL : j ≠ sL f → y (sL f) = H1 := fun h => by
    rw [hy.2.1 _ (lt_of_le_of_ne (Fin.le_last j) h), hD.wsL]
  have y0 : j ≠ 0 → y 0 = δ o 0 := fun h => hy.1 _ (Fin.pos_iff_ne_zero.2 h)
  have e : ∀ (z : Fin (f + 2) → ℕ) x, x ≠ o → Function.update (et δ w t) o z x = et δ w t x := fun z x h =>
    Function.update_of_ne h _ _
  have e0 : ∀ z, Function.update (et δ w t) o z o = z := fun z => Function.update_self _ _ _
  have et1 : ∀ x ∈ t, et δ w t x = δ x := fun x hx => by simp [et, hx]
  have et2 : ∀ x, x ∉ t → et δ w t x = w x := fun x hx => by simp [et, hx]
  -- a place `≥ y` is not filled
  have nof : ∀ x ∈ t, ¬ ∀ a, y a ≤ δ x a := by
    intro x hx h
    have b1 := sum_lt_of hle hj
    have b2 : ∑ a, y a ≤ ∑ a, δ x a := sum_le_sum fun a _ => h a
    have b3 := h1 x hx
    omega
  -- members of the first configuration
  have memC : ∀ z, z ∈ univ.image (Function.update (et δ w t) o y) → z = y ∨ (∃ x ∈ t, z = δ x) ∨
      ∃ x, x ≠ o ∧ z = w x := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    by_cases hx : x = o
    · left; rw [hx, e0]
    · right
      rw [e y x hx]
      by_cases hxt : x ∈ t
      · left; exact ⟨x, hxt, et1 x hxt⟩
      · right; exact ⟨x, hx, et2 x hxt⟩
  have hinj : Function.Injective (Function.update (et δ w t) o (dn y j)) := by
    have key : ∀ x, x ≠ o → et δ w t x ≠ dn y j := by
      intro x hx he
      by_cases hxt : x ∈ t
      · rw [et1 x hxt] at he
        have b1 : ∑ a, δ o a ≤ ∑ a, δ x a := by rw [he]; exact sum_le_sum fun a _ => hle' a
        have b2 := (sum_eq_sum_iff_of_le (s := univ) fun a _ => hle' a).1 (by rw [← he]; exact le_antisymm b1 (h1 x hxt))
        exact hx (hD.inj (he.trans (funext fun a => (b2 a (mem_univ a)).symm)))
      · rw [et2 x hxt] at he
        by_cases hj0 : j = 0
        · have h10 : (1 : Fin (f + 2)) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            simp at this
          have := congrFun he 1
          rw [dn_ne _ (by rw [hj0]; exact h10), hy.2.1 1 (by rw [hj0]; exact Fin.pos_iff_ne_zero.2 h10)] at this
          exact hx (hD.w1 _ _ this)
        · have := congrFun he 0
          rw [dn_ne _ (Ne.symm hj0), y0 hj0] at this
          exact absurd this (hzw _ _ _).ne'
    intro x x' h
    by_cases hx : x = o <;> by_cases hx' : x' = o
    · rw [hx, hx']
    · rw [hx, e0, e _ x' hx'] at h; exact absurd h.symm (key x' hx')
    · rw [hx', e0, e _ x hx] at h; exact absurd h (key x hx)
    · rw [e _ x hx, e _ x' hx'] at h
      by_cases a1 : x ∈ t <;> by_cases a2 : x' ∈ t
      · rw [et1 x a1, et1 x' a2] at h; exact hD.inj h
      · rw [et1 x a1, et2 x' a2] at h; exact absurd (congrFun h 0) (hzw _ _ _).ne
      · rw [et2 x a1, et1 x' a2] at h; exact absurd (congrFun h 0) (hzw _ _ _).ne'
      · rw [et2 x a1, et2 x' a2] at h; exact hD.winj h
  have hmon : ∀ z, Monotone z → ∀ x, Monotone (Function.update (et δ w t) o z x) := by
    intro z hz x
    by_cases hx : x = o
    · rw [hx, e0]; exact hz
    · rw [e _ x hx]
      by_cases a1 : x ∈ t
      · rw [et1 x a1]; exact hD.mono x
      · rw [et2 x a1]; exact hD.wmono x
  have hmv : Mv (Function.update (et δ w t) o y) (Function.update (et δ w t) o (dn y j)) := by
    intro x
    by_cases hx : x = o
    · rw [hx, e0, e0]; exact ⟨hydn, hsum.le⟩
    · rw [e _ x hx, e _ x hx]; exact ⟨le_rfl, Nat.le_succ _⟩
  have h2L : y (s2 f) < y (sL f) := by
    by_cases hjL : j = sL f
    · rw [hy.1 _ (hjL ▸ s2_lt)]
      have b1 : δ o (s2 f) ≤ δ o (sL f) := hD.mono o (Fin.le_last _)
      rw [hjL] at hj; omega
    · rw [ysL hjL]; have := hD.h12; omega
  have cases3 : ∀ a : Fin (f + 2), a < s2 f ∨ a = s2 f ∨ a = sL f := by
    intro a
    rcases lt_trichotomy a (s2 f) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      apply Fin.ext
      have h3 : f < a.val := h
      have := a.isLt
      show a.val = f + 1; omega
  have hCL : CL1 f (univ.image (Function.update (et δ w t) o y))
      (univ.image (Function.update (et δ w t) o (dn y j))) := by
    refine ⟨⟨y, dn y j, ?_, ?_, h2L, ?_, ?_⟩, ?_⟩
    · intro z hz hne
      obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      have hx : x ≠ o := fun h => hne (by rw [h, e0])
      exact mem_image.2 ⟨x, mem_univ _, by rw [e _ x hx, e _ x hx]⟩
    · intro z hz hne
      obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      have hx : x ≠ o := fun h => hne (by rw [h, e0])
      exact mem_image.2 ⟨x, mem_univ _, by rw [e _ x hx, e _ x hx]⟩
    · intro z hz hh
      rcases memC z hz with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact le_rfl
      · by_contra hcon
        refine nof x hx fun a => ?_
        rcases (Fin.le_last a).eq_or_lt with h | h
        · rw [h]; exact (not_le.1 hcon).le
        · exact (hh a h).ge
      · by_cases hj0 : j = 0
        · rw [ysL (by rw [hj0]; exact lt0L.ne), hD.wsL]
        · have := hh 0 lt0L
          rw [y0 hj0] at this
          exact absurd this (hzw _ _ _).ne'
    · intro z hz hh hh2
      rcases memC z hz with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · omega
      · by_contra hcon
        refine nof x hx fun a => ?_
        rcases cases3 a with h | h | h
        · exact (hh a h).ge
        · rw [h, hh2]; exact Nat.le_succ _
        · rw [h]; exact not_lt.1 hcon
      · by_cases hj0 : j = 0
        · rw [hy.2.1 _ (by rw [hj0]; exact lt0), hD.ws2, hD.ws2] at hh2
          omega
        · have := hh 0 lt0
          rw [y0 hj0] at this
          exact absurd this (hzw _ _ _).ne'
    · intro p hp hpD hpC
      have caseH : p (sL f) + 1 = H1 → p (s2 f) ≤ H2 → (p 0 = Z + 1 ∨ j ≠ sL f) → p (s2 f) < p (sL f) ∧
          ad p (s2 f) ∉ univ.image (Function.update (et δ w t) o y) := by
        intro a1 a2 a3
        have h12 := hD.h12
        refine ⟨by omega, fun h => ?_⟩
        have b1 : ad p (s2 f) (sL f) = p (sL f) := ad_ne _ s2_lt.ne'
        have b0 : ad p (s2 f) 0 = p 0 := ad_ne _ lt0.ne
        rcases memC _ h with h | ⟨x, hx, h⟩ | ⟨x, hx, h⟩
        · rw [h] at b1 b0
          by_cases hjL : j = sL f
          · have a4 := a3.resolve_right (not_not.2 hjL)
            rw [y0 (by rw [hjL]; exact lt0L.ne')] at b0
            have := hD.le o 0; omega
          · rw [ysL hjL] at b1; omega
        · rw [h] at b1
          have := hD.le x (sL f)
          have := hD.hZ
          omega
        · rw [h, hD.wsL] at b1; omega
      rcases memC _ hpC with h | ⟨x, hx, h⟩ | ⟨x, hx, h⟩
      · have hp' : p = dn y (sL f) := by rw [← h, dn_ad]
        by_cases hjL : j = sL f
        · exfalso
          refine hpD (mem_image.2 ⟨o, mem_univ _, ?_⟩)
          rw [e0, hp', hjL]
        · have b1 := congrFun h (sL f)
          have b2 := congrFun h (s2 f)
          rw [ad_self, ysL hjL] at b1
          rw [ad_ne _ s2_lt.ne] at b2
          exact caseH b1 (by omega) (Or.inr hjL)
      · exfalso
        obtain ⟨x', hx'⟩ := hD.down x p hp (h ▸ le_ad p (sL f))
        have hs := sum_ad p (sL f)
        rw [h] at hs
        have hx't : x' ∈ t := by
          by_contra hcon
          have := h2 x hx x' hcon
          rw [hx'] at this; omega
        have hne : x' ≠ o := fun h => ho (h ▸ hx't)
        exact hpD (mem_image.2 ⟨x', mem_univ _, by rw [e _ x' hne, et1 x' hx't, hx']⟩)
      · have b1 := congrFun h (sL f)
        have b2 := congrFun h (s2 f)
        have b3 := congrFun h 0
        rw [ad_self, hD.wsL] at b1
        rw [ad_ne _ s2_lt.ne, hD.ws2] at b2
        rw [ad_ne _ lt0L.ne, hD.w0] at b3
        exact caseH b1 b2.le (Or.inl b3)
  exact gd_step1 hf hS hG hinj hinj (hmon _ ym) (hmon _ ym) (hmon _ ym') (hmon _ ym') hmv hmv hCL hCL

/-- one token goes all the way -/
theorem fill_one {Z H1 H2 : ℕ} {δ w : ι → Fin (f + 2) → ℕ} (hD : Dat f Z H1 H2 δ w) (hf : 2 ≤ f)
    {t : Finset ι} {o : ι} (ho : o ∉ t) (h1 : ∀ x ∈ t, ∑ a, δ x a ≤ ∑ a, δ o a)
    (h2 : ∀ x ∈ t, ∀ y, y ∉ t → ∑ a, δ x a ≤ ∑ a, δ y a)
    {S : Set (Equiv.Perm ι)} (hS : S.Nonempty) (T : ℕ) : ∀ (y : Fin (f + 2) → ℕ) (j : Fin (f + 2)),
    Bt (δ o) (w o) y j → ∑ a, y a ≤ (∑ a, δ o a) + T →
    Gd (Function.update (et δ w t) o y) (Function.update (et δ w t) o y) S →
    Gd (Function.update (et δ w t) o (δ o)) (Function.update (et δ w t) o (δ o)) S := by
  have hzw : ∀ a, δ o a < w o a := fun a => by
    have b1 := hD.le o a
    have b2 := hD.wmono o (Fin.zero_le a)
    rw [hD.w0] at b2; omega
  have hle : ∀ (y : Fin (f + 2) → ℕ) (j : Fin (f + 2)), Bt (δ o) (w o) y j → ∀ a, δ o a ≤ y a := by
    intro y j hy a
    rcases lt_trichotomy a j with h | h | h
    · exact (hy.1 a h).ge
    · rw [h]; exact hy.2.2.1
    · rw [hy.2.1 a h]; exact (hzw _).le
  induction T with
  | zero =>
    intro y j hy hT hG
    have b2 := (sum_eq_sum_iff_of_le (s := univ) fun a _ => hle y j hy a).1
      (le_antisymm (sum_le_sum fun a _ => hle y j hy a) hT)
    have : y = δ o := funext fun a => (b2 a (mem_univ a)).symm
    rwa [this] at hG
  | succ T ih =>
    intro y j hy hT hG
    by_cases hne : y = δ o
    · rwa [hne] at hG
    obtain ⟨j, hy, hj⟩ := bt_norm hzw hy hne
    have hsum : ∑ a, y a = (∑ a, dn y j a) + 1 := by
      rw [← sum_ad (dn y j) j, ad_dn (by omega)]
    refine ih (dn y j) j ⟨fun k hk => by rw [dn_ne _ hk.ne]; exact hy.1 k hk,
      fun k hk => by rw [dn_ne _ hk.ne']; exact hy.2.1 k hk,
      by rw [dn_self]; omega, by rw [dn_self]; have := hy.2.2.2; omega⟩ (by omega)
      (fill_step hD hf ho h1 h2 hS hy hj hG)

/-- **All tokens in the corner.** -/
theorem fill_all {Z H1 H2 : ℕ} {δ w : ι → Fin (f + 2) → ℕ} (hD : Dat f Z H1 H2 δ w) (hf : 2 ≤ f)
    {S : Set (Equiv.Perm ι)} (hS : S.Nonempty) (h : Gd w w S) : Gd δ δ S := by
  have key : ∀ t : Finset ι, (∀ x ∈ t, ∀ y, y ∉ t → ∑ a, δ x a ≤ ∑ a, δ y a) → Gd (et δ w t) (et δ w t) S := by
    intro t
    refine Finset.induction_on_max_value (fun o => ∑ a, δ o a) t ?_ ?_
    · intro _
      have : et δ w ∅ = w := by funext o; simp [et]
      rwa [this]
    · intro o t ho hmax ih hcl
      have hcl' : ∀ x ∈ t, ∀ y, y ∉ t → ∑ a, δ x a ≤ ∑ a, δ y a := by
        intro x hx y hy
        by_cases hyo : y = o
        · rw [hyo]; exact hmax x hx
        · exact hcl x (mem_insert_of_mem hx) y (by simp [hyo, hy])
      have h0 := ih hcl'
      have e1 : Function.update (et δ w t) o (w o) = et δ w t := by
        have : et δ w t o = w o := by simp [et, ho]
        rw [← this, Function.update_eq_self]
      have e2 : Function.update (et δ w t) o (δ o) = et δ w (insert o t) := by
        funext x
        by_cases hx : x = o
        · rw [hx, Function.update_self]; simp [et]
        · rw [Function.update_of_ne hx]; simp [et, hx]
      rw [← e2]
      have hle : ∀ a, δ o a ≤ w o a := fun a => by
        have b1 := hD.le o a
        have b2 := hD.wmono o (Fin.zero_le a)
        rw [hD.w0] at b2; omega
      refine fill_one hD hf ho hmax hcl' hS (∑ a, w o a) (w o) 0
        ⟨fun k hk => absurd hk (not_lt.2 (Fin.zero_le k)), fun _ _ => rfl, hle 0, le_rfl⟩ (Nat.le_add_left _ _) ?_
      rw [e1]; exact h0
  have := key univ fun _ _ y hy => absurd (mem_univ y) hy
  have e : et δ w univ = δ := by funext o; simp [et]
  rwa [e] at this

/-- **The corner with all even matchings.** -/
theorem corner (f : ℕ) (hf : 2 ≤ f) {q : ℕ} (δ : Fin q → Fin (f + 2) → ℕ) (hi : Function.Injective δ)
    (hm : ∀ o, Monotone (δ o)) (hd : ∀ o y, Monotone y → y ≤ δ o → ∃ o', δ o' = y) :
    Gd δ δ ((alternatingGroup (Fin q) : Subgroup (Equiv.Perm (Fin q))) : Set (Equiv.Perm (Fin q))) := by
  obtain ⟨M, hM⟩ := alt_all f hf q
  set Z := ∑ o, ∑ a, δ o a with hZ
  have hle : ∀ o a, δ o a ≤ Z := fun o a =>
    (single_le_sum (f := fun a => δ o a) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans
      (single_le_sum (f := fun o => ∑ a, δ o a) (fun _ _ => Nat.zero_le _) (mem_univ o))
  obtain ⟨B0, hB0⟩ := hM (Z + 1 + q)
  set B := B0 + (Z + 1 + q) with hB
  have hV : Vl (Z + 1 + q) (fun _ : Fin q => Z + 1) (fun o : Fin q => Z + 1 + o.val) :=
    ⟨fun o => by omega, fun o => by have := o.isLt; omega, fun o o' _ h => Fin.ext (by omega)⟩
  have hVB : Vl B (fun _ : Fin q => Z + 1) (fun o : Fin q => Z + 1 + o.val) :=
    ⟨hV.le, fun o => (hV.bd o).trans (by omega), hV.inj⟩
  set w := cf f B (B + (M + 2)) (B + (M + 2) + 2) (fun _ : Fin q => Z + 1) (fun o : Fin q => Z + 1 + o.val) with hw
  have hp : ∀ o, Pl f M (B + (M + 2)) (B + (M + 2) + 2) (w o) := fun o => cf_pl hf le_rfl (by omega) hVB o
  have hG := hB0 B (by omega) (B + (M + 2)) le_rfl (B + (M + 2) + 2) (by omega) _ _ hV w (cf_inj hV) hp
  refine fill_all (Z := Z) (H1 := B + (M + 2) + 2) (H2 := B + (M + 2)) (w := w) ?_ hf
    ⟨1, Subgroup.one_mem _⟩ hG
  refine ⟨hi, hm, hd, hle, cf_inj hV, fun o => (hp o).1, fun o => ?_, fun o o' h => ?_, fun o => (hp o).2.2.1,
    fun o => (hp o).2.2.2, le_rfl, by omega⟩
  · simp [hw, cf, pt]
  · have : Z + 1 + o.val = Z + 1 + o'.val := by simpa [hw, cf, pt] using h
    exact Fin.ext (by omega)

end StanleyLmn
