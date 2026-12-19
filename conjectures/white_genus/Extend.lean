import conjectures.white_genus.Tight

/-!
# Two more rows (PROOF.md, section 1: the diamond sum with a quadrangular `K_{4,s}`)

For `m + n` even and any rotation system of `K_{l,m,n}` there is one of `K_{l+2,m,n}` with
exactly `m + n` more faces. Keep a vertex `X` of part 0, add a copy `I` of it and a reversed
copy `J`. Colour the neighbours of `X` alternately along the cyclic order around `X`
(possible because their number is even). Around a neighbour of the first colour replace `X`
by `I, J, X`; around a neighbour of the second colour replace `X` by `X, J, I`. The old faces
survive (with `I` in place of `X` at every second corner), and there are `m + n` new
quadrangles, one through each dart into `J`.
-/

open Function

namespace WhiteGenus

variable {l m n : ℕ}

theorem ext_iter {α β : Type} (f : α → α) (g : β → β) (e : α → β) (P : α → Prop)
    (hP : ∀ z, P z → P (f z)) (h : ∀ z, P z → g (e z) = e (f z)) :
    ∀ (i : ℕ) (z : α), P z → g^[i] (e z) = e (f^[i] z) := by
  intro i
  induction i with
  | zero => intro z _; rfl
  | succ i ih =>
    intro z hz
    rw [iterate_succ_apply, iterate_succ_apply, h z hz, ih (f z) (hP z hz)]

def ext_emb : V l m n → V (l + 2) m n
  | .inl a => .inl (Fin.castAdd 2 a)
  | .inr y => .inr y

def ext_I : V (l + 2) m n := .inl ⟨l, by omega⟩
def ext_J : V (l + 2) m n := .inl ⟨l + 1, by omega⟩

theorem ext_part_emb (u : V l m n) : part (ext_emb u) = part u := by
  rcases u with a | y | y <;> rfl

theorem ext_emb_inj : Injective (ext_emb (l := l) (m := m) (n := n)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [ext_emb]

theorem ext_I_ne_emb (u : V l m n) : ext_I ≠ ext_emb u := by
  cases u <;> simp [ext_emb, ext_I, Fin.ext_iff]; omega

theorem ext_J_ne_emb (u : V l m n) : ext_J ≠ ext_emb u := by
  cases u <;> simp [ext_emb, ext_J, Fin.ext_iff]; omega

theorem ext_J_ne_I : (ext_J : V (l + 2) m n) ≠ ext_I := by
  simp [ext_I, ext_J]

theorem ext_cases (u : V (l + 2) m n) : (∃ a, u = ext_emb a) ∨ u = ext_I ∨ u = ext_J := by
  rcases u with a | y
  · by_cases h : a.val < l
    · exact Or.inl ⟨.inl ⟨a.val, h⟩, by simp [ext_emb]⟩
    · by_cases h' : a.val = l
      · exact Or.inr (Or.inl (by simp [ext_I, Fin.ext_iff, h']))
      · exact Or.inr (Or.inr (by simp [ext_J, Fin.ext_iff]; omega))
  · exact Or.inl ⟨.inr y, rfl⟩

theorem ext_part_I : part (ext_I : V (l + 2) m n) = 0 := rfl
theorem ext_part_J : part (ext_J : V (l + 2) m n) = 0 := rfl

theorem ext_part_inr {l m n : ℕ} (y : Fin m ⊕ Fin n) : part (Sum.inr y : V l m n) ≠ 0 := by
  cases y <;> simp [part]

theorem ext_sym {l m n : ℕ} (w : V l m n) (h : part w ≠ 0) : ∃ y, w = .inr y := by
  rcases w with a | y
  · exact absurd rfl h
  · exact ⟨y, rfl⟩

section construction

variable (R : Rot l m n) (x0 : Fin l) (c : Fin m ⊕ Fin n → Bool)

def ext_ρ (y : Fin m ⊕ Fin n) : Fin m ⊕ Fin n :=
  match R.rot (.inl x0) (.inr y) with
  | .inr z => z
  | .inl _ => y

theorem ext_rotX (y : Fin m ⊕ Fin n) : R.rot (.inl x0) (.inr y) = .inr (ext_ρ R x0 y) := by
  have h := R.nbr (.inl x0) (.inr y) (ext_part_inr y)
  unfold ext_ρ
  generalize R.rot (.inl x0) (.inr y) = w at h ⊢
  rcases w with a | z
  · exact absurd rfl h
  · rfl

theorem ext_ρ_inj : Injective (ext_ρ R x0) := by
  intro y y' h
  have := rot_inj R (.inl x0) (u := .inr y) (u' := .inr y') (ext_part_inr y) (ext_part_inr y')
    (by rw [ext_rotX, ext_rotX, h])
  exact Sum.inr_injective this

theorem ext_ρ_bij : Bijective (ext_ρ R x0) := Finite.injective_iff_bijective.mp (ext_ρ_inj R x0)

noncomputable def ext_ρi : Fin m ⊕ Fin n → Fin m ⊕ Fin n :=
  (Equiv.ofBijective _ (ext_ρ_bij R x0)).symm

theorem ext_ρ_ρi (y : Fin m ⊕ Fin n) : ext_ρ R x0 (ext_ρi R x0 y) = y :=
  (Equiv.ofBijective _ (ext_ρ_bij R x0)).apply_symm_apply y

theorem ext_ρi_ρ (y : Fin m ⊕ Fin n) : ext_ρi R x0 (ext_ρ R x0 y) = y :=
  (Equiv.ofBijective _ (ext_ρ_bij R x0)).symm_apply_apply y

theorem ext_iterX (i : ℕ) (y : Fin m ⊕ Fin n) :
    (R.rot (.inl x0))^[i] (.inr y) = .inr ((ext_ρ R x0)^[i] y) :=
  ext_iter (ext_ρ R x0) (R.rot (.inl x0)) Sum.inr (fun _ => True) (fun _ _ => trivial)
    (fun z _ => ext_rotX R x0 z) i y trivial

theorem ext_reach (y y' : Fin m ⊕ Fin n) : ∃ i, (ext_ρ R x0)^[i] y = y' := by
  obtain ⟨i, hi⟩ := R.cyc (.inl x0) (.inr y) (.inr y') (ext_part_inr y) (ext_part_inr y')
  rw [ext_iterX] at hi
  exact ⟨i, Sum.inr_injective hi⟩

theorem ext_par (hs : (m + n) % 2 = 0) (y0 : Fin m ⊕ Fin n) {i j : ℕ}
    (h : (ext_ρ R x0)^[i] y0 = (ext_ρ R x0)^[j] y0) : i % 2 = j % 2 := by
  set f := ext_ρ R x0
  obtain ⟨k, hk, hkp⟩ := exists_period (ext_ρ_inj R x0) y0
  have hp : 0 < minimalPeriod f y0 := IsPeriodicPt.minimalPeriod_pos hk hkp
  set p := minimalPeriod f y0
  have hcard : p = m + n := by
    have h1 : (Finset.range p).image (fun i => f^[i] y0) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro y
      obtain ⟨i, hi⟩ := ext_reach R x0 y0 y
      rw [Finset.mem_image]
      exact ⟨i % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), by rw [iterate_mod_minimalPeriod_eq, hi]⟩
    have h2 : ((Finset.range p).image (fun i => f^[i] y0)).card = p := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp ha)
        (Finset.mem_range.mp hb)).mp hab
    rw [h1, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h2
    exact h2.symm
  rw [← iterate_mod_minimalPeriod_eq (n := i), ← iterate_mod_minimalPeriod_eq (n := j)] at h
  have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)).mp h
  have h2 : 2 ∣ p := by omega
  rw [← Nat.mod_mod_of_dvd i h2, ← Nat.mod_mod_of_dvd j h2, this]

theorem ext_colour (hs : (m + n) % 2 = 0) (hm : 1 ≤ m) :
    ∃ c : Fin m ⊕ Fin n → Bool, ∀ y, c (ext_ρ R x0 y) = !c y := by
  classical
  let y0 : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
  let idx : Fin m ⊕ Fin n → ℕ := fun y => Nat.find (ext_reach R x0 y0 y)
  refine ⟨fun y => decide (idx y % 2 = 1), fun y => ?_⟩
  have h1 : (ext_ρ R x0)^[idx y] y0 = y := Nat.find_spec (ext_reach R x0 y0 y)
  have h2 : (ext_ρ R x0)^[idx (ext_ρ R x0 y)] y0 = ext_ρ R x0 y :=
    Nat.find_spec (ext_reach R x0 y0 (ext_ρ R x0 y))
  have h3 : (ext_ρ R x0)^[idx y + 1] y0 = ext_ρ R x0 y := by
    rw [iterate_succ_apply', h1]
  have := ext_par R x0 hs y0 (h2.trans h3.symm)
  by_cases h : idx y % 2 = 1
  · have : idx (ext_ρ R x0 y) % 2 = 0 := by omega
    simp [this, h]
  · have : idx (ext_ρ R x0 y) % 2 = 1 := by omega
    simp [this, h]


theorem ext_other (hn : 1 ≤ n) (hm : 1 ≤ m) (x : Fin m ⊕ Fin n) :
    ∃ y : Fin m ⊕ Fin n, part (Sum.inr y : V l m n) ≠ part (Sum.inr x : V l m n) := by
  rcases x with x | x
  · exact ⟨.inr ⟨0, hn⟩, by simp [part]⟩
  · exact ⟨.inl ⟨0, hm⟩, by simp [part]⟩

theorem ext_q_ne (hn : 1 ≤ n) (hm : 1 ≤ m) (x : Fin m ⊕ Fin n) :
    R.rot (.inr x) (.inl x0) ≠ .inl x0 := by
  obtain ⟨y, hy⟩ := ext_other (l := l) hn hm x
  exact rot_ne R (.inr x) (u := .inl x0) (w := .inr y) (Ne.symm (ext_part_inr x)) hy (by simp)

theorem ext_pred (hn : 1 ≤ n) (hm : 1 ≤ m) (x : Fin m ⊕ Fin n) :
    ∃ p, part p ≠ part (Sum.inr x : V l m n) ∧ R.rot (.inr x) p = .inl x0 := by
  have h0 : part (Sum.inl x0 : V l m n) ≠ part (Sum.inr x : V l m n) := Ne.symm (ext_part_inr x)
  have hq := R.nbr (.inr x) (.inl x0) h0
  obtain ⟨i, hi⟩ := R.cyc (.inr x) _ _ hq h0
  have hcl : ∀ j, part ((R.rot (.inr x))^[j] (R.rot (.inr x) (.inl x0))) ≠ part (Sum.inr x : V l m n) := by
    intro j
    induction j with
    | zero => exact hq
    | succ j ih => rw [iterate_succ_apply']; exact R.nbr _ _ ih
  cases i with
  | zero => exact absurd hi (ext_q_ne R x0 hn hm x)
  | succ i =>
    rw [iterate_succ_apply'] at hi
    exact ⟨_, hcl i, hi⟩

def ext_q (x : Fin m ⊕ Fin n) : V l m n := R.rot (.inr x) (.inl x0)

def ext_base (x : Fin m ⊕ Fin n) (u : V l m n) : V (l + 2) m n :=
  if c x = false ∧ R.rot (.inr x) u = .inl x0 then ext_I else ext_emb (R.rot (.inr x) u)

def ext_rotS (x : Fin m ⊕ Fin n) (u : V (l + 2) m n) : V (l + 2) m n :=
  match u with
  | .inr y => ext_base R x0 c x (.inr y)
  | .inl a =>
    if h : a.val < l then
      (if (⟨a.val, h⟩ : Fin l) = x0 then (if c x then ext_J else ext_emb (ext_q R x0 x))
       else ext_base R x0 c x (.inl ⟨a.val, h⟩))
    else if a.val = l then (if c x then ext_emb (ext_q R x0 x) else ext_J)
    else (if c x then ext_I else ext_emb (.inl x0))

noncomputable def ext_rot0 (a : Fin (l + 2)) (u : V (l + 2) m n) : V (l + 2) m n :=
  match u with
  | .inl _ => u
  | .inr y =>
    if h : a.val < l then ext_emb (R.rot (.inl ⟨a.val, h⟩) (.inr y))
    else if a.val = l then ext_emb (R.rot (.inl x0) (.inr y))
    else .inr (ext_ρi R x0 y)

noncomputable def ext_rot (v u : V (l + 2) m n) : V (l + 2) m n :=
  match v with
  | .inl a => ext_rot0 R x0 a u
  | .inr x => ext_rotS R x0 c x u

theorem ext_rot_emb0 (a : Fin l) (y : Fin m ⊕ Fin n) :
    ext_rot R x0 c (ext_emb (.inl a)) (.inr y) = ext_emb (R.rot (.inl a) (.inr y)) := by
  simp [ext_rot, ext_emb, ext_rot0]

theorem ext_rot_I (y : Fin m ⊕ Fin n) :
    ext_rot R x0 c ext_I (.inr y) = .inr (ext_ρ R x0 y) := by
  simp [ext_rot, ext_I, ext_rot0, ext_rotX, ext_emb]

theorem ext_rot_J (y : Fin m ⊕ Fin n) :
    ext_rot R x0 c ext_J (.inr y) = .inr (ext_ρi R x0 y) := by
  simp [ext_rot, ext_J, ext_rot0]

theorem ext_rotS_emb (x : Fin m ⊕ Fin n) (u : V l m n) :
    ext_rot R x0 c (.inr x) (ext_emb u) =
      if u = .inl x0 then (if c x then ext_J else ext_emb (ext_q R x0 x))
      else ext_base R x0 c x u := by
  rcases u with a | y
  · simp [ext_rot, ext_rotS, ext_emb]
  · simp [ext_rot, ext_rotS, ext_emb]

theorem ext_rotS_I (x : Fin m ⊕ Fin n) :
    ext_rot R x0 c (.inr x) ext_I = if c x then ext_emb (ext_q R x0 x) else ext_J := by
  simp [ext_rot, ext_rotS, ext_I]

theorem ext_rotS_J (x : Fin m ⊕ Fin n) :
    ext_rot R x0 c (.inr x) ext_J = if c x then ext_I else ext_emb (.inl x0) := by
  simp [ext_rot, ext_rotS, ext_J]


theorem ext_part_x (x : Fin m ⊕ Fin n) :
    part (Sum.inr x : V (l + 2) m n) = part (Sum.inr x : V l m n) := ext_part_emb (.inr x)

theorem ext_ρi_iter (i : ℕ) (y : Fin m ⊕ Fin n) :
    (ext_ρi R x0)^[i] ((ext_ρ R x0)^[i] y) = y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply, iterate_succ_apply', ext_ρi_ρ, ih]

theorem ext_nbr (v u : V (l + 2) m n) (h : part u ≠ part v) :
    part (ext_rot R x0 c v u) ≠ part v := by
  rcases ext_cases v with ⟨a, rfl⟩ | rfl | rfl
  · rcases a with a | x
    · obtain ⟨y, rfl⟩ := ext_sym u h
      rw [ext_rot_emb0, ext_part_emb, ext_part_emb]
      exact R.nbr _ _ (ext_part_inr y)
    · show part (ext_rot R x0 c (.inr x) u) ≠ part (Sum.inr x : V (l + 2) m n)
      rw [ext_part_x]
      have hx : part (Sum.inl x0 : V l m n) ≠ part (Sum.inr x : V l m n) := Ne.symm (ext_part_inr x)
      have h0 : (0 : Fin 3) ≠ part (Sum.inr x : V l m n) := Ne.symm (ext_part_inr x)
      rcases ext_cases u with ⟨b, rfl⟩ | rfl | rfl
      · rw [ext_rotS_emb]
        split_ifs
        · exact h0
        · rw [ext_part_emb]; exact R.nbr _ _ hx
        · unfold ext_base
          split_ifs
          · exact h0
          · rw [ext_part_emb]
            apply R.nbr
            rw [← ext_part_emb b, ← ext_part_emb (.inr x)]; exact h
      · rw [ext_rotS_I]
        split_ifs
        · rw [ext_part_emb]; exact R.nbr _ _ hx
        · exact h0
      · rw [ext_rotS_J]
        split_ifs
        · exact h0
        · exact h0
  · obtain ⟨y, rfl⟩ := ext_sym u h
    rw [ext_rot_I, ext_part_I]; exact ext_part_inr _
  · obtain ⟨y, rfl⟩ := ext_sym u h
    rw [ext_rot_J, ext_part_J]; exact ext_part_inr _


theorem ext_cycS (hn : 1 ≤ n) (hm : 1 ≤ m) (x : Fin m ⊕ Fin n) (u w : V (l + 2) m n)
    (hu : part u ≠ part (Sum.inr x : V (l + 2) m n))
    (hw : part w ≠ part (Sum.inr x : V (l + 2) m n)) :
    ∃ i, (ext_rot R x0 c (.inr x))^[i] u = w := by
  set g := ext_rot R x0 c (.inr x) with hg
  set f := R.rot (.inr x) with hf
  have hX : part (Sum.inl x0 : V l m n) ≠ part (Sum.inr x : V l m n) := Ne.symm (ext_part_inr x)
  have hqX : f (.inl x0) ≠ .inl x0 := ext_q_ne R x0 hn hm x
  have gX : g (ext_emb (.inl x0)) = if c x then ext_J else ext_emb (f (.inl x0)) := by
    rw [hg, ext_rotS_emb]; simp [ext_q, hf]
  have gI : g ext_I = if c x then ext_emb (f (.inl x0)) else ext_J := by
    rw [hg, ext_rotS_I]; rfl
  have gJ : g ext_J = if c x then ext_I else ext_emb (.inl x0) := by
    rw [hg, ext_rotS_J]
  have gA : ∀ a, a ≠ .inl x0 → g (ext_emb a) =
      if c x = false ∧ f a = .inl x0 then ext_I else ext_emb (f a) := by
    intro a ha
    rw [hg, ext_rotS_emb, if_neg ha]; rfl
  -- one step
  have step : ∀ a, ∃ j, g^[j] (ext_emb a) = ext_emb (f a) := by
    intro a
    by_cases ha : a = .inl x0
    · subst ha
      cases hc : c x
      · exact ⟨1, by rw [iterate_one]; rw [gX, hc]; rfl⟩
      · refine ⟨3, ?_⟩
        show g (g (g _)) = _
        rw [gX, hc, if_pos rfl, gJ, hc, if_pos rfl, gI, hc, if_pos rfl]
    · by_cases hb : c x = false ∧ f a = .inl x0
      · refine ⟨3, ?_⟩
        show g (g (g _)) = _
        rw [gA a ha, if_pos hb, gI, hb.1, if_neg (by decide), gJ, hb.1, if_neg (by decide), hb.2]
      · exact ⟨1, by rw [iterate_one]; rw [gA a ha, if_neg hb]⟩
  have multi : ∀ i a, ∃ j, g^[j] (ext_emb a) = ext_emb (f^[i] a) := by
    intro i
    induction i with
    | zero => intro a; exact ⟨0, rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨j1, h1⟩ := step a
      obtain ⟨j2, h2⟩ := ih (f a)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ a, part a ≠ part (Sum.inr x : V l m n) ∧ ∃ j, g^[j] u = ext_emb a := by
    rcases ext_cases u with ⟨a, rfl⟩ | rfl | rfl
    · refine ⟨a, ?_, 0, rfl⟩
      rw [← ext_part_emb a, ← ext_part_x]; exact hu
    · cases hc : c x
      · exact ⟨.inl x0, hX, 2, by show g (g _) = _; rw [gI, hc, if_neg (by simp), gJ, hc]; rfl⟩
      · exact ⟨f (.inl x0), R.nbr _ _ hX, 1, by rw [iterate_one]; rw [gI, hc, if_pos rfl]⟩
    · cases hc : c x
      · exact ⟨.inl x0, hX, 1, by rw [iterate_one]; rw [gJ, hc]; rfl⟩
      · exact ⟨f (.inl x0), R.nbr _ _ hX, 2,
          by show g (g _) = _; rw [gJ, hc, if_pos rfl, gI, hc, if_pos rfl]⟩
  have hto : ∃ b, part b ≠ part (Sum.inr x : V l m n) ∧ ∃ j, g^[j] (ext_emb b) = w := by
    obtain ⟨p, hp, hpX⟩ := ext_pred R x0 hn hm x
    have hpne : p ≠ .inl x0 := by
      rintro rfl; exact hqX hpX
    rcases ext_cases w with ⟨b, rfl⟩ | rfl | rfl
    · refine ⟨b, ?_, 0, rfl⟩
      rw [← ext_part_emb b, ← ext_part_x]; exact hw
    · cases hc : c x
      · exact ⟨p, hp, 1, by rw [iterate_one]; rw [gA p hpne, if_pos ⟨hc, hpX⟩]⟩
      · exact ⟨.inl x0, hX, 2, by show g (g _) = _; rw [gX, hc, if_pos rfl, gJ, hc, if_pos rfl]⟩
    · cases hc : c x
      · exact ⟨p, hp, 2, by show g (g _) = _; rw [gA p hpne, if_pos ⟨hc, hpX⟩, gI, hc]; rfl⟩
      · exact ⟨.inl x0, hX, 1, by rw [iterate_one]; rw [gX, hc, if_pos rfl]⟩
  obtain ⟨a, ha, j1, h1⟩ := hfrom
  obtain ⟨b, hb, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := R.cyc (.inr x) a b ha hb
  obtain ⟨j2, h2⟩ := multi i a
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem ext_cyc (hn : 1 ≤ n) (hm : 1 ≤ m) (v u w : V (l + 2) m n)
    (hu : part u ≠ part v) (hw : part w ≠ part v) :
    ∃ i, (ext_rot R x0 c v)^[i] u = w := by
  rcases ext_cases v with ⟨a, rfl⟩ | rfl | rfl
  · rcases a with a | x
    · rw [ext_part_emb] at hu hw
      obtain ⟨y, rfl⟩ := ext_sym u hu
      obtain ⟨y', rfl⟩ := ext_sym w hw
      have hu' : part (Sum.inr y : V l m n) ≠ part (Sum.inl a : V l m n) := by
        rw [← ext_part_x]; exact hu
      have hw' : part (Sum.inr y' : V l m n) ≠ part (Sum.inl a : V l m n) := by
        rw [← ext_part_x]; exact hw
      obtain ⟨i, hi⟩ := R.cyc (.inl a) (.inr y) (.inr y') hu' hw'
      refine ⟨i, ?_⟩
      have := ext_iter (R.rot (.inl a)) (ext_rot R x0 c (ext_emb (.inl a))) ext_emb
        (fun z => part z ≠ part (Sum.inl a : V l m n)) (fun z hz => R.nbr _ _ hz)
        (fun z hz => by
          obtain ⟨y, rfl⟩ := ext_sym z hz
          exact ext_rot_emb0 R x0 c a y) i (.inr y) hu'
      exact this.trans (by rw [hi]; rfl)
    · exact ext_cycS R x0 c hn hm x u w hu hw
  · obtain ⟨y, rfl⟩ := ext_sym u hu
    obtain ⟨y', rfl⟩ := ext_sym w hw
    obtain ⟨i, hi⟩ := ext_reach R x0 y y'
    refine ⟨i, ?_⟩
    rw [ext_iter (ext_ρ R x0) (ext_rot R x0 c ext_I) Sum.inr (fun _ => True) (fun _ _ => trivial)
      (fun z _ => ext_rot_I R x0 c z) i y trivial, hi]
  · obtain ⟨y, rfl⟩ := ext_sym u hu
    obtain ⟨y', rfl⟩ := ext_sym w hw
    obtain ⟨i, hi⟩ := ext_reach R x0 y' y
    refine ⟨i, ?_⟩
    rw [ext_iter (ext_ρi R x0) (ext_rot R x0 c ext_J) Sum.inr (fun _ => True) (fun _ _ => trivial)
      (fun z _ => ext_rot_J R x0 c z) i y trivial, ← hi, ext_ρi_iter]

noncomputable def ext_R (hn : 1 ≤ n) (hm : 1 ≤ m) : Rot (l + 2) m n where
  rot := ext_rot R x0 c
  nbr := ext_nbr R x0 c
  cyc := ext_cyc R x0 c hn hm


def ext_back : V (l + 2) m n → V l m n
  | .inl a => if h : a.val < l then .inl ⟨a.val, h⟩ else .inl x0
  | .inr y => .inr y

theorem ext_back_emb (u : V l m n) : ext_back x0 (ext_emb u) = u := by
  rcases u with a | y
  · simp [ext_back, ext_emb]
  · rfl

theorem ext_back_I : ext_back (m := m) (n := n) x0 ext_I = .inl x0 := by
  simp [ext_back, ext_I]

theorem ext_part_back (u : V (l + 2) m n) : part (ext_back x0 u) = part u := by
  rcases u with a | y | y
  · simp only [ext_back]; split_ifs <;> rfl
  · rfl
  · rfl

def ext_ιp : V l m n × V l m n → V (l + 2) m n × V (l + 2) m n
  | (.inr x, v) => if v = .inl x0 ∧ c x = false then (.inr x, ext_I) else (.inr x, ext_emb v)
  | (.inl a, .inr y) => if a = x0 ∧ c y = true then (ext_I, .inr y) else (ext_emb (.inl a), .inr y)
  | (.inl a, .inl b) => (ext_emb (.inl a), ext_emb (.inl b))

theorem ext_back_ιp (p : V l m n × V l m n) :
    ext_back x0 (ext_ιp x0 c p).1 = p.1 ∧ ext_back x0 (ext_ιp x0 c p).2 = p.2 := by
  rcases p with ⟨a | x, b | y⟩
  · simp [ext_ιp, ext_back_emb]
  · simp only [ext_ιp]
    split_ifs with h
    · simp [ext_back_I, h.1]; rfl
    · simp [ext_back_emb]; rfl
  · simp only [ext_ιp]
    split_ifs with h
    · simp [ext_back_I, h.1]; rfl
    · simp [ext_back_emb]; rfl
  · simp [ext_ιp, ext_back]; rfl

theorem ext_ιp_part (p : V l m n × V l m n) (h : part p.1 ≠ part p.2) :
    part (ext_ιp x0 c p).1 ≠ part (ext_ιp x0 c p).2 := by
  rw [← ext_part_back x0, ← ext_part_back x0 (ext_ιp x0 c p).2, (ext_back_ιp x0 c p).1,
    (ext_back_ιp x0 c p).2]
  exact h

def ext_ι (d : Dart l m n) : Dart (l + 2) m n := ⟨ext_ιp x0 c d.1, ext_ιp_part x0 c d.1 d.2⟩

theorem ext_ι_inj : Injective (ext_ι x0 c (l := l) (m := m) (n := n)) := by
  intro d e h
  have h1 := congrArg (fun d => ext_back x0 d.1.1) h
  have h2 := congrArg (fun d => ext_back x0 d.1.2) h
  simp only [ext_ι, (ext_back_ιp x0 c _).1, (ext_back_ιp x0 c _).2] at h1 h2
  exact Subtype.ext (Prod.ext h1 h2)


theorem ext_comm (hn : 1 ≤ n) (hm : 1 ≤ m) (hc : ∀ y, c (ext_ρ R x0 y) = !c y)
    (d : Dart l m n) :
    (ext_R R x0 c hn hm).next (ext_ι x0 c d) = ext_ι x0 c (R.next d) := by
  apply Subtype.ext
  show ((ext_ιp x0 c d.1).2, ext_rot R x0 c (ext_ιp x0 c d.1).2 (ext_ιp x0 c d.1).1) =
    ext_ιp x0 c (d.1.2, R.rot d.1.2 d.1.1)
  rcases d with ⟨⟨u, v⟩, h⟩
  simp only
  rcases u with a | x
  · rcases v with b | y
    · exact absurd rfl h
    · by_cases ha : a = x0 ∧ c y = true
      · obtain ⟨rfl, hcy⟩ := ha
        have hq := ext_q_ne R a hn hm y
        simp only [ext_ιp, hcy, and_self, if_true, ext_rotS_I, ext_q]
        rw [if_neg (by simp)]
      · simp only [ext_ιp, if_neg ha]
        rw [ext_rotS_emb]
        by_cases hax : a = x0
        · subst hax
          have hcy : c y = false := by simpa using ha
          have hq := ext_q_ne R a hn hm y
          simp only [if_true, hcy, ext_q]
          simp [hq]
        · simp only [Sum.inl.injEq, hax, if_false, ext_base]
          by_cases hh : c y = false ∧ R.rot (.inr y) (.inl a) = .inl x0
          · rw [if_pos hh, if_pos ⟨hh.2, hh.1⟩]
          · rw [if_neg hh, if_neg (fun h' => hh ⟨h'.2, h'.1⟩)]
  · by_cases hv : v = .inl x0 ∧ c x = false
    · obtain ⟨rfl, hcx⟩ := hv
      simp only [ext_ιp, hcx, and_self, if_true, ext_rot_I, ext_rotX, hc, Bool.not_false]
    · simp only [ext_ιp, if_neg hv]
      rcases v with b | y
      · have hb := R.nbr (.inl b) (.inr x) (ext_part_inr x)
        obtain ⟨z, hz⟩ := ext_sym _ hb
        rw [ext_rot_emb0, hz]
        dsimp only
        rw [if_neg]
        · rfl
        · rintro ⟨rfl, hcz⟩
          rw [ext_rotX] at hz
          cases Sum.inr_injective hz
          rw [hc] at hcz
          apply hv
          refine ⟨rfl, ?_⟩
          simpa using hcz
      · change (Sum.inr y, ext_rot R x0 c (.inr y) (ext_emb (.inr x))) = _
        rw [ext_rotS_emb, if_neg (by simp)]
        simp only [ext_base]
        by_cases hh : c y = false ∧ R.rot (.inr y) (.inr x) = .inl x0
        · rw [if_pos hh, if_pos ⟨hh.2, hh.1⟩]
        · rw [if_neg hh, if_neg (fun h' => hh ⟨h'.2, h'.1⟩)]


def ext_K (x : Fin m ⊕ Fin n) : V (l + 2) m n := if c x then ext_emb (.inl x0) else ext_I

theorem ext_part_K (x : Fin m ⊕ Fin n) : part (ext_K x0 c x) = 0 := by
  unfold ext_K; split <;> rfl

def ext_d0 (x : Fin m ⊕ Fin n) : Dart (l + 2) m n :=
  ⟨(.inr x, ext_J), by
    show part (Sum.inr x : V (l + 2) m n) ≠ part (ext_J : V (l + 2) m n)
    rw [ext_part_J]; exact ext_part_inr x⟩

noncomputable def ext_d1 (x : Fin m ⊕ Fin n) : Dart (l + 2) m n :=
  ⟨(ext_J, .inr (ext_ρi R x0 x)), by
    show part (ext_J : V (l + 2) m n) ≠ part (Sum.inr (ext_ρi R x0 x) : V (l + 2) m n)
    rw [ext_part_J]; exact (ext_part_inr _).symm⟩

noncomputable def ext_d2 (x : Fin m ⊕ Fin n) : Dart (l + 2) m n :=
  ⟨(.inr (ext_ρi R x0 x), ext_K x0 c x), by
    show part (Sum.inr (ext_ρi R x0 x) : V (l + 2) m n) ≠ part (ext_K x0 c x)
    rw [ext_part_K]; exact ext_part_inr _⟩

def ext_d3 (x : Fin m ⊕ Fin n) : Dart (l + 2) m n :=
  ⟨(ext_K x0 c x, .inr x), by
    show part (ext_K x0 c x) ≠ part (Sum.inr x : V (l + 2) m n)
    rw [ext_part_K]; exact (ext_part_inr _).symm⟩

section quad

variable (hn : 1 ≤ n) (hm : 1 ≤ m) (hc : ∀ y, c (ext_ρ R x0 y) = !c y)

include hc in
theorem ext_c_ρi (x : Fin m ⊕ Fin n) : c (ext_ρi R x0 x) = !c x := by
  have := hc (ext_ρi R x0 x)
  rw [ext_ρ_ρi] at this
  rw [this, Bool.not_not]

theorem ext_q01 (x : Fin m ⊕ Fin n) :
    (ext_R R x0 c hn hm).next (ext_d0 x) = ext_d1 R x0 x := by
  apply Subtype.ext
  show (ext_J, ext_rot R x0 c ext_J (.inr x)) = (ext_J, .inr (ext_ρi R x0 x))
  rw [ext_rot_J]

include hc in
theorem ext_q12 (x : Fin m ⊕ Fin n) :
    (ext_R R x0 c hn hm).next (ext_d1 R x0 x) = ext_d2 R x0 c x := by
  apply Subtype.ext
  show (Sum.inr (ext_ρi R x0 x), ext_rot R x0 c (.inr (ext_ρi R x0 x)) ext_J) =
    (Sum.inr (ext_ρi R x0 x), ext_K x0 c x)
  rw [ext_rotS_J, ext_c_ρi R x0 c hc]
  unfold ext_K
  cases c x <;> rfl

theorem ext_q23 (x : Fin m ⊕ Fin n) :
    (ext_R R x0 c hn hm).next (ext_d2 R x0 c x) = ext_d3 x0 c x := by
  apply Subtype.ext
  show (ext_K x0 c x, ext_rot R x0 c (ext_K x0 c x) (.inr (ext_ρi R x0 x))) =
    (ext_K x0 c x, Sum.inr x)
  unfold ext_K
  cases c x
  · simp only [Bool.false_eq_true, if_false, ext_rot_I, ext_ρ_ρi]
  · simp only [if_true, ext_rot_emb0, ext_rotX, ext_ρ_ρi]; rfl

theorem ext_q30 (x : Fin m ⊕ Fin n) :
    (ext_R R x0 c hn hm).next (ext_d3 x0 c x) = ext_d0 x := by
  apply Subtype.ext
  show (Sum.inr x, ext_rot R x0 c (.inr x) (ext_K x0 c x)) = (Sum.inr x, ext_J)
  unfold ext_K
  cases hcx : c x
  · simp only [Bool.false_eq_true, if_false, ext_rotS_I, hcx]
  · simp only [if_true, ext_rotS_emb, hcx]

theorem ext_it1 (x : Fin m ⊕ Fin n) :
    ((ext_R R x0 c hn hm).next)^[1] (ext_d0 x) = ext_d1 R x0 x := ext_q01 R x0 c hn hm x

include hc in
theorem ext_it2 (x : Fin m ⊕ Fin n) :
    ((ext_R R x0 c hn hm).next)^[2] (ext_d0 x) = ext_d2 R x0 c x := by
  rw [iterate_succ_apply', ext_it1, ext_q12 R x0 c hn hm hc]

include hc in
theorem ext_it3 (x : Fin m ⊕ Fin n) :
    ((ext_R R x0 c hn hm).next)^[3] (ext_d0 x) = ext_d3 x0 c x := by
  rw [iterate_succ_apply', ext_it2 R x0 c hn hm hc, ext_q23]

include hc in
theorem ext_it4 (x : Fin m ⊕ Fin n) :
    ((ext_R R x0 c hn hm).next)^[4] (ext_d0 x) = ext_d0 x := by
  rw [iterate_succ_apply', ext_it3 R x0 c hn hm hc, ext_q30]

include hc in
theorem ext_card4 (x : Fin m ⊕ Fin n) :
    (orb (ext_R R x0 c hn hm).next (ext_d0 x)).card = 4 := by
  have i1 := ext_it1 R x0 c hn hm x
  have i2 := ext_it2 R x0 c hn hm hc x
  have i3 := ext_it3 R x0 c hn hm hc x
  have i4 := ext_it4 R x0 c hn hm hc x
  rw [orb_eq_image (by norm_num) i4, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hKJ : ext_K x0 c x ≠ ext_J := by
    unfold ext_K; split
    · exact (ext_J_ne_emb _).symm
    · exact ext_J_ne_I.symm
  have hK0 : ∀ y : Fin m ⊕ Fin n, ext_K x0 c x ≠ Sum.inr y := by
    intro y; unfold ext_K; split
    · simp [ext_emb]
    · simp [ext_I]
  interval_cases i <;> interval_cases j <;>
    simp only [iterate_zero, id, i1, i2, i3] at hij <;>
    first
    | rfl
    | (exfalso
       simp only [ext_d0, ext_d1, ext_d2, ext_d3, Subtype.mk.injEq, Prod.mk.injEq] at hij <;>
       first
       | exact hKJ hij.2.symm
       | exact hKJ hij.2
       | exact hKJ hij.1.symm
       | exact hKJ hij.1
       | exact hK0 _ hij.1
       | exact hK0 _ hij.1.symm
       | simp [ext_J] at hij)

include hc in
theorem ext_class (y : Dart (l + 2) m n) :
    (∃ d, ext_ι x0 c d = y) ∨ ∃ x, y ∈ orb (ext_R R x0 c hn hm).next (ext_d0 x) := by
  rcases y with ⟨⟨u, v⟩, h⟩
  have h' : part u ≠ part v := h
  rcases ext_cases u with ⟨a, rfl⟩ | rfl | rfl <;> rcases ext_cases v with ⟨b, rfl⟩ | rfl | rfl
  · rw [ext_part_emb, ext_part_emb] at h'
    rcases a with a | x <;> rcases b with b | y
    · exact absurd rfl h'
    · by_cases ha : a = x0 ∧ c y = true
      · obtain ⟨rfl, hcy⟩ := ha
        refine Or.inr ⟨y, mem_orb.mpr ⟨3, ?_⟩⟩
        rw [ext_it3 R a c hn hm hc]
        apply Subtype.ext
        show (ext_K a c y, Sum.inr y) = (ext_emb (Sum.inl a), ext_emb (Sum.inr y))
        simp [ext_K, hcy]; rfl
      · refine Or.inl ⟨⟨(.inl a, .inr y), h'⟩, Subtype.ext ?_⟩
        show ext_ιp x0 c (.inl a, .inr y) = _
        simp only [ext_ιp, if_neg ha]; rfl
    · by_cases hb : b = x0 ∧ c x = false
      · obtain ⟨rfl, hcx⟩ := hb
        refine Or.inr ⟨ext_ρ R b x, mem_orb.mpr ⟨2, ?_⟩⟩
        rw [ext_it2 R b c hn hm hc]
        apply Subtype.ext
        show (Sum.inr (ext_ρi R b (ext_ρ R b x)), ext_K b c (ext_ρ R b x)) =
          (ext_emb (Sum.inr x), ext_emb (Sum.inl b))
        rw [ext_ρi_ρ]
        simp [ext_K, hc, hcx]; rfl
      · refine Or.inl ⟨⟨(.inr x, .inl b), h'⟩, Subtype.ext ?_⟩
        show ext_ιp x0 c (.inr x, .inl b) = _
        simp only [ext_ιp]
        rw [if_neg (by simpa using hb)]; rfl
    · refine Or.inl ⟨⟨(.inr x, .inr y), h'⟩, Subtype.ext ?_⟩
      show ext_ιp x0 c (.inr x, .inr y) = _
      simp only [ext_ιp]
      rw [if_neg (by simp)]; rfl
  · rcases a with a | x
    · exact absurd rfl h'
    · cases hcx : c x
      · refine Or.inl ⟨⟨(.inr x, .inl x0), ext_part_inr x⟩, Subtype.ext ?_⟩
        show ext_ιp x0 c (.inr x, .inl x0) = _
        simp only [ext_ιp]
        rw [if_pos (by simp [hcx])]; rfl
      · refine Or.inr ⟨ext_ρ R x0 x, mem_orb.mpr ⟨2, ?_⟩⟩
        rw [ext_it2 R x0 c hn hm hc]
        apply Subtype.ext
        show (Sum.inr (ext_ρi R x0 (ext_ρ R x0 x)), ext_K x0 c (ext_ρ R x0 x)) =
          (ext_emb (Sum.inr x), ext_I)
        rw [ext_ρi_ρ]
        simp [ext_K, hc, hcx]; rfl
  · rcases a with a | x
    · exact absurd rfl h'
    · exact Or.inr ⟨x, mem_orb.mpr ⟨0, rfl⟩⟩
  · rcases b with b | y
    · exact absurd rfl h'
    · cases hcy : c y
      · refine Or.inr ⟨y, mem_orb.mpr ⟨3, ?_⟩⟩
        rw [ext_it3 R x0 c hn hm hc]
        apply Subtype.ext
        show (ext_K x0 c y, Sum.inr y) = (ext_I, ext_emb (Sum.inr y))
        simp [ext_K, hcy]; rfl
      · refine Or.inl ⟨⟨(.inl x0, .inr y), fun e => ext_part_inr y e.symm⟩, Subtype.ext ?_⟩
        show ext_ιp x0 c (.inl x0, .inr y) = _
        simp only [ext_ιp]
        rw [if_pos (by simp [hcy])]; rfl
  · exact absurd rfl h'
  · exact absurd rfl h'
  · rcases b with b | y
    · exact absurd rfl h'
    · refine Or.inr ⟨ext_ρ R x0 y, mem_orb.mpr ⟨1, ?_⟩⟩
      rw [ext_it1 R x0 c hn hm]
      apply Subtype.ext
      show (ext_J, Sum.inr (ext_ρi R x0 (ext_ρ R x0 y))) = (ext_J, ext_emb (Sum.inr y))
      rw [ext_ρi_ρ]; rfl
  · exact absurd rfl h'
  · exact absurd rfl h'

end quad

end construction

theorem extend (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (hs : (m + n) % 2 = 0) (R : Rot l m n) :
    ∃ R' : Rot (l + 2) m n, R'.faces = R.faces + (m + n) := by
  let x0 : Fin l := ⟨0, hl⟩
  obtain ⟨c, hc⟩ := ext_colour R x0 hs hm
  refine ⟨ext_R R x0 c hn hm, ?_⟩
  have key := norb_extend (next_inj R) (next_inj (ext_R R x0 c hn hm)) (ext_ι x0 c)
    (ext_ι_inj x0 c) (ext_comm R x0 c hn hm hc) 4 (by norm_num) (fun y hy => by
      rcases ext_class R x0 c hn hm hc y with ⟨d, hd⟩ | ⟨x, hx⟩
      · exact absurd ⟨d, hd⟩ hy
      · rw [orb_eq_of_mem (next_inj _) hx]
        exact ext_card4 R x0 c hn hm hc x)
  rw [card_dart, card_dart] at key
  have e : 2 * ((l + 2) * m + (l + 2) * n + m * n) = 2 * (l * m + l * n + m * n) + 4 * (m + n) := by
    ring
  rw [e, Nat.add_sub_cancel_left] at key
  rw [faces_eq, faces_eq]
  omega

theorem isMin_extend (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hs : (m + n) % 2 = 0)
    (R : Rot l m n) (h : IsMin R) : ∃ R' : Rot (l + 2) m n, IsMin R' := by
  obtain ⟨R', hR'⟩ := extend hn (by omega) (by omega) hs R
  refine ⟨R', ?_⟩
  unfold IsMin at h ⊢
  rw [hR']
  obtain ⟨t, ht⟩ : ∃ t, m + n = 2 * t + 2 := ⟨(m + n - 2) / 2, by omega⟩
  have hW : W (l + 2) m n = W l m n + t := by
    unfold W
    rw [ht, show 2 * t + 2 - 2 = 2 * t by omega, show l + 2 - 2 = l by omega]
    rcases Nat.lt_or_ge l 2 with hl | hl
    · have : t = 0 := by omega
      subst this
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
      rw [show k + 2 - 2 = k by omega,
        show (k + 2) * (2 * t) + 3 = (k * (2 * t) + 3) + 4 * t by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
  rw [hW]
  have e1 : (l + 2) * m + (l + 2) * n + m * n = (l * m + l * n + m * n) + 2 * (m + n) := by ring
  rw [e1]
  omega

/-- Any even number of rows can be added. -/
theorem isMin_extend_many (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hs : (m + n) % 2 = 0)
    (R : Rot l m n) (h : IsMin R) (j : ℕ) : ∃ R' : Rot (l + 2 * j) m n, IsMin R' := by
  induction j with
  | zero => exact ⟨R, h⟩
  | succ j ih =>
    obtain ⟨R₁, h₁⟩ := ih
    obtain ⟨R₂, h₂⟩ := isMin_extend hn hnm (by omega) hs R₁ h₁
    rw [show l + 2 * (j + 1) = l + 2 * j + 2 by ring]
    exact ⟨R₂, h₂⟩

end WhiteGenus
