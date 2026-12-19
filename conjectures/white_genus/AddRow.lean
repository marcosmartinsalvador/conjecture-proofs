import conjectures.white_genus.Extend

/-!
# One more row (replaces the "expanding a letter" step of PROOF.md, section 4)

For `m + n` even and any rotation system of `K_{l,m,n}` there is one of `K_{l+1,m,n}` with
`(m + n) / 2` more faces when `m + n ≡ 2 (mod 4)`, and with `(m + n) / 2 - 1` more faces when
`4 ∣ m + n`. This is the diamond sum with a (nearly) quadrangular `K_{3,s}`, written out.

Keep a vertex `X` of part 0 and let `ρ` be the rotation at `X` (a single cycle through all
`s = m + n` symbols, see `ext_ρ` in `Extend.lean`). Colour the symbols alternately along `ρ`
("even" and "odd"). `X` is replaced by two rows `b` (in the place of `X`) and `c` (the new
vertex):

* around `b`: an even symbol `y` is followed by `ρ y`, an odd symbol `y` by `ρ⁻¹ (ρ⁻¹ (ρ⁻¹ y))`;
* around `c`: an odd symbol `y` is followed by `ρ y`, an even symbol `y` by `ρ (ρ (ρ y))`,
  with two exceptions when `4 ∣ s`: for one fixed even symbol `e₀`, `e₀` is followed by `ρ e₀`
  and `ρ⁻¹ (ρ⁻¹ e₀)` is followed by `ρ (ρ (ρ e₀))`;
* around an even symbol `X` is replaced by `b, c`; around an odd symbol by `c, b`;
* everything else is unchanged.

Writing `x_i = ρ^i e₀`: `b = (x_0, x_1, x_{-2}, x_{-1}, x_{-4}, …)` is always one cycle;
`c` moves `x_j ↦ x_{j+4}` on the odd indices, one cycle when `s/2` is odd; when `4 ∣ s` the two
exceptions join the two cycles `1, 5, …, s-3` and `3, 7, …, s-1` into one.

The old faces survive: the corner `y, X, ρ y` becomes `y, b, ρ y` for even `y` and `y, c, ρ y`
for odd `y`. The new faces are the quadrangles `y, b, ρ⁻³ y, c` for odd `y`; when `4 ∣ s` the
two of them through `x_1` and `x_3` are replaced by one octagon
`x_1, b, x_{-2}, c, x_3, b, x_0, c`.

(The construction was tested on 441 rotation systems before it was written here.)
-/

open Function

namespace WhiteGenus

variable {l m n : ℕ}

section ar_count

open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem ar_orb_weight_gen {M : Type} [AddCommMonoid M] {f : α → α}
    (hf : Function.Injective f) (w : α → M) (c : M)
    (hw : ∀ x, ∑ y ∈ orb f x, w y = c) : ∑ x, w x = norb f • c := by
  rw [sum_eq_sum_orbs hf w, norb, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro O hO
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hO
  exact hw z

private theorem ar_orb_norb_rat {f : α → α} (hf : Function.Injective f) :
    ∑ x, (1 : ℚ) / ((orb f x).card : ℚ) = (norb f : ℚ) := by
  rw [ar_orb_weight_gen hf _ (1 : ℚ), nsmul_eq_mul, mul_one]
  intro x
  have hcx : ∀ y ∈ orb f x, (orb f y).card = (orb f x).card := fun y hy => by
    rw [orb_eq_of_mem hf hy]
  rw [Finset.sum_congr rfl (fun y hy => by rw [hcx y hy]), Finset.sum_const, nsmul_eq_mul]
  have : ((orb f x).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, mem_orb_self f x⟩).ne'
  field_simp

theorem ar_card_orb {f : α → α} {x : α} {k : ℕ} (hk : 0 < k) (h : f^[k] x = x)
    (hmin : ∀ j, 0 < j → j < k → f^[j] x ≠ x) : (orb f x).card = k := by
  have := sum_orb_eq hk h hmin (fun _ => (1 : ℕ))
  simpa using this

/-- `norb_extend` with one exceptional orbit of `2 * k` points. -/
theorem ar_norb_extend_exc {β : Type} [Fintype β] [DecidableEq β] {f : α → α} {g : β → β}
    (hf : Injective f) (hg : Injective g) (ι : α → β) (hinj : Injective ι)
    (hι : ∀ x, g (ι x) = ι (f x)) (k : ℕ) (hk : 0 < k) (z : β) (hz : z ∉ Set.range ι)
    (hzc : (orb g z).card = 2 * k)
    (hc : ∀ y, y ∉ Set.range ι → y ∉ orb g z → (orb g y).card = k) :
    k * norb g + k = k * norb f + (Fintype.card β - Fintype.card α) := by
  have hle : Fintype.card α ≤ Fintype.card β := Fintype.card_le_of_injective ι hinj
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have eg := ar_orb_norb_rat hg
  have ef := ar_orb_norb_rat hf
  have hsplit := (Finset.sum_add_sum_compl (univ.image ι)
    (fun y => (1 : ℚ) / ((orb g y).card : ℚ))).symm
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hsplit
  have hA : ∑ x, (1 : ℚ) / ((orb g (ι x)).card : ℚ) = ∑ x, (1 : ℚ) / ((orb f x).card : ℚ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [orb_map ι hι x, Finset.card_image_of_injective _ hinj]
  have hsub : orb g z ⊆ (univ.image ι)ᶜ := by
    intro y hy
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨x, rfl⟩
    apply hz
    have h1 : orb g (ι x) = orb g z := orb_eq_of_mem hg hy
    have h2 : z ∈ orb g (ι x) := h1 ▸ mem_orb_self g z
    rw [orb_map ι hι x, Finset.mem_image] at h2
    obtain ⟨w, -, hw⟩ := h2
    exact ⟨w, hw⟩
  have hB : ∑ y ∈ (univ.image ι)ᶜ, (1 : ℚ) / ((orb g y).card : ℚ)
      = ∑ y ∈ orb g z, (1 : ℚ) / (2 * k : ℚ) +
        ∑ y ∈ (univ.image ι)ᶜ \ orb g z, (1 : ℚ) / (k : ℚ) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro y hy
      rw [orb_eq_of_mem hg hy, hzc]
      push_cast
      ring
    · apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_compl] at hy
      rw [hc y (by simpa using hy.1) hy.2]
  have hcard : ((univ.image ι)ᶜ).card = Fintype.card β - Fintype.card α := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have h2k : 2 * k ≤ Fintype.card β - Fintype.card α := by
    rw [← hcard, ← hzc]; exact Finset.card_le_card hsub
  have hcard2 : ((univ.image ι)ᶜ \ orb g z).card = (Fintype.card β - Fintype.card α) - 2 * k := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hzc]
  rw [hA, hB, Finset.sum_const, Finset.sum_const, hzc, hcard2, nsmul_eq_mul, nsmul_eq_mul]
    at hsplit
  rw [ef, eg] at hsplit
  have : ((k * norb g + k : ℕ) : ℚ) =
      ((k * norb f + (Fintype.card β - Fintype.card α) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hle, Nat.cast_sub h2k] at hsplit ⊢
    rw [hsplit]
    field_simp
    ring
  exact_mod_cast this

end ar_count

theorem ar_cyc_root {α : Type} (f : α → α) (r : α) (k : ℕ) (hk : 0 < k) (hper : f^[k] r = r)
    (hall : ∀ w, ∃ j, f^[j] r = w) : ∀ u w, ∃ i, f^[i] u = w := by
  intro u w
  obtain ⟨i, rfl⟩ := hall u
  obtain ⟨j, rfl⟩ := hall w
  refine ⟨j + (k * i - i), ?_⟩
  rw [iterate_add_apply, ← iterate_add_apply f (k * i - i),
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hk), iterate_mul, iterate_fixed hper]

section construction

variable (R : Rot l m n) (x0 : Fin l) (c : Fin m ⊕ Fin n → Bool)

def ar_emb : V l m n → V (l + 1) m n
  | .inl a => .inl (Fin.castSucc a)
  | .inr y => .inr y

def ar_C : V (l + 1) m n := .inl (Fin.last l)

theorem ar_part_emb (u : V l m n) : part (ar_emb u) = part u := by
  rcases u with a | y | y <;> rfl

theorem ar_part_C : part (ar_C : V (l + 1) m n) = 0 := rfl

theorem ar_emb_inj : Injective (ar_emb (l := l) (m := m) (n := n)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [ar_emb]

theorem ar_C_ne_emb (u : V l m n) : ar_C ≠ ar_emb u := by
  cases u <;> simp [ar_emb, ar_C, Fin.ext_iff]; omega

theorem ar_cases (u : V (l + 1) m n) : (∃ a, u = ar_emb a) ∨ u = ar_C := by
  rcases u with a | y
  · by_cases h : a.val < l
    · exact Or.inl ⟨.inl ⟨a.val, h⟩, by simp [ar_emb, Fin.ext_iff]⟩
    · exact Or.inr (by simp [ar_C, Fin.ext_iff]; omega)
  · exact Or.inl ⟨.inr y, rfl⟩

def ar_back : V (l + 1) m n → V l m n
  | .inl a => if h : a.val < l then .inl ⟨a.val, h⟩ else .inl x0
  | .inr y => .inr y

theorem ar_back_emb (u : V l m n) : ar_back x0 (ar_emb u) = u := by
  rcases u with a | y
  · simp [ar_back, ar_emb]
  · rfl

theorem ar_back_C : ar_back (m := m) (n := n) x0 ar_C = .inl x0 := by
  simp [ar_back, ar_C]

theorem ar_part_back (u : V (l + 1) m n) : part (ar_back x0 u) = part u := by
  rcases u with a | y | y
  · simp only [ar_back]; split_ifs <;> rfl
  · rfl
  · rfl

noncomputable def ar_ρ3i (y : Fin m ⊕ Fin n) : Fin m ⊕ Fin n :=
  ext_ρi R x0 (ext_ρi R x0 (ext_ρi R x0 y))

def ar_ρ3 (y : Fin m ⊕ Fin n) : Fin m ⊕ Fin n := ext_ρ R x0 (ext_ρ R x0 (ext_ρ R x0 y))

noncomputable def ar_rb (y : Fin m ⊕ Fin n) : Fin m ⊕ Fin n :=
  if c y then ar_ρ3i R x0 y else ext_ρ R x0 y

def ar_rc2 (y : Fin m ⊕ Fin n) : Fin m ⊕ Fin n :=
  if c y then ext_ρ R x0 y else ar_ρ3 R x0 y

noncomputable def ar_rc4 (e0 : Fin m ⊕ Fin n) (y : Fin m ⊕ Fin n) : Fin m ⊕ Fin n :=
  if y = e0 then ext_ρ R x0 e0
  else if y = ext_ρi R x0 (ext_ρi R x0 e0) then ar_ρ3 R x0 e0
  else ar_rc2 R x0 c y

def ar_q (x : Fin m ⊕ Fin n) : V l m n := R.rot (.inr x) (.inl x0)

def ar_rotS (x : Fin m ⊕ Fin n) (u : V (l + 1) m n) : V (l + 1) m n :=
  if u = ar_C then (if c x then ar_emb (.inl x0) else ar_emb (ar_q R x0 x))
  else if ar_back x0 u = .inl x0 then (if c x then ar_emb (ar_q R x0 x) else ar_C)
  else if R.rot (.inr x) (ar_back x0 u) = .inl x0 then
    (if c x then ar_C else ar_emb (.inl x0))
  else ar_emb (R.rot (.inr x) (ar_back x0 u))

variable (rc : Fin m ⊕ Fin n → Fin m ⊕ Fin n)

noncomputable def ar_rot0 (a : Fin (l + 1)) (u : V (l + 1) m n) : V (l + 1) m n :=
  match u with
  | .inl _ => u
  | .inr y =>
    if h : a.val < l then
      (if (⟨a.val, h⟩ : Fin l) = x0 then .inr (ar_rb R x0 c y)
       else ar_emb (R.rot (.inl ⟨a.val, h⟩) (.inr y)))
    else .inr (rc y)

noncomputable def ar_rot (v u : V (l + 1) m n) : V (l + 1) m n :=
  match v with
  | .inl a => ar_rot0 R x0 c rc a u
  | .inr x => ar_rotS R x0 c x u

theorem ar_rot_emb0 (a : Fin l) (ha : a ≠ x0) (y : Fin m ⊕ Fin n) :
    ar_rot R x0 c rc (ar_emb (.inl a)) (.inr y) = ar_emb (R.rot (.inl a) (.inr y)) := by
  simp [ar_rot, ar_emb, ar_rot0, ha]

theorem ar_rot_B (y : Fin m ⊕ Fin n) :
    ar_rot R x0 c rc (ar_emb (.inl x0)) (.inr y) = .inr (ar_rb R x0 c y) := by
  simp [ar_rot, ar_emb, ar_rot0]

theorem ar_rot_C (y : Fin m ⊕ Fin n) :
    ar_rot R x0 c rc ar_C (.inr y) = .inr (rc y) := by
  simp [ar_rot, ar_C, ar_rot0]

theorem ar_rotS_C (x : Fin m ⊕ Fin n) :
    ar_rot R x0 c rc (.inr x) ar_C =
      if c x then ar_emb (.inl x0) else ar_emb (ar_q R x0 x) := by
  simp [ar_rot, ar_rotS]

theorem ar_rotS_emb (x : Fin m ⊕ Fin n) (v : V l m n) :
    ar_rot R x0 c rc (.inr x) (ar_emb v) =
      if v = .inl x0 then (if c x then ar_emb (ar_q R x0 x) else ar_C)
      else if R.rot (.inr x) v = .inl x0 then (if c x then ar_C else ar_emb (.inl x0))
      else ar_emb (R.rot (.inr x) v) := by
  simp only [ar_rot, ar_rotS, ar_back_emb, if_neg (ar_C_ne_emb v).symm]

theorem ar_nbr (v u : V (l + 1) m n) (h : part u ≠ part v) :
    part (ar_rot R x0 c rc v u) ≠ part v := by
  rcases ar_cases v with ⟨a, rfl⟩ | rfl
  · rcases a with a | x
    · obtain ⟨y, rfl⟩ := ext_sym u h
      by_cases ha : a = x0
      · rw [ha, ar_rot_B, ar_part_emb]; exact ext_part_inr _
      · rw [ar_rot_emb0 R x0 c rc a ha, ar_part_emb, ar_part_emb]
        exact R.nbr _ _ (ext_part_inr y)
    · have hp : part (ar_emb (.inr x) : V (l + 1) m n) = part (Sum.inr x : V l m n) :=
        ar_part_emb (.inr x)
      rw [hp]
      rw [hp] at h
      have hx : part (Sum.inl x0 : V l m n) ≠ part (Sum.inr x : V l m n) :=
        Ne.symm (ext_part_inr x)
      have h0 : (0 : Fin 3) ≠ part (Sum.inr x : V l m n) := Ne.symm (ext_part_inr x)
      show part (ar_rot R x0 c rc (.inr x) u) ≠ _
      rcases ar_cases u with ⟨b, rfl⟩ | rfl
      · rw [ar_rotS_emb]
        split_ifs
        · rw [ar_part_emb]; exact R.nbr _ _ hx
        · exact h0
        · exact h0
        · exact h0
        · rw [ar_part_emb]; apply R.nbr; rw [← ar_part_emb b]; exact h
      · rw [ar_rotS_C]
        split_ifs
        · exact h0
        · rw [ar_part_emb]; exact R.nbr _ _ hx
  · obtain ⟨y, rfl⟩ := ext_sym u h
    rw [ar_rot_C, ar_part_C]; exact ext_part_inr _


theorem ar_cycS (hn : 1 ≤ n) (hm : 1 ≤ m) (x : Fin m ⊕ Fin n) (u w : V (l + 1) m n)
    (hu : part u ≠ part (Sum.inr x : V (l + 1) m n))
    (hw : part w ≠ part (Sum.inr x : V (l + 1) m n)) :
    ∃ i, (ar_rot R x0 c rc (.inr x))^[i] u = w := by
  set g := ar_rot R x0 c rc (.inr x) with hg
  set f := R.rot (.inr x) with hf
  have hpx : part (Sum.inr x : V (l + 1) m n) = part (Sum.inr x : V l m n) :=
    ar_part_emb (.inr x)
  have hX : part (Sum.inl x0 : V l m n) ≠ part (Sum.inr x : V l m n) :=
    Ne.symm (ext_part_inr x)
  have hqX : f (.inl x0) ≠ .inl x0 := ext_q_ne R x0 hn hm x
  have gX : g (ar_emb (.inl x0)) = if c x then ar_emb (f (.inl x0)) else ar_C := by
    rw [hg, ar_rotS_emb, if_pos rfl]; rfl
  have gC : g ar_C = if c x then ar_emb (.inl x0) else ar_emb (f (.inl x0)) := by
    rw [hg, ar_rotS_C]; rfl
  have gA : ∀ a, a ≠ .inl x0 → g (ar_emb a) =
      if f a = .inl x0 then (if c x then ar_C else ar_emb (.inl x0)) else ar_emb (f a) := by
    intro a ha
    rw [hg, ar_rotS_emb, if_neg ha]
  have step : ∀ a, ∃ j, g^[j] (ar_emb a) = ar_emb (f a) := by
    intro a
    by_cases ha : a = .inl x0
    · rw [ha]
      cases hc : c x
      · refine ⟨2, ?_⟩
        show g (g _) = _
        rw [gX, hc, if_neg (by simp), gC, hc, if_neg (by simp)]
      · exact ⟨1, by rw [iterate_one, gX, hc, if_pos rfl]⟩
    · by_cases hb : f a = .inl x0
      · cases hc : c x
        · exact ⟨1, by rw [iterate_one, gA a ha, if_pos hb, hc, if_neg (by simp), hb]⟩
        · refine ⟨2, ?_⟩
          show g (g _) = _
          rw [gA a ha, if_pos hb, hc, if_pos rfl, gC, hc, if_pos rfl, hb]
      · exact ⟨1, by rw [iterate_one, gA a ha, if_neg hb]⟩
  have multi : ∀ i a, ∃ j, g^[j] (ar_emb a) = ar_emb (f^[i] a) := by
    intro i
    induction i with
    | zero => intro a; exact ⟨0, rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨j1, h1⟩ := step a
      obtain ⟨j2, h2⟩ := ih (f a)
      exact ⟨j2 + j1, by rw [iterate_add_apply, h1, h2, iterate_succ_apply]⟩
  have hfrom : ∃ a, part a ≠ part (Sum.inr x : V l m n) ∧ ∃ j, g^[j] u = ar_emb a := by
    rcases ar_cases u with ⟨a, rfl⟩ | rfl
    · exact ⟨a, by rw [← ar_part_emb a, ← hpx]; exact hu, 0, rfl⟩
    · cases hc : c x
      · exact ⟨f (.inl x0), R.nbr _ _ hX, 1, by rw [iterate_one, gC, hc]; rfl⟩
      · exact ⟨.inl x0, hX, 1, by rw [iterate_one, gC, hc]; rfl⟩
  have hto : ∃ b, part b ≠ part (Sum.inr x : V l m n) ∧ ∃ j, g^[j] (ar_emb b) = w := by
    obtain ⟨p, hp, hpX⟩ := ext_pred R x0 hn hm x
    have hpne : p ≠ .inl x0 := by
      rintro rfl; exact hqX hpX
    rcases ar_cases w with ⟨b, rfl⟩ | rfl
    · exact ⟨b, by rw [← ar_part_emb b, ← hpx]; exact hw, 0, rfl⟩
    · cases hc : c x
      · exact ⟨.inl x0, hX, 1, by rw [iterate_one, gX, hc]; rfl⟩
      · exact ⟨p, hp, 1, by rw [iterate_one, gA p hpne, if_pos hpX, hc]; rfl⟩
  obtain ⟨a, ha, j1, h1⟩ := hfrom
  obtain ⟨b, hb, j3, h3⟩ := hto
  obtain ⟨i, hi⟩ := R.cyc (.inr x) a b ha hb
  obtain ⟨j2, h2⟩ := multi i a
  exact ⟨j3 + (j2 + j1), by rw [iterate_add_apply, iterate_add_apply, h1, h2, hi, h3]⟩

theorem ar_cyc (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : ∀ y y', ∃ i, (ar_rb R x0 c)^[i] y = y')
    (hC : ∀ y y', ∃ i, rc^[i] y = y') (v u w : V (l + 1) m n)
    (hu : part u ≠ part v) (hw : part w ≠ part v) :
    ∃ i, (ar_rot R x0 c rc v)^[i] u = w := by
  rcases ar_cases v with ⟨a, rfl⟩ | rfl
  · rcases a with a | x
    · obtain ⟨y, rfl⟩ := ext_sym u hu
      obtain ⟨y', rfl⟩ := ext_sym w hw
      by_cases ha : a = x0
      · rw [ha]
        obtain ⟨i, hi⟩ := hB y y'
        refine ⟨i, ?_⟩
        rw [ext_iter (ar_rb R x0 c) (ar_rot R x0 c rc (ar_emb (.inl x0))) Sum.inr
          (fun _ => True) (fun _ _ => trivial) (fun z _ => ar_rot_B R x0 c rc z) i y trivial, hi]
      · have hu' : part (Sum.inr y : V l m n) ≠ part (Sum.inl a : V l m n) := ext_part_inr y
        have hw' : part (Sum.inr y' : V l m n) ≠ part (Sum.inl a : V l m n) := ext_part_inr y'
        obtain ⟨i, hi⟩ := R.cyc (.inl a) (.inr y) (.inr y') hu' hw'
        refine ⟨i, ?_⟩
        have := ext_iter (R.rot (.inl a)) (ar_rot R x0 c rc (ar_emb (.inl a))) ar_emb
          (fun z => part z ≠ part (Sum.inl a : V l m n)) (fun z hz => R.nbr _ _ hz)
          (fun z hz => by
            obtain ⟨y, rfl⟩ := ext_sym z hz
            exact ar_rot_emb0 R x0 c rc a ha y) i (.inr y) hu'
        exact this.trans (by rw [hi]; rfl)
    · exact ar_cycS R x0 c rc hn hm x u w hu hw
  · obtain ⟨y, rfl⟩ := ext_sym u hu
    obtain ⟨y', rfl⟩ := ext_sym w hw
    obtain ⟨i, hi⟩ := hC y y'
    exact ⟨i, by rw [ext_iter rc (ar_rot R x0 c rc ar_C) Sum.inr (fun _ => True)
      (fun _ _ => trivial) (fun z _ => ar_rot_C R x0 c rc z) i y trivial, hi]⟩

noncomputable def ar_R (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hB : ∀ y y', ∃ i, (ar_rb R x0 c)^[i] y = y') (hC : ∀ y y', ∃ i, rc^[i] y = y') :
    Rot (l + 1) m n where
  rot := ar_rot R x0 c rc
  nbr := ar_nbr R x0 c rc
  cyc := ar_cyc R x0 c rc hn hm hB hC

def ar_ιp : V l m n × V l m n → V (l + 1) m n × V (l + 1) m n
  | (.inr x, v) => if v = .inl x0 ∧ c x = true then (.inr x, ar_C) else (.inr x, ar_emb v)
  | (.inl a, .inr y) =>
    if a = x0 ∧ c y = false then (ar_C, .inr y) else (ar_emb (.inl a), .inr y)
  | (.inl a, .inl b) => (ar_emb (.inl a), ar_emb (.inl b))

theorem ar_back_ιp (p : V l m n × V l m n) :
    ar_back x0 (ar_ιp x0 c p).1 = p.1 ∧ ar_back x0 (ar_ιp x0 c p).2 = p.2 := by
  rcases p with ⟨a | x, b | y⟩
  · simp [ar_ιp, ar_back_emb]
  · simp only [ar_ιp]
    split_ifs with h
    · simp [ar_back_C, h.1]; rfl
    · simp [ar_back_emb]; rfl
  · simp only [ar_ιp]
    split_ifs with h
    · simp [ar_back_C, h.1]; rfl
    · simp [ar_back_emb]; rfl
  · simp [ar_ιp, ar_back]; rfl

theorem ar_ιp_part (p : V l m n × V l m n) (h : part p.1 ≠ part p.2) :
    part (ar_ιp x0 c p).1 ≠ part (ar_ιp x0 c p).2 := by
  rw [← ar_part_back x0, ← ar_part_back x0 (ar_ιp x0 c p).2, (ar_back_ιp x0 c p).1,
    (ar_back_ιp x0 c p).2]
  exact h

def ar_ι (d : Dart l m n) : Dart (l + 1) m n := ⟨ar_ιp x0 c d.1, ar_ιp_part x0 c d.1 d.2⟩

theorem ar_ι_inj : Injective (ar_ι x0 c (l := l) (m := m) (n := n)) := by
  intro d e h
  have h1 := congrArg (fun d => ar_back x0 d.1.1) h
  have h2 := congrArg (fun d => ar_back x0 d.1.2) h
  simp only [ar_ι, (ar_back_ιp x0 c _).1, (ar_back_ιp x0 c _).2] at h1 h2
  exact Subtype.ext (Prod.ext h1 h2)


theorem ar_comm (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : ∀ y y', ∃ i, (ar_rb R x0 c)^[i] y = y')
    (hC : ∀ y y', ∃ i, rc^[i] y = y') (hc : ∀ y, c (ext_ρ R x0 y) = !c y)
    (hodd : ∀ y, c y = true → rc y = ext_ρ R x0 y) (d : Dart l m n) :
    (ar_R R x0 c rc hn hm hB hC).next (ar_ι x0 c d) = ar_ι x0 c (R.next d) := by
  apply Subtype.ext
  show ((ar_ιp x0 c d.1).2, ar_rot R x0 c rc (ar_ιp x0 c d.1).2 (ar_ιp x0 c d.1).1) =
    ar_ιp x0 c (d.1.2, R.rot d.1.2 d.1.1)
  rcases d with ⟨⟨u, v⟩, h⟩
  simp only
  rcases u with a | x
  · rcases v with b | y
    · exact absurd rfl h
    · by_cases ha : a = x0 ∧ c y = false
      · obtain ⟨rfl, hcy⟩ := ha
        have hq := ext_q_ne R a hn hm y
        simp only [ar_ιp, hcy, and_self, if_true, ar_rotS_C, ar_q]
        simp [hq]
      · simp only [ar_ιp, if_neg ha]
        rw [ar_rotS_emb]
        by_cases hax : a = x0
        · subst hax
          have hcy : c y = true := by simpa using ha
          have hq := ext_q_ne R a hn hm y
          simp [hcy, ar_q, hq]
        · simp only [Sum.inl.injEq, hax, if_false]
          by_cases hh : R.rot (.inr y) (.inl a) = .inl x0
          · cases hcy : c y <;> simp [hh, hcy]
          · simp [hh]
  · by_cases hv : v = .inl x0 ∧ c x = true
    · obtain ⟨rfl, hcx⟩ := hv
      simp only [ar_ιp, hcx, and_self, if_true, ar_rot_C, hodd x hcx, ext_rotX, hc,
        Bool.not_true]
    · simp only [ar_ιp, if_neg hv]
      rcases v with b | y
      · have hb := R.nbr (.inl b) (.inr x) (ext_part_inr x)
        obtain ⟨z, hz⟩ := ext_sym _ hb
        by_cases hbx : b = x0
        · subst hbx
          have hcx : c x = false := by simpa using hv
          rw [ar_rot_B, ext_rotX]
          simp [ar_ιp, ar_rb, hcx, hc]
        · rw [ar_rot_emb0 R x0 c rc b hbx, hz]
          simp [hbx, ar_emb]
      · change (Sum.inr y, ar_rot R x0 c rc (.inr y) (ar_emb (.inr x))) = _
        rw [ar_rotS_emb, if_neg (by simp)]
        by_cases hh : R.rot (.inr y) (.inr x) = .inl x0
        · cases hcy : c y <;> simp [hh, hcy]
        · simp [hh]


section darts

variable (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : ∀ y y', ∃ i, (ar_rb R x0 c)^[i] y = y')
  (hC : ∀ y y', ∃ i, rc^[i] y = y') (hc : ∀ y, c (ext_ρ R x0 y) = !c y)

include hc in
theorem ar_c_ρ3i (y : Fin m ⊕ Fin n) : c (ar_ρ3i R x0 y) = !c y := by
  simp [ar_ρ3i, ext_c_ρi R x0 c hc]

include hc in
theorem ar_c_ρ3 (y : Fin m ⊕ Fin n) : c (ar_ρ3 R x0 y) = !c y := by
  simp [ar_ρ3, hc]

theorem ar_ρ3i_ρ3 (y : Fin m ⊕ Fin n) : ar_ρ3i R x0 (ar_ρ3 R x0 y) = y := by
  simp [ar_ρ3i, ar_ρ3, ext_ρi_ρ]

theorem ar_ρ3_ρ3i (y : Fin m ⊕ Fin n) : ar_ρ3 R x0 (ar_ρ3i R x0 y) = y := by
  simp [ar_ρ3i, ar_ρ3, ext_ρ_ρi]

def ar_D0 (y : Fin m ⊕ Fin n) : Dart (l + 1) m n :=
  ⟨(.inr y, ar_emb (.inl x0)), ext_part_inr y⟩

noncomputable def ar_D1 (y : Fin m ⊕ Fin n) : Dart (l + 1) m n :=
  ⟨(ar_emb (.inl x0), .inr (ar_ρ3i R x0 y)), fun h => ext_part_inr _ h.symm⟩

noncomputable def ar_D2 (y : Fin m ⊕ Fin n) : Dart (l + 1) m n :=
  ⟨(.inr (ar_ρ3i R x0 y), ar_C), ext_part_inr _⟩

noncomputable def ar_D3 (y : Fin m ⊕ Fin n) : Dart (l + 1) m n :=
  ⟨(ar_C, .inr (rc (ar_ρ3i R x0 y))), fun h => ext_part_inr _ h.symm⟩

theorem ar_D1_ne_D0 (y y' : Fin m ⊕ Fin n) : ar_D1 R x0 y ≠ ar_D0 x0 y' := by
  intro h
  have := congrArg (fun d => d.1.1) h
  simp [ar_D1, ar_D0, ar_emb] at this

theorem ar_D2_ne_D0 (y y' : Fin m ⊕ Fin n) : ar_D2 R x0 y ≠ ar_D0 x0 y' := by
  intro h
  have : (ar_C : V (l + 1) m n) = ar_emb (.inl x0) := congrArg (fun d => d.1.2) h
  exact ar_C_ne_emb _ this

theorem ar_D3_ne_D0 (y y' : Fin m ⊕ Fin n) : ar_D3 R x0 rc y ≠ ar_D0 x0 y' := by
  intro h
  have := congrArg (fun d => d.1.1) h
  simp [ar_D3, ar_D0, ar_C] at this

theorem ar_D0_ne_D0 {y y' : Fin m ⊕ Fin n} (hne : y ≠ y') : ar_D0 (l := l) x0 y ≠ ar_D0 x0 y' := by
  intro h
  have := congrArg (fun d => d.1.1) h
  simp [ar_D0] at this
  exact hne this

theorem ar_n01 (y : Fin m ⊕ Fin n) (hy : c y = true) :
    (ar_R R x0 c rc hn hm hB hC).next (ar_D0 x0 y) = ar_D1 R x0 y := by
  apply Subtype.ext
  show (ar_emb (.inl x0), ar_rot R x0 c rc (ar_emb (.inl x0)) (.inr y)) =
    (ar_emb (.inl x0), .inr (ar_ρ3i R x0 y))
  rw [ar_rot_B]; simp [ar_rb, hy]

include hc in
theorem ar_n12 (y : Fin m ⊕ Fin n) (hy : c y = true) :
    (ar_R R x0 c rc hn hm hB hC).next (ar_D1 R x0 y) = ar_D2 R x0 y := by
  apply Subtype.ext
  show (Sum.inr (ar_ρ3i R x0 y), ar_rot R x0 c rc (.inr (ar_ρ3i R x0 y)) (ar_emb (.inl x0))) =
    (Sum.inr (ar_ρ3i R x0 y), ar_C)
  rw [ar_rotS_emb, if_pos rfl, ar_c_ρ3i R x0 c hc, hy]; rfl

theorem ar_n23 (y : Fin m ⊕ Fin n) :
    (ar_R R x0 c rc hn hm hB hC).next (ar_D2 R x0 y) = ar_D3 R x0 rc y := by
  apply Subtype.ext
  show (ar_C, ar_rot R x0 c rc ar_C (.inr (ar_ρ3i R x0 y))) = (ar_C, .inr (rc (ar_ρ3i R x0 y)))
  rw [ar_rot_C]

theorem ar_n30 (y : Fin m ⊕ Fin n) (hy : c (rc (ar_ρ3i R x0 y)) = true) :
    (ar_R R x0 c rc hn hm hB hC).next (ar_D3 R x0 rc y) = ar_D0 x0 (rc (ar_ρ3i R x0 y)) := by
  apply Subtype.ext
  show (Sum.inr (rc (ar_ρ3i R x0 y)), ar_rot R x0 c rc (.inr (rc (ar_ρ3i R x0 y))) ar_C) =
    (Sum.inr (rc (ar_ρ3i R x0 y)), ar_emb (.inl x0))
  rw [ar_rotS_C, if_pos hy]

theorem ar_it1 (y : Fin m ⊕ Fin n) (hy : c y = true) :
    ((ar_R R x0 c rc hn hm hB hC).next)^[1] (ar_D0 x0 y) = ar_D1 R x0 y :=
  ar_n01 R x0 c rc hn hm hB hC y hy

include hc in
theorem ar_it2 (y : Fin m ⊕ Fin n) (hy : c y = true) :
    ((ar_R R x0 c rc hn hm hB hC).next)^[2] (ar_D0 x0 y) = ar_D2 R x0 y := by
  rw [iterate_succ_apply', ar_it1 R x0 c rc hn hm hB hC y hy, ar_n12 R x0 c rc hn hm hB hC hc y hy]

include hc in
theorem ar_it3 (y : Fin m ⊕ Fin n) (hy : c y = true) :
    ((ar_R R x0 c rc hn hm hB hC).next)^[3] (ar_D0 x0 y) = ar_D3 R x0 rc y := by
  rw [iterate_succ_apply', ar_it2 R x0 c rc hn hm hB hC hc y hy, ar_n23]

include hc in
theorem ar_it4 (heo : ∀ z, c z = false → c (rc z) = true) (y : Fin m ⊕ Fin n)
    (hy : c y = true) :
    ((ar_R R x0 c rc hn hm hB hC).next)^[4] (ar_D0 x0 y) = ar_D0 x0 (rc (ar_ρ3i R x0 y)) := by
  rw [iterate_succ_apply', ar_it3 R x0 c rc hn hm hB hC hc y hy, ar_n30]
  apply heo
  rw [ar_c_ρ3i R x0 c hc, hy]; rfl

include hc in
theorem ar_card4 (heo : ∀ z, c z = false → c (rc z) = true) (y : Fin m ⊕ Fin n)
    (hy : c y = true) (hT : rc (ar_ρ3i R x0 y) = y) :
    (orb (ar_R R x0 c rc hn hm hB hC).next (ar_D0 x0 y)).card = 4 := by
  apply ar_card_orb (by norm_num)
  · rw [ar_it4 R x0 c rc hn hm hB hC hc heo y hy, hT]
  · intro j hj0 hj
    interval_cases j
    · rw [ar_it1 R x0 c rc hn hm hB hC y hy]; exact ar_D1_ne_D0 R x0 y y
    · rw [ar_it2 R x0 c rc hn hm hB hC hc y hy]; exact ar_D2_ne_D0 R x0 y y
    · rw [ar_it3 R x0 c rc hn hm hB hC hc y hy]; exact ar_D3_ne_D0 R x0 rc y y

include hc in
theorem ar_class (hsurj : ∀ y, c y = true → ∃ z, c z = false ∧ rc z = y)
    (d : Dart (l + 1) m n) :
    (∃ e, ar_ι x0 c e = d) ∨
      ∃ y, c y = true ∧ d ∈ orb (ar_R R x0 c rc hn hm hB hC).next (ar_D0 x0 y) := by
  rcases d with ⟨⟨u, v⟩, h⟩
  have h' : part u ≠ part v := h
  rcases ar_cases u with ⟨a, rfl⟩ | rfl <;> rcases ar_cases v with ⟨b, rfl⟩ | rfl
  · rw [ar_part_emb, ar_part_emb] at h'
    rcases a with a | x <;> rcases b with b | y
    · exact absurd rfl h'
    · by_cases ha : a = x0 ∧ c y = false
      · obtain ⟨hax, hcy⟩ := ha
        rw [hax]
        have hy3 : c (ar_ρ3 R x0 y) = true := by rw [ar_c_ρ3 R x0 c hc, hcy]; rfl
        refine Or.inr ⟨ar_ρ3 R x0 y, hy3, mem_orb.mpr ⟨1, ?_⟩⟩
        rw [ar_it1 R x0 c rc hn hm hB hC _ hy3]
        apply Subtype.ext
        show (ar_emb (.inl x0), Sum.inr (ar_ρ3i R x0 (ar_ρ3 R x0 y))) =
          (ar_emb (.inl x0), ar_emb (.inr y))
        rw [ar_ρ3i_ρ3]; rfl
      · refine Or.inl ⟨⟨(.inl a, .inr y), h'⟩, Subtype.ext ?_⟩
        show ar_ιp x0 c (.inl a, .inr y) = _
        simp only [ar_ιp, if_neg ha]; rfl
    · by_cases hb : b = x0 ∧ c x = true
      · obtain ⟨hbx, hcx⟩ := hb
        rw [hbx]
        exact Or.inr ⟨x, hcx, mem_orb.mpr ⟨0, rfl⟩⟩
      · refine Or.inl ⟨⟨(.inr x, .inl b), h'⟩, Subtype.ext ?_⟩
        show ar_ιp x0 c (.inr x, .inl b) = _
        simp only [ar_ιp]
        rw [if_neg (by simpa using hb)]; rfl
    · refine Or.inl ⟨⟨(.inr x, .inr y), h'⟩, Subtype.ext ?_⟩
      show ar_ιp x0 c (.inr x, .inr y) = _
      simp only [ar_ιp]
      rw [if_neg (by simp)]; rfl
  · rcases a with a | x
    · exact absurd rfl h'
    · cases hcx : c x
      · have hx3 : c (ar_ρ3 R x0 x) = true := by rw [ar_c_ρ3 R x0 c hc, hcx]; rfl
        refine Or.inr ⟨ar_ρ3 R x0 x, hx3, mem_orb.mpr ⟨2, ?_⟩⟩
        rw [ar_it2 R x0 c rc hn hm hB hC hc _ hx3]
        apply Subtype.ext
        show (Sum.inr (ar_ρ3i R x0 (ar_ρ3 R x0 x)), ar_C) = (ar_emb (.inr x), ar_C)
        rw [ar_ρ3i_ρ3]; rfl
      · refine Or.inl ⟨⟨(.inr x, .inl x0), ext_part_inr x⟩, Subtype.ext ?_⟩
        show ar_ιp x0 c (.inr x, .inl x0) = _
        simp only [ar_ιp]
        rw [if_pos (by simp [hcx])]; rfl
  · rcases b with b | y
    · exact absurd rfl h'
    · cases hcy : c y
      · refine Or.inl ⟨⟨(.inl x0, .inr y), fun e => ext_part_inr y e.symm⟩, Subtype.ext ?_⟩
        show ar_ιp x0 c (.inl x0, .inr y) = _
        simp only [ar_ιp]
        rw [if_pos (by simp [hcy])]; rfl
      · obtain ⟨z, hz, hzy⟩ := hsurj y hcy
        have hz3 : c (ar_ρ3 R x0 z) = true := by rw [ar_c_ρ3 R x0 c hc, hz]; rfl
        refine Or.inr ⟨ar_ρ3 R x0 z, hz3, mem_orb.mpr ⟨3, ?_⟩⟩
        rw [ar_it3 R x0 c rc hn hm hB hC hc _ hz3]
        apply Subtype.ext
        show (ar_C, Sum.inr (rc (ar_ρ3i R x0 (ar_ρ3 R x0 z)))) = (ar_C, ar_emb (.inr y))
        rw [ar_ρ3i_ρ3, hzy]; rfl
  · exact absurd rfl h'

end darts


section index

variable (hc : ∀ y, c (ext_ρ R x0 y) = !c y)

theorem ar_period (y0 : Fin m ⊕ Fin n) : minimalPeriod (ext_ρ R x0) y0 = m + n := by
  set f := ext_ρ R x0
  obtain ⟨k, hk, hkp⟩ := exists_period (ext_ρ_inj R x0) y0
  have hp : 0 < minimalPeriod f y0 := IsPeriodicPt.minimalPeriod_pos hk hkp
  set p := minimalPeriod f y0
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

theorem ar_ρs (y : Fin m ⊕ Fin n) : (ext_ρ R x0)^[m + n] y = y := by
  have := iterate_minimalPeriod (f := ext_ρ R x0) (x := y)
  rwa [ar_period] at this

variable (e0 : Fin m ⊕ Fin n)

def ar_x (i : ℕ) : Fin m ⊕ Fin n := (ext_ρ R x0)^[i] e0

theorem ar_x_zero : ar_x R x0 e0 0 = e0 := rfl

theorem ar_x_s : ar_x R x0 e0 (m + n) = e0 := ar_ρs R x0 e0

theorem ar_x_add_s (i : ℕ) : ar_x R x0 e0 (i + (m + n)) = ar_x R x0 e0 i := by
  unfold ar_x; rw [iterate_add_apply, ar_ρs]

theorem ar_x_add_mul (i q : ℕ) : ar_x R x0 e0 (i + (m + n) * q) = ar_x R x0 e0 i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show i + (m + n) * (q + 1) = (i + (m + n) * q) + (m + n) by ring, ar_x_add_s, ih]

theorem ar_x_mod (i : ℕ) : ar_x R x0 e0 (i % (m + n)) = ar_x R x0 e0 i := by
  conv_rhs => rw [← Nat.mod_add_div i (m + n)]
  rw [ar_x_add_mul]

theorem ar_x_succ (i : ℕ) : ext_ρ R x0 (ar_x R x0 e0 i) = ar_x R x0 e0 (i + 1) :=
  (iterate_succ_apply' _ _ _).symm

theorem ar_x_inj {i j : ℕ} (hi : i < m + n) (hj : j < m + n)
    (h : ar_x R x0 e0 i = ar_x R x0 e0 j) : i = j := by
  have hp := ar_period R x0 e0
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (hp ▸ hi) (hp ▸ hj)).mp h

theorem ar_x_surj (y : Fin m ⊕ Fin n) : ∃ i, ar_x R x0 e0 i = y := ext_reach R x0 e0 y

include hc in
theorem ar_c_x (he0 : c e0 = false) (i : ℕ) : c (ar_x R x0 e0 i) = decide (i % 2 = 1) := by
  induction i with
  | zero => simp [ar_x, he0]
  | succ i ih =>
    rw [← ar_x_succ, hc, ih]
    by_cases h : i % 2 = 1
    · simp [h, show ¬ ((i + 1) % 2 = 1) by omega]
    · simp [h, show (i + 1) % 2 = 1 by omega]

theorem ar_ρ3_x (i : ℕ) : ar_ρ3 R x0 (ar_x R x0 e0 i) = ar_x R x0 e0 (i + 3) := by
  simp only [ar_ρ3, ar_x_succ]

theorem ar_ρ3i_x (i : ℕ) : ar_ρ3i R x0 (ar_x R x0 e0 (i + 3)) = ar_x R x0 e0 i := by
  rw [← ar_ρ3_x, ar_ρ3i_ρ3]

include hc in
theorem ar_rb_cyc (hm : 1 ≤ m) (hs : (m + n) % 2 = 0) (he0 : c e0 = false) :
    ∀ y y', ∃ i, (ar_rb R x0 c)^[i] y = y' := by
  have hcx := ar_c_x R x0 c hc e0 he0
  set x := ar_x R x0 e0 with hx
  set f := ar_rb R x0 c with hf
  have hE : ∀ i, i % 2 = 0 → f (x i) = x (i + 1) := by
    intro i hi
    rw [hf, ar_rb, hcx, if_neg (by simp; omega)]; exact ar_x_succ R x0 e0 i
  have hO : ∀ i, i % 2 = 0 → f (x (i + 3)) = x i := by
    intro i hi
    rw [hf, ar_rb, hcx, if_pos (by simp; omega)]; exact ar_ρ3i_x R x0 e0 i
  have hj : ∀ j i, i % 2 = 0 → f^[2 * j] (x (2 * j + i)) = x i := by
    intro j
    induction j with
    | zero => intro i _; simp
    | succ j ih =>
      intro i hi
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, iterate_add_apply,
        show (f^[2]) (x (2 * j + 2 + i)) = f (f (x (2 * j + 2 + i))) from rfl,
        show 2 * j + 2 + i = (2 * j + i) + 2 by ring, hE _ (by omega),
        show 2 * j + i + 2 + 1 = (2 * j + i) + 3 by ring, hO _ (by omega), ih i hi]
  have hxs : x (m + n) = e0 := ar_x_s R x0 e0
  have hper : f^[m + n] e0 = e0 := by
    have := hj ((m + n) / 2) 0 rfl
    rw [show 2 * ((m + n) / 2) + 0 = m + n by omega, show 2 * ((m + n) / 2) = m + n by omega,
      hxs] at this
    exact this
  have hall : ∀ w, ∃ j, f^[j] e0 = w := by
    intro w
    obtain ⟨k, rfl⟩ := ar_x_surj R x0 e0 w
    rw [← ar_x_mod, ← hx]
    have hk : k % (m + n) < m + n := Nat.mod_lt _ (by omega)
    set k' := k % (m + n)
    rcases Nat.mod_two_eq_zero_or_one k' with hev | hod
    · refine ⟨m + n - k', ?_⟩
      have := hj ((m + n - k') / 2) k' hev
      rw [show 2 * ((m + n - k') / 2) = m + n - k' by omega,
        show m + n - k' + k' = m + n by omega, hxs] at this
      exact this
    · refine ⟨1 + (m + n - (k' - 1)), ?_⟩
      have := hj ((m + n - (k' - 1)) / 2) (k' - 1) (by omega)
      rw [show 2 * ((m + n - (k' - 1)) / 2) = m + n - (k' - 1) by omega,
        show m + n - (k' - 1) + (k' - 1) = m + n by omega, hxs] at this
      rw [iterate_add_apply, this, iterate_one, hE _ (by omega),
        show k' - 1 + 1 = k' by omega]
  exact ar_cyc_root f e0 (m + n) (by omega) hper hall

include hc in
theorem ar_rc2_cyc (hs : (m + n) % 4 = 2) (he0 : c e0 = false) :
    ∀ y y', ∃ i, (ar_rc2 R x0 c)^[i] y = y' := by
  have hcx := ar_c_x R x0 c hc e0 he0
  set x := ar_x R x0 e0 with hx
  set f := ar_rc2 R x0 c with hf
  have hO : ∀ i, i % 2 = 1 → f (x i) = x (i + 1) := by
    intro i hi
    rw [hf, ar_rc2, hcx, if_pos (by simp; omega)]; exact ar_x_succ R x0 e0 i
  have hE : ∀ i, i % 2 = 0 → f (x i) = x (i + 3) := by
    intro i hi
    rw [hf, ar_rc2, hcx, if_neg (by simp; omega)]; exact ar_ρ3_x R x0 e0 i
  have hj : ∀ j i, i % 2 = 1 → f^[2 * j] (x i) = x (i + 4 * j) := by
    intro j
    induction j with
    | zero => intro i _; simp
    | succ j ih =>
      intro i hi
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, iterate_add_apply,
        show (f^[2]) (x i) = f (f (x i)) from rfl, hO i hi, hE _ (by omega),
        ih _ (by omega)]
      congr 1; ring
  obtain ⟨t, ht⟩ : ∃ t, m + n = 4 * t + 2 := ⟨(m + n) / 4, by omega⟩
  have hodd : ∀ k, k % 2 = 1 → ∃ j, f^[j] (x 1) = x k := by
    intro k hk
    obtain ⟨a, rfl⟩ : ∃ a, k = 2 * a + 1 := ⟨k / 2, by omega⟩
    refine ⟨2 * (a * (t + 1)), ?_⟩
    rw [hj _ 1 rfl, show 1 + 4 * (a * (t + 1)) = (2 * a + 1) + (m + n) * a by rw [ht]; ring,
      hx, ar_x_add_mul]
  have hall : ∀ w, ∃ j, f^[j] (x 1) = w := by
    intro w
    obtain ⟨k, rfl⟩ := ar_x_surj R x0 e0 w
    rw [← hx]
    rcases Nat.mod_two_eq_zero_or_one k with hev | hod
    · obtain ⟨j, hj'⟩ := hodd (k + (m + n) - 1) (by omega)
      refine ⟨1 + j, ?_⟩
      rw [iterate_add_apply, hj', iterate_one, hO _ (by omega),
        show k + (m + n) - 1 + 1 = k + (m + n) by omega, hx, ar_x_add_s]
    · exact hodd k hod
  have hper : f^[2 * (2 * t + 1)] (x 1) = x 1 := by
    rw [hj _ 1 rfl, show 1 + 4 * (2 * t + 1) = 1 + (m + n) * 2 by rw [ht]; ring, hx,
      ar_x_add_mul]
  exact ar_cyc_root f (x 1) (2 * (2 * t + 1)) (by omega) hper hall

theorem ar_ρi_x (i : ℕ) : ext_ρi R x0 (ar_x R x0 e0 (i + 1)) = ar_x R x0 e0 i := by
  rw [← ar_x_succ, ext_ρi_ρ]

theorem ar_x_three : ar_ρ3 R x0 e0 = ar_x R x0 e0 3 := ar_ρ3_x R x0 e0 0

theorem ar_z2 {t : ℕ} (ht : m + n = 4 * t + 4) :
    ext_ρi R x0 (ext_ρi R x0 e0) = ar_x R x0 e0 (4 * t + 2) := by
  have h : e0 = ar_x R x0 e0 (4 * t + 2 + 1 + 1) := by
    rw [show 4 * t + 2 + 1 + 1 = m + n by omega, ar_x_s]
  conv_lhs => rw [h]
  rw [ar_ρi_x, ar_ρi_x]

include hc in
theorem ar_rc4_cyc (hs : (m + n) % 4 = 0) (hm : 1 ≤ m) (hn : 1 ≤ n) (he0 : c e0 = false) :
    ∀ y y', ∃ i, (ar_rc4 R x0 c e0)^[i] y = y' := by
  have hcx := ar_c_x R x0 c hc e0 he0
  obtain ⟨t, ht⟩ : ∃ t, m + n = 4 * t + 4 := ⟨(m + n) / 4 - 1, by omega⟩
  have hx2 := ar_z2 R x0 e0 ht
  set x := ar_x R x0 e0 with hx
  set f := ar_rc4 R x0 c e0 with hf
  have hinj : ∀ i j, i < 4 * t + 4 → j < 4 * t + 4 → x i = x j → i = j := fun i j hi hj h =>
    ar_x_inj R x0 e0 (by omega) (by omega) h
  have hO : ∀ i, i % 2 = 1 → f (x i) = x (i + 1) := by
    intro i hi
    have hci : c (x i) = true := by rw [hcx]; simp [hi]
    have h1 : x i ≠ e0 := fun h => by rw [h, he0] at hci; exact absurd hci (by simp)
    have h2 : x i ≠ ext_ρi R x0 (ext_ρi R x0 e0) := fun h => by
      rw [h, hx2, hcx, decide_eq_true_eq] at hci; omega
    rw [hf, ar_rc4, if_neg h1, if_neg h2, ar_rc2, if_pos hci]; exact ar_x_succ R x0 e0 i
  have hE : ∀ i, i % 2 = 0 → i < 4 * t + 4 → 0 < i → i ≠ 4 * t + 2 → f (x i) = x (i + 3) := by
    intro i hi hlt hpos hne
    have hci : c (x i) = false := by rw [hcx]; simp; omega
    have h1 : x i ≠ e0 := fun h => by
      have := hinj i 0 hlt (by omega) h; omega
    have h2 : x i ≠ ext_ρi R x0 (ext_ρi R x0 e0) := fun h => by
      rw [hx2] at h; have := hinj _ _ hlt (by omega) h; omega
    rw [hf, ar_rc4, if_neg h1, if_neg h2, ar_rc2, if_neg (by simp [hci])]
    exact ar_ρ3_x R x0 e0 i
  have hZ : f (x 0) = x 1 := by
    show ar_rc4 R x0 c e0 e0 = ext_ρ R x0 e0
    simp [ar_rc4]
  have hz2ne : ext_ρi R x0 (ext_ρi R x0 e0) ≠ e0 := fun h => by
    rw [hx2] at h; have := hinj _ 0 (by omega) (by omega) h; omega
  have hS : f (x (4 * t + 2)) = x 3 := by
    rw [← hx2, hf, ar_rc4, if_neg hz2ne, if_pos rfl, ar_x_three]
  have hxs : x (4 * t + 4) = x 0 := by rw [← ht]; exact ar_x_s R x0 e0
  have ha : ∀ a, a ≤ t → f^[2 * a] (x 1) = x (4 * a + 1) := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
      intro ha
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply',
        ih (by omega), hO _ (by omega), hE _ (by omega) (by omega) (by omega) (by omega)]
      congr 1
  have hb : f^[2 * (t + 1)] (x 1) = x 3 := by
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply',
      ha t le_rfl, hO _ (by omega), hS]
  have hc3 : ∀ a, a ≤ t → f^[2 * a] (x 3) = x (4 * a + 3) := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
      intro ha
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply',
        ih (by omega), hO _ (by omega), hE _ (by omega) (by omega) (by omega) (by omega)]
      exact congrArg x (by omega)
  have hd : f^[2 * (t + 1)] (x 3) = x 1 := by
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply',
      hc3 t le_rfl, hO _ (by omega), hxs, hZ]
  have hper : f^[4 * (t + 1)] (x 1) = x 1 := by
    rw [show 4 * (t + 1) = 2 * (t + 1) + 2 * (t + 1) by ring, iterate_add_apply, hb, hd]
  have hreach : ∀ k, k % 2 = 1 → k < 4 * t + 4 → ∃ j, f^[j] (x 1) = x k := by
    intro k hk hlt
    rcases Nat.lt_or_ge (k % 4) 2 with h4 | h4
    · refine ⟨2 * (k / 4), ?_⟩
      rw [ha _ (by omega)]; congr 1; omega
    · refine ⟨2 * (k / 4) + 2 * (t + 1), ?_⟩
      rw [iterate_add_apply, hb, hc3 _ (by omega)]; congr 1; omega
  have hall : ∀ w, ∃ j, f^[j] (x 1) = w := by
    intro w
    obtain ⟨k, rfl⟩ := ar_x_surj R x0 e0 w
    rw [← ar_x_mod, ← hx]
    have hk : k % (m + n) < 4 * t + 4 := by rw [← ht]; exact Nat.mod_lt _ (by omega)
    set k' := k % (m + n)
    rcases Nat.mod_two_eq_zero_or_one k' with hev | hod
    · rcases Nat.eq_zero_or_pos k' with h0 | hpos
      · obtain ⟨j, hj⟩ := hreach (4 * t + 3) (by omega) (by omega)
        refine ⟨1 + j, ?_⟩
        rw [iterate_add_apply, hj, iterate_one, hO _ (by omega), h0, hxs]
      · obtain ⟨j, hj⟩ := hreach (k' - 1) (by omega) (by omega)
        refine ⟨1 + j, ?_⟩
        rw [iterate_add_apply, hj, iterate_one, hO _ (by omega), show k' - 1 + 1 = k' by omega]
    · exact hreach k' hod hk
  exact ar_cyc_root f (x 1) (4 * (t + 1)) (by omega) hper hall

end index

end construction

theorem ar_colour0 (R : Rot l m n) (x0 : Fin l) (hs : (m + n) % 2 = 0) (hm : 1 ≤ m) :
    ∃ c : Fin m ⊕ Fin n → Bool, (∀ y, c (ext_ρ R x0 y) = !c y) ∧ ∃ e0, c e0 = false := by
  obtain ⟨c, hc⟩ := ext_colour R x0 hs hm
  let e0 : Fin m ⊕ Fin n := .inl ⟨0, hm⟩
  refine ⟨fun y => if c e0 then !c y else c y, fun y => ?_, e0, ?_⟩
  · cases h : c e0 <;> simp [hc]
  · cases h : c e0 <;> simp [h]

/-- One more row when `m + n ≡ 2 (mod 4)`: exactly `(m + n) / 2` new faces. -/
theorem add_row (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (hs : (m + n) % 4 = 2) (R : Rot l m n) :
    ∃ R' : Rot (l + 1) m n, 2 * R'.faces = 2 * R.faces + (m + n) := by
  have hs2 : (m + n) % 2 = 0 := by omega
  obtain ⟨c, hc, e0, he0⟩ := ar_colour0 R ⟨0, hl⟩ hs2 hm
  set x0 : Fin l := ⟨0, hl⟩
  have hB := ar_rb_cyc R x0 c hc e0 hm hs2 he0
  have hC := ar_rc2_cyc R x0 c hc e0 hs he0
  have hodd : ∀ y, c y = true → ar_rc2 R x0 c y = ext_ρ R x0 y := fun y h => by
    simp [ar_rc2, h]
  have hT : ∀ y, c y = true → ar_rc2 R x0 c (ar_ρ3i R x0 y) = y := fun y h => by
    rw [ar_rc2, ar_c_ρ3i R x0 c hc, h]; simp [ar_ρ3_ρ3i]
  have hsurj : ∀ y, c y = true → ∃ z, c z = false ∧ ar_rc2 R x0 c z = y := fun y h =>
    ⟨ar_ρ3i R x0 y, by rw [ar_c_ρ3i R x0 c hc, h]; rfl, hT y h⟩
  have heo : ∀ z, c z = false → c (ar_rc2 R x0 c z) = true := fun z h => by
    rw [ar_rc2, h]; simp [ar_c_ρ3 R x0 c hc, h]
  refine ⟨ar_R R x0 c (ar_rc2 R x0 c) hn hm hB hC, ?_⟩
  have key := norb_extend (next_inj R) (next_inj (ar_R R x0 c (ar_rc2 R x0 c) hn hm hB hC))
    (ar_ι x0 c) (ar_ι_inj x0 c) (ar_comm R x0 c _ hn hm hB hC hc hodd) 4 (by norm_num)
    (fun y hy => by
      rcases ar_class R x0 c _ hn hm hB hC hc hsurj y with ⟨d, hd⟩ | ⟨x, hx, hmem⟩
      · exact absurd ⟨d, hd⟩ hy
      · rw [orb_eq_of_mem (next_inj _) hmem]
        exact ar_card4 R x0 c _ hn hm hB hC hc heo x hx (hT x hx))
  rw [card_dart, card_dart] at key
  have e : 2 * ((l + 1) * m + (l + 1) * n + m * n) =
      2 * (l * m + l * n + m * n) + 2 * (m + n) := by ring
  rw [e, Nat.add_sub_cancel_left] at key
  rw [faces_eq, faces_eq]
  omega

/-- One more row when `4 ∣ m + n`: exactly `(m + n) / 2 - 1` new faces. -/
theorem add_row4 (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (hs : (m + n) % 4 = 0) (R : Rot l m n) :
    ∃ R' : Rot (l + 1) m n, 2 * R'.faces + 2 = 2 * R.faces + (m + n) := by
  have hs2 : (m + n) % 2 = 0 := by omega
  obtain ⟨c, hc, e0, he0⟩ := ar_colour0 R ⟨0, hl⟩ hs2 hm
  set x0 : Fin l := ⟨0, hl⟩
  obtain ⟨t, ht⟩ : ∃ t, m + n = 4 * t + 4 := ⟨(m + n) / 4 - 1, by omega⟩
  have hB := ar_rb_cyc R x0 c hc e0 hm hs2 he0
  have hC := ar_rc4_cyc R x0 c hc e0 hs hm hn he0
  set rc := ar_rc4 R x0 c e0 with hrc
  set z2 := ext_ρi R x0 (ext_ρi R x0 e0) with hz2
  set y1 := ext_ρ R x0 e0 with hy1
  set y3 := ar_ρ3 R x0 e0 with hy3
  have hinj : ∀ i j, i < 4 * t + 4 → j < 4 * t + 4 →
      ar_x R x0 e0 i = ar_x R x0 e0 j → i = j := fun i j hi hj h =>
    ar_x_inj R x0 e0 (by omega) (by omega) h
  have hz2x : z2 = ar_x R x0 e0 (4 * t + 2) := ar_z2 R x0 e0 ht
  have hz2ne : z2 ≠ e0 := fun h => by
    rw [hz2x] at h; have := hinj _ 0 (by omega) (by omega) h; omega
  have hy13 : y1 ≠ y3 := fun h => by
    rw [hy3, ar_x_three] at h; have := hinj 1 3 (by omega) (by omega) h; omega
  have hcy1 : c y1 = true := by rw [hy1, hc, he0]; rfl
  have hcy3 : c y3 = true := by rw [hy3, ar_c_ρ3 R x0 c hc, he0]; rfl
  have hcz2 : c z2 = false := by rw [hz2, ext_c_ρi R x0 c hc, ext_c_ρi R x0 c hc, he0]; rfl
  have hρ3i1 : ar_ρ3i R x0 y1 = z2 := by simp [ar_ρ3i, hy1, hz2, ext_ρi_ρ]
  have hρ3i3 : ar_ρ3i R x0 y3 = e0 := ar_ρ3i_ρ3 R x0 e0
  have hrz2 : rc z2 = y3 := by rw [hrc, ar_rc4, if_neg hz2ne, if_pos rfl]
  have hre0 : rc e0 = y1 := by rw [hrc, ar_rc4, if_pos rfl]
  have hodd : ∀ y, c y = true → rc y = ext_ρ R x0 y := fun y h => by
    have h1 : y ≠ e0 := fun e => by rw [e, he0] at h; exact absurd h (by simp)
    have h2 : y ≠ z2 := fun e => by rw [e, hcz2] at h; exact absurd h (by simp)
    rw [hrc, ar_rc4, if_neg h1, if_neg h2, ar_rc2, if_pos h]
  have hT : ∀ y, c y = true → y ≠ y1 → y ≠ y3 → rc (ar_ρ3i R x0 y) = y := fun y h h1 h3 => by
    have hn1 : ar_ρ3i R x0 y ≠ e0 := fun e => h3 (by rw [← ar_ρ3_ρ3i R x0 y, e])
    have hn2 : ar_ρ3i R x0 y ≠ z2 := fun e => h1 (by
      rw [← ar_ρ3_ρ3i R x0 y, e, hz2, hy1]; simp [ar_ρ3, ext_ρ_ρi])
    rw [hrc, ar_rc4, if_neg hn1, if_neg hn2, ar_rc2, ar_c_ρ3i R x0 c hc, h]
    simp [ar_ρ3_ρ3i]
  have hsurj : ∀ y, c y = true → ∃ z, c z = false ∧ rc z = y := by
    intro y h
    by_cases h1 : y = y1
    · exact ⟨e0, he0, by rw [hre0, h1]⟩
    · by_cases h3 : y = y3
      · exact ⟨z2, hcz2, by rw [hrz2, h3]⟩
      · exact ⟨ar_ρ3i R x0 y, by rw [ar_c_ρ3i R x0 c hc, h]; rfl, hT y h h1 h3⟩
  have heo : ∀ z, c z = false → c (rc z) = true := by
    intro z h
    by_cases h1 : z = e0
    · rw [h1, hre0, hcy1]
    · by_cases h2 : z = z2
      · rw [h2, hrz2, hcy3]
      · rw [hrc, ar_rc4, if_neg h1, if_neg h2, ar_rc2, h]
        simp [ar_c_ρ3 R x0 c hc, h]
  set R' := ar_R R x0 c rc hn hm hB hC with hR'
  refine ⟨R', ?_⟩
  have h4a : (R'.next)^[4] (ar_D0 x0 y1) = ar_D0 x0 y3 := by
    rw [ar_it4 R x0 c rc hn hm hB hC hc heo y1 hcy1, hρ3i1, hrz2]
  have h4b : (R'.next)^[4] (ar_D0 x0 y3) = ar_D0 x0 y1 := by
    rw [ar_it4 R x0 c rc hn hm hB hC hc heo y3 hcy3, hρ3i3, hre0]
  have hcard8 : (orb R'.next (ar_D0 x0 y1)).card = 2 * 4 := by
    apply ar_card_orb (by norm_num)
    · rw [show 2 * 4 = 4 + 4 from rfl, iterate_add_apply, h4a, h4b]
    · intro j hj0 hj
      have e1 := ar_it1 R x0 c rc hn hm hB hC
      have e2 := ar_it2 R x0 c rc hn hm hB hC hc
      have e3 := ar_it3 R x0 c rc hn hm hB hC hc
      interval_cases j
      · rw [e1 _ hcy1]; exact ar_D1_ne_D0 R x0 _ _
      · rw [e2 _ hcy1]; exact ar_D2_ne_D0 R x0 _ _
      · rw [e3 _ hcy1]; exact ar_D3_ne_D0 R x0 rc _ _
      · rw [h4a]; exact ar_D0_ne_D0 x0 (Ne.symm hy13)
      · rw [show 5 = 1 + 4 from rfl, iterate_add_apply, h4a, e1 _ hcy3]
        exact ar_D1_ne_D0 R x0 _ _
      · rw [show 6 = 2 + 4 from rfl, iterate_add_apply, h4a, e2 _ hcy3]
        exact ar_D2_ne_D0 R x0 _ _
      · rw [show 7 = 3 + 4 from rfl, iterate_add_apply, h4a, e3 _ hcy3]
        exact ar_D3_ne_D0 R x0 rc _ _
  have hz : ar_D0 x0 y1 ∉ Set.range (ar_ι x0 c) := by
    rintro ⟨⟨⟨u, v⟩, hp⟩, he⟩
    have h1 := congrArg (fun d => ar_back x0 d.1.1) he
    have h2 := congrArg (fun d => ar_back x0 d.1.2) he
    simp only [ar_ι, (ar_back_ιp x0 c _).1, (ar_back_ιp x0 c _).2] at h1 h2
    have h1' : u = .inr y1 := h1
    have h2' : v = .inl x0 := by rw [h2]; exact ar_back_emb (m := m) (n := n) x0 (.inl x0)
    subst h1' h2'
    have := congrArg (fun d => d.1.2) he
    simp [ar_ι, ar_ιp, hcy1, ar_D0] at this
    exact ar_C_ne_emb _ this
  have key := ar_norb_extend_exc (next_inj R) (next_inj R') (ar_ι x0 c) (ar_ι_inj x0 c)
    (ar_comm R x0 c rc hn hm hB hC hc hodd) 4 (by norm_num) (ar_D0 x0 y1) hz hcard8
    (fun y hy hy' => by
      rcases ar_class R x0 c rc hn hm hB hC hc hsurj y with ⟨d, hd⟩ | ⟨x, hx, hmem⟩
      · exact absurd ⟨d, hd⟩ hy
      · rw [orb_eq_of_mem (next_inj _) hmem]
        by_cases h1 : x = y1
        · rw [h1] at hmem; exact absurd hmem hy'
        · by_cases h3 : x = y3
          · exfalso; apply hy'
            have hm3 : ar_D0 x0 y3 ∈ orb R'.next (ar_D0 x0 y1) := mem_orb.mpr ⟨4, h4a⟩
            rw [← orb_eq_of_mem (next_inj _) hm3, ← h3]; exact hmem
          · exact ar_card4 R x0 c rc hn hm hB hC hc heo x hx (hT x hx h1 h3))
  rw [card_dart, card_dart] at key
  have e : 2 * ((l + 1) * m + (l + 1) * n + m * n) =
      2 * (l * m + l * n + m * n) + 2 * (m + n) := by ring
  rw [e, Nat.add_sub_cancel_left] at key
  rw [faces_eq, faces_eq]
  omega

/-- When `m + n ≡ 2 (mod 4)` the formula has no rounding, and one more row keeps the genus
minimal. -/
theorem isMin_add_row (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hs : (m + n) % 4 = 2)
    (R : Rot l m n) (h : IsMin R) : ∃ R' : Rot (l + 1) m n, IsMin R' := by
  obtain ⟨R', hR'⟩ := add_row hn (by omega) (by omega) hs R
  refine ⟨R', ?_⟩
  unfold IsMin at h ⊢
  obtain ⟨t, ht⟩ : ∃ t, m + n = 4 * t + 2 := ⟨(m + n) / 4, by omega⟩
  have hW : W (l + 1) m n = W l m n + t := by
    unfold W
    rw [ht, show 4 * t + 2 - 2 = 4 * t by omega]
    rcases Nat.lt_or_ge l 2 with hl | hl
    · have : t = 0 := by omega
      subst this
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
      rw [show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega,
        show (k + 1) * (4 * t) + 3 = (k * (4 * t) + 3) + 4 * t by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
  rw [hW]
  have e1 : (l + 1) * m + (l + 1) * n + m * n = (l * m + l * n + m * n) + (m + n) := by ring
  rw [e1]
  omega

/-- When `4 ∣ m + n` and `l` is even, one more row keeps the genus minimal (the formula rounds
up at the odd value `l + 1`, which pays for the missing face). -/
theorem isMin_add_row4 (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hs : (m + n) % 4 = 0)
    (hl2 : l % 2 = 0) (R : Rot l m n) (h : IsMin R) : ∃ R' : Rot (l + 1) m n, IsMin R' := by
  obtain ⟨R', hR'⟩ := add_row4 hn (by omega) (by omega) hs R
  refine ⟨R', ?_⟩
  unfold IsMin at h ⊢
  obtain ⟨t, ht⟩ : ∃ t, m + n = 4 * t + 4 := ⟨(m + n) / 4 - 1, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, l = 2 * u + 2 := ⟨(l - 2) / 2, by omega⟩
  have hW1 : W l m n = u * (2 * t + 1) := by
    unfold W
    rw [ht, hu, show 4 * t + 4 - 2 = 4 * t + 2 by omega, show 2 * u + 2 - 2 = 2 * u by omega,
      show 2 * u * (4 * t + 2) + 3 = 3 + 4 * (u * (2 * t + 1)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    omega
  have hW2 : W (l + 1) m n = u * (2 * t + 1) + (t + 1) := by
    unfold W
    rw [ht, hu, show 4 * t + 4 - 2 = 4 * t + 2 by omega,
      show 2 * u + 2 + 1 - 2 = 2 * u + 1 by omega,
      show (2 * u + 1) * (4 * t + 2) + 3 = (4 * t + 5) + 4 * (u * (2 * t + 1)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    omega
  rw [hW2]
  rw [hW1] at h
  have e1 : (l + 1) * m + (l + 1) * n + m * n = (l * m + l * n + m * n) + (m + n) := by ring
  rw [e1]
  omega

/-- For `m + n ≡ 2 (mod 4)`: any number of rows can be added. -/
theorem isMin_add_rows (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hs : (m + n) % 4 = 2)
    (R : Rot l m n) (h : IsMin R) (j : ℕ) : ∃ R' : Rot (l + j) m n, IsMin R' := by
  induction j with
  | zero => exact ⟨R, h⟩
  | succ j ih =>
    obtain ⟨R₁, h₁⟩ := ih
    obtain ⟨R₂, h₂⟩ := isMin_add_row hn hnm (by omega) hs R₁ h₁
    rw [show l + (j + 1) = l + j + 1 by ring]
    exact ⟨R₂, h₂⟩

end WhiteGenus
