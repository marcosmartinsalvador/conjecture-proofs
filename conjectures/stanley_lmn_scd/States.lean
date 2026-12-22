import conjectures.stanley_lmn_scd.Statement

/-!
# Growing chains outwards from the middle

`State m n i π`: the ranks `i, ..., mn - i` are split into symmetric chains, and the chain that starts
at `x` (rank `i`) ends at the complement of `π x`.
-/

namespace StanleyLmn

open Finset

variable {m n : ℕ}

/-- complement -/
def compl (y : L m n) : L m n :=
  ⟨fun a => Fin.rev (y.1 (Fin.rev a)), fun a b h => by
    simp only [Fin.rev_le_rev]
    exact y.2 (Fin.rev_le_rev.2 h)⟩

theorem compl_compl' (y : L m n) : compl (compl y) = y := by
  apply Subtype.ext; funext a; simp [compl]

theorem compl_inj {y z : L m n} (h : compl y = compl z) : y = z := by
  rw [← compl_compl' y, h, compl_compl']

theorem compl_le {y z : L m n} (h : y ≤ z) : compl z ≤ compl y := by
  intro a
  simp only [compl, Fin.rev_le_rev]
  exact h _

theorem rank_compl (y : L m n) : rank (compl y) + rank y = m * n := by
  unfold rank
  have h1 : ∑ a, ((compl y).1 a : ℕ) = ∑ a, (n - (y.1 a : ℕ)) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun a => (n - (y.1 a : ℕ)))]
    refine sum_congr rfl fun a _ => ?_
    simp [compl, Fin.val_rev]
  rw [h1, ← sum_add_distrib]
  have h2 : ∀ a ∈ (univ : Finset (Fin m)), n - (y.1 a : ℕ) + (y.1 a : ℕ) = n := by
    intro a _
    have := (y.1 a).2
    omega
  rw [sum_congr rfl h2]
  simp

theorem rank_mono {y z : L m n} (h : y ≤ z) : rank y ≤ rank z :=
  sum_le_sum fun a _ => Fin.le_def.1 (h a)

theorem eq_of_le_of_rank {y z : L m n} (h : y ≤ z) (hr : rank y = rank z) : y = z := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  exact (sum_eq_sum_iff_of_le (fun a _ => Fin.le_def.1 (h a))).1 hr a (mem_univ a)

/-- the elements of rank `i` -/
abbrev Lev (m n i : ℕ) : Type := {y : L m n // rank y = i}

/-- See the header. -/
def State (m n i : ℕ) (π : Equiv.Perm (Lev m n i)) : Prop :=
  ∃ D : Finset (Finset (L m n)),
    (∀ y : L m n, i ≤ rank y → rank y + i ≤ m * n → ∃! C, C ∈ D ∧ y ∈ C) ∧
    (∀ C ∈ D, IsChain (· ≤ ·) (C : Set (L m n)) ∧
      ∃ r, i ≤ r ∧ 2 * r ≤ m * n ∧ C.image rank = Finset.Icc r (m * n - r)) ∧
    ∀ x : Lev m n i, ∀ C ∈ D, x.1 ∈ C → compl (π x).1 ∈ C

theorem scd_of_state {π : Equiv.Perm (Lev m n 0)} (h : State m n 0 π) :
    ∃ D : Finset (Finset (L m n)), IsSymmetricChainDecomposition m n D := by
  obtain ⟨D, h1, h2, -⟩ := h
  refine ⟨D, fun y => h1 y (Nat.zero_le _) ?_, fun C hC => ?_⟩
  · have := rank_compl y; omega
  · obtain ⟨h3, r, -, h4, h5⟩ := h2 C hC
    exact ⟨h3, r, h4, h5⟩

/-- in a chain, elements are determined by their rank -/
theorem chain_eq {C : Finset (L m n)} (hC : IsChain (· ≤ ·) (C : Set (L m n))) {y z : L m n}
    (hy : y ∈ C) (hz : z ∈ C) (h : rank y = rank z) : y = z := by
  rcases hC.total hy hz with h1 | h1
  · exact eq_of_le_of_rank h1 h
  · exact (eq_of_le_of_rank h1 h.symm).symm

theorem chain_le {C : Finset (L m n)} (hC : IsChain (· ≤ ·) (C : Set (L m n))) {y z : L m n}
    (hy : y ∈ C) (hz : z ∈ C) (h : rank y ≤ rank z) : y ≤ z := by
  rcases hC.total hy hz with h1 | h1
  · exact h1
  · have := rank_mono h1
    exact (chain_eq hC hy hz (le_antisymm h this)).le

/-- One step down. -/
theorem state_step {i : ℕ} (hi : 2 * (i + 1) ≤ m * n) {π : Equiv.Perm (Lev m n (i + 1))}
    (h : State m n (i + 1) π) (f g : Lev m n i → Lev m n (i + 1)) (π' : Equiv.Perm (Lev m n i))
    (hf : Function.Injective f) (hfl : ∀ y, y.1 ≤ (f y).1) (hgl : ∀ y, y.1 ≤ (g y).1)
    (hfg : ∀ y, π (f y) = g (π' y)) : State m n i π' := by
  classical
  obtain ⟨D, h1, h2, h3⟩ := h
  have hg : Function.Injective g := by
    intro y y' he
    have h4 := hfg (π'.symm y)
    have h5 := hfg (π'.symm y')
    rw [Equiv.apply_symm_apply] at h4 h5
    have := hf (π.injective (h4.trans (he.trans h5.symm)))
    exact π'.symm.injective this
  let lo : Finset (L m n) → Finset (L m n) := fun C =>
    (univ.filter fun y : Lev m n i => (f y).1 ∈ C).image Subtype.val
  let up : Finset (L m n) → Finset (L m n) := fun C =>
    (univ.filter fun y : Lev m n i => compl (g y).1 ∈ C).image fun y => compl y.1
  let ext : Finset (L m n) → Finset (L m n) := fun C => C ∪ (lo C ∪ up C)
  have hlo : ∀ C y, y ∈ lo C ↔ ∃ hy : rank y = i, (f ⟨y, hy⟩).1 ∈ C := by
    intro C y
    simp only [lo, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨z, hz⟩, h4, rfl⟩; exact ⟨hz, h4⟩
    · rintro ⟨hy, h4⟩; exact ⟨⟨y, hy⟩, h4, rfl⟩
  have hup : ∀ C z, z ∈ up C ↔ ∃ y : Lev m n i, compl (g y).1 ∈ C ∧ compl y.1 = z := by
    intro C z
    simp only [up, mem_image, mem_filter, mem_univ, true_and]
  have hrlo : ∀ C y, y ∈ lo C → rank y = i := fun C y hy => ((hlo C y).1 hy).1
  have hrup : ∀ C y, y ∈ up C → rank y + i = m * n := by
    intro C y hy
    obtain ⟨z, -, rfl⟩ := (hup C y).1 hy
    have := rank_compl z.1; rw [z.2] at this; exact this
  have hrC : ∀ C ∈ D, ∀ y ∈ C, i + 1 ≤ rank y ∧ rank y + (i + 1) ≤ m * n := by
    intro C hC y hy
    obtain ⟨-, r, h4, h5, h6⟩ := h2 C hC
    have : rank y ∈ C.image rank := mem_image_of_mem _ hy
    rw [h6, mem_Icc] at this
    omega
  -- the two ends of a chain are extended together
  have hends : ∀ C ∈ D, ∀ y y' : Lev m n i, (f y).1 ∈ C → compl (g y').1 ∈ C → y' = π' y := by
    intro C hC y y' h4 h5
    have h6 := h3 (f y) C hC h4
    have h7 : compl (g y').1 = compl (π (f y)).1 := by
      apply chain_eq (h2 C hC).1 h5 h6
      have := rank_compl (g y').1
      have := rank_compl (π (f y)).1
      have := (g y').2
      have := (π (f y)).2
      omega
    have h8 := Subtype.ext (compl_inj h7)
    rw [hfg] at h8
    exact hg h8
  have hboth : ∀ C ∈ D, ∀ y : Lev m n i, (f y).1 ∈ C ↔ compl (g (π' y)).1 ∈ C := by
    intro C hC y
    constructor
    · intro h4; rw [← hfg]; exact h3 (f y) C hC h4
    · intro h4
      obtain ⟨C', ⟨hC', h5⟩, -⟩ := h1 (f y).1 (by rw [(f y).2]) (by rw [(f y).2]; omega)
      have h6 := h3 (f y) C' hC' h5
      rw [hfg] at h6
      have hr : rank (compl (g (π' y)).1) + (i + 1) = m * n := by
        have := rank_compl (g (π' y)).1; rw [(g (π' y)).2] at this; exact this
      obtain ⟨C'', -, hu⟩ := h1 (compl (g (π' y)).1) (by omega) (by omega)
      have e1 := hu C ⟨hC, h4⟩
      have e2 := hu C' ⟨hC', h6⟩
      rw [e1, ← e2]; exact h5
  have hmid : ∀ C ∈ D, ∀ y, i + 1 ≤ rank y → rank y + (i + 1) ≤ m * n → (y ∈ ext C ↔ y ∈ C) := by
    intro C hC y h4 h5
    simp only [ext, mem_union]
    constructor
    · rintro (h6 | h6 | h6)
      · exact h6
      · have := hrlo C y h6; omega
      · have := hrup C y h6; omega
    · exact Or.inl
  refine ⟨D.image ext, ?_, ?_, ?_⟩
  · intro y hy1 hy2
    have huniq : ∀ C₀ ∈ D, y ∈ ext C₀ → (∀ C ∈ D, y ∈ ext C → C = C₀) →
        ∃! C, C ∈ D.image ext ∧ y ∈ C := by
      intro C₀ h4 h5 h6
      refine ⟨ext C₀, ⟨mem_image_of_mem _ h4, h5⟩, ?_⟩
      rintro C ⟨hC, hyC⟩
      obtain ⟨C₁, hC₁, rfl⟩ := mem_image.1 hC
      rw [h6 C₁ hC₁ hyC]
    rcases Nat.lt_or_ge i (rank y) with h4 | h4
    · rcases Nat.lt_or_ge (rank y + i) (m * n) with h5 | h5
      · obtain ⟨C₀, ⟨hC₀, hyC₀⟩, hu⟩ := h1 y (by omega) (by omega)
        refine huniq C₀ hC₀ ((hmid C₀ hC₀ y (by omega) (by omega)).2 hyC₀) fun C hC hyC => ?_
        exact hu C ⟨hC, (hmid C hC y (by omega) (by omega)).1 hyC⟩
      · -- rank `mn - i`
        have hr : rank (compl y) = i := by have := rank_compl y; omega
        set y' : Lev m n i := ⟨compl y, hr⟩ with hy'
        have hrg : rank (compl (g y').1) + (i + 1) = m * n := by
          have := rank_compl (g y').1; rw [(g y').2] at this; exact this
        obtain ⟨C₀, ⟨hC₀, hyC₀⟩, hu⟩ := h1 (compl (g y').1) (by omega) (by omega)
        refine huniq C₀ hC₀ ?_ fun C hC hyC => ?_
        · simp only [ext, mem_union]
          refine Or.inr (Or.inr ((hup C₀ y).2 ⟨y', hyC₀, ?_⟩))
          rw [hy']; exact compl_compl' y
        · simp only [ext, mem_union] at hyC
          rcases hyC with h6 | h6 | h6
          · have := hrC C hC y h6; omega
          · have := hrlo C y h6; omega
          · obtain ⟨z, h7, h8⟩ := (hup C y).1 h6
            have : z = y' := by
              apply Subtype.ext
              show z.1 = compl y
              rw [← h8, compl_compl']
            rw [this] at h7
            exact hu C ⟨hC, h7⟩
    · have hr : rank y = i := by omega
      set y' : Lev m n i := ⟨y, hr⟩ with hy'
      obtain ⟨C₀, ⟨hC₀, hyC₀⟩, hu⟩ := h1 (f y').1 (by rw [(f y').2]) (by rw [(f y').2]; omega)
      refine huniq C₀ hC₀ ?_ fun C hC hyC => ?_
      · simp only [ext, mem_union]
        exact Or.inr (Or.inl ((hlo C₀ y).2 ⟨hr, hyC₀⟩))
      · simp only [ext, mem_union] at hyC
        rcases hyC with h6 | h6 | h6
        · have := hrC C hC y h6; omega
        · have h7 := ((hlo C y).1 h6).2
          exact hu C ⟨hC, h7⟩
        · have := hrup C y h6; omega
  · intro C' hC'
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    obtain ⟨hch, r, hr1, hr2, hr3⟩ := h2 C hC
    have hloC : ∀ y ∈ lo C, ∀ z ∈ C, y ≤ z := by
      intro y hy z hz
      obtain ⟨hy1, hy2⟩ := (hlo C y).1 hy
      refine le_trans (hfl ⟨y, hy1⟩) (chain_le hch hy2 hz ?_)
      rw [(f ⟨y, hy1⟩).2]; exact (hrC C hC z hz).1
    have hupC : ∀ y ∈ up C, ∀ z ∈ C, z ≤ y := by
      intro y hy z hz
      obtain ⟨y', hy1, rfl⟩ := (hup C y).1 hy
      refine le_trans (chain_le hch hz hy1 ?_) (compl_le (hgl y'))
      have := rank_compl (g y').1
      rw [(g y').2] at this
      have := (hrC C hC z hz).2
      omega
    have hlolo : ∀ y ∈ lo C, ∀ z ∈ lo C, y = z := by
      intro y hy z hz
      obtain ⟨hy1, hy2⟩ := (hlo C y).1 hy
      obtain ⟨hz1, hz2⟩ := (hlo C z).1 hz
      have h4 := chain_eq hch hy2 hz2 (by rw [(f ⟨y, hy1⟩).2, (f ⟨z, hz1⟩).2])
      have := hf (Subtype.ext h4)
      exact congrArg Subtype.val this
    have hupup : ∀ y ∈ up C, ∀ z ∈ up C, y = z := by
      intro y hy z hz
      obtain ⟨y', hy1, rfl⟩ := (hup C y).1 hy
      obtain ⟨z', hz1, rfl⟩ := (hup C z).1 hz
      have h4 := chain_eq hch hy1 hz1 (by
        have := rank_compl (g y').1
        have := rank_compl (g z').1
        have := (g y').2
        have := (g z').2
        omega)
      rw [hg (Subtype.ext (compl_inj h4))]
    have hne : ∀ y ∈ lo C, ∀ z ∈ up C, y ≤ z := by
      intro y hy z hz
      obtain ⟨hy1, hy2⟩ := (hlo C y).1 hy
      exact le_trans (hloC y hy _ hy2) (hupC z hz _ hy2)
    refine ⟨?_, ?_⟩
    · intro y hy z hz hyz
      simp only [ext, coe_union, Set.mem_union, mem_coe] at hy hz
      show y ≤ z ∨ z ≤ y
      rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz
      · exact hch hy hz hyz
      · exact Or.inr (hloC z hz y hy)
      · exact Or.inl (hupC z hz y hy)
      · exact Or.inl (hloC y hy z hz)
      · exact absurd (hlolo y hy z hz) hyz
      · exact Or.inl (hne y hy z hz)
      · exact Or.inr (hupC y hy z hz)
      · exact Or.inr (hne z hz y hy)
      · exact absurd (hupup y hy z hz) hyz
    · by_cases hex : ∃ y : Lev m n i, (f y).1 ∈ C
      · obtain ⟨y, hy⟩ := hex
        have hri : r = i + 1 := by
          have : i + 1 ∈ C.image rank := mem_image.2 ⟨_, hy, (f y).2⟩
          rw [hr3, mem_Icc] at this; omega
        have h4 := (hboth C hC y).1 hy
        refine ⟨i, le_rfl, by omega, ?_⟩
        ext j
        rw [mem_Icc]
        constructor
        · intro hj
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
          simp only [ext, mem_union] at hz
          rcases hz with hz | hz | hz
          · have := hrC C hC z hz; omega
          · have := hrlo C z hz; omega
          · have := hrup C z hz; omega
        · intro hj
          rcases Nat.lt_or_ge i j with h5 | h5
          · rcases Nat.lt_or_ge (j + i) (m * n) with h6 | h6
            · have : j ∈ C.image rank := by rw [hr3, mem_Icc]; omega
              obtain ⟨z, hz, rfl⟩ := mem_image.1 this
              exact mem_image.2 ⟨z, by simp only [ext, mem_union]; exact Or.inl hz, rfl⟩
            · refine mem_image.2 ⟨compl (π' y).1, ?_, ?_⟩
              · simp only [ext, mem_union]
                exact Or.inr (Or.inr ((hup C _).2 ⟨π' y, h4, rfl⟩))
              · have := rank_compl (π' y).1; rw [(π' y).2] at this; omega
          · refine mem_image.2 ⟨y.1, ?_, ?_⟩
            · simp only [ext, mem_union]
              exact Or.inr (Or.inl ((hlo C _).2 ⟨y.2, hy⟩))
            · rw [y.2]; omega
      · have hl : lo C = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨hy1, hy2⟩ := (hlo C y).1 hy
          exact hex ⟨_, hy2⟩
        have hu : up C = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨y', hy1, rfl⟩ := (hup C y).1 hy
          apply hex
          refine ⟨π'.symm y', (hboth C hC _).2 ?_⟩
          rw [Equiv.apply_symm_apply]; exact hy1
        refine ⟨r, by omega, hr2, ?_⟩
        simp only [ext, hl, hu, union_empty, hr3]
  · intro y C' hC' hy
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    simp only [ext, mem_union] at hy ⊢
    rcases hy with hy | hy | hy
    · have := hrC C hC _ hy; rw [y.2] at this; omega
    · obtain ⟨hy1, hy2⟩ := (hlo C y.1).1 hy
      exact Or.inr (Or.inr ((hup C _).2 ⟨π' y, (hboth C hC y).1 hy2, rfl⟩))
    · have := hrup C _ hy; rw [y.2] at this; omega

/-- The middle level, `mn` even. -/
theorem state_even {i : ℕ} (hi : 2 * i = m * n) : ∃ π : Equiv.Perm (Lev m n i), State m n i π := by
  classical
  have hc : ∀ y : Lev m n i, rank (compl y.1) = i := by
    intro y; have := rank_compl y.1; have := y.2; omega
  refine ⟨⟨fun y => ⟨compl y.1, hc y⟩, fun y => ⟨compl y.1, hc y⟩, fun y => ?_, fun y => ?_⟩,
    univ.image fun y : Lev m n i => ({y.1} : Finset (L m n)), ?_, ?_, ?_⟩
  · exact Subtype.ext (compl_compl' _)
  · exact Subtype.ext (compl_compl' _)
  · intro y h1 h2
    refine ⟨{y}, ⟨mem_image.2 ⟨⟨y, by omega⟩, mem_univ _, rfl⟩, mem_singleton_self _⟩, ?_⟩
    rintro C ⟨hC, hy⟩
    obtain ⟨z, -, rfl⟩ := mem_image.1 hC
    rw [mem_singleton] at hy
    rw [hy]
  · intro C hC
    obtain ⟨z, -, rfl⟩ := mem_image.1 hC
    refine ⟨by simp, i, le_rfl, hi.le, ?_⟩
    rw [image_singleton, z.2]
    have : m * n - i = i := by omega
    rw [this, Icc_self]
  · intro x C hC hx
    obtain ⟨z, -, rfl⟩ := mem_image.1 hC
    rw [mem_singleton] at hx ⊢
    simp only [Equiv.coe_fn_mk, compl_compl', hx]

/-- The two middle levels, `mn` odd, from a perfect matching between them. -/
theorem state_odd {i : ℕ} (hi : 2 * i + 1 = m * n) (M : Lev m n i ≃ Lev m n (i + 1))
    (hM : ∀ y, y.1 ≤ (M y).1) : ∃ π : Equiv.Perm (Lev m n i), State m n i π := by
  classical
  have hc : ∀ y : Lev m n (i + 1), rank (compl y.1) = i := by
    intro y; have := rank_compl y.1; have := y.2; omega
  have hc' : ∀ y : Lev m n i, rank (compl y.1) = i + 1 := by
    intro y; have := rank_compl y.1; have := y.2; omega
  let c : Lev m n (i + 1) ≃ Lev m n i :=
    ⟨fun y => ⟨compl y.1, hc y⟩, fun y => ⟨compl y.1, hc' y⟩,
      fun y => Subtype.ext (compl_compl' _), fun y => Subtype.ext (compl_compl' _)⟩
  refine ⟨M.trans c, univ.image fun y : Lev m n i => ({y.1, (M y).1} : Finset (L m n)), ?_, ?_, ?_⟩
  · intro y h1 h2
    rcases Nat.lt_or_ge i (rank y) with h3 | h3
    · have hy : rank y = i + 1 := by omega
      refine ⟨{(M.symm ⟨y, hy⟩).1, (M (M.symm ⟨y, hy⟩)).1},
        ⟨mem_image.2 ⟨_, mem_univ _, rfl⟩, by simp⟩, ?_⟩
      rintro C ⟨hC, hyC⟩
      obtain ⟨z, -, rfl⟩ := mem_image.1 hC
      rw [mem_insert, mem_singleton] at hyC
      rcases hyC with h | h
      · have := z.2; rw [← h] at this; omega
      · have : z = M.symm ⟨y, hy⟩ := by
          rw [Equiv.eq_symm_apply]; exact Subtype.ext h.symm
        rw [this]
    · have hy : rank y = i := by omega
      refine ⟨{y, (M ⟨y, hy⟩).1}, ⟨mem_image.2 ⟨⟨y, hy⟩, mem_univ _, rfl⟩, by simp⟩, ?_⟩
      rintro C ⟨hC, hyC⟩
      obtain ⟨z, -, rfl⟩ := mem_image.1 hC
      rw [mem_insert, mem_singleton] at hyC
      rcases hyC with h | h
      · have : z = ⟨y, hy⟩ := Subtype.ext h.symm
        rw [this]
      · have := (M z).2; rw [← h] at this; omega
  · intro C hC
    obtain ⟨z, -, rfl⟩ := mem_image.1 hC
    refine ⟨?_, i, le_rfl, by omega, ?_⟩
    · rw [coe_pair]
      exact IsChain.pair (hM z)
    · rw [image_insert, image_singleton, z.2, (M z).2]
      have : m * n - i = i + 1 := by omega
      rw [this]
      ext j; simp only [mem_insert, mem_singleton, mem_Icc]; omega
  · intro x C hC hx
    obtain ⟨z, -, rfl⟩ := mem_image.1 hC
    rw [mem_insert, mem_singleton] at hx
    have : z = x := by
      rcases hx with h | h
      · exact Subtype.ext h.symm
      · have := (M z).2; rw [← h, x.2] at this; omega
    subst this
    simp [c, compl_compl']

/-- If the state is the identity, a matching of all lower levels finishes. -/
theorem state_descend {i : ℕ} (hi : 2 * i ≤ m * n)
    (hdown : ∀ j < i, ∃ f : Lev m n j → Lev m n (j + 1), Function.Injective f ∧ ∀ y, y.1 ≤ (f y).1)
    (h : State m n i (Equiv.refl _)) : State m n 0 (Equiv.refl _) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨f, hf, hfl⟩ := hdown i (Nat.lt_succ_self i)
    refine ih (by omega) (fun j hj => hdown j (by omega)) ?_
    exact state_step hi h f f (Equiv.refl _) hf hfl hfl fun y => rfl

end StanleyLmn
