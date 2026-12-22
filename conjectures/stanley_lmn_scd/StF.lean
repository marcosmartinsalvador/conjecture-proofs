import conjectures.stanley_lmn_scd.States
import conjectures.stanley_lmn_scd.Hall
import conjectures.stanley_lmn_scd.Lower
import conjectures.stanley_lmn_scd.Peck

/-!
# States, written with tuples of natural numbers
-/

namespace StanleyLmn

open Finset

/-- level `i` as a type -/
abbrev Sl (n m i : ℕ) : Type := {w : Fin m → ℕ // w ∈ srt n m (i : ℤ)}

variable {m n : ℕ}

/-- `Lev` and `Sl` are the same thing -/
def lv (i : ℕ) : Lev m n i ≃ Sl n m i where
  toFun x := ⟨fun a => (x.1.1 a : ℕ), mem_srt.2 ⟨fun a => Nat.lt_succ_iff.1 (x.1.1 a).2,
    by exact_mod_cast x.2, fun _ _ h => Fin.le_def.1 (x.1.2 h)⟩⟩
  invFun w := ⟨⟨fun a => ⟨w.1 a, Nat.lt_succ_iff.2 ((mem_srt.1 w.2).1 a)⟩,
    fun _ _ h => Fin.le_def.2 ((mem_srt.1 w.2).2.2 h)⟩, by
      have := (mem_srt.1 w.2).2.1
      unfold rank; exact_mod_cast this⟩
  left_inv x := rfl
  right_inv w := rfl

theorem lv_le {i j : ℕ} {x : Lev m n i} {y : Lev m n j} : x.1 ≤ y.1 ↔ (lv i x).1 ≤ (lv j y).1 := by
  constructor
  · intro h a; exact Fin.le_def.1 (h a)
  · intro h a; exact Fin.le_def.2 (h a)

/-- a state, for a permutation of `Sl` -/
def St (m n i : ℕ) (P : Equiv.Perm (Sl n m i)) : Prop :=
  State m n i (((lv i).trans P).trans (lv i).symm)

theorem st_step {i : ℕ} (hi : 2 * (i + 1) ≤ m * n) {P : Equiv.Perm (Sl n m (i + 1))}
    (h : St m n (i + 1) P) (f g : Sl n m i → Sl n m (i + 1)) (P' : Equiv.Perm (Sl n m i))
    (hf : Function.Injective f) (hfl : ∀ y, y.1 ≤ (f y).1) (hgl : ∀ y, y.1 ≤ (g y).1)
    (hfg : ∀ y, P (f y) = g (P' y)) : St m n i P' := by
  refine state_step hi h (fun y => (lv (i + 1)).symm (f (lv i y))) (fun y => (lv (i + 1)).symm (g (lv i y)))
    _ (fun y y' he => (lv i).injective (hf ((lv (i + 1)).symm.injective he))) ?_ ?_ ?_
  · intro y; rw [lv_le, Equiv.apply_symm_apply]; exact hfl _
  · intro y; rw [lv_le, Equiv.apply_symm_apply]; exact hgl _
  · intro y
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hfg]

theorem st_even {i : ℕ} (hi : 2 * i = m * n) : ∃ P, St m n i P := by
  obtain ⟨π, h⟩ := state_even hi
  refine ⟨((lv i).symm.trans π).trans (lv i), ?_⟩
  unfold St
  convert h
  ext x; simp

/-- the covering relation between two levels -/
def cv {i j : ℕ} (y : Sl n m i) (x : Sl n m j) : Prop := y.1 ≤ x.1

instance {i j : ℕ} (y : Sl n m i) (x : Sl n m j) : Decidable (cv y x) := by unfold cv; infer_instance

/-- forget the level -/
def und {i : ℕ} (A : Finset (Sl n m i)) : Finset (Fin m → ℕ) := A.map (Function.Embedding.subtype _)

theorem und_sub {i : ℕ} (A : Finset (Sl n m i)) : und A ⊆ srt n m (i : ℤ) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx
  exact y.2

theorem card_und {i : ℕ} (A : Finset (Sl n m i)) : #(und A) = #A := card_map _

theorem mem_und {i : ℕ} {A : Finset (Sl n m i)} {x : Sl n m i} : x.1 ∈ und A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := mem_map.1 h
    rwa [show x = y from Subtype.ext he.symm]
  · intro h; exact mem_map.2 ⟨x, h, rfl⟩

theorem und_nb {i : ℕ} (A : Finset (Sl n m i)) :
    und (nb (cv (j := i + 1)) A) = upS n m (i : ℤ) (und A) := by
  ext x
  constructor
  · intro h
    obtain ⟨x', hx', rfl⟩ := mem_map.1 h
    obtain ⟨-, y, hy, hyx⟩ := mem_filter.1 hx'
    exact mem_filter.2 ⟨x'.2, y.1, mem_und.2 hy, hyx⟩
  · intro h
    obtain ⟨hx, y, hy, hyx⟩ := mem_filter.1 h
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact mem_map.2 ⟨⟨x, hx⟩, mem_filter.2 ⟨mem_univ _, y', hy', hyx⟩, rfl⟩

theorem und_nbd {i : ℕ} (F : Finset (Sl n m (i + 1))) :
    und (nbd (cv (i := i)) F) = loS n m ((i + 1 : ℕ) : ℤ) (und F) := by
  have e : (((i + 1 : ℕ) : ℤ) - 1) = i := by push_cast; ring
  ext y
  constructor
  · intro h
    obtain ⟨y', hy', rfl⟩ := mem_map.1 h
    obtain ⟨-, x, hx, hyx⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨by rw [e]; exact y'.2, x.1, mem_und.2 hx, hyx⟩
  · intro h
    obtain ⟨hy, x, hx, hyx⟩ := mem_filter.1 h
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    rw [e] at hy
    exact mem_map.2 ⟨⟨y, hy⟩, mem_filter.2 ⟨mem_univ _, x', hx', hyx⟩, rfl⟩

/-- the step property between the levels `i` and `i + 1` -/
def SP (n m i : ℕ) : Prop := ∀ A ⊆ srt n m (i : ℤ), ∀ F ⊆ srt n m ((i + 1 : ℕ) : ℤ),
  #F ≤ #(upS n m (i : ℤ) A) → #A + #F ≤ #(upS n m (i : ℤ) A) + #(loS n m ((i + 1 : ℕ) : ℤ) F)

theorem st_sp {i : ℕ} (hi : 2 * (i + 1) ≤ m * n) (h : SP n m i) {P : Equiv.Perm (Sl n m (i + 1))}
    (hP : St m n (i + 1) P) : ∃ P', St m n i P' := by
  classical
  obtain ⟨f, g, π', hf, -, hfl, hgl, hfg⟩ := hall_step_of_sp (cv (n := n) (m := m) (i := i) (j := i + 1))
    (cv (i := i) (j := i + 1)) P rfl (by
      intro A F hF
      have h1 := h (und A) (und_sub A) (und F) (und_sub F)
      rw [← und_nb, ← und_nbd] at h1
      simp only [card_und] at h1
      exact h1 hF)
  exact ⟨π', st_step hi hP f g π' hf hfl hgl hfg⟩

/-- the two middle levels, `m * n` odd -/
theorem st_odd {i : ℕ} (hi : 2 * i + 1 = m * n) : ∃ P, St m n i P := by
  classical
  have hc : Fintype.card (Sl n m i) = Fintype.card (Sl n m (i + 1)) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have := p_symm n m (i : ℤ)
    unfold p at this
    have e : (m : ℤ) * n - i = ((i + 1 : ℕ) : ℤ) := by
      have : ((2 * i + 1 : ℕ) : ℤ) = (m * n : ℕ) := by exact_mod_cast hi
      push_cast at this ⊢; linarith
    rw [e] at this; exact_mod_cast this.symm
  have hH : ∀ A : Finset (Sl n m i), #A ≤ #(A.biUnion fun y => univ.filter fun x : Sl n m (i + 1) => cv y x) := by
    intro A
    have h1 := peck (q := m) (n := n) (k := i) (by omega) (und_sub A)
    rw [card_und, ← und_nb, card_und] at h1
    refine h1.trans (card_le_card ?_)
    intro x hx
    obtain ⟨-, y, hy, hyx⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hyx⟩⟩
  obtain ⟨F, hF, hFt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hH
  have hb : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2 ⟨hF, hc⟩
  obtain ⟨π, h⟩ := state_odd hi (((lv i).trans (Equiv.ofBijective F hb)).trans (lv (i + 1)).symm) (by
    intro y
    rw [lv_le]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    exact (mem_filter.1 (hFt (lv i y))).2)
  refine ⟨((lv i).symm.trans π).trans (lv i), ?_⟩
  unfold St
  convert h
  ext x; simp

/-- from the middle down to level `i0`, if the step property holds there -/
theorem st_all {i0 : ℕ} (h : ∀ i, i0 ≤ i → 2 * (i + 1) ≤ m * n → SP n m i) :
    ∀ i, i0 ≤ i → 2 * i ≤ m * n → ∃ P, St m n i P := by
  have key : ∀ j i, i + j = m * n / 2 → i0 ≤ i → ∃ P, St m n i P := by
    intro j
    induction j with
    | zero =>
      intro i hi _
      rcases Nat.even_or_odd (m * n) with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact st_even (by omega)
      · exact st_odd (by omega)
    | succ j ih =>
      intro i hi hi0
      obtain ⟨P, hP⟩ := ih (i + 1) (by omega) (by omega)
      exact st_sp (by omega) (h i hi0 (by omega)) hP
  intro i hi h2
  exact key (m * n / 2 - i) i (by omega) hi

/-- the identity goes all the way down -/
theorem scd_of_st {i : ℕ} (hi : 2 * i ≤ m * n) (h : St m n i (Equiv.refl _)) :
    ∃ D : Finset (Finset (L m n)), IsSymmetricChainDecomposition m n D := by
  classical
  have h1 : State m n i (Equiv.refl _) := by
    unfold St at h; convert h; ext x; simp
  refine scd_of_state (state_descend hi ?_ h1)
  intro j hj
  have hH : ∀ A : Finset (Sl n m j), #A ≤ #(A.biUnion fun y => univ.filter fun x : Sl n m (j + 1) => cv y x) := by
    intro A
    have h1 := peck (q := m) (n := n) (k := j) (by omega) (und_sub A)
    rw [card_und, ← und_nb, card_und] at h1
    refine h1.trans (card_le_card ?_)
    intro x hx
    obtain ⟨-, y, hy, hyx⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hyx⟩⟩
  obtain ⟨F, hF, hFt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hH
  refine ⟨fun y => (lv (j + 1)).symm (F (lv j y)), fun y y' he =>
    (lv j).injective (hF ((lv (j + 1)).symm.injective he)), fun y => ?_⟩
  rw [lv_le, Equiv.apply_symm_apply]
  exact (mem_filter.1 (hFt (lv j y))).2

end StanleyLmn
