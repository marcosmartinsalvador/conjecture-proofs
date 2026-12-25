import conjectures.heawood_empire.CycStrip

/-!
# What follows from counting

When a map that looks the same from every empire has as many sides as there are steps, every step
belongs to one side only, and at least three borders meet at every country.
-/

open Function

namespace HeawoodEmpire
namespace Cyc
variable {n : ℕ} {S : Type} (E : Cyc n S)

theorem steps [NeZero n] [Fintype S] {m : ℕ} (hS : Fintype.card S = 6 * m) (hn : n = 6 * m + 1)
    (htw : ∀ s, E.tw s = false) (cov : ∀ x : ZMod n, x ≠ 0 → (∃ s, E.c s = x) ∨ (∃ s, E.c s = -x)) :
    (∀ s, E.c s ≠ 0) ∧ Injective E.c := by
  classical
  have cg : ∀ s, E.c (E.g s) = -E.c s := fun s => E.c_g0 s (htw s)
  have key : ∀ x : {x : ZMod n // x ≠ 0}, ∃ s, E.c s = x.1 := by
    rintro ⟨x, hx⟩
    rcases cov x hx with h | ⟨s, h⟩
    · exact h
    · exact ⟨E.g s, by rw [cg, h, neg_neg]⟩
  choose f hf using key
  have fi : Injective f := fun a b h => Subtype.ext (by rw [← hf, ← hf, h])
  have cn : Fintype.card {x : ZMod n // x ≠ 0} = Fintype.card S := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq, hS, hn]; rfl
  have fs := ((Fintype.bijective_iff_injective_and_card f).2 ⟨fi, cn⟩).2
  constructor
  · intro s; obtain ⟨x, rfl⟩ := fs s; rw [hf]; exact x.2
  · intro a b h
    obtain ⟨x, rfl⟩ := fs a
    obtain ⟨y, rfl⟩ := fs b
    rw [hf, hf] at h; rw [Subtype.ext h]

theorem deg3 [NeZero n] [Fintype S] {m : ℕ} (h2 : 2 ≤ m) (hS : Fintype.card S = 6 * m) (hn : n = 6 * m + 1)
    (htw : ∀ s, E.tw s = false) (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (cov : ∀ x : ZMod n, x ≠ 0 → (∃ s, E.c s = x) ∨ (∃ s, E.c s = -x)) (s : S) :
    E.nx (E.g (E.nx (E.g s))) ≠ s := by
  classical
  intro e
  have cg : ∀ s, E.c (E.g s) = -E.c s := fun s => E.c_g0 s (htw s)
  have ci := (E.steps hS hn htw cov).2
  set s' := E.nx (E.g s) with hs'
  have t1 : E.nx s = E.g (E.nx s') := by
    apply ci
    have a := E.sum (E.g s)
    have b := E.sum (E.g s')
    rw [← hs'] at a
    rw [e] at b
    rw [cg] at a b ⊢
    linear_combination b + a
  let X : Finset S := {E.g s, s', E.nx s', E.g s', s, E.nx s}
  have xn : ∀ x, E.nx x ∈ X ↔ x ∈ X := by
    have h1 : ∀ x ∈ X, E.nx x ∈ X := by
      intro x hx
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · left; rw [hs', E.nx3]
      · right; right; right; right; left; exact e
      · right; right; right; right; right; rfl
      · right; right; right; left; conv_lhs => rw [← e]
        rw [E.nx3]
    exact fun x => ⟨fun h => by have := h1 _ (h1 _ h); rwa [E.nx3] at this, h1 x⟩
  have xg : ∀ x, E.g x ∈ X ↔ x ∈ X := by
    have h1 : ∀ x ∈ X, E.g x ∈ X := by
      intro x hx
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [E.g_g]; tauto
      · tauto
      · rw [t1]; tauto
      · rw [E.g_g]; tauto
      · tauto
      · rw [t1, E.g_g]; tauto
    exact fun x => ⟨fun h => by have := h1 _ h; rwa [E.g_g] at this, h1 x⟩
  have all : ∀ x : S, x ∈ X := by
    have h := hconn (fun d => decide (d.2 ∈ X)) ⟨fun x s => by simp only [xn], fun x s => by simp only [xg, Bool.false_xor]⟩
    intro x
    have h1 := (h (0, x)).trans (h (0, s)).symm
    simp only [decide_eq_decide] at h1
    exact h1.2 (by simp [X])
  have c1 : Fintype.card S ≤ 6 := by
    rw [← Finset.card_univ, ← Finset.eq_univ_iff_forall.2 all]
    exact Finset.card_le_six
  omega

end Cyc
end HeawoodEmpire
