import Mathlib
import conjectures.flag_layered_blowup.Statement

namespace FlagBlow

open Finset

/-! Moving a family along an injective map of the vertices, and back. -/

/-- The image of a 1-layered family under an injective map of the vertices is 1-layered. -/
theorem isOneLayered_map {V W : Type} {r N : ℕ} {L : Fin N → Set (Finset V)}
    (e : V ↪ W) (h : IsOneLayered r L) :
    IsOneLayered r (fun t => Finset.map e '' L t) := by
  obtain ⟨hne, hcard, hdisj, hint⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (hne t).image _
  · rintro t _ ⟨F, hF, rfl⟩
    rw [card_map]
    exact hcard t F hF
  · rintro t t' _ ⟨F, hF, rfl⟩ ⟨G, hG, hGF⟩
    have hFG : G = F := map_injective e hGF
    subst hFG
    exact hdisj t t' G hF hG
  · rintro S hS a b c hab hbc ⟨_, ⟨F, hF, rfl⟩, hSF⟩ ⟨_, ⟨F', hF', rfl⟩, hSF'⟩
    obtain ⟨S', hS'F, rfl⟩ := subset_map_iff.mp hSF
    have hS'F' : S' ⊆ F' := map_subset_map.mp hSF'
    have hS'ne : S'.Nonempty := map_nonempty.mp hS
    obtain ⟨G, hG, hS'G⟩ := hint S' hS'ne a b c hab hbc ⟨F, hF, hS'F⟩ ⟨F', hF', hS'F'⟩
    exact ⟨G.map e, ⟨G, hG, rfl⟩, map_subset_map.mpr hS'G⟩

/-- The image of a flag 1-layered family of `r`-sets, `r ≥ 1`, is flag. -/
theorem isFlag_map {V W : Type} {r N : ℕ} {L : Fin N → Set (Finset V)}
    (e : V ↪ W) (hr : 1 ≤ r) (h1 : IsOneLayered r L) (h : IsFlag L) :
    IsFlag (fun t => Finset.map e '' L t) := by
  rintro t _ ⟨F, hF, rfl⟩ ⟨w, hw, hadj⟩
  have hFne : F.Nonempty := by
    rw [← card_pos, h1.2.1 t F hF]
    omega
  obtain ⟨u, hu⟩ := hFne
  obtain ⟨_, t', _, ⟨G, hG, rfl⟩, _, hwG⟩ := hadj (e u) (mem_map_of_mem e hu)
  obtain ⟨w0, _, rfl⟩ := mem_map.mp hwG
  refine h t F hF ⟨w0, ?_, ?_⟩
  · intro hw0
    exact hw (mem_map_of_mem e hw0)
  · intro x hx
    obtain ⟨hne, s, _, ⟨H, hH, rfl⟩, hxH, hwH⟩ := hadj (e x) (mem_map_of_mem e hx)
    refine ⟨fun hxw => hne (by rw [hxw]), s, H, hH, ?_, ?_⟩
    · exact (mem_map' e).mp hxH
    · exact (mem_map' e).mp hwH

/-- Pulling a flag 1-layered family back along an injective map whose image contains
every vertex that the family uses. -/
theorem comap_good {V W : Type} {r N : ℕ} {Λ : Fin N → Set (Finset W)}
    (φ : V ↪ W) (hcov : ∀ t, ∀ F ∈ Λ t, ∀ x ∈ F, x ∈ Set.range φ)
    (h1 : IsOneLayered r Λ) (h2 : IsFlag Λ) :
    IsOneLayered r (fun t => {F : Finset V | F.map φ ∈ Λ t}) ∧
      IsFlag (fun t => {F : Finset V | F.map φ ∈ Λ t}) := by
  obtain ⟨hne, hcard, hdisj, hint⟩ := h1
  -- every member of a layer is the image of a finite set of `V`
  have lift : ∀ t, ∀ G ∈ Λ t, ∃ F : Finset V, F.map φ = G := by
    intro t G hG
    refine ⟨G.preimage φ φ.injective.injOn, ?_⟩
    ext x
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hcov t G hG x hx
      exact ⟨i, hx, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    obtain ⟨G, hG⟩ := hne t
    obtain ⟨F, rfl⟩ := lift t G hG
    exact ⟨F, hG⟩
  · intro t F hF
    have := hcard _ _ hF
    rwa [card_map] at this
  · intro t t' F hF hF'
    exact hdisj _ _ _ hF hF'
  · rintro S hS a b c hab hbc ⟨F, hF, hSF⟩ ⟨F', hF', hSF'⟩
    obtain ⟨G, hG, hSG⟩ := hint (S.map φ) (map_nonempty.mpr hS) _ _ _ hab hbc
      ⟨_, hF, map_subset_map.mpr hSF⟩ ⟨_, hF', map_subset_map.mpr hSF'⟩
    obtain ⟨F'', rfl⟩ := lift b G hG
    exact ⟨F'', hG, map_subset_map.mp hSG⟩
  · rintro t F hF ⟨w, hw, hadj⟩
    refine h2 _ _ hF ⟨φ w, ?_, ?_⟩
    · intro hw'
      exact hw ((mem_map' φ).mp hw')
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨hne', t', F', hF', huF', hwF'⟩ := hadj u hu
      exact ⟨fun h => hne' (φ.injective h), t', _, hF', mem_map_of_mem φ huF',
        mem_map_of_mem φ hwF'⟩

/-- More vertices: a flag 1-layered family on `Fin m` gives one with the same number of
layers on `Fin m'` for every `m' ≥ m`. -/
theorem pad {r N m m' : ℕ} (h : m ≤ m') (hr : 1 ≤ r) {L : Fin N → Set (Finset (Fin m))}
    (h1 : IsOneLayered r L) (h2 : IsFlag L) :
    ∃ L' : Fin N → Set (Finset (Fin m')), IsOneLayered r L' ∧ IsFlag L' :=
  ⟨fun t => Finset.map (Fin.castLEEmb h) '' L t, isOneLayered_map _ h1,
    isFlag_map _ hr h1 h2⟩

/-- The family with no layers. -/
theorem empty_family (r m : ℕ) :
    ∃ L : Fin 0 → Set (Finset (Fin m)), IsOneLayered r L ∧ IsFlag L :=
  ⟨fun _ => (∅ : Set _), ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
    fun _ _ a => a.elim0⟩, fun t => t.elim0⟩

end FlagBlow
