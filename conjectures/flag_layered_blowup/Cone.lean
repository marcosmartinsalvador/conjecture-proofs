import Mathlib
import conjectures.flag_layered_blowup.Statement

namespace FlagRate

open Finset

/-! Corollary 5 of `PROOF.md`: add one new vertex to every member and keep the layers. -/

/-- The cone map: add the new vertex `Fin.last m` to a set of old vertices. -/
def coneMap (m : ℕ) (F : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (F.map Fin.castSuccEmb)

lemma last_mem_coneMap {m : ℕ} (F : Finset (Fin m)) : Fin.last m ∈ coneMap m F := by
  simp [coneMap]

lemma castSucc_mem_coneMap {m : ℕ} (F : Finset (Fin m)) (u : Fin m) :
    u.castSucc ∈ coneMap m F ↔ u ∈ F := by
  simp [coneMap, Fin.castSucc_ne_last]

lemma last_not_mem_map_castSucc {m : ℕ} (F : Finset (Fin m)) :
    Fin.last m ∉ F.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

lemma card_coneMap {m : ℕ} (F : Finset (Fin m)) : (coneMap m F).card = F.card + 1 := by
  rw [coneMap, card_insert_of_notMem (last_not_mem_map_castSucc F), card_map]

lemma coneMap_injective (m : ℕ) : Function.Injective (coneMap m) := by
  intro A B h
  ext u
  rw [← castSucc_mem_coneMap A u, ← castSucc_mem_coneMap B u, h]

/-- The old vertices of `S`. -/
def oldPart {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  univ.filter fun i : Fin m => i.castSucc ∈ S

lemma subset_coneMap_iff {m : ℕ} (S : Finset (Fin (m + 1))) (F : Finset (Fin m)) :
    S ⊆ coneMap m F ↔ oldPart S ⊆ F := by
  constructor
  · intro h y hy
    rw [oldPart, mem_filter] at hy
    exact (castSucc_mem_coneMap F y).1 (h hy.2)
  · intro h x hx
    rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
    · exact (castSucc_mem_coneMap F y).2 (h (by simp [oldPart, hx]))
    · exact last_mem_coneMap F

lemma exists_layer_iff {m N : ℕ} (L : Fin N → Set (Finset (Fin m)))
    (S : Finset (Fin (m + 1))) (t : Fin N) :
    (∃ F' ∈ coneMap m '' L t, S ⊆ F') ↔ ∃ F ∈ L t, oldPart S ⊆ F := by
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, hS⟩
    exact ⟨F, hF, (subset_coneMap_iff S F).1 hS⟩
  · rintro ⟨F, hF, hS⟩
    exact ⟨coneMap m F, ⟨F, hF, rfl⟩, (subset_coneMap_iff S F).2 hS⟩

/-- The cone: one new vertex `Fin.last m` added to every member. -/
theorem cone {r N m : ℕ} {L : Fin N → Set (Finset (Fin m))}
    (h1 : IsOneLayered r L) (h2 : IsFlag L) :
    ∃ L' : Fin N → Set (Finset (Fin (m + 1))), IsOneLayered (r + 1) L' ∧ IsFlag L' := by
  obtain ⟨hne, hcard, hdisj, hint⟩ := h1
  refine ⟨fun t => coneMap m '' L t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    exact (hne t).image _
  · rintro t _ ⟨F, hF, rfl⟩
    rw [card_coneMap, hcard t F hF]
  · rintro t t' _ ⟨F, hF, rfl⟩ ⟨G, hG, hGF⟩
    have hFG : G = F := coneMap_injective m hGF
    subst hFG
    exact hdisj t t' G hF hG
  · intro S _ a b c hab hbc ha hc
    have ha' := (exists_layer_iff L S a).1 ha
    have hc' := (exists_layer_iff L S c).1 hc
    refine (exists_layer_iff L S b).2 ?_
    rcases (oldPart S).eq_empty_or_nonempty with h | h
    · obtain ⟨F, hF⟩ := hne b
      exact ⟨F, hF, by rw [h]; exact empty_subset F⟩
    · exact hint (oldPart S) h a b c hab hbc ha' hc'
  · rintro t _ ⟨F, hF, rfl⟩ ⟨w, hw, hadj⟩
    rcases Fin.eq_castSucc_or_eq_last w with ⟨w₀, rfl⟩ | rfl
    · apply h2 t F hF
      refine ⟨w₀, fun h => hw ((castSucc_mem_coneMap F w₀).2 h), fun u hu => ?_⟩
      obtain ⟨hne', t', _, ⟨G, hG, rfl⟩, hu', hw'⟩ :=
        hadj u.castSucc ((castSucc_mem_coneMap F u).2 hu)
      exact ⟨fun h => hne' (by rw [h]), t', G, hG, (castSucc_mem_coneMap G u).1 hu',
        (castSucc_mem_coneMap G w₀).1 hw'⟩
    · exact hw (last_mem_coneMap F)

end FlagRate
