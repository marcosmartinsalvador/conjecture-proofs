import conjectures.evasiveness_general_bound.World

/-!
# Fixings (F)

If `dom S`, the world graph has a point joined to all others, so it contains a star; if `iso S`,
it has an isolated point, so it lies in the complement of a star.
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

variable {p r : ℕ}

/-- The star with centre `c` on the points. -/
def starPt (c : Pt p r) : SimpleGraph (Pt p r) := SimpleGraph.fromRel (fun a b => a = c ∨ b = c)

/-- All pairs that avoid `c`. -/
def coStarPt (c : Pt p r) : SimpleGraph (Pt p r) := SimpleGraph.fromRel (fun a b => a ≠ c ∧ b ≠ c)

theorem map_eq_of_equiv {X Y : Type} (E : X ≃ Y) (G : SimpleGraph X) (H : SimpleGraph Y)
    (h : ∀ a b, H.Adj (E a) (E b) ↔ G.Adj a b) : G.map E.toEmbedding = H := by
  ext x y
  obtain ⟨a, rfl⟩ := E.surjective x
  obtain ⟨b, rfl⟩ := E.surjective y
  rw [show E a = E.toEmbedding a from rfl, show E b = E.toEmbedding b from rfl,
    SimpleGraph.map_adj_apply]
  exact (h a b).symm

theorem starPt_map {n : ℕ} (E : Pt p r ≃ Fin n) (c : Pt p r) :
    (starPt c).map E.toEmbedding = starGraph (E c) := by
  apply map_eq_of_equiv
  intro a b
  simp only [starGraph_adj, starPt, fromRel_adj, ne_eq, E.injective.eq_iff]
  tauto

theorem coStarPt_map {n : ℕ} (E : Pt p r ≃ Fin n) (c : Pt p r) :
    (coStarPt c).map E.toEmbedding = coStarGraph (E c) := by
  apply map_eq_of_equiv
  intro a b
  simp only [coStarGraph_adj, coStarPt, fromRel_adj, ne_eq, E.injective.eq_iff]
  tauto

theorem star_le {S : ℕ} {c : Pt p r} (h : ∀ b, b ≠ c → S.testBit (cls c b) = true) :
    starPt c ≤ WG S := by
  intro a b hab
  simp only [starPt, fromRel_adj] at hab
  rw [WG_adj]
  refine ⟨hab.1, ?_⟩
  rcases hab.2 with (rfl | rfl) | (rfl | rfl)
  · exact h b (Ne.symm hab.1)
  · rw [cls_comm]; exact h a hab.1
  · rw [cls_comm]; exact h a hab.1
  · exact h b (Ne.symm hab.1)

theorem le_coStar {S : ℕ} {c : Pt p r} (h : ∀ b, b ≠ c → S.testBit (cls c b) = false) :
    WG S ≤ coStarPt c := by
  intro a b hab
  rw [WG_adj] at hab
  simp only [coStarPt, fromRel_adj]
  refine ⟨hab.1, Or.inl ⟨?_, ?_⟩⟩
  · rintro rfl
    rw [h b (Ne.symm hab.1)] at hab; exact absurd hab.2 (by simp)
  · rintro rfl
    rw [cls_comm, h a hab.1] at hab; exact absurd hab.2 (by simp)

theorem dom_star (hr : 0 < r) {S : ℕ} (hS : dom S = true) : ∃ c : Pt p r, starPt c ≤ WG S := by
  simp only [dom, has, Bool.or_eq_true, Bool.and_eq_true] at hS
  rcases hS with (((((h | h) | h) | h) | h) | h)
  · refine ⟨.v, star_le fun b hb => ?_⟩
    rcases b with _ | j | ⟨i, x⟩
    · exact absurd rfl hb
    · simp only [cls]; tauto
    · fin_cases i <;> simp only [cls] <;> simp_all
  · refine ⟨.R ⟨0, hr⟩, star_le fun b hb => ?_⟩
    rcases b with _ | j | ⟨i, x⟩
    · simp only [cls]; tauto
    · simp only [cls]; tauto
    · fin_cases i <;> simp only [cls] <;> simp_all
  all_goals
    first
    | (refine ⟨.V 0 0, star_le fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)
    | (refine ⟨.V 1 0, star_le fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)
    | (refine ⟨.V 2 0, star_le fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)
    | (refine ⟨.V 3 0, star_le fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)

theorem iso_coStar (hr : 0 < r) {S : ℕ} (hS : iso S = true) :
    ∃ c : Pt p r, WG S ≤ coStarPt c := by
  simp only [iso, has, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hS
  rcases hS with (((((h | h) | h) | h) | h) | h)
  · refine ⟨.v, le_coStar fun b hb => ?_⟩
    rcases b with _ | j | ⟨i, x⟩
    · exact absurd rfl hb
    · simp only [cls]; tauto
    · fin_cases i <;> simp only [cls] <;> simp_all
  · refine ⟨.R ⟨0, hr⟩, le_coStar fun b hb => ?_⟩
    rcases b with _ | j | ⟨i, x⟩
    · simp only [cls]; tauto
    · simp only [cls]; tauto
    · fin_cases i <;> simp only [cls] <;> simp_all
  all_goals
    first
    | (refine ⟨.V 0 0, le_coStar fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)
    | (refine ⟨.V 1 0, le_coStar fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)
    | (refine ⟨.V 2 0, le_coStar fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)
    | (refine ⟨.V 3 0, le_coStar fun b hb => ?_⟩
       rcases b with _ | j | ⟨i, x⟩
       · simp only [cls]; simp_all
       · simp only [cls]; simp_all
       · fin_cases i <;> simp [cls, bIdx] <;> simp_all
       done)

end Evasive.W
