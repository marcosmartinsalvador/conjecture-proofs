import conjectures.heawood_empire.Bound

/-! The repair.  A star is a triangle `1 3 5` with its three neighbours `1 2 3`, `3 4 5`, `5 6 1`.
Its four triangles are replaced by the six triangles `1 2 5`, `2 3 5`, `3 4 1`, `4 5 1`, `5 6 3`,
`6 1 3`: one cross-cap more, no new country, and three new borders `1 4`, `2 5`, `3 6`. -/

namespace HeawoodEmpire
open Function

namespace StarTab
/-- The moves on the 24 old flags of a star; `fS` leaves the flags on the rim alone. -/
def eS : Fin 24 → Fin 24 := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]
def vS : Fin 24 → Fin 24 := ![5, 2, 1, 4, 3, 0, 11, 8, 7, 10, 9, 6, 17, 14, 13, 16, 15, 12, 23, 20, 19, 22, 21, 18]
def fS : Fin 24 → Fin 24 := ![6, 12, 17, 18, 23, 11, 0, 7, 8, 9, 10, 5, 1, 13, 14, 15, 16, 2, 3, 19, 20, 21, 22, 4]
/-- The moves on the 36 new flags. -/
def eT : Fin 36 → Fin 36 := ![24, 7, 29, 31, 10, 22, 13, 1, 28, 30, 4, 34, 26, 6, 35, 33, 18, 19, 16, 17, 27, 25, 5, 32, 0, 21, 12, 20, 8, 2, 9, 3, 23, 15, 11, 14]
def vT : Fin 36 → Fin 36 := ![5, 2, 1, 4, 3, 0, 11, 8, 7, 10, 9, 6, 17, 14, 13, 16, 15, 12, 23, 20, 19, 22, 21, 18, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34]
def fT : Fin 36 → Fin 36 := ![6, 12, 17, 18, 23, 11, 0, 7, 8, 9, 10, 5, 1, 13, 14, 15, 16, 2, 3, 19, 20, 21, 22, 4, 26, 27, 24, 25, 30, 31, 28, 29, 34, 35, 32, 33]
def vN : Fin 12 → Fin 12 := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]
def fN : Fin 12 → Fin 12 := ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
/-- The corner of the hexagon at which a flag sits. -/
def pos : Fin 36 → Fin 6 := ![0, 0, 4, 4, 2, 2, 0, 0, 1, 1, 2, 2, 0, 0, 5, 5, 4, 4, 4, 4, 3, 3, 2, 2, 0, 3, 0, 3, 1, 4, 1, 4, 2, 5, 2, 5]
def rep : Fin 6 → Fin 24 := ![0, 8, 4, 20, 2, 14]
def run {K : Type} (v e f : K → K) : List (Fin 3) → K → K
  | [], x => x
  | i :: l, x => run v e f l (![v, e, f] i x)
def conn : Fin 36 → List (Fin 3) := ![[], [1, 2, 1, 2], [1, 2, 1, 0, 2], [0, 2, 1, 2, 1, 0, 2], [0, 2, 1, 2, 1, 2], [0], [2], [1, 2, 1, 2, 1], [1, 2, 1, 2, 1, 0], [0, 2, 1, 2, 1, 2, 1, 0], [0, 2, 1, 2, 1, 2, 1], [0, 2], [1, 2, 1], [2, 1], [2, 1, 0], [0, 2, 1, 0, 2, 1], [0, 2, 1, 0, 2, 1, 0], [1, 2, 1, 0], [0, 2, 1, 2, 1, 0], [1, 0, 2, 1, 0], [1, 0, 2, 1], [0, 1, 0], [0, 1], [0, 2, 1, 2, 1], [1], [1, 0], [1, 2], [1, 0, 2], [1, 2, 1, 0, 2, 1, 0], [1, 2, 1, 0, 2, 1], [1, 2, 1, 0, 2, 1, 0, 2], [1, 2, 1, 0, 2, 1, 2], [0, 2, 1, 2], [0, 2, 1, 0, 2], [0, 2, 1], [0, 2, 1, 0]]
def conO : Fin 24 → List (Fin 3) := ![[], [1], [], [1], [], [1], [2], [2, 1], [], [1], [1, 2, 1], [1, 2], [1, 2], [1, 2, 1], [], [1], [2, 1], [2], [1, 2], [1, 2, 1], [], [1], [2, 1], [2]]
def conN : Fin 36 → List (Fin 3) := ![[], [1, 2, 1, 2], [], [1, 2, 1], [], [2, 1, 2, 1, 2], [2], [1, 2, 1, 2, 1], [], [1, 2, 1], [1], [2, 1, 2, 1], [1, 2, 1], [2, 1], [], [1, 2, 1], [1, 2, 1, 2, 1], [2], [1, 2, 1, 2], [2, 1], [], [1, 2, 1], [2, 1, 2, 1, 2, 1], [2], [1], [1, 2], [1, 2], [1], [1], [1], [1, 2], [1, 2], [2, 1], [1, 2], [2, 1, 2], [1]]
def odd : List (Fin 3) := [0, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 0, 1, 2, 1]
def old (k : Fin 24) : Fin 36 := ⟨k, by omega⟩
def new (k : Fin 12) : Fin 36 := ⟨k + 24, by omega⟩

theorem run_inv {K : Type} {C : Sort*} (v e f : K → K) (g : K → C) (hv : ∀ x, g (v x) = g x)
    (he : ∀ x, g (e x) = g x) (hf : ∀ x, g (f x) = g x) (l : List (Fin 3)) (x : K) :
    g (run v e f l x) = g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [run, ih]; fin_cases i; exacts [hv x, he x, hf x]

theorem eT_sq : ∀ k, eT (eT k) = k := by decide
theorem eT_ne : ∀ k, eT k ≠ k := by decide
theorem vT_old : ∀ k, vT (old k) = old (vS k) := by decide
theorem fT_old : ∀ k, fS k ≠ k → fT (old k) = old (fS k) := by decide
theorem fT_old' : ∀ k, fS k = k → fT (old k) = old k := by decide
theorem vT_new : ∀ k, vT (new k) = new (vN k) := by decide
theorem fT_new : ∀ k, fT (new k) = new (fN k) := by decide
theorem corner1 : ∀ k, vT (eT k) ≠ k := by decide
theorem corner2 : ∀ k, vT (eT (vT (eT k))) ≠ k := by decide
theorem tri : ∀ k, vT (eT (vT (eT (vT (eT k))))) = k := by decide
theorem conn_spec : ∀ k, run vT eT fT (conn k) (old 0) = k := by decide
theorem conO_spec : ∀ k, run id eS fS (conO k) (rep (pos (old k))) = k := by decide
theorem conN_spec : ∀ k, run id eT fT (conN k) (old (rep (pos k))) = k := by decide
theorem pos_eT : ∀ k, pos (eT k) = pos k := by decide
theorem pos_eS : ∀ k, pos (old (eS k)) = pos (old k) := by decide
theorem pos_fN : ∀ k, pos (new (fN k)) = pos (new k) := by decide
theorem eS_sq : ∀ k, eS (eS k) = k := by decide
theorem vS_sq : ∀ k, vS (vS k) = k := by decide
theorem cases36 (k : Fin 36) : (∃ i, k = old i) ∨ ∃ i, k = new i := by
  rcases lt_or_ge k.1 24 with h | h
  · exact .inl ⟨⟨k, h⟩, rfl⟩
  · exact .inr ⟨⟨k - 24, by omega⟩, by ext; simp [new]; omega⟩

/-- The walk `odd` has odd length and really moves at every step. -/
def realRun : List (Fin 3) → Fin 36 → Bool
  | [], _ => true
  | i :: l, x => (![vT, eT, fT] i x ≠ x) && realRun l (![vT, eT, fT] i x)
theorem odd_real : realRun odd (old 0) = true := by decide
theorem odd_closed : run vT eT fT odd (old 0) = old 0 := by decide
theorem odd_length : odd.length % 2 = 1 := by decide

end StarTab
open StarTab

theorem bool_flip {p q : Bool} (h : p ≠ q) : p = !q := by revert h; cases p <;> cases q <;> simp

variable {Φ : Type} (M : SurfaceMap Φ)

/-- `c` lists the 24 flags of a star of `M`. -/
structure IsStar (c : Fin 24 → Φ) : Prop where
  inj : Injective c
  e : ∀ k, M.e (c k) = c (eS k)
  v : ∀ k, M.v (c k) = c (vS k)
  f : ∀ k, fS k ≠ k → M.f (c k) = c (fS k)

section star
variable (c : Fin 24 → Φ)

/-- The new flags inside the new map. -/
def emb (k : Fin 36) : Φ ⊕ Fin 12 :=
  if h : k.1 < 24 then .inl (c ⟨k, h⟩) else .inr ⟨k - 24, by omega⟩

@[simp] theorem emb_old (k) : emb c (old k) = .inl (c k) := by simp [emb, old]
@[simp] theorem emb_new (k) : emb c (new k) = .inr k := by simp [emb, new]

open Classical in
noncomputable def starE : Φ ⊕ Fin 12 → Φ ⊕ Fin 12
  | .inl x => if h : ∃ k, c k = x then emb c (eT (old h.choose)) else .inl (M.e x)
  | .inr n => emb c (eT (new n))
def starV : Φ ⊕ Fin 12 → Φ ⊕ Fin 12
  | .inl x => .inl (M.v x)
  | .inr n => .inr (vN n)
def starF : Φ ⊕ Fin 12 → Φ ⊕ Fin 12
  | .inl x => .inl (M.f x)
  | .inr n => .inr (fN n)

variable {M c} (H : IsStar M c)
include H

theorem starE_emb (k) : starE M c (emb c k) = emb c (eT k) := by
  rcases cases36 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have h : ∃ k, c k = c i := ⟨i, rfl⟩
    rw [emb_old, starE, dite_eq_left h, H.inj h.choose_spec]
  · rw [emb_new, starE]

omit H in
theorem starE_out {x : Φ} (h : ∀ k, c k ≠ x) : starE M c (.inl x) = .inl (M.e x) := by
  rw [starE, dite_eq_right (by simpa using h)]

theorem starV_emb (k) : starV M (emb c k) = emb c (vT k) := by
  rcases cases36 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [vT_old, emb_old, emb_old, starV, H.v]
  · rw [vT_new, emb_new, emb_new, starV]

theorem starF_emb (k) : (starF M (emb c k) = emb c (fT k)) ∨ fT k = k := by
  rcases cases36 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · by_cases h : fS i = i
    · exact .inr (fT_old' i h)
    · left; rw [fT_old i h, emb_old, emb_old, starF, H.f i h]
  · left; rw [fT_new, emb_new, emb_new, starF]

theorem emb_inj : Injective (emb c) := by
  intro a b h
  rcases cases36 a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases cases36 b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [emb_old, emb_new, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · rw [H.inj h]
  · rw [h]

omit H in
/-- Every flag of the new map is a flag of the new star or an old flag outside the star. -/
theorem star_cases (x : Φ ⊕ Fin 12) : (∃ k, x = emb c k) ∨ ∃ y, x = .inl y ∧ ∀ k, c k ≠ y := by
  rcases x with x | n
  · by_cases h : ∃ k, c k = x
    · obtain ⟨k, rfl⟩ := h; exact .inl ⟨old k, by simp⟩
    · exact .inr ⟨x, rfl, by simpa using h⟩
  · exact .inl ⟨new n, by simp⟩

theorem out_e {x : Φ} (h : ∀ k, c k ≠ x) : ∀ k, c k ≠ M.e x := by
  intro k hk; exact h (eS k) (by rw [← H.e, hk, M.e_sq])
theorem out_v {x : Φ} (h : ∀ k, c k ≠ x) : ∀ k, c k ≠ M.v x := by
  intro k hk; exact h (vS k) (by rw [← H.v, hk, M.v_sq])

theorem starE_sq (x) : starE M c (starE M c x) = x := by
  rcases star_cases (c := c) x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
  · rw [starE_emb H, starE_emb H, eT_sq]
  · rw [starE_out h, starE_out (out_e H h), M.e_sq]

omit H in
theorem starV_sq (x) : starV M (starV M x) = x := by
  rcases x with x | n
  · simp [starV, M.v_sq]
  · simp only [starV]; congr 1; revert n; decide

omit H in
theorem starF_sq (x) : starF M (starF M x) = x := by
  rcases x with x | n
  · simp [starF, M.f_sq]
  · simp only [starF]; congr 1; revert n; decide

/-- The repaired map. -/
noncomputable def starMap : SurfaceMap (Φ ⊕ Fin 12) where
  nonempty := ⟨.inr 0⟩
  v := (show Involutive (starV M) from starV_sq).toPerm
  e := (show Involutive (starE M c) from starE_sq H).toPerm
  f := (show Involutive (starF M) from starF_sq).toPerm
  v_sq := starV_sq
  e_sq := starE_sq H
  f_sq := starF_sq
  v_ne := by
    rintro (x | n)
    · simpa [starV] using M.v_ne x
    · simp only [Involutive.coe_toPerm, starV, ne_eq, Sum.inr.injEq]; revert n; decide
  e_ne := by
    intro x
    simp only [Involutive.coe_toPerm]
    rcases star_cases (c := c) x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
    · rw [starE_emb H]; exact fun h => eT_ne k (emb_inj H h)
    · rw [starE_out h]; simpa using M.e_ne y
  f_ne := by
    rintro (x | n)
    · simpa [starF] using M.f_ne x
    · simp only [Involutive.coe_toPerm, starF, ne_eq, Sum.inr.injEq]; revert n; decide
  vf_comm := by
    rintro (x | n)
    · simp [starF, starV, M.vf_comm]
    · simp only [Involutive.coe_toPerm, starF, starV, Sum.inr.injEq]; revert n; decide
  vf_ne := by
    rintro (x | n)
    · simpa [starF, starV] using M.vf_ne x
    · simp only [Involutive.coe_toPerm, starF, starV, ne_eq, Sum.inr.injEq]; revert n; decide
  corner := by
    intro x
    simp only [Involutive.coe_toPerm]
    rcases star_cases (c := c) x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
    · simp only [starE_emb H, starV_emb H]
      exact ⟨fun h => corner1 k (emb_inj H h), fun h => corner2 k (emb_inj H h)⟩
    · have h2 := out_v H (out_e H h)
      rw [starE_out h]; simp only [starV]; rw [starE_out h2]
      simpa [starV] using M.corner y
  connected := by
    refine connected_of_inv (emb c (old 0)) ?_
    intro g hv he hf
    have hk : ∀ k, g (emb c k) = g (emb c (old 0)) := by
      intro k
      conv_lhs => rw [← conn_spec k]
      refine run_inv vT eT fT (fun k => g (emb c k)) ?_ ?_ ?_ _ _
      · intro k; rw [← starV_emb H]; exact hv _
      · intro k; rw [← starE_emb H]; exact he _
      · intro k
        rcases starF_emb H k with h | h
        · rw [← h]; exact hf _
        · rw [h]
    have hko : ∀ k, g (.inl (c k)) = g (emb c (old 0)) := fun k => by rw [← emb_old]; exact hk _
    have hi : ∀ x, g (.inl x) = g (.inl (c 0)) := fun x =>
      M.inv_const (fun x => g (.inl x)) (fun x => hv (.inl x)) (fun x => by
        by_cases h : ∃ k, c k = x
        · obtain ⟨k, rfl⟩ := h; rw [H.e, hko, hko]
        · have h : ∀ k, c k ≠ x := by simpa using h
          rw [← he (.inl x)]; exact congrArg g (starE_out h).symm) (fun x => hf (.inl x)) x (c 0)
    intro x
    rcases star_cases (c := c) x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
    · exact hk k
    · rw [hi, hko]

@[simp] theorem starMap_v (x) : (starMap H).v x = starV M x := rfl
@[simp] theorem starMap_e (x) : (starMap H).e x = starE M c x := rfl
@[simp] theorem starMap_f (x) : (starMap H).f x = starF M x := rfl

theorem starMap_tri (hT : M.Tri) : (starMap H).Tri := by
  intro x
  simp only [starMap_v, starMap_e]
  rcases star_cases (c := c) x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
  · simp only [starE_emb H, starV_emb H, tri]
  · have h2 := out_v H (out_e H h)
    have h4 := out_v H (out_e H h2)
    rw [starE_out h]; simp only [starV]; rw [starE_out h2]; simp only
    rw [starE_out h4]; simp only; rw [hT y]

theorem star_oneSided : ¬ (starMap H).TwoSided := by
  rintro ⟨b, hb⟩
  have key : ∀ (l : List (Fin 3)) (k : Fin 36), realRun l k = true →
      b (emb c (run vT eT fT l k)) = (b (emb c k) ^^ decide (l.length % 2 = 1)) := by
    intro l
    induction l with
    | nil => intro k _; simp [run]
    | cons i l ih =>
      intro k hk
      simp only [realRun, Bool.and_eq_true, decide_eq_true_eq] at hk
      rw [run, ih _ hk.2]
      have h1 : b (emb c (![vT, eT, fT] i k)) = !b (emb c k) := by
        have hb' := hb (emb c k)
        simp only [starMap_v, starMap_e, starMap_f] at hb'
        refine bool_flip ?_
        fin_cases i
        · have := hb'.1; rw [starV_emb H] at this; simpa using this
        · have := hb'.2.1; rw [starE_emb H] at this; simpa using this
        · rcases starF_emb H k with h | h
          · have := hb'.2.2; rw [h] at this; simpa using this
          · exact absurd h hk.1
      rw [h1, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one l.length with h | h
      · have : (l.length + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (l.length + 1) % 2 = 0 := by omega
        simp [h, this]
  have := key odd (old 0) odd_real
  rw [odd_closed, odd_length] at this
  simp at this


/-! ### Countries -/

theorem star_country_old (k k' : Fin 24) (h : pos (old k) = pos (old k')) :
    M.country (c k) = M.country (c k') := by
  have key : ∀ k, M.country (c k) = M.country (c (rep (pos (old k)))) := by
    intro k
    conv_lhs => rw [← conO_spec k]
    refine run_inv id eS fS (fun k => M.country (c k)) (fun _ => rfl) ?_ ?_ _ _
    · intro k; rw [← H.e]; exact cell_left (a := M.e) (b := M.f) _
    · intro k
      by_cases h : fS k = k
      · rw [h]
      · rw [← H.f k h]; exact cell_right (a := M.e) (b := M.f) _
  rw [key k, key k', h]

theorem star_country_new (k k' : Fin 36) (h : pos k = pos k') :
    (starMap H).country (emb c k) = (starMap H).country (emb c k') := by
  have key : ∀ k, (starMap H).country (emb c k)
      = (starMap H).country (emb c (old (rep (pos k)))) := by
    intro k
    conv_lhs => rw [← conN_spec k]
    refine run_inv id eT fT (fun k => (starMap H).country (emb c k)) (fun _ => rfl) ?_ ?_ _ _
    · intro k; rw [← starE_emb H]
      exact cell_left (a := (starMap H).e) (b := (starMap H).f) _
    · intro k
      rcases starF_emb H k with h | h
      · rw [← h]; exact cell_right (a := (starMap H).e) (b := (starMap H).f) _
      · rw [h]
  rw [key k, key k', h]

omit H in
/-- The old country of a new flag. -/
def starBack (c : Fin 24 → Φ) : Φ ⊕ Fin 12 → Φ
  | .inl x => x
  | .inr n => c (rep (pos (new n)))

theorem starBack_emb (k : Fin 36) :
    M.country (starBack c (emb c k)) = M.country (c (rep (pos k))) := by
  rcases cases36 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [emb_old]; exact star_country_old H _ _ (by revert i; decide)
  · rw [emb_new]; rfl

/-- The countries stay the same. -/
noncomputable def starCountry : (starMap H).Country ≃ M.Country :=
  cellEquiv (fun x => M.country (starBack c x))
    (by
      intro x
      rcases star_cases (c := c) x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
      · rw [starMap_e, starE_emb H, starBack_emb H, starBack_emb H, pos_eT]
      · rw [starMap_e, starE_out h]; exact cell_left (a := M.e) (b := M.f) y)
    (by rintro (x | n)
        · exact cell_right (a := M.e) (b := M.f) x
        · simp only [starMap_f, starF, starBack, pos_fN])
    (fun q => by induction q using cell_ind with | _ x => exact ⟨.inl x, rfl⟩)
    (by
      have k : ∀ x, (starMap H).country x = (starMap H).country (.inl (starBack c x)) := by
        rintro (x | n)
        · rfl
        · rw [starBack, ← emb_old, ← emb_new c]
          exact star_country_new H _ _ (by revert n; decide)
      have hl : ∀ x y, M.country x = M.country y →
          (starMap H).country (.inl x) = (starMap H).country (.inl y) := by
        intro x y h
        have := congrArg (cellLift (a := M.e) (b := M.f)
          (fun x => (starMap H).country (.inl x)) (fun x => ?_) (fun x => ?_)) h
        · exact this
        · by_cases h1 : ∃ k, c k = x
          · obtain ⟨k, rfl⟩ := h1
            rw [H.e, ← emb_old, ← emb_old]; exact star_country_new H _ _ (pos_eS k)
          · have h1 : ∀ k, c k ≠ x := by simpa using h1
            have := cell_left (a := (starMap H).e) (b := (starMap H).f) (.inl x)
            rwa [starMap_e, starE_out h1] at this
        · exact cell_right (a := (starMap H).e) (b := (starMap H).f) (.inl x)
      intro x y h
      change (starMap H).country x = (starMap H).country y
      rw [k x, k y]; exact hl _ _ h)

@[simp] theorem starCountry_inl (x : Φ) :
    starCountry H ((starMap H).country (.inl x)) = M.country x := rfl

end star

/-- Two countries have a common border. -/
def Adj (M : SurfaceMap Φ) (C D : M.Country) : Prop := ∃ x, M.country x = C ∧ M.country (M.v x) = D

/-- The three new borders of a star, as pairs of old flags. -/
def newPair : Fin 3 → Fin 24 × Fin 24 := ![(0, 20), (8, 2), (4, 14)]

/-- A star that is not touched by the repair of another one stays a star. -/
theorem IsStar.keep {c d : Fin 24 → Φ} (H : IsStar M c) (K : IsStar M d)
    (hcd : ∀ i j, c i ≠ d j) : IsStar (starMap H) (fun k => .inl (d k)) where
  inj := fun a b h => K.inj (Sum.inl.inj h)
  e := fun k => by rw [starMap_e, starE_out (fun i => hcd i k), K.e]
  v := fun k => by rw [starMap_v, starV, K.v]
  f := fun k h => by rw [starMap_f, starF, K.f k h]

theorem star_newPair {c : Fin 24 → Φ} (H : IsStar M c) (i : Fin 3) :
    ∃ x, starCountry H ((starMap H).country x) = M.country (c (newPair i).1) ∧
      starCountry H ((starMap H).country ((starMap H).v x)) = M.country (c (newPair i).2) := by
  refine ⟨.inr (![0, 4, 8] i), ?_, ?_⟩
  · exact star_country_old H _ _ (by revert i; decide)
  · exact star_country_old H _ _ (by revert i; decide)

/-- Any number of disjoint stars. -/
theorem stars_aux : ∀ (k : ℕ) {Φ : Type} [Fintype Φ] (M : SurfaceMap Φ) (_ : M.Tri)
    (L : List (Fin 24 → Φ)) (_ : L.length = k) (_ : ∀ c ∈ L, IsStar M c)
    (_ : L.Pairwise fun c d => ∀ i j, c i ≠ d j),
    ∃ (Φ' : Type) (_ : Fintype Φ') (M' : SurfaceMap Φ') (φ : M'.Country ≃ M.Country), M'.Tri ∧
      Fintype.card Φ' = Fintype.card Φ + 12 * L.length ∧ (L ≠ [] ∨ ¬ M.TwoSided → ¬ M'.TwoSided) ∧
      (∀ x, ∃ x', φ (M'.country x') = M.country x ∧ φ (M'.country (M'.v x')) = M.country (M.v x)) ∧
      ∀ c ∈ L, ∀ i, ∃ x', φ (M'.country x') = M.country (c (newPair i).1) ∧
        φ (M'.country (M'.v x')) = M.country (c (newPair i).2) := by
  intro k
  induction k with
  | zero =>
    intro Φ _ M hT L hk _ _
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact ⟨Φ, inferInstance, M, Equiv.refl _, hT, by simp, by simp,
      fun x => ⟨x, rfl, rfl⟩, by simp⟩
  | succ k ih =>
    intro Φ _ M hT L hk h1 h2
    obtain ⟨c, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    have H := h1 c (by simp)
    rw [List.pairwise_cons] at h2
    obtain ⟨Φ', i', M', φ, a1, a2, a3, a4, a5⟩ := ih (starMap H) (starMap_tri H hT)
      (L.map fun d k => .inl (d k)) (by simpa using hk)
      (by
        intro d' hd'
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
        exact H.keep M (h1 d (by simp [hd])) (h2.1 d hd))
      (by
        rw [List.pairwise_map]
        exact h2.2.imp fun h i j hij => h i j (Sum.inl.inj hij))
    refine ⟨Φ', i', M', φ.trans (starCountry H), a1, ?_, fun _ => a3 (.inr (star_oneSided H)),
      fun x => ?_, fun d hd i => ?_⟩
    · rw [a2]; simp only [Fintype.card_sum, Fintype.card_fin, List.length_map, List.length_cons]; ring
    · obtain ⟨x', e1, e2⟩ := a4 (.inl x)
      exact ⟨x', by rw [Equiv.trans_apply, e1]; rfl, by rw [Equiv.trans_apply, e2]; rfl⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · obtain ⟨x, e1, e2⟩ := star_newPair M H i
        obtain ⟨x', e1', e2'⟩ := a4 x
        exact ⟨x', by rw [Equiv.trans_apply, e1', e1], by rw [Equiv.trans_apply, e2', e2]⟩
      · obtain ⟨x', e1, e2⟩ := a5 _ (List.mem_map_of_mem hd) i
        exact ⟨x', by rw [Equiv.trans_apply, e1]; rfl, by rw [Equiv.trans_apply, e2]; rfl⟩

/-- From a triangulated base and a list of disjoint stars to a map with the missing borders. -/
theorem possible_of_stars {Φ : Type} [Fintype Φ] (M : SurfaceMap Φ) (hT : M.Tri) {m n : ℕ}
    (emp : M.Country → Fin n) (hm : ∀ i, Nat.card {C // emp C = i} = m)
    (L : List (Fin 24 → Φ)) (h1 : ∀ c ∈ L, IsStar M c)
    (h2 : L.Pairwise fun c d => ∀ i j, c i ≠ d j) (h3 : L ≠ [] ∨ ¬ M.TwoSided)
    (h4 : ∀ i j, i ≠ j → (∃ x, emp (M.country x) = i ∧ emp (M.country (M.v x)) = j) ∨
      ∃ c ∈ L, ∃ k, (emp (M.country (c (newPair k).1)) = i ∧ emp (M.country (c (newPair k).2)) = j) ∨
        (emp (M.country (c (newPair k).1)) = j ∧ emp (M.country (c (newPair k).2)) = i)) :
    ∃ χ : ℤ, 12 * χ = 12 * (m * n) - (Fintype.card Φ + 12 * L.length) ∧ Possible false χ m n := by
  classical
  obtain ⟨Φ', i', M', φ, a1, a2, a3, a4, a5⟩ := stars_aux _ M hT L rfl h1 h2
  have hV : Nat.card M'.Country = n * m := by
    have : Fintype M.Country := Fintype.ofFinite _
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := emp) (t := Finset.univ) (by intro x _; simp)]
    refine (Finset.sum_const_nat (m := m) fun i _ => ?_).trans (by simp)
    rw [← hm i, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨M'.euler, ?_, Φ', i', M', rfl, by simp [a3 h3], fun C => emp (φ C), fun i => ?_,
    fun i j hij => ?_⟩
  · have e1 := M'.card_border
    have e2 := M'.card_corner a1
    simp only [SurfaceMap.euler, hV]
    push_cast
    have := mul_comm (n : ℤ) m
    zify at a2 e1 e2
    linarith
  · refine le_of_eq ((Nat.card_congr ?_).trans (hm i))
    exact φ.subtypeEquiv fun c => Iff.rfl
  · rcases h4 i j hij with ⟨x, e1, e2⟩ | ⟨c, hc, k, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · obtain ⟨x', f1, f2⟩ := a4 x
      exact ⟨x', (congrArg emp f1).trans e1, (congrArg emp f2).trans e2⟩
    · obtain ⟨x', f1, f2⟩ := a5 c hc k
      exact ⟨x', (congrArg emp f1).trans e1, (congrArg emp f2).trans e2⟩
    · obtain ⟨x', f1, f2⟩ := a5 c hc k
      exact ⟨M'.v x', (congrArg emp f2).trans e2, by rw [M'.v_sq]; exact (congrArg emp f1).trans e1⟩

end HeawoodEmpire
