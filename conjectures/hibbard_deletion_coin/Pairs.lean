import conjectures.hibbard_deletion_coin.StampsT
import Mathlib.Data.Finset.Max

/-! The place of an old stamp and the pair that bounds it: one deletion. `K` is the order of the
keys, seen from one side. -/

namespace Coin

open Finset Function

variable {n : ℕ}

/-- `u` is the next key after `j` (`t = true`) or before `j`. -/
def Nb (K : Fin n → ℤ) (t : Bool) (j u : Fin n) : Prop :=
  if t then K j < K u ∧ ∀ x, K j < K x → K u ≤ K x else K u < K j ∧ ∀ x, K x < K j → K x ≤ K u

/-- The keys seen from the side `e`. -/
def KK (e : Bool) (c : Fin n → ℕ) (x : Fin n) : ℤ := if e then c x else -(c x : ℤ)

lemma KK_inj {e : Bool} {c : Fin n → ℕ} (h : Injective c) : Injective (KK e c) := by
  intro x y hxy
  unfold KK at hxy
  apply h
  split_ifs at hxy <;> omega

lemma nb_KK (d e : Bool) (c : Fin n → ℕ) (j u : Fin n) :
    IsNb d c j u ↔ Nb (KK e c) (d == e) j u := by
  unfold IsNb Nb KK
  cases d <;> cases e <;> simp

lemma Nb.ne {K : Fin n → ℤ} {t : Bool} {j u : Fin n} (h : Nb K t j u) : u ≠ j := by
  rintro rfl
  unfold Nb at h
  split_ifs at h <;> exact absurd h.1 (lt_irrefl _)

lemma exists_nb {K : Fin n → ℤ} {j : Fin n} (t : Bool)
    (h : if t then ∃ x, K j < K x else ∃ x, K x < K j) : ∃ u, Nb K t j u := by
  classical
  cases t with
  | true =>
    simp only [ite_true] at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨u, hu1, hu2⟩ := exists_min_image (univ.filter fun z => K j < K z) K
      ⟨x, by simpa using hx⟩
    refine ⟨u, ?_⟩
    unfold Nb; simp only [ite_true]
    exact ⟨by simpa using hu1, fun z hz => hu2 z (by simpa using hz)⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨u, hu1, hu2⟩ := exists_max_image (univ.filter fun z => K z < K j) K
      ⟨x, by simpa using hx⟩
    refine ⟨u, ?_⟩
    unfold Nb; simp only [Bool.false_eq_true, ite_false]
    exact ⟨by simpa using hu1, fun z hz => hu2 z (by simpa using hz)⟩

/-- Where the old stamp is after the deletion. -/
def Jump (K : Fin n → ℤ) (b : Fin n → ℕ) (j : Fin n) (t : Bool) (W W' : Fin n) : Prop :=
  (W ≠ j ∧ W' = W) ∨ (W = j ∧ Nb K t j W' ∧ ∃ u, Nb K (!t) j u ∧ b j < b u) ∨
    (W = j ∧ Nb K (!t) j W' ∧ b W' ≤ b j)

/-- The move of the pair. -/
def PStep (K : Fin n → ℤ) (j : Fin n) (t : Bool) (u v u' v' : Fin n) : Prop :=
  (j ≠ u ∧ j ≠ v ∧ u' = u ∧ v' = v) ∨
  (j = u ∧ Nb K true u v ∧ u' = v ∧ Nb K true v v') ∨
  (j = u ∧ ¬ Nb K true u v ∧ t = true ∧ Nb K true u u' ∧ v' = v) ∨
  (j = u ∧ ¬ Nb K true u v ∧ t = false ∧ Nb K false u u' ∧ v' = v) ∨
  (j = v ∧ Nb K true u v ∧ t = false ∧ u' = u ∧ Nb K true v v') ∨
  (j = v ∧ t = true ∧ u' = u ∧ Nb K true v v') ∨
  (j = v ∧ ¬ Nb K true u v ∧ t = false ∧ u' = u ∧ Nb K false v v')

lemma nbT {K : Fin n → ℤ} {j u : Fin n} :
    Nb K true j u ↔ K j < K u ∧ ∀ x, K j < K x → K u ≤ K x := by simp [Nb]

lemma nbF {K : Fin n → ℤ} {j u : Fin n} :
    Nb K false j u ↔ K u < K j ∧ ∀ x, K x < K j → K x ≤ K u := by simp [Nb]

lemma not_nb {K : Fin n → ℤ} {u v : Fin n} (huv : K u < K v) (h : ¬ Nb K true u v) :
    ∃ y, K u < K y ∧ K y < K v := by
  rw [nbT] at h
  by_contra h1
  push Not at h1
  exact h ⟨huv, h1⟩

/-- The order part: the stamp stays on its side, and nothing new gets between the pair. -/
lemma PStep.order {K : Fin n → ℤ} (hK : Injective K) {b : Fin n → ℕ} {j : Fin n} {t : Bool}
    {u v u' v' W W' : Fin n} (h : PStep K j t u v u' v') (huv : K u < K v) (hW : K W ≤ K u)
    (hin : ∀ x, K u < K x → K x < K v → b W < b x) (hJ : Jump K b j t W W') :
    u' ≠ j ∧ v' ≠ j ∧ K u' < K v' ∧ K W' ≤ K u' ∧ ∀ x, x ≠ j → K u' < K x → K x < K v' →
      K u < K x ∧ K x < K v ∧ (Nb K t j x → K u < K j ∧ K j < K v) := by
  have hne : ∀ x y, x ≠ y → K x ≠ K y := fun x y hxy h => hxy (hK h)
  have hnj : ∀ y, (y ≠ j ↔ K y ≠ K j) := fun y => ⟨hne y j, fun h h' => h (by rw [h'])⟩
  have hJ' : (K W ≠ K j ∧ K W' = K W) ∨ (K W = K j ∧ (Nb K true j W' ∨ Nb K false j W')) := by
    rcases hJ with ⟨h1, rfl⟩ | ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
    · exact Or.inl ⟨hne _ _ h1, rfl⟩
    · cases t
      · exact Or.inr ⟨rfl, Or.inr h1⟩
      · exact Or.inr ⟨rfl, Or.inl h1⟩
    · cases t
      · exact Or.inr ⟨rfl, Or.inl h1⟩
      · exact Or.inr ⟨rfl, Or.inr h1⟩
  have hW' : t = false → Nb K true W W' → W = j → b W' ≤ b W := by
    rintro rfl h1 rfl
    rcases hJ with ⟨h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h2⟩
    · exact absurd rfl h2
    · rw [nbT] at h1; rw [nbF] at h2; omega
    · exact h2
  clear hJ
  simp only [nbT, nbF] at hJ'
  rcases h with ⟨h1, h2, rfl, rfl⟩ | ⟨rfl, h1, rfl, h2⟩ | ⟨rfl, h1, rfl, h2, rfl⟩ |
    ⟨rfl, h1, rfl, h2, rfl⟩ | ⟨rfl, h1, rfl, rfl, h2⟩ | ⟨rfl, rfl, rfl, h2⟩ |
    ⟨rfl, h1, rfl, rfl, h2⟩
  · refine ⟨Ne.symm h1, Ne.symm h2, huv, ?_, fun x hx h3 h4 => ⟨h3, h4, fun h5 => ?_⟩⟩
    · have a1 := hne _ _ h1
      rcases hJ' with ⟨-, h3⟩ | ⟨h3, h4 | h4⟩
      · omega
      · have := h4.2 u'; omega
      · omega
    · have a1 := hne _ _ h1
      have a2 := hne _ _ h2
      cases t
      · rw [nbF] at h5
        have := h5.2 v'; omega
      · rw [nbT] at h5
        have := h5.2 u'; omega
  · rw [nbT] at h1 h2
    refine ⟨fun h => by rw [h] at h1; omega, fun h => by rw [h] at h2; omega, h2.1, ?_, ?_⟩
    · rcases hJ' with h3 | ⟨h3, h4 | h4⟩
      · omega
      · have := h4.2 u'; omega
      · omega
    · intro x _ h3 h4
      have := h2.2 x; omega
  · obtain ⟨y, y1, y2⟩ := not_nb huv h1
    rw [nbT] at h2
    have y3 := h2.2 y y1
    refine ⟨fun h => by rw [h] at h2; omega, fun h => by rw [h] at huv; omega, by omega, ?_, ?_⟩
    · rcases hJ' with h3 | ⟨h3, h4 | h4⟩
      · omega
      · have := h4.2 u'; omega
      · omega
    · intro x _ h3 h4
      refine ⟨by omega, h4, fun h5 => ?_⟩
      rw [nbT] at h5
      have := h5.2 u'; omega
  · obtain ⟨y, y1, y2⟩ := not_nb huv h1
    rw [nbF] at h2
    refine ⟨fun h => by rw [h] at h2; omega, fun h => by rw [h] at huv; omega, by omega, ?_, ?_⟩
    · rcases hJ' with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩
      · have := h2.2 W; omega
      · exfalso
        obtain rfl := hK h3
        have h5 := hW' rfl (nbT.2 h4) rfl
        have h6 := h4.2 y y1
        have := hin W' h4.1 (by omega)
        omega
      · have := h2.2 W'; omega
    · intro x hx h3 h4
      have h6 := hne _ _ hx
      have h7 : K j < K x := by
        by_contra h7
        have := h2.2 x; omega
      refine ⟨h7, h4, fun h5 => ?_⟩
      rw [nbF] at h5
      omega
  · rw [nbT] at h1 h2
    have h0 : K W' ≤ K u' := by
      rcases hJ' with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;> omega
    refine ⟨fun h => by rw [h] at huv; omega, fun h => by rw [h] at h2; omega, by omega, h0, ?_⟩
    intro x hx h3 h4
    have h5 := h1.2 x h3
    have h6 := hne _ _ hx
    have := h2.2 x; omega
  · rw [nbT] at h2
    have h0 : K W' ≤ K u' := by
      rcases hJ' with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;> omega
    refine ⟨fun h => by rw [h] at huv; omega, fun h => by rw [h] at h2; omega, by omega, h0, ?_⟩
    intro x hx h3 h4
    have h6 := hne _ _ hx
    have h7 : K x < K j := by
      by_contra h7
      have := h2.2 x; omega
    refine ⟨h3, h7, fun h5 => ?_⟩
    rw [nbT] at h5
    omega
  · obtain ⟨y, y1, y2⟩ := not_nb huv h1
    rw [nbF] at h2
    have y3 := h2.2 y y2
    have h0 : K W' ≤ K u' := by
      rcases hJ' with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;> omega
    refine ⟨fun h => by rw [h] at huv; omega, fun h => by rw [h] at h2; omega, by omega, h0, ?_⟩
    intro x hx h3 h4
    refine ⟨h3, by omega, fun h5 => ?_⟩
    rw [nbF] at h5
    have := h5.2 v'; omega

/-- One deletion: what holds of the old stamp and the pair on one side. -/
lemma PStep.env {K K' : Fin n → ℤ} (hK : Injective K) {b b' : Fin n → ℕ} {θ : ℕ} {j : Fin n}
    {t : Bool} (hK' : ∀ x, x ≠ j → K' x = K x) (hbj : b' j = θ)
    (hb : ∀ x, x ≠ j → b' x = b x ∨ Nb K t j x ∧ b' x = min (b x) (b j))
    {u v u' v' W W' : Fin n} (h : PStep K j t u v u' v') (huv : K u < K v) (hW : K W ≤ K u)
    (hWj : W' ≠ j) (hθ : b W < θ)
    (hin : ∀ x, K u < K x → K x < K v → b W < b x) (hJ : Jump K b j t W W')
    (hbW : b' W' ≤ b W) :
    K' u' < K' v' ∧ K' W' ≤ K' u' ∧ ∀ x, K' u' < K' x → K' x < K' v' → b' W' < b' x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.order hK huv hW hin hJ
  rw [hK' _ h1, hK' _ h2, hK' _ hWj]
  refine ⟨h3, h4, fun x hx1 hx2 => ?_⟩
  by_cases hx : x = j
  · rw [hx, hbj]; omega
  · rw [hK' _ hx] at hx1 hx2
    obtain ⟨g1, g2, g3⟩ := h5 x hx hx1 hx2
    have g4 := hin x g1 g2
    rcases hb x hx with g5 | ⟨g5, g6⟩
    · omega
    · have := hin j (g3 g5).1 (g3 g5).2
      rw [g6]; omega

/-- The old stamp has a place after the deletion. -/
lemma exists_jump {K : Fin n → ℤ} {b b' : Fin n → ℕ} {j : Fin n} {t : Bool}
    (hb : ∀ x, x ≠ j → b' x ≤ b x)
    (hb' : ∀ x u, Nb K t j x → Nb K (!t) j u → b j < b u → b' x ≤ b j)
    {W : Fin n} (h1 : ∃ x, K x < K W) (h2 : ∃ x, K W < K x) :
    ∃ W', W' ≠ j ∧ b' W' ≤ b W ∧ Jump K b j t W W' := by
  by_cases hW : W = j
  · subst hW
    obtain ⟨p, hp⟩ := exists_nb (K := K) (j := W) false (by simpa using h1)
    obtain ⟨q, hq⟩ := exists_nb (K := K) (j := W) true (by simpa using h2)
    have key : ∀ x u, Nb K t W x → Nb K (!t) W u → ∃ W', W' ≠ W ∧ b' W' ≤ b W ∧
        Jump K b W t W W' := by
      intro x u hx hu
      rcases lt_or_ge (b W) (b u) with h | h
      · exact ⟨x, hx.ne, hb' x u hx hu h, Or.inr (Or.inl ⟨rfl, hx, u, hu, h⟩)⟩
      · exact ⟨u, hu.ne, (hb u hu.ne).trans h, Or.inr (Or.inr ⟨rfl, hu, h⟩)⟩
    cases t
    · exact key p q hp hq
    · exact key q p hq hp
  · exact ⟨W, hW, hb W hW, Or.inl ⟨hW, rfl⟩⟩

end Coin
