import Mathlib

/-! The rule on pointed lists of gaps `(Y | Q)`: `Y` is the gap before the point, `Q` the other gaps in order. -/

open List

namespace SymmVenn

def Lt (R : List ℕ) (Y : ℕ) : Prop := ∀ a ∈ R, a < Y

abbrev fours (k : ℕ) : List ℕ := replicate k 4

def StrongC (Y : ℕ) (Q : List ℕ) : Prop := ∃ k R, Q = fours k ++ Y :: R ∧ Lt R Y
def StrongB (Y : ℕ) (Q : List ℕ) : Prop := ∃ k R, Q = fours k ++ (Y + 1) :: 3 :: R ∧ Lt R Y
def StrongD (Y : ℕ) (Q : List ℕ) : Prop := ∃ k R, Q = 3 :: (fours k ++ Y :: 3 :: R) ∧ Lt R Y
def Strong (Y : ℕ) (Q : List ℕ) : Prop := 5 ≤ Y ∧ (StrongC Y Q ∨ StrongB Y Q ∨ StrongD Y Q)

def Allowed (Y : ℕ) (Q : List ℕ) : Prop :=
  (∀ a ∈ Q, a ≤ Y) ∧ ∀ k R, Q = 3 :: (fours k ++ Y :: R) → ∃ R', R = 3 :: R'

/-- What the rule may pick. -/
def Win (Y : ℕ) (Q : List ℕ) : Prop :=
  Strong Y Q ∨ (Allowed Y Q ∧ ∀ A Z B, Q = A ++ Z :: B → ¬ Strong Z (B ++ Y :: A))

/-- A list where the point is sure to be picked. -/
def Sure (Y : ℕ) (Q : List ℕ) : Prop :=
  Strong Y Q ∨ (Lt Q Y ∧ ¬ (6 ≤ Y ∧ ∃ R j, Q = 3 :: (R ++ (Y - 1) :: fours j) ∧ Lt R (Y - 1)))

lemma not_mem_fours {k Y : ℕ} (h : Y ≠ 4) : Y ∉ fours k := by
  intro h1; exact h (mem_replicate.1 h1).2

lemma Lt.notMem {R : List ℕ} {Y : ℕ} (h : Lt R Y) : Y ∉ R := fun h1 => lt_irrefl _ (h Y h1)

lemma sum_fours (k : ℕ) : (fours k).sum = k * 4 := by simp

/-- Two places of the same list cannot both be strong. -/
lemma strong_unique {Y Z : ℕ} {A B : List ℕ} (hodd : Odd (Y + (A ++ Z :: B).sum)) (h1 : Strong Y (A ++ Z :: B))
    (h2 : Strong Z (B ++ Y :: A)) : False := by
  obtain ⟨y5, h1⟩ := h1
  obtain ⟨z5, h2⟩ := h2
  -- the lists of (C) and (D) contain only parts up to `Y`
  have CD : ∀ {Y : ℕ} {Q : List ℕ}, 5 ≤ Y → StrongC Y Q ∨ StrongD Y Q → ∀ a ∈ Q, a ≤ Y := by
    rintro Y Q h (⟨k, R, rfl, hR⟩ | ⟨k, R, rfl, hR⟩) a ha
    · simp only [mem_append, mem_replicate, mem_cons] at ha
      rcases ha with ha | ha | ha
      · omega
      · omega
      · exact (hR a ha).le
    · simp only [mem_append, mem_replicate, mem_cons] at ha
      rcases ha with ha | ha | ha | ha | ha
      · omega
      · omega
      · omega
      · omega
      · exact (hR a ha).le
  -- (B) against (C) or (D)
  have BCD : ∀ {Y Z : ℕ} {A B : List ℕ}, 5 ≤ Y → 5 ≤ Z → StrongC Y (A ++ Z :: B) ∨ StrongD Y (A ++ Z :: B) →
      StrongB Z (B ++ Y :: A) → False := by
    rintro Y Z A B y5 z5 h ⟨j, R', e, hR'⟩
    have m1 := CD y5 h
    have hZY : Z + 1 ≤ Y := by
      have : Z + 1 ∈ B ++ Y :: A := by rw [e]; simp
      simp only [mem_append, mem_cons] at this
      rcases this with h | h | h
      · exact m1 _ (by simp [h])
      · omega
      · exact m1 _ (by simp [h])
    have hY : Y = Z + 1 := by
      have : Y ∈ fours j ++ (Z + 1) :: 3 :: R' := by rw [← e]; simp
      simp only [mem_append, mem_replicate, mem_cons] at this
      rcases this with h | h | h | h
      · omega
      · omega
      · omega
      · have := hR' _ h; omega
    subst hY
    obtain ⟨e1, -, e2⟩ := (append_cons_inj_of_notMem (x₁ := fours j) (z₁ := 3 :: R') (a₁ := Z + 1) (a₂ := Z + 1)
      (not_mem_fours (by omega)) (by
        rw [mem_cons, not_or]; exact ⟨by omega, fun h => by have := hR' _ h; omega⟩)).1 e.symm
    have : Z + 1 ∈ A ++ Z :: B := by
      rcases h with ⟨k, R, h, -⟩ | ⟨k, R, h, -⟩ <;> rw [h] <;> simp
    rw [← e1, ← e2] at this
    simp only [mem_append, mem_replicate, mem_cons] at this
    rcases this with (h | h) | h | h
    · omega
    · have := hR' _ h; omega
    · omega
    · omega
  have key : (StrongC Y (A ++ Z :: B) ∨ StrongD Y (A ++ Z :: B)) → (StrongC Z (B ++ Y :: A) ∨ StrongD Z (B ++ Y :: A)) → False := by
    intro h h'
    have : Z = Y := le_antisymm (CD y5 h Z (by simp)) (CD z5 h' Y (by simp))
    subst this
    have hC : ∀ {A B}, StrongC Z (A ++ Z :: B) → ∃ k, A = fours k := by
      rintro A B ⟨k, R, e, hR⟩
      exact ⟨k, ((append_cons_inj_of_notMem (not_mem_fours (by omega)) hR.notMem).1 e.symm).1.symm⟩
    have hD : ∀ {A B}, StrongD Z (A ++ Z :: B) → (∃ k, A = 3 :: fours k) ∧ ∃ R, B = 3 :: R := by
      rintro A B ⟨k, R, e, hR⟩
      rw [← cons_append] at e
      obtain ⟨e1, -, e2⟩ := (append_cons_inj_of_notMem (x₁ := 3 :: fours k) (z₁ := 3 :: R) (a₁ := Z) (a₂ := Z)
        (by rw [mem_cons, not_or]; exact ⟨by omega, not_mem_fours (by omega)⟩)
        (by rw [mem_cons, not_or]; exact ⟨by omega, hR.notMem⟩)).1 e.symm
      exact ⟨⟨k, e1.symm⟩, R, e2.symm⟩
    have hx : ∀ {A : List ℕ}, (∃ k, A = fours k) → (∃ R, A = 3 :: R) → False := by
      rintro A ⟨k, rfl⟩ ⟨R, h⟩
      have : (3 : ℕ) ∈ fours k := by rw [h]; simp
      exact not_mem_fours (by omega) this
    rcases h with h | h <;> rcases h' with h' | h'
    · obtain ⟨k, rfl⟩ := hC h
      obtain ⟨j, rfl⟩ := hC h'
      rw [sum_append, sum_cons, sum_fours, sum_fours] at hodd
      obtain ⟨t, ht⟩ := hodd; omega
    · exact hx (hC h) (hD h').2
    · exact hx (hC h') (hD h).2
    · obtain ⟨k, rfl⟩ := (hD h).1
      obtain ⟨j, rfl⟩ := (hD h').1
      simp only [sum_append, sum_cons, sum_fours] at hodd
      obtain ⟨t, ht⟩ := hodd; omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact key (Or.inl h1) (Or.inl h2)
  · exact BCD y5 z5 (Or.inl h1) h2
  · exact key (Or.inl h1) (Or.inr h2)
  · exact BCD z5 y5 (Or.inl h2) h1
  · -- twice (B)
    obtain ⟨k, R, e, hR⟩ := h1
    obtain ⟨j, R', e', hR'⟩ := h2
    have m1 : Y + 1 ∈ A ++ Z :: B := by rw [e]; simp
    have m2 : Z + 1 ∈ B ++ Y :: A := by rw [e']; simp
    have m3 : Z ∈ fours k ++ (Y + 1) :: 3 :: R := by rw [← e]; simp
    have m4 : Y ∈ fours j ++ (Z + 1) :: 3 :: R' := by rw [← e']; simp
    simp only [mem_append, mem_replicate, mem_cons] at m3 m4
    have m3' : Z ≤ Y + 1 ∧ Z ≠ Y := by
      rcases m3 with h | h | h | h
      · omega
      · omega
      · omega
      · have := hR _ h; omega
    have m4' : Y ≤ Z + 1 ∧ Z ≠ Y := by
      rcases m4 with h | h | h | h
      · omega
      · omega
      · omega
      · have := hR' _ h; omega
    rcases Nat.lt_or_ge Y Z with h | h
    · have : Z + 1 ∈ fours k ++ (Y + 1) :: 3 :: R := by
        rw [← e]; simp only [mem_append, mem_cons] at m2 ⊢
        rcases m2 with h | h | h
        · exact Or.inr (Or.inr h)
        · omega
        · exact Or.inl h
      simp only [mem_append, mem_replicate, mem_cons] at this
      rcases this with h | h | h | h
      · omega
      · omega
      · omega
      · have := hR _ h; omega
    · have : Y + 1 ∈ fours j ++ (Z + 1) :: 3 :: R' := by
        rw [← e']; simp only [mem_append, mem_cons] at m1 ⊢
        rcases m1 with h | h | h
        · exact Or.inr (Or.inr h)
        · omega
        · exact Or.inl h
      simp only [mem_append, mem_replicate, mem_cons] at this
      rcases this with h | h | h | h
      · omega
      · omega
      · omega
      · have := hR' _ h; omega
  · exact BCD z5 y5 (Or.inr h2) h1
  · exact key (Or.inr h1) (Or.inl h2)
  · exact BCD y5 z5 (Or.inr h1) h2
  · exact key (Or.inr h1) (Or.inr h2)

/-- In a good list no other place can be picked. -/
lemma Sure.other {Y Z : ℕ} {A B : List ℕ} (hodd : Odd (Y + (A ++ Z :: B).sum)) (h : Sure Y (A ++ Z :: B)) :
    ¬ Win Z (B ++ Y :: A) := by
  rcases h with h | ⟨h, h'⟩
  · rintro (h2 | ⟨-, h2⟩)
    · exact strong_unique hodd h h2
    · exact h2 B Y A rfl h
  · have hZ : Z < Y := h Z (by simp)
    rintro (⟨z5, h2⟩ | ⟨⟨h2, -⟩, -⟩)
    · rcases h2 with ⟨k, R, e, hR⟩ | ⟨k, R, e, hR⟩ | ⟨k, R, e, hR⟩
      · have : Y ∈ fours k ++ Z :: R := by rw [← e]; simp
        simp only [mem_append, mem_replicate, mem_cons] at this
        rcases this with h | h | h
        · omega
        · omega
        · have := hR _ h; omega
      · have : Y ∈ fours k ++ (Z + 1) :: 3 :: R := by rw [← e]; simp
        have hY : Y = Z + 1 := by
          simp only [mem_append, mem_replicate, mem_cons] at this
          rcases this with h | h | h | h
          · omega
          · omega
          · omega
          · have := hR _ h; omega
        subst hY
        obtain ⟨e1, -, e2⟩ := (append_cons_inj_of_notMem (x₁ := fours k) (z₁ := 3 :: R) (a₁ := Z + 1) (a₂ := Z + 1)
          (not_mem_fours (by omega)) (by
            rw [mem_cons, not_or]; exact ⟨by omega, fun h => by have := hR _ h; omega⟩)).1 e.symm
        exact h' ⟨by omega, R, k, by rw [← e1, ← e2]; simp, hR⟩
      · have : Y ∈ 3 :: (fours k ++ Z :: 3 :: R) := by rw [← e]; simp
        simp only [mem_append, mem_replicate, mem_cons] at this
        rcases this with h | h | h | h | h
        · omega
        · omega
        · omega
        · omega
        · have := hR _ h; omega
    · have := h2 Y (by simp); omega

/-- Some place of every list may be picked. -/
lemma exists_win {Y : ℕ} {Q : List ℕ} (h3 : ∃ a ∈ Q ++ [Y], 4 ≤ a) :
    Win Y Q ∨ ∃ A Z B, Q = A ++ Z :: B ∧ Win Z (B ++ Y :: A) := by
  by_cases hs : Strong Y Q
  · exact Or.inl (Or.inl hs)
  by_cases hs' : ∃ A Z B, Q = A ++ Z :: B ∧ Strong Z (B ++ Y :: A)
  · obtain ⟨A, Z, B, h, h'⟩ := hs'
    exact Or.inr ⟨A, Z, B, h, Or.inl h'⟩
  push Not at hs'
  -- a place with a largest gap
  have hmax : ∃ M, M ∈ Q ++ [Y] ∧ ∀ a ∈ Q ++ [Y], a ≤ M := by
    obtain ⟨M, h1, h2⟩ := (Q ++ [Y]).toFinset.exists_max_image id ⟨Y, by simp⟩
    exact ⟨M, mem_toFinset.1 h1, fun a ha => h2 a (mem_toFinset.2 ha)⟩
  obtain ⟨M, hM, hle⟩ := hmax
  have hM4 : 4 ≤ M := by obtain ⟨a, h1, h2⟩ := h3; exact h2.trans (hle a h1)
  -- all rotations have no strong place
  have hno : ∀ A Z B, Q = A ++ Z :: B → ∀ A' Z' B', B ++ Y :: A = A' ++ Z' :: B' → ¬ Strong Z' (B' ++ Z :: A') := by
    intro A Z B e A' Z' B' e' h
    rcases append_eq_append_iff.1 e' with ⟨u, e1, e2⟩ | ⟨u, e1, e2⟩
    · -- `Y :: A = u ++ Z' :: B'`, `A' = B ++ u`
      rcases u with _ | ⟨w, u⟩
      · simp only [nil_append, cons.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        rw [append_nil] at e1; subst e1
        exact hs (e ▸ h)
      · simp only [cons_append, cons.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        subst e1
        exact hs' u Z' (B' ++ Z :: B) (by rw [e]; simp) (by simpa using h)
    · -- `B = A' ++ u`, `Z' :: B' = u ++ Y :: A`
      rcases u with _ | ⟨w, u⟩
      · simp only [nil_append, cons.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        rw [append_nil] at e1; subst e1
        exact hs (e ▸ h)
      · simp only [cons_append, cons.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        subst e1
        exact hs' (A ++ Z :: A') Z' u (by rw [e]; simp) (by simpa using h)
  -- a largest gap whose place is not allowed is followed by one that is
  have hstep : ∀ Q' : List ℕ, (∀ a ∈ Q', a ≤ M) → ¬ Allowed M Q' → ∃ k R, Q' = (3 :: fours k) ++ M :: R ∧
      Allowed M (R ++ M :: 3 :: fours k) := by
    intro Q' h1 h2
    unfold Allowed at h2
    push Not at h2
    obtain ⟨k, R, e, h2⟩ := h2 h1
    refine ⟨k, R, by simpa using e, ?_, ?_⟩
    · intro a ha
      simp only [mem_append, mem_replicate, mem_cons] at ha
      rcases ha with h | h | h | h
      · exact h1 a (by rw [e]; simp [h])
      · omega
      · omega
      · omega
    · intro j R' e'
      exfalso
      rcases R with _ | ⟨r, R⟩
      · simp only [nil_append, cons.injEq] at e'; omega
      · simp only [cons_append, cons.injEq] at e'
        exact h2 R (by rw [e'.1])
  rw [mem_append, mem_singleton] at hM
  by_cases hMY : M = Y
  · subst hMY
    by_cases hal : Allowed M Q
    · exact Or.inl (Or.inr ⟨hal, hs'⟩)
    · obtain ⟨k, R, e, h⟩ := hstep Q (fun a ha => hle a (by simp [ha])) hal
      exact Or.inr ⟨_, _, _, e, Or.inr ⟨h, hno _ _ _ e⟩⟩
  · obtain ⟨A, B, e⟩ := append_of_mem (hM.resolve_right hMY)
    by_cases hal : Allowed M (B ++ Y :: A)
    · exact Or.inr ⟨A, M, B, e, Or.inr ⟨hal, hno _ _ _ e⟩⟩
    · obtain ⟨k, R, e', h⟩ := hstep (B ++ Y :: A) (fun a ha => hle a (by
        rw [e]; simp only [mem_append, mem_cons] at ha ⊢; tauto)) hal
      have n1 := hno _ _ _ e
      rcases append_eq_append_iff.1 e' with ⟨u, e1, e2⟩ | ⟨u, e1, e2⟩
      · rcases u with _ | ⟨w, u⟩
        · simp only [nil_append, cons.injEq] at e2
          exact absurd e2.1.symm hMY
        · simp only [cons_append, cons.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          rw [e1] at h
          refine Or.inr ⟨u, M, R ++ M :: B, by rw [e]; simp, Or.inr ⟨by simpa using h, ?_⟩⟩
          exact hno _ _ _ (by rw [e]; simp)
      · rcases u with _ | ⟨w, u⟩
        · simp only [nil_append, cons.injEq] at e2
          exact absurd e2.1 hMY
        · simp only [cons_append, cons.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          subst e1
          refine Or.inr ⟨A ++ M :: 3 :: fours k, M, u, by rw [e]; simp, Or.inr ⟨by simpa using h, ?_⟩⟩
          exact hno _ _ _ (by rw [e]; simp)

end SymmVenn
