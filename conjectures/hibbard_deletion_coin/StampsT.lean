import conjectures.hibbard_deletion_coin.Stamps

/-! The stamps of the textbook rule: the neighbour on the chosen side takes over the stamp of a
deleted key only if the key has two subtrees, which means that both neighbours are there and are
younger. -/

namespace Coin

open Finset Function

variable {n : ℕ}

open Classical in
/-- The new stamps, after the key in slot `j` is deleted by the textbook rule with the coin `e`. -/
noncomputable def bstepT (θ : ℕ) (c b : Fin n → ℕ) (j : Fin n) (e : Bool) (u : Fin n) : ℕ :=
  if u = j then θ else if IsNb e c j u ∧ ∃ u', IsNb (!e) c j u' ∧ b j < b u' then min (b u) (b j)
    else b u

/-- The stamps after the updates in the list. -/
noncomputable def brunT (θ : ℕ) (c b : Fin n → ℕ) : List (Fin n × Bool × ℕ) → Fin n → ℕ
  | [] => b
  | p :: l => brunT (θ + 1) (update c p.1 p.2.2) (bstepT θ c b p.1 p.2.1) l

lemma brunT_append (θ : ℕ) (c b : Fin n → ℕ) (l l' : List (Fin n × Bool × ℕ)) :
    brunT θ c b (l ++ l') = brunT (θ + l.length) (krun c l) (brunT θ c b l) l' := by
  induction l generalizing c b θ with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append, krun, brunT, ih, List.length_cons]
    congr 1; omega

/-- Stamps are smaller than the clock. -/
lemma brunT_lt {θ : ℕ} {c b : Fin n → ℕ} (h : ∀ a, b a < θ) (l : List (Fin n × Bool × ℕ)) :
    ∀ u, brunT θ c b l u < θ + l.length := by
  induction l generalizing θ c b with
  | nil => simpa [brunT] using h
  | cons p l ih =>
    intro u
    have := ih (θ := θ + 1) (c := update c p.1 p.2.2) (b := bstepT θ c b p.1 p.2.1) (by
      intro a
      have h1 := h a
      unfold bstepT
      split_ifs <;> omega) u
    simp only [brunT, List.length_cons]; omega

/-- A stamp from before is the stamp of one of the ages that would be there with a coin at every
deletion. -/
lemma trun_brunT {θ : ℕ} {β : Fin n → ℕ} (l : List (Fin n × Bool × ℕ)) :
    ∀ (θ' : ℕ) (c b : Fin n → ℕ) (A : Fin n → Fin n → Prop), θ ≤ θ' →
      (∀ u, b u < θ → ∃ a, A a u ∧ b u = β a) →
      ∀ u, brunT θ' c b l u < θ → ∃ a, trun c A l a u ∧ brunT θ' c b l u = β a := by
  induction l with
  | nil => intro θ' c b A _ h2; exact h2
  | cons p l ih =>
    intro θ' c b A hθ h2
    refine ih (θ' + 1) _ _ _ (by omega) ?_
    intro u hu
    unfold bstepT at hu ⊢
    by_cases huj : u = p.1
    · rw [ite_eq_left huj] at hu; omega
    · rw [ite_eq_right huj] at hu ⊢
      by_cases hnb : IsNb p.2.1 c p.1 u ∧ ∃ u', IsNb (!p.2.1) c p.1 u' ∧ b p.1 < b u'
      · rw [ite_eq_left hnb] at hu ⊢
        rcases le_total (b u) (b p.1) with h | h
        · rw [min_eq_left h] at hu ⊢
          obtain ⟨a, ha, ha'⟩ := h2 u hu
          exact ⟨a, ⟨huj, Or.inl ha⟩, ha'⟩
        · rw [min_eq_right h] at hu ⊢
          obtain ⟨a, ha, ha'⟩ := h2 _ hu
          exact ⟨a, ⟨huj, Or.inr ⟨ha, hnb.1⟩⟩, ha'⟩
      · rw [ite_eq_right hnb] at hu ⊢
        obtain ⟨a, ha, ha'⟩ := h2 u hu
        exact ⟨a, ⟨huj, Or.inl ha⟩, ha'⟩

/-- Only the order of the keys matters. -/
lemma Same.brunT {r : Bool} {τ : Equiv.Perm (Fin n)} : ∀ {l l' : List (Fin n × Bool × ℕ)}
    {θ : ℕ} {c c' b b' : Fin n → ℕ}, Same r τ c l c' l' → (∀ u, b' (τ u) = b u) →
    ∀ u, Coin.brunT θ c' b' l' (τ u) = Coin.brunT θ c b l u
  | [], [], _, _, _, _, _, _, hb => hb
  | p :: l, p' :: l', θ, c, c', b, b', h, hb => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine Same.brunT (l := l) (l' := l') h4 fun u => ?_
    unfold bstepT
    rw [h2, h3, hb, hb]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    have h5 : (IsNb (xor r p.2.1) c' (τ p.1) (τ u) ∧
        ∃ u', IsNb (!(xor r p.2.1)) c' (τ p.1) u' ∧ b p.1 < b' u') =
        (IsNb p.2.1 c p.1 u ∧ ∃ u', IsNb (!p.2.1) c p.1 u' ∧ b p.1 < b u') := by
      have e : (!(xor r p.2.1)) = xor r (!p.2.1) := by cases r <;> cases p.2.1 <;> rfl
      rw [h1.nb, e, eq_iff_iff]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨u', g1, g2⟩
        refine ⟨τ.symm u', ?_, ?_⟩
        · rw [← h1.nb, Equiv.apply_symm_apply]; exact g1
        · have := hb (τ.symm u')
          rw [Equiv.apply_symm_apply] at this
          rw [← this]; exact g2
      · rintro ⟨u', g1, g2⟩
        exact ⟨τ u', (h1.nb _ _ _).2 g1, by rw [hb]; exact g2⟩
    by_cases h6 : IsNb p.2.1 c p.1 u ∧ ∃ u', IsNb (!p.2.1) c p.1 u' ∧ b p.1 < b u'
    · rw [ite_eq_left h6, ite_eq_left ((iff_of_eq h5).2 h6)]
    · rw [ite_eq_right h6, ite_eq_right (mt (iff_of_eq h5).1 h6)]
  | [], _ :: _, _, _, _, _, _, h, _ => absurd h id
  | _ :: _, [], _, _, _, _, _, h, _ => absurd h id

/-! ### Both rules at once: `x = false` for a coin at every deletion, `x = true` for the textbook -/

/-- The new stamps. -/
noncomputable def stepS (x : Bool) (θ : ℕ) (c b : Fin n → ℕ) (j : Fin n) (e : Bool) : Fin n → ℕ :=
  match x with
  | false => bstep θ c b j e
  | true => bstepT θ c b j e

/-- The stamps after the updates in the list. -/
noncomputable def runS (x : Bool) (θ : ℕ) (c b : Fin n → ℕ) (l : List (Fin n × Bool × ℕ)) :
    Fin n → ℕ :=
  match x with
  | false => brun θ c b l
  | true => brunT θ c b l

lemma runS_nil (x : Bool) (θ : ℕ) (c b : Fin n → ℕ) : runS x θ c b [] = b := by cases x <;> rfl

lemma runS_cons (x : Bool) (θ : ℕ) (c b : Fin n → ℕ) (p : Fin n × Bool × ℕ)
    (l : List (Fin n × Bool × ℕ)) : runS x θ c b (p :: l) =
      runS x (θ + 1) (update c p.1 p.2.2) (stepS x θ c b p.1 p.2.1) l := by cases x <;> rfl

lemma runS_lt (x : Bool) {θ : ℕ} {c b : Fin n → ℕ} (h : ∀ a, b a < θ)
    (l : List (Fin n × Bool × ℕ)) : ∀ u, runS x θ c b l u < θ + l.length := by
  cases x
  · exact brun_lt h l
  · exact brunT_lt h l

lemma Same.runS (x : Bool) {r : Bool} {τ : Equiv.Perm (Fin n)} {l l' : List (Fin n × Bool × ℕ)}
    {θ : ℕ} {c c' b b' : Fin n → ℕ} (h : Same r τ c l c' l') (hb : ∀ u, b' (τ u) = b u) :
    ∀ u, Coin.runS x θ c' b' l' (τ u) = Coin.runS x θ c b l u := by
  cases x
  · exact h.brun hb
  · exact h.brunT hb

end Coin
