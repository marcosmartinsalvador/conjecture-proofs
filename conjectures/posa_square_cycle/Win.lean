import conjectures.posa_square_cycle.Rows
import conjectures.posa_square_cycle.Link

/-!
**Moves inside a window, as data.** A few joined points `p 0, .., p (r-1)` outside a longest square
cycle. A move is a list of symbols: `n < 16` stands for the place `t+n`, `16+i` for the point `p i`.
Which point sees which place is a number `m`: bit `rj+i` says that `p i` sees place `t+j`.
-/

namespace Posa.Win

open Finset

/-- the two symbols are joined, as far as `m` tells -/
def ad (r m s t : ℕ) : Bool :=
  if s < 16 then
    (if t < 16 then s + 1 == t || s + 2 == t || t + 1 == s || t + 2 == s
      else m.testBit (r * s + (t - 16)))
  else (if t < 16 then m.testBit (r * t + (s - 16)) else s != t)

def pth (r m : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | [a, b] => ad r m a b
  | a :: b :: d :: l => ad r m a b && ad r m a d && pth r m (b :: d :: l)

/-- the move `0, 1, P, w-2, w-1` is a square path with more points than places in the window -/
def okp (r m w : ℕ) (P : List ℕ) : Bool :=
  pth r m (0 :: 1 :: (P ++ [w - 2, w - 1])) && P.all (fun s => (2 ≤ s && s + 2 < w) || (16 ≤ s && s < 16 + r))
    && decide P.Nodup && decide (w < P.length + 4) && decide (4 ≤ w) && decide (w ≤ 9)

variable {V : Type*} {G : SimpleGraph V} {r c : ℕ} {f : ℕ → V}

/-- bit `b` of `m` true implies that point `b % r` sees place `t + b / r` -/
def Inf (G : SimpleGraph V) (f : ℕ → V) (r : ℕ) (p : ℕ → V) (m t : ℕ) : Prop :=
  ∀ b, m.testBit b = true → G.Adj (p (b % r)) (f (t + b / r))

def sym (f p : ℕ → V) (t n : ℕ) : V := if n < 16 then f (t + n) else p (n - 16)

def oks (r s : ℕ) : Prop := s < 9 ∨ (16 ≤ s ∧ s < 16 + r)

theorem ad_sound (hC : CycF G c f) {p : ℕ → V} (hp : ∀ i j, i < r → j < r → i ≠ j → G.Adj (p i) (p j))
    {m t : ℕ} (hm : Inf G f r p m t) {s s' : ℕ} (h1 : oks r s) (h2 : oks r s') (h : ad r m s s' = true) :
    G.Adj (sym f p t s) (sym f p t s') := by
  unfold ad at h
  unfold sym
  have key : ∀ a b, a < 16 → b < 16 → (a + 1 = b ∨ a + 2 = b) → G.Adj (f (t + a)) (f (t + b)) := by
    rintro a b - - (rfl | rfl)
    · exact hC.adj1 _
    · exact hC.adj2 _
  have key2 : ∀ a b, a < 16 → 16 ≤ b → b < 16 + r → m.testBit (r * a + (b - 16)) = true →
      G.Adj (p (b - 16)) (f (t + a)) := by
    intro a b _ _ _ h
    have := hm _ h
    rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.add_zero] at this
  unfold oks at h1 h2
  by_cases a1 : s < 16 <;> by_cases a2 : s' < 16
  · simp only [a1, a2, ite_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact key _ _ a1 a2 (Or.inl h)
    · exact key _ _ a1 a2 (Or.inr h)
    · exact (key _ _ a2 a1 (Or.inl h)).symm
    · exact (key _ _ a2 a1 (Or.inr h)).symm
  · simp only [a1, a2, ite_true, ite_false] at h ⊢
    exact (key2 _ _ a1 (by omega) (by omega) h).symm
  · simp only [a1, a2, ite_true, ite_false] at h ⊢
    exact key2 _ _ a2 (by omega) (by omega) h
  · simp only [a1, a2, ite_false, bne_iff_ne, ne_eq] at h ⊢
    exact hp _ _ (by omega) (by omega) (by omega)

theorem pth_sound (hC : CycF G c f) {p : ℕ → V}
    (hp : ∀ i j, i < r → j < r → i ≠ j → G.Adj (p i) (p j)) {m t : ℕ} (hm : Inf G f r p m t) :
    ∀ l : List ℕ, (∀ s ∈ l, oks r s) → pth r m l = true → SqP G (l.map (sym f p t))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [a, b], h, h' => ad_sound hC hp hm (h a (by simp)) (h b (by simp)) h'
  | a :: b :: d :: l, h, h' => by
    simp only [pth, Bool.and_eq_true] at h'
    exact ⟨ad_sound hC hp hm (h a (by simp)) (h b (by simp)) h'.1.1,
      ad_sound hC hp hm (h a (by simp)) (h d (by simp)) h'.1.2,
      pth_sound hC hp hm (b :: d :: l) (fun s hs => h s (List.mem_cons_of_mem _ hs)) h'.2⟩

theorem okp_le {m w : ℕ} {P : List ℕ} (h : okp r m w P = true) : w ≤ 9 := by
  simp only [okp, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **A move that is all right does not occur.** -/
theorem okp_sound (hC : Opt G c f) {p : ℕ → V}
    (hp : ∀ i j, i < r → j < r → i ≠ j → G.Adj (p i) (p j)) (ho : ∀ i < r, ∀ t, f t ≠ p i)
    {m t w : ℕ} {P : List ℕ} (hc : w ≤ c) (h : okp r m w P = true) (hm : Inf G f r p m t) : False := by
  simp only [okp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hs := pth_sound hC.toCycF hp hm _ (by
    intro s hs
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs
    unfold oks
    rcases hs with rfl | rfl | hs | rfl | rfl
    · omega
    · omega
    · have := h2 s hs; omega
    · omega
    · omega) h1
  have e : ∀ n, n < 16 → sym f p t n = f (t + n) := fun n hn => by simp [sym, hn]
  have e' : ∀ n, 16 ≤ n → sym f p t n = p (n - 16) := fun n hn => by
    simp [sym, show ¬ n < 16 by omega]
  have := hC.no_move (t := t) (s := t + (w - 2)) (by omega) (by omega) (P.map (sym f p t)) ?_ ?_ ?_
  · simp only [List.length_map] at this; omega
  · refine List.Nodup.map_on ?_ h3
    intro a ha b hb hab
    have a1 := h2 a ha
    have b1 := h2 b hb
    rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1
    · rw [e _ (by omega), e _ (by omega)] at hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (hC.inj _ _ (by omega) (by omega))
      · exact h
      · exact absurd hab.symm (hC.inj _ _ (by omega) (by omega))
    · rw [e _ (by omega), e' _ (by omega)] at hab
      exact absurd hab (ho _ (by omega) _)
    · rw [e' _ (by omega), e _ (by omega)] at hab
      exact absurd hab.symm (ho _ (by omega) _)
    · rw [e' _ (by omega), e' _ (by omega)] at hab
      by_contra hne
      exact (hp (a - 16) (b - 16) (by omega) (by omega) (by omega)).ne hab
  · intro v hv i hi1 hi2 hiv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    rcases h2 a ha with a1 | a1
    · rw [e _ (by omega)] at hiv
      exact hC.inj (t + a) i (by omega) (by omega) hiv.symm
    · rw [e' _ (by omega)] at hiv
      exact ho _ (by omega) _ hiv
  · simpa [e, show w - 2 < 16 by omega, show w - 1 < 16 by omega,
      show t + (w - 2) + 1 = t + (w - 1) by omega] using hs

end Posa.Win
