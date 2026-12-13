import conjectures.oberwolfach_three.Decode

namespace Ober

/-- All b starting at j for a given n,a. -/
def rowOK (n a j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (n < a+2*j)
  | (t,u) :: l => certify a j (n-a-j) t u && rowOK n a (j+1) l

def orderOK (n i : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => decide (n < 3*i)
  | l :: ls => rowOK n i i l && orderOK n (i+1) ls

theorem rowOK_sound {n a b c j : ℕ} (ha : 3 ≤ a) (hj : j ≤ b)
    (hbc : b ≤ c) (hs : a+b+c = n)
    (l : List (ℕ × ℕ)) (h : rowOK n a j l = true) : OP a b c := by
  induction l generalizing j with
  | nil => simp [rowOK] at h; omega
  | cons p l ih =>
    obtain ⟨t,u⟩ := p
    rw [rowOK,Bool.and_eq_true] at h
    by_cases eq : j = b
    · rw [eq,show n-a-b = c by omega] at h
      exact certify_sound ha h.1
    exact ih (by omega) h.2

theorem orderOK_sound {n : ℕ} (ls : List (List (ℕ × ℕ))) (h : orderOK n 3 ls = true) :
    GoodOrder n := by
  intro a b c ha hab hbc hs _
  suffices ∀ i, i ≤ a → orderOK n i ls = true → OP a b c from this 3 ha h
  clear h
  induction ls with
  | nil =>
    intro i hi h
    simp [orderOK] at h
    omega
  | cons l ls ih =>
    intro i hi h
    rw [orderOK,Bool.and_eq_true] at h
    by_cases eq : i = a
    · subst i; exact rowOK_sound ha hab hbc hs l h.1
    exact ih _ (by omega) h.2

theorem nextOrder {lo hi : ℕ} (h : InRange lo hi) (k : GoodOrder (hi+1)) :
    InRange lo (hi+1) := by
  intro n hn he
  by_cases eq : n = hi+1
  · exact eq.symm ▸ k
  exact h n hn (by omega)

end Ober

namespace Ober

def FromRow (n i : ℕ) :=
  ∀ a b c, i ≤ a → a ≤ b → b ≤ c → a+b+c = n → OP a b c

theorem beyond {n i : ℕ} (h : n < 3*i) : FromRow n i := by
  intro a b c ha hab hbc hs
  omega

theorem addRow {n i : ℕ} (l : List (ℕ × ℕ)) (h : 3 ≤ i) (ok : rowOK n i i l = true)
    (tail : FromRow n (i+1)) : FromRow n i := by
  intro a b c ha hab hbc hs
  by_cases e : i = a
  · subst i
    exact rowOK_sound h hab hbc hs l ok
  exact tail a b c (by omega) hab hbc hs

theorem fromRows {n : ℕ} (h : FromRow n 3) : GoodOrder n := by
  intro a b c ha hb hc eq _
  exact h a b c ha hb hc eq

end Ober
