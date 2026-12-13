import conjectures.oberwolfach_three.Families

namespace Ober

/-- Cover a row of the triangular array of induction bases. -/
def Row (n a b : ℕ) :=
  ∀ j k, b ≤ j → j ≤ k → a+j+k = n → (n ≤ 116 ∨ j < 20) → Region a j k

theorem endRow {n a b : ℕ} (h : n < a+2*b ∨ (116 < n ∧ 20 ≤ b)) : Row n a b := by
  intro j k hb hj eq hi; omega

theorem rowCons {n a b : ℕ} (h : Region a b (n-a-b)) (hs : Row n a (b+1)) :
    Row n a b := by
  intro j k hb hj eq hi
  by_cases e : j = b
  · subst j; rwa [show n-a-b = k by omega] at h
  exact hs j k (by omega) hj eq hi

def Tri (n a : ℕ) :=
  ∀ i j k, a ≤ i → i ≤ j → j ≤ k → i+j+k = n → (n ≤ 116 ∨ j < 20) → Region i j k

theorem endTri {n a : ℕ} (h : n < 3*a ∨ (116 < n ∧ 20 ≤ a)) : Tri n a := by
  intro i j k ha hi hj eq hu; omega

theorem triCons {n a : ℕ} (h : Row n a a) (hs : Tri n (a+1)) : Tri n a := by
  intro i j k ha hi hj eq hu
  by_cases e : i = a
  · subst i; exact h j k hi hj eq hu
  exact hs i j k (by omega) hi hj eq hu

def Covered (n : ℕ) := ∀ i, 101 ≤ i → i ≤ n → Tri i 3

theorem noBases : Covered 100 := by intro i lo hi; omega

theorem nextTri {n : ℕ} (h : Covered n) (k : Tri (n+1) 3) : Covered (n+1) := by
  intro i lo hi
  by_cases e : i = n+1
  · exact e.symm ▸ k
  exact h i lo (by omega)

theorem covered (h : Covered 132) : ∀ a b c, Base a b c → Region a b c := by
  rintro a b c ⟨ha,hb,hc,hn,hu⟩
  exact h _ hn (by omega) a b c ha hb hc rfl (by omega)

end Ober
