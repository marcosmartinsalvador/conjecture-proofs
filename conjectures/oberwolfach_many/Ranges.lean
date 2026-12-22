import conjectures.oberwolfach_many.Decode

namespace Ober

/-- The small nonstandard schedules are supplied in full. -/
def direct (a b c w : ℕ) (ts : List ℕ) : Bool :=
  let n := a+b+c+w
  let days := ts.map (decode a b c w)
  let mask := days.foldr (fun t z => arcs n t ||| z) 0
  ts.length == (n-1)/2 && days.all (fun s => vertexBits s == full n) &&
  (List.range n).all fun x =>
    (List.range n).all fun y => x == y || mask.testBit (n*x+y)

theorem direct_sound {a b c w : ℕ} (ts : List ℕ) (ho : (a+b+c+w)%2 = 1)
    (h : direct a b c w ts = true) : OP a b c w := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hp : Matching (a+b+c+w) id := by intro x hx; simp [hx,ho]
  apply of_cover (ts.map (decode a b c w)) (by rw [List.length_map,h.1.1]) _ hp
  · intro x hx y hy ne _
    have hb := h.2 x (List.mem_range.mpr hx) y (List.mem_range.mpr hy)
    rw [Bool.or_eq_true, beq_iff_eq] at hb
    have help (l : List Night)
        (e : (l.foldr (fun t z => arcs (a+b+c+w) t ||| z) 0).testBit ((a+b+c+w)*x+y) = true) :
        (x,y) ∈ l.flatMap sides := by
      induction l with
      | nil => simp at e
      | cons s l ih =>
        rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at e
        rw [List.flatMap_cons,List.mem_append]
        exact e.imp (in_arcs hy) ih
    exact help _ (hb.resolve_left (Ne.symm ne))
  · intro s hs
    have k := h.1.2 s hs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    exact decoded k

/-- Two packed starters, or a full list of nights for the direct check. -/
abbrev Code := List ℕ

def checkCode (a b c w : ℕ) (p : Code) : Bool :=
  match p with
  | [t,u] => certify a b c w t u
  | ts => (a+b+c+w)%2 == 1 && direct a b c w ts

theorem code_sound {a b c w : ℕ} (ha : 3 ≤ a) (p : Code)
    (h : checkCode a b c w p = true) : OP a b c w := by
  unfold checkCode at h
  split at h
  · exact certify_sound ha h
  · rw [Bool.and_eq_true,beq_iff_eq] at h
    exact direct_sound _ h.1 h.2

/-- Each empty suffix certifies that the next lower bound is impossible. -/
def rowOK (n a b j : ℕ) : List Code → Bool
  | [] => decide (n < a+b+2*j)
  | p :: l => checkCode a b j (n-a-b-j) p && rowOK n a b (j+1) l

def slabOK (n a i : ℕ) : List (List Code) → Bool
  | [] => decide (n < a+3*i)
  | l :: ls => rowOK n a i i l && slabOK n a (i+1) ls

def orderOK (n i : ℕ) : List (List (List Code)) → Bool
  | [] => decide (n < 4*i)
  | l :: ls => slabOK n i i l && orderOK n (i+1) ls

theorem rowOK_sound {n a b c w j : ℕ} (ha : 3 ≤ a) (hj : j ≤ c)
    (hc : c ≤ w) (hs : a+b+c+w = n)
    (l : List Code) (h : rowOK n a b j l = true) : OP a b c w := by
  induction l generalizing j with
  | nil => simp [rowOK] at h; omega
  | cons p l ih =>
    rw [rowOK,Bool.and_eq_true] at h
    by_cases eq : j = c
    · rw [eq,show n-a-b-c = w by omega] at h
      exact code_sound ha p h.1
    exact ih (by omega) h.2

theorem slabOK_sound {n a b c w i : ℕ} (ha : 3 ≤ a) (hi : i ≤ b)
    (hb : b ≤ c) (hc : c ≤ w) (hs : a+b+c+w = n)
    (l : List (List Code)) (h : slabOK n a i l = true) : OP a b c w := by
  induction l generalizing i with
  | nil => simp [slabOK] at h; omega
  | cons p l ih =>
    rw [slabOK,Bool.and_eq_true] at h
    by_cases eq : i = b
    · subst i; exact rowOK_sound ha hb hc hs p h.1
    exact ih (by omega) h.2

theorem orderOK_sound {n : ℕ} (ls : List (List (List Code))) (h : orderOK n 3 ls = true) :
    GoodOrder n := by
  intro a b c w ha hab hb hc hs _
  suffices ∀ i, i ≤ a → orderOK n i ls = true → OP a b c w from this 3 ha h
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
    · subst i; exact slabOK_sound ha hab hb hc hs l h.1
    exact ih _ (by omega) h.2

theorem initial : InRange 0 12 := by
  intro n hn he a b c w ha hab hb hc hs ne
  omega

theorem nextOrder {lo hi : ℕ} (h : InRange lo hi) (k : GoodOrder (hi+1)) :
    InRange lo (hi+1) := by
  intro n hn he
  by_cases eq : n = hi+1
  · exact eq.symm ▸ k
  exact h n hn (by omega)

end Ober
