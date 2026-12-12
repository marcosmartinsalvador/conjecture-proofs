import conjectures.bipartite_thickness.Book

/-!
The one-extra-row construction in Section 6. The layer order is
P L X R Q u T v, where T consists of all columns outside the layer's
group. Insert other rows in gaps within T.
-/
namespace BT.Theta

def start (d i : ℕ) := i*(2*d+2)
def far (d N : ℕ) := 2*d+2+N

def column (d N i y : ℕ) :=
  if y = start d i then 2*d+1
  else if y = start d i + 2*d+1 then far d N
  else if start d i < y ∧ y ≤ start d i+2*d then y-start d i
  else 2*d+2+y

/-- The three row slots are 0,d,2d. Slot j follows column coordinate j. -/
def Main (d N g v : ℕ) (p : Bool) :=
  if p then
    (g = 0 ∧ (v ≤ d ∨ 2*d < v)) ∨
    (g = d ∧ d < v ∧ v ≤ 2*d+1) ∨ (g = 2*d ∧ v = 2*d+1)
  else
    (g = d ∧ (v ≤ d ∨ v = far d N)) ∨
    (g = 2*d ∧ d < v ∧ v ≠ 2*d+1 ∧ v ≤ far d N)

def Edge (d N g v : ℕ) (p : Bool) :=
  Main d N g v p ∨ (2*d+2 ≤ g ∧ (if p then v = g else v = g+1))

variable {d N i y w r s g h v u : ℕ} {p : Bool}

theorem main_nc (hd : 0 < d) (ne : g ≠ h) (e : Main d N g u p) (f : Main d N h v p) :
    Noncross (g,r+1) (u,0) (h,s+1) (v,0) := by
  simp [Noncross,Between,Before,Prod.ext_iff]
  cases p <;> simp [Main, far] at e f <;> omega

theorem short_nc (hy : u ≤ far d N) (hw : v ≤ far d N)
    (hg : 2*d+2 ≤ g) (e : if p then u = g else u = g+1) (f : Edge d N h v p)
    (hh : h < far d N) :
    Noncross (g,r+1) (u,0) (h,s+1) (v,0) := by
  cases p
  · have he : u = g+1 := e
    refine short_right (N := far d N + 1) (by simp) (by simp) (Or.inl he)
      (by dsimp; omega) (by omega) ?_
    simp only
    intro eq
    simp [Edge, Main] at f
    omega
  · have he : u = g := e
    subst u
    apply short_left (by simp) (by simp)
    simp only
    intro eq
    simp [Edge, Main] at f
    omega

theorem nc (hd : 0 < d) (hy : u ≤ far d N) (hw : v ≤ far d N)
    (hg : g < far d N) (hh : h < far d N)
    (uniq : g = h → g ≤ 2*d → r = s) (e : Edge d N g u p) (f : Edge d N h v p) :
    Noncross (g,r+1) (u,0) (h,s+1) (v,0) := by
  rcases e with e|⟨he,e⟩
  · rcases f with f|⟨hf,f⟩
    · by_cases eq : g = h
      · have : r = s := uniq eq (by unfold Main at e; split at e <;> omega)
        exact Or.inl (by rw [eq,this])
      exact main_nc hd eq e f
    exact Noncross.flip (by simp) (by simp) rfl rfl (short_nc hw hy hf f (Or.inl e) hg)
  exact short_nc hy hw he e f hh

theorem col_bound (hy : y < N) : column d N i y ≤ far d N := by
  unfold column far
  split_ifs <;> omega

theorem col_inj (hy : y < N) (hw : w < N) (e : column d N i y = column d N i w) :
    y = w := by
  unfold column far at e
  split_ifs at e <;> omega

end BT.Theta
