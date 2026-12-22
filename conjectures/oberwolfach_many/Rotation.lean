import conjectures.oberwolfach_many.Counting

namespace Ober

/-- Addition in a row, with both summands in [0,m). -/
def addCol (m i x : ℕ) := if x+i < m then x+i else x+i-m

def gap (m x y : ℕ) := if x ≤ y then y-x else y+m-x

def spin (m i x : ℕ) :=
  if x < m then addCol m i x else
  if x < 2*m then m + addCol m i (x-m) else x

def move (m i : ℕ) (T : Night) : Night := T.map (List.map (spin m i))

variable {a b c w m n i j x y u v : ℕ} {S T : Night}

theorem spin_onto (hn : 2*m ≤ n) (hi : i < m) (hx : x < n) :
    ∃ z < n, spin m i z = x := by
  by_cases h : x < m
  · refine ⟨gap m i x, ?_, ?_⟩
    · unfold gap; split <;> omega
    · unfold spin gap addCol; split_ifs <;> omega
  by_cases k : x < 2*m
  · refine ⟨m + gap m i (x-m), ?_, ?_⟩
    · unfold gap; split <;> omega
    · unfold spin gap addCol; split_ifs <;> omega
  exact ⟨x,hx, by simp [spin,h,k]⟩

theorem move_seats (hn : 2*m ≤ a+b+c+w) (hi : i < m) (hs : Seating a b c w S) :
    Seating a b c w (move m i S) := by
  refine ⟨?_, ?_⟩
  · simpa [move, List.map_map, Function.comp_def] using hs.1
  · have eq : (move m i S).flatten = S.flatten.map (spin m i) := by
      unfold move
      clear hs
      induction S with
      | nil => rfl
      | cons t s ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append]
        exact congrArg _ ih
    rw [eq]
    apply List.Perm.symm
    apply List.Subperm.perm_of_length_le
    · apply List.nodup_range.subperm
      intro x hx
      obtain ⟨z,hz,he⟩ := spin_onto hn hi (List.mem_range.mp hx)
      exact List.mem_map.mpr ⟨z, hs.2.mem_iff.mpr (List.mem_range.mpr hz), he⟩
    · rw [List.length_map, hs.2.length_eq]; exact Nat.le_refl _

theorem path_move (f : ℕ → ℕ) (x z : ℕ) (l : List ℕ) :
    path (f x) (f z) (l.map f) = (path x z l).map (fun e => (f e.1,f e.2)) := by
  induction l generalizing x with
  | nil => rfl
  | cons y ys ih => simp [path, ih]

theorem side_move (h : (x,y) ∈ sides S) (m i : ℕ) :
    (spin m i x, spin m i y) ∈ sides (move m i S) := by
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  cases l with
  | nil => simp [circle] at e
  | cons z zs =>
    rw [List.map_cons, circle, path_move]
    exact List.mem_map.mpr ⟨(x,y),e,rfl⟩

theorem side_flip (h : (x,y) ∈ sides S) : (y,x) ∈ sides S := by
  obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨l,hl,?_⟩
  have aux (r s : ℕ) (l : List ℕ) (hh : (x,y) ∈ path r s l) :
      (y,x) ∈ path r s l := by
    induction l generalizing r with
    | nil => simp [path] at *; grind
    | cons z zs ih =>
      simp only [path, List.mem_cons, Prod.mk.injEq] at hh ⊢
      grind
  cases l with
  | nil => exact False.elim (List.not_mem_nil e)
  | cons => exact aux _ _ _ e

/-- S is used for the first half, T for the second. For odd row
length only common sides are used, so one may take S = T. -/
def Has (m : ℕ) (S T : Night) (x y : ℕ) : Prop :=
  ((x,y) ∈ sides S ∧ (x,y) ∈ sides T) ∨
  (m % 2 = 0 ∧ ∃ U ∈ [S,T], (x,y) ∈ sides U ∧
    (spin m (m/2) x, spin m (m/2) y) ∈ sides U)

theorem Has.flip (h : Has m S T x y) : Has m S T y x := by
  rcases h with ⟨h,k⟩ | ⟨he,U,hu,h,k⟩
  · exact .inl ⟨side_flip h,side_flip k⟩
  · exact .inr ⟨he,U,hu,side_flip h,side_flip k⟩

def nights (m : ℕ) (S T : Night) : List Night :=
  (List.range m).map (fun i => move m i (if i < m/2 then S else T))

theorem spin_half (he : m % 2 = 0) (hi : i < m) (x : ℕ) :
    spin m (if i < m/2 then i+m/2 else i-m/2) (spin m (m/2) x) = spin m i x := by
  by_cases h : x < m
  · have hx : addCol m (m/2) x < m := by unfold addCol; split <;> omega
    simp only [spin, h, hx, ↓reduceIte]
    unfold addCol; split_ifs <;> omega
  by_cases k : x < 2*m
  · have hx : addCol m (m/2) (x-m) < m := by unfold addCol; split <;> omega
    have h₁ : ¬ m + addCol m (m/2) (x-m) < m := by omega
    have h₂ : m + addCol m (m/2) (x-m) < 2*m := by omega
    simp only [spin, h, k, h₁, h₂, ↓reduceIte, Nat.add_sub_cancel_left]
    unfold addCol; split_ifs <;> omega
  simp [spin,h,k]

theorem Has.orbit (h : Has m S T x y) (hi : i < m) :
    (spin m i x, spin m i y) ∈ (nights m S T).flatMap sides := by
  have take (j : ℕ) (hj : j < m) {e : Arc}
      (he : e ∈ sides (move m j (if j < m/2 then S else T))) :
      e ∈ (nights m S T).flatMap sides :=
    List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,he⟩
  rcases h with ⟨hs,ht⟩ | ⟨he,U,hu,h₁,h₂⟩
  · apply take i hi
    split <;> exact side_move (by assumption) m i
  · have aux : ∀ j < m, (if j < m/2 then S else T) = U →
        ∀ x y, (x,y) ∈ sides U →
        (spin m j x, spin m j y) ∈ (nights m S T).flatMap sides := by
      intro j hj eq x y hh
      apply take j hj
      rw [eq]
      exact side_move hh m j
    by_cases h : (if i < m/2 then S else T) = U
    · exact aux i hi h _ _ h₁
    · let j := if i < m/2 then i+m/2 else i-m/2
      have hj : j < m := by unfold j; split <;> omega
      have eq : (if j < m/2 then S else T) = U := by
        simp at hu
        unfold j
        split_ifs at * <;> first | omega | grind
      have hh := aux j hj eq _ _ h₂
      unfold j at hh
      rwa [spin_half he hi, spin_half he hi] at hh

end Ober
