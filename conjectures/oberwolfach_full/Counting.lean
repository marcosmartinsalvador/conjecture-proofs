import conjectures.oberwolfach_full.Statement

namespace Ober

def Pool (n : ℕ) (p : ℕ → ℕ) (x : ℕ) : List ℕ :=
  if n % 2 = 1 then (List.range n).erase x
  else ((List.range n).erase x).erase (p x)

variable {sizes : List ℕ} {n : ℕ} {p : ℕ → ℕ}

theorem mem_pool (hp : Matching n p) {x y : ℕ} (hx : x < n) :
    y ∈ Pool n p x ↔ y < n ∧ y ≠ x ∧ y ≠ p x := by
  have ⟨_, _, eq⟩ := hp x hx
  have nd : (List.range n).Nodup := List.nodup_range
  unfold Pool
  split
  · simp only [nd.mem_erase_iff, List.mem_range]
    grind
  · simp only [(nd.erase x).mem_erase_iff, nd.mem_erase_iff, List.mem_range]
    grind

theorem length_pool (hp : Matching n p) {x : ℕ} (hx : x < n) :
    (Pool n p x).length = 2 * ((n-1)/2) := by
  have hx' := List.mem_range.mpr hx
  have ⟨h, _, eq⟩ := hp x hx
  unfold Pool
  split
  · rw [List.length_erase_of_mem hx', List.length_range]
    omega
  · have ne : p x ≠ x := by omega
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne ne).mpr (List.mem_range.mpr h)),
      List.length_erase_of_mem hx', List.length_range]
    omega

def pairs (n : ℕ) (p : ℕ → ℕ) :=
  (List.range n).flatMap fun x => (Pool n p x).map (Prod.mk x)

theorem pairs_iff (hp : Matching n p) {x y : ℕ} :
    (x,y) ∈ pairs n p ↔ x < n ∧ y < n ∧ y ≠ x ∧ y ≠ p x := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, h, v, hv, rfl, rfl⟩
    exact ⟨h, (mem_pool hp h).mp hv⟩
  · rintro ⟨h, hy⟩
    exact ⟨x, h, y, (mem_pool hp h).mpr hy, rfl, rfl⟩

theorem distinct_pairs : (pairs n p).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro x _
    apply List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
    unfold Pool
    split <;> repeat first | apply List.Nodup.erase | exact List.nodup_range
  · apply List.Pairwise.imp _ List.nodup_range
    intro x y ne
    change List.Disjoint ((Pool n p x).map (Prod.mk x)) ((Pool n p y).map (Prod.mk y))
    intro z hz h'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨_, _, e⟩ := List.mem_map.mp h'
    exact ne (Prod.mk.inj e).1.symm

theorem flat_length {α β : Type} {s : List α} {f : α → List β} {k : ℕ}
    (h : ∀ x ∈ s, (f x).length = k) : (s.flatMap f).length = s.length * k := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp),
        ih (fun y hy => h y (by simp [hy])), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem path_length (x z : ℕ) (xs : List ℕ) : (path x z xs).length = 2 * (xs.length + 1) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [path, List.length_cons, ih]; omega

theorem circle_length (xs : List ℕ) : (circle xs).length = 2 * xs.length := by
  cases xs with
  | nil => rfl
  | cons => exact path_length _ _ _

theorem sides_length {t : Night} (ht : Seating sizes t) :
    (sides t).length = 2 * (sizes.sum) := by
  have aux (l : Night) : (sides l).length = 2 * l.flatten.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      unfold sides at *
      rw [List.flatMap_cons, List.length_append, circle_length, ih,
        List.flatten_cons, List.length_append, Nat.mul_add]
  rw [aux, ht.2.length_eq, List.length_range]

/-- Covering the required pairs already forces exactness by counting slots. -/
theorem of_cover (days : List Night)
    (len : days.length = (sizes.sum-1)/2) (seats : ∀ t ∈ days, Seating sizes t)
    (hp : Matching (sizes.sum) p)
    (cover : ∀ x < sizes.sum, ∀ y < sizes.sum, y ≠ x → y ≠ p x → (x,y) ∈ days.flatMap sides) :
    OP sizes := by
  have sub : pairs (sizes.sum) p ⊆ days.flatMap sides := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,h₁,h₂⟩ := (pairs_iff hp).mp h
    exact cover x hx y hy h₁ h₂
  have eq : (pairs (sizes.sum) p).Perm (days.flatMap sides) := by
    apply (distinct_pairs.subperm sub).perm_of_length_le
    unfold pairs
    rw [flat_length (fun t ht => sides_length (seats t ht)), len,
        flat_length (k := 2 * ((sizes.sum-1)/2)) (by
          intro x hx
          rw [List.length_map, length_pool hp (List.mem_range.mp hx)]),
        List.length_range]
    apply Nat.le_of_eq; ac_rfl
  refine ⟨days, p, len, seats, hp, distinct_pairs.perm eq, ?_⟩
  intro x hx y hy
  rw [← eq.mem_iff, pairs_iff hp]
  simp [hx, hy]

end Ober
