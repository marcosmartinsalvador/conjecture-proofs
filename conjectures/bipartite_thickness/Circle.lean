import conjectures.bipartite_thickness.Book
import conjectures.bipartite_thickness.Fans

namespace BT

open Classical in
noncomputable def rank (N : ℕ) (move : Prop) (y : ℕ) :=
  if move then (if y = 0 then N-1 else if y = N-1 then 0 else y) else y

variable {N y z : ℕ} {move : Prop} {B C : Band}

theorem rank_lt (h : y < N) : rank N move y < N := by
  unfold rank
  split_ifs <;> omega

theorem rank_inj (h : rank N move y = rank N move z) : y = z := by
  unfold rank at h
  split_ifs at h <;> omega

theorem gap_rank (hn : 4 ≤ N) {p : ℕ × ℕ} (h : Gap N move p) :
    let l := rank N move (p.1%N)
    let r := rank N move (p.2%N)
    r = l+1 ∨ (l+1 = N ∧ r = 0) := by
  dsimp only
  rcases h with ⟨he,hc⟩|⟨hc,he,hf⟩
  · by_cases hm : move
    · have := hc hm
      rw [Nat.mod_eq_of_lt (by omega : p.1 < N), Nat.mod_eq_of_lt (by omega : p.2 < N)]
      unfold rank
      split_ifs <;> omega
    · simp only [rank,hm,ite_false,he]
      have ht := Nat.mod_lt p.1 (by omega : 0 < N)
      rw [← Nat.mod_add_mod]
      rcases (show p.1%N+1 < N ∨ p.1%N+1 = N by omega) with ht|ht
      · exact Or.inl (Nat.mod_eq_of_lt ht)
      · exact Or.inr ⟨ht,by rw [ht,Nat.mod_self]⟩
  · rw [he,hf,Nat.mod_eq_of_lt (by omega : N-1 < N),Nat.mod_eq_of_lt (by omega : 1 < N)]
    simp [rank,hc,show N-1 ≠ 0 by omega,show 1 ≠ N-1 by omega]

def Band.left (B : Band) (N : ℕ) := B.u%N
def Band.right (B : Band) (N : ℕ) := (B.u+B.h+1)%N

/-- Slots are indexed by the column preceding the slot. -/
def Band.out (B : Band) (N g : ℕ) :=
  (B.left N < B.right N ∧ (g < B.left N ∨ B.right N ≤ g)) ∨
  (B.right N < B.left N ∧ B.right N ≤ g ∧ g < B.left N)

def Band.outCol (B : Band) (N y : ℕ) :=
  (B.left N < B.right N ∧ (y ≤ B.left N ∨ B.right N ≤ y)) ∨
  (B.right N < B.left N ∧ B.right N ≤ y ∧ y ≤ B.left N)

def Band.inCol (B : Band) (N y : ℕ) :=
  (B.left N < B.right N ∧ B.left N ≤ y ∧ y ≤ B.right N) ∨
  (B.right N < B.left N ∧ (B.left N ≤ y ∨ y ≤ B.right N))

theorem Band.bounds (h : B.good N move) :
    B.left N < N ∧ B.right N < N ∧
    (B.right N = B.left N+B.h+1 ∨ B.right N+N = B.left N+B.h+1) := by
  have hn := h.2.1
  have ht := Nat.mod_lt B.u (by omega : 0 < N)
  refine ⟨ht,Nat.mod_lt _ (by omega),?_⟩
  unfold left right
  rw [Nat.add_assoc,← Nat.mod_add_mod]
  by_cases hh : B.u%N + (B.h+1) < N
  · rw [Nat.mod_eq_of_lt hh]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : B.u%N + (B.h+1) ≥ N),
      Nat.mod_eq_of_lt (by omega : B.u%N + (B.h+1) - N < N)]
    omega

theorem Band.fixed (h : B.good N move) {j : ℕ} (hj : j ≤ B.h+1) :
    rank N move ((B.u+j)%N) = (B.u+j)%N := by
  by_cases hm : move
  · have := h.2.2 hm
    have := h.2.1
    rw [Nat.mod_eq_of_lt (by omega : B.u+j < N)]
    unfold rank
    split_ifs <;> omega
  · simp [rank,hm]

theorem Band.neighbour (h : B.good N move) (hy : B.contains N y) :
    B.inCol N (rank N move y) := by
  obtain ⟨j,hj,rfl⟩ := hy
  have := B.bounds h
  have := h.2.1
  rw [B.fixed h hj,← Nat.mod_add_mod]
  change B.inCol N ((B.left N+j)%N)
  unfold inCol
  by_cases hh : B.left N+j < N
  · rw [Nat.mod_eq_of_lt hh]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : B.left N+j ≥ N),
      Nat.mod_eq_of_lt (by omega : B.left N+j-N < N)]
    omega

theorem Band.outside (h : B.good N move) (hy : y < N) (hn : ¬B.inside N y) :
    B.outCol N (rank N move y) := by
  have := B.bounds h
  have := h.2.1
  have hr := rank_lt (move:=move) hy
  by_contra hb
  unfold outCol at hb
  apply hn
  obtain ⟨j,hj,he⟩ : ∃ j < B.h,
      B.left N+(1+j) = rank N move y ∨ B.left N+(1+j) = rank N move y + N := by
    by_cases hlt : B.left N < rank N move y
    · exact ⟨rank N move y-B.left N-1, by omega, Or.inl (by omega)⟩
    · exact ⟨rank N move y+N-B.left N-1, by omega, Or.inr (by omega)⟩
  refine ⟨j,hj,?_⟩
  rw [Nat.add_assoc]
  apply rank_inj (move:=move) (N:=N)
  rw [B.fixed h (by omega), ← Nat.mod_add_mod]
  unfold left at he
  rcases he with e|e
  · rw [e,Nat.mod_eq_of_lt hr]
  · rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem Band.separated (h : B.good N move) (g : C.good N move) (e : B.apart C N) :
    B.out N (C.left N) ∧ C.out N (B.left N) ∧ B.out N (C.right N) ∧
    (∀ y, C.inCol N y → B.outCol N y) ∧ (∀ y, B.inCol N y → C.outCol N y) := by
  have ht := B.bounds h
  have hu := C.bounds g
  unfold apart at e
  have bl : B.left N = B.u := Nat.mod_eq_of_lt e.2.2
  have cl : C.left N = C.u := Nat.mod_eq_of_lt (by omega)
  have cr : C.right N = C.u+C.h+1 := Nat.mod_eq_of_lt (by omega)
  unfold out inCol outCol
  refine ⟨by omega,by omega,by omega,fun y hy => ?_,fun y hy => ?_⟩ <;> omega

theorem Band.clear (h : B.good N move) : B.out N (B.right N) := by
  have := B.bounds h
  have := h.2.1
  unfold out
  omega

end BT
