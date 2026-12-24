import conjectures.winter_cycles_six.W3C0

namespace WinterSix

def W3A0 : List Relab := [⟨[0,1,2], [0,1,2,3,4,5], [0,0,0,0,0,0]⟩, ⟨[0,1,2], [3,4,5,0,1,2], [0,0,0,0,0,0]⟩, ⟨[0,2,1], [2,1,0,5,4,3], [1,1,1,1,1,1]⟩, ⟨[0,2,1], [5,4,3,2,1,0], [1,1,1,1,1,1]⟩, ⟨[1,0,2], [0,2,1,3,5,4], [1,1,1,1,1,1]⟩, ⟨[1,0,2], [3,5,4,0,2,1], [1,1,1,1,1,1]⟩, ⟨[1,2,0], [1,2,0,4,5,3], [0,0,0,0,0,0]⟩, ⟨[1,2,0], [4,5,3,1,2,0], [0,0,0,0,0,0]⟩, ⟨[2,0,1], [2,0,1,5,3,4], [0,0,0,0,0,0]⟩, ⟨[2,0,1], [5,3,4,2,0,1], [0,0,0,0,0,0]⟩, ⟨[2,1,0], [1,0,2,4,3,5], [1,1,1,1,1,1]⟩, ⟨[2,1,0], [4,3,5,1,0,2], [1,1,1,1,1,1]⟩]

def W3W0 : List (ℕ × ℕ) := [(64, 0x3000501000002020005000003000306000100000702000002000206000004000000000001040000030004010000000007000000000002060000000000)]

def W3all0 : List (List ℕ × List (ℕ × ℕ)) := W3c0

theorem W3cov0 : covOK 3 [0,1,2] W3A0 ((W3all0.map fun q => (q.1, unpackAll q.2)).map Prod.fst) (unpackAll W3W0) = true := by decide +kernel

theorem W3cls0 : clsOK 3 [0,1,2] (unpackAll W3T0) (W3all0.map fun q => (q.1, unpackAll q.2)) = true := by
  simp only [W3all0]
  exact W3c0_ok

theorem W3pat0 (x : ℕ → ℕ) (hx : admissible 3 [0,1,2] x) : ∃ c, valid 3 [0,1,2] c = true ∧ works 3 x c :=
  pat_sound W3t0 W3cls0 W3cov0 x hx

def W3pats : List (List ℕ) := [[0,1,2]]

def W3norm : List (List ℕ × ℕ × Relab) := [([1,2], 0, ⟨[0,1,2], [0,1,2,3,4,5], [0,0,0,0,0,0]⟩),
  ([2,1], 0, ⟨[0,1,2], [0,1,2,5,4,3], [0,0,0,1,1,1]⟩)]

theorem W3normOK : normOK 3 W3pats W3norm = true := by decide +kernel

theorem model3 (t : List ℕ) (ht : t.length = 2) (hlt : ∀ a ∈ t, a < 3) (hnd : (0 :: t).Nodup)
    (x : ℕ → ℕ) (hx : admissible 3 (0 :: t) x) : ∃ c, valid 3 (0 :: t) c = true ∧ works 3 x c := by
  refine model_of (pats := W3pats) (tbl := W3norm) ?_ W3normOK t ht hlt hnd x hx
  intro π' hπ'
  simp only [W3pats, List.mem_cons, List.not_mem_nil, or_false] at hπ'
  rcases hπ' with rfl
  exacts [W3pat0]

end WinterSix
