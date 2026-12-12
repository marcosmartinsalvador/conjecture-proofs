import conjectures.tripartite_c7.Data
import conjectures.tripartite_c7.Small

namespace TripartiteC7

/-! Look up direct cases one pattern at a time to keep the kernel's
memory use bounded. We only need soundness of this shortcut. -/

def chunks : List (List ℕ) :=
  [Data00.keysD,
   Data01.keysD,
   Data02.keysD,
   Data03.keysD,
   Data04.keysD,
   Data05.keysD,
   Data06.keysD,
   Data07.keysD,
   Data08.keysD,
   Data09.keysD,
   Data10.keysD,
   Data11.keysD,
   Data12.keysD,
   Data13.keysD,
   Data14.keysD,
   Data15.keysD]

def hasFast (r s t : ℕ) : Bool :=
  let p := 8 * ((r+1)%2) + 4*((r+1)%4/2) + 2*((s+1)%4/2) + (t+1)%4/2
  decide (s < 1000) && decide (t < 1000) &&
    List.elem (r*1000000+s*1000+t) (chunks.getD p [])

lemma chunk_mem (cs : List (List ℕ)) (p k : ℕ) (h : k ∈ cs.getD p []) : k ∈ cs.flatten := by
  induction cs generalizing p with
  | nil => simp at h
  | cons c cs ih =>
    cases p with
    | zero => exact List.mem_append_left _ (show k ∈ c from h)
    | succ p => exact List.mem_append_right _ (ih p h)

lemma hasFast_spec {r s t : ℕ} (h : hasFast r s t = true) : hasD r s t = true := by
  simp only [hasFast, hasD, Bool.and_eq_true, List.elem_iff] at h ⊢
  have he : keysAll = chunks.flatten := by
    simp only [keysAll, chunks, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [he]
  exact ⟨h.1, chunk_mem chunks _ _ h.2⟩

set_option maxRecDepth 100000

private theorem rows0 : (List.range' 0 15).all (rowB hasFast) = true := by decide +kernel

private theorem rows15 : (List.range' 15 8).all (rowB hasFast) = true := by decide +kernel

private theorem rows23 : (List.range' 23 7).all (rowB hasFast) = true := by decide +kernel

private theorem rows30 : (List.range' 30 6).all (rowB hasFast) = true := by decide +kernel

private theorem rows36 : (List.range' 36 6).all (rowB hasFast) = true := by decide +kernel

private theorem rows42 : (List.range' 42 6).all (rowB hasFast) = true := by decide +kernel

private theorem rows48 : (List.range' 48 5).all (rowB hasFast) = true := by decide +kernel

private theorem rows53 : (List.range' 53 5).all (rowB hasFast) = true := by decide +kernel

private theorem rows58 : (List.range' 58 5).all (rowB hasFast) = true := by decide +kernel

private theorem rows63 : (List.range' 63 5).all (rowB hasFast) = true := by decide +kernel

private theorem rows68 : (List.range' 68 5).all (rowB hasFast) = true := by decide +kernel

private theorem rows73 : (List.range' 73 4).all (rowB hasFast) = true := by decide +kernel

private theorem rows77 : (List.range' 77 4).all (rowB hasFast) = true := by decide +kernel

private theorem rows81 : (List.range' 81 4).all (rowB hasFast) = true := by decide +kernel

private theorem rows85 : (List.range' 85 4).all (rowB hasFast) = true := by decide +kernel

private theorem rows89 : (List.range' 89 3).all (rowB hasFast) = true := by decide +kernel

private theorem rows92 : (List.range' 92 3).all (rowB hasFast) = true := by decide +kernel

private theorem rows95 : (List.range' 95 3).all (rowB hasFast) = true := by decide +kernel

private theorem rows98 : (List.range' 98 2).all (rowB hasFast) = true := by decide +kernel

/-- The scan in §5, in batches of rows. -/
theorem small_scan : ∀ r, r < 100 → rowB hasFast r = true := by
  intro r hr
  by_cases h15 : r < 15
  · exact List.all_eq_true.mp rows0 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h23 : r < 23
  · exact List.all_eq_true.mp rows15 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h30 : r < 30
  · exact List.all_eq_true.mp rows23 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h36 : r < 36
  · exact List.all_eq_true.mp rows30 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h42 : r < 42
  · exact List.all_eq_true.mp rows36 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h48 : r < 48
  · exact List.all_eq_true.mp rows42 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h53 : r < 53
  · exact List.all_eq_true.mp rows48 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h58 : r < 58
  · exact List.all_eq_true.mp rows53 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h63 : r < 63
  · exact List.all_eq_true.mp rows58 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h68 : r < 68
  · exact List.all_eq_true.mp rows63 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h73 : r < 73
  · exact List.all_eq_true.mp rows68 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h77 : r < 77
  · exact List.all_eq_true.mp rows73 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h81 : r < 81
  · exact List.all_eq_true.mp rows77 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h85 : r < 85
  · exact List.all_eq_true.mp rows81 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h89 : r < 89
  · exact List.all_eq_true.mp rows85 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h92 : r < 92
  · exact List.all_eq_true.mp rows89 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h95 : r < 95
  · exact List.all_eq_true.mp rows92 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h98 : r < 98
  · exact List.all_eq_true.mp rows95 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h100 : r < 100
  · exact List.all_eq_true.mp rows98 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  omega

end TripartiteC7
