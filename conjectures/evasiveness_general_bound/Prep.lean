import conjectures.evasiveness_general_bound.Checker

/-!
# From the tests of the world to compact tests

A test of the certificate is given by `A`, `B`, the group permutation `g` that fixes both, and one
permutation for each of its terms (and for `A` and `B`), which takes the term to the key under
which the checker stores it. `prep` merges the terms with equal keys; `prep_sound` says that the
result is a valid compact test for every `F` that satisfies `Hyps`.
-/

namespace Evasive.Fin20

/-- A test as the certificate gives it. -/
structure RawTest where
  A : ℕ
  B : ℕ
  g : ℕ
  sA : ℕ
  sB : ℕ
  sig : List ℕ

/-- Add `c` to the coefficient of key `k`. -/
def mergeAdd (k : ℕ) (c : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(k, c)]
  | e :: es => if e.1 = k then (e.1, e.2 + c) :: es else e :: mergeAdd k c es

/-- Merge a list of terms into `acc`. -/
def mergeAll : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | acc, [] => acc
  | acc, e :: es => mergeAll (mergeAdd e.1 e.2 acc) es

/-- The terms with their keys. -/
def keyed : List (ℤ × ℕ) → List ℕ → List (ℕ × ℤ)
  | p :: ps, s :: ss => (act (symAt s) p.2, p.1) :: keyed ps ss
  | _, _ => []

/-- The certificate's data for a test are well formed. -/
def prepOK (r : RawTest) : Bool :=
  validTest r.A r.B (symAt r.g) && orbitsOK (symAt r.g) (r.B ^^^ r.A) && decide (r.A < 2 ^ 20) && decide (r.g < 24) &&
    decide (r.sA < 24) && decide (r.sB < 24) && r.sig.all (fun s => decide (s < 24)) &&
    (r.sig.length == (testTerms r.A r.B (symAt r.g)).length) &&
    (testTerms r.A r.B (symAt r.g)).all (fun p => decide (p.2 < 2 ^ 20))

/-- The compact test (a trivial one if the data are not well formed). -/
def prep (r : RawTest) : CTest :=
  if prepOK r then
    ⟨act (symAt r.sA) r.A, act (symAt r.sB) r.B,
      ((testTerms r.A r.B (symAt r.g)).map Prod.fst).sum,
      mergeAll [] (keyed (testTerms r.A r.B (symAt r.g)) r.sig)⟩
  else ⟨0, 0, 1, []⟩

section Sound

variable {F : ℕ → Bool}

theorem mergeAdd_sum (k : ℕ) (c : ℤ) : ∀ L : List (ℕ × ℤ),
    ((mergeAdd k c L).map (tval F)).sum = (L.map (tval F)).sum + tval F (k, c)
  | [] => by simp [mergeAdd]
  | e :: es => by
    simp only [mergeAdd]
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, tval]
      rw [h]; split_ifs <;> ring
    · simp only [List.map_cons, List.sum_cons, mergeAdd_sum k c es]; ring

theorem mergeAll_sum : ∀ acc L : List (ℕ × ℤ),
    ((mergeAll acc L).map (tval F)).sum = (acc.map (tval F)).sum + (L.map (tval F)).sum
  | acc, [] => by simp [mergeAll]
  | acc, e :: es => by
    simp only [mergeAll, mergeAll_sum _ es, mergeAdd_sum, List.map_cons, List.sum_cons]; ring

theorem keyed_sum (hH : Hyps F) : ∀ (raw : List (ℤ × ℕ)) (sig : List ℕ),
    sig.length = raw.length → (∀ s ∈ sig, s < 24) → (∀ p ∈ raw, p.2 < 2 ^ 20) →
    ((keyed raw sig).map (tval F)).sum = (raw.map (fun p => if F p.2 then p.1 else 0)).sum
  | [], [], _, _, _ => by simp [keyed]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | p :: ps, s :: ss, h, hs, hp => by
    simp only [keyed, List.map_cons, List.sum_cons]
    rw [keyed_sum hH ps ss (by simpa using h) (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))
      (fun p' h' => hp p' (List.mem_cons_of_mem _ h'))]
    congr 1
    unfold tval
    rw [hH.sym _ (symAt_mem (hs s (List.mem_cons_self ..))) _ (hp p (List.mem_cons_self ..))]

theorem split_sum : ∀ raw : List (ℤ × ℕ),
    (raw.map (fun p => if F p.2 then p.1 else 0)).sum +
      (raw.map (fun p => if F p.2 then (0 : ℤ) else p.1)).sum = (raw.map Prod.fst).sum
  | [] => by simp
  | p :: ps => by
    simp only [List.map_cons, List.sum_cons]
    have := split_sum ps
    split_ifs <;> linarith

theorem prep_sound (hH : Hyps F) (r : RawTest) : CompactHolds F (prep r) := by
  unfold prep
  split_ifs with hok
  · simp only [prepOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, ho⟩, hA⟩, hg⟩, hsA⟩, hsB⟩, hsig⟩, hlen⟩, hraw⟩ := hok
    have hB : r.B < 2 ^ 20 := by
      unfold validTest at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.1.1.1
    intro hFA hFB
    simp only at hFA hFB ⊢
    rw [hH.sym _ (symAt_mem hsA) _ hA] at hFA
    rw [hH.sym _ (symAt_mem hsB) _ hB] at hFB
    have htest := hH.test r.A r.B (symAt r.g) (symAt_mem hg) hv ho hFA hFB
    rw [mergeAll_sum, keyed_sum hH _ _ hlen hsig hraw]
    have := split_sum (F := F) (testTerms r.A r.B (symAt r.g))
    simp only [List.map_nil, List.sum_nil, zero_add]
    linarith
  · intro h1 h2
    simp only at h1 h2
    rw [h1] at h2
    exact absurd h2 (by simp)

/-- All compact tests made by `prep` are valid. -/
theorem prep_all (hH : Hyps F) (rs : List RawTest) : ∀ c ∈ rs.map prep, CompactHolds F c := by
  intro c hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hc
  exact prep_sound hH r

end Sound

end Evasive.Fin20
