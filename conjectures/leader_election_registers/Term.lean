import Mathlib

/-! Why the stages must end: a purely combinatorial statement about lists and marks. -/

namespace LeaderElection

/-- What a step of a run does: it uses a covered register (`inn`), another register (`out`), the member
stops in front of a write that would be seen (`stop`), or it has its answer (`fin`). -/
inductive Cls
  | inn | out | stop | fin

/-- Member number `j` has its marks at the places `(a+1) j + p`, for `p ≤ a`. -/
def Stuck (a : ℕ) (tr : ℕ → Option Cls) (j : ℕ) : Prop := ∃ p ≤ a, tr ((a + 1) * j + p) = some .stop

theorem no_endless_stages (a : ℕ) (sl : ℕ → List ℕ) (tr : ℕ → ℕ → Option Cls)
    (hlt : ∀ k, ∀ n ∈ sl k, n < a) (hpre : ∀ k, sl k <+: sl (k + 1))
    (hgrow : ∀ k, (sl k).length < (sl (k + 1)).length)
    (hpar : ∀ k j, (sl k).length ≤ j → j < (sl (k + 1)).length →
      ∃ p < (sl k).length, Stuck a (tr k) p ∧ (sl k).getD p 0 + 1 ≤ (sl (k + 1)).getD j 0)
    (hflip : ∀ k, ∃ q₀, (∀ q < q₀, tr (k + 1) q = tr k q ∧ tr k q ≠ some .stop) ∧
      (tr k q₀ = some .out ∨ tr k q₀ = some .stop) ∧ tr (k + 1) q₀ = some .inn) : False := by
  choose q₀ h1 h2 h3 using hflip
  -- the first change moves to infinity
  have far : ∀ q, ∃ K, ∀ k ≥ K, q < q₀ k := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      have : ∃ K, ∀ k ≥ K, q ≤ q₀ k := by
        choose! K hK using ih
        refine ⟨(Finset.range q).sup K, fun k hk => ?_⟩
        by_contra hlt'
        push Not at hlt'
        have := hK (q₀ k) hlt' k (le_trans (Finset.le_sup (Finset.mem_range.2 hlt')) hk)
        exact lt_irrefl _ this
      obtain ⟨K, hK⟩ := this
      by_cases hex : ∃ k ≥ K, q₀ k = q
      · obtain ⟨k1, hk1, e⟩ := hex
        have inn : ∀ n, tr (k1 + 1 + n) q = some .inn ∧ q < q₀ (k1 + 1 + n) := by
          have aux : ∀ k ≥ K, tr k q = some .inn → q < q₀ k := by
            intro k hk hi
            refine lt_of_le_of_ne (hK k hk) fun e' => ?_
            rw [e'] at hi
            rcases h2 k with h | h <;> rw [hi] at h <;> cases h
          intro n
          induction n with
          | zero =>
            have : tr (k1 + 1) q = some .inn := by rw [← e]; exact h3 k1
            exact ⟨this, aux _ (by omega) this⟩
          | succ n ihn =>
            have : tr (k1 + 1 + n + 1) q = some .inn := by rw [(h1 _ q ihn.2).1]; exact ihn.1
            exact ⟨this, aux _ (by omega) this⟩
        refine ⟨k1 + 1, fun k hk => ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact (inn n).2
      · refine ⟨K, fun k hk => lt_of_le_of_ne (hK k hk) fun e => hex ⟨k, hk, e.symm⟩⟩
  -- so every member stops being stuck
  have quiet : ∀ j, ∃ K, ∀ k ≥ K, ¬ Stuck a (tr k) j := by
    intro j
    choose K hK using far
    refine ⟨(Finset.range (a + 1)).sup fun p => K ((a + 1) * j + p), fun k hk => ?_⟩
    rintro ⟨p, hp, hs⟩
    refine (h1 k _ (hK ((a + 1) * j + p) k (le_trans ?_ hk))).2 hs
    exact Finset.le_sup (f := fun p => K ((a + 1) * j + p)) (Finset.mem_range.2 (by omega))
  have len : ∀ k, k ≤ (sl k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact lt_of_le_of_lt ih (hgrow k)
  have mono : ∀ k n, sl k <+: sl (k + n) := by
    intro k n
    induction n with
    | zero => exact List.prefix_rfl
    | succ n ih => exact ih.trans (hpre _)
  have mono' : ∀ {k k'}, k ≤ k' → sl k <+: sl k' := by
    intro k k' h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact mono k n
  have same : ∀ {k k' j}, k ≤ k' → j < (sl k).length → (sl k').getD j 0 = (sl k).getD j 0 := by
    intro k k' j h hj
    obtain ⟨t, ht⟩ := mono' h
    rw [← ht, List.getD_append _ _ _ _ hj]
  -- so all but finitely many members are old
  have old : ∀ e, ∃ B, ∀ j ≥ B, ∀ k, j < (sl k).length → e ≤ (sl k).getD j 0 := by
    intro e
    induction e with
    | zero => exact ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
    | succ e ih =>
      obtain ⟨B, hB⟩ := ih
      choose K hK using quiet
      set K0 := (Finset.range B).sup K with hK0
      refine ⟨(sl K0).length, fun j hj k hjk => ?_⟩
      classical
      have hex : ∃ k, j < (sl k).length := ⟨k, hjk⟩
      have hf := Nat.find_spec hex
      have hfk : Nat.find hex ≤ k := Nat.find_min' hex hjk
      have hgt : K0 < Nat.find hex := by
        by_contra hcon
        push Not at hcon
        have := (mono' hcon).length_le
        omega
      obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hnot : ¬ j < (sl n).length := Nat.find_min hex (by omega)
      rw [hn] at hf hfk
      obtain ⟨p, hp, hst, hle⟩ := hpar n j (not_lt.1 hnot) hf
      have hpB : B ≤ p := by
        by_contra hcon
        push Not at hcon
        refine hK p n ?_ hst
        have : K p ≤ K0 := Finset.le_sup (Finset.mem_range.2 hcon)
        omega
      rw [same hfk hf]
      exact le_trans (Nat.succ_le_succ (hB p hpB n hp)) hle
  obtain ⟨B, hB⟩ := old a
  have h := hB B le_rfl (B + 1) (lt_of_lt_of_le (Nat.lt_succ_self B) (len _))
  have hBl : B < (sl (B + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self B) (len _)
  rw [List.getD_eq_getElem _ _ hBl] at h
  exact absurd (hlt _ _ (List.getElem_mem hBl)) (not_lt.2 h)

end LeaderElection
