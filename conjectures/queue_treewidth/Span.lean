import conjectures.queue_treewidth.Statement

namespace QueueTreewidth

private def earns (E : ℕ → ℕ → Prop) (a b s : ℕ) : Prop :=
  (∃ i, s = 2*i ∧ Above E a b i) ∨
    (∃ i c d, s = 2*i+1 ∧ E c d ∧ Above E c d i ∧
      (c < a ∧ b = d ∨ c = a ∧ b < d))

private theorem maximum (P : ℕ → Prop) (base : P 0) (k : ℕ) :
    ∃ s, P s ∧ s ≤ k ∧ ∀ t, P t → t ≤ k → t ≤ s := by
  induction k with
  | zero => exact ⟨0, base, by omega, fun _ _ ht => ht⟩
  | succ k ih =>
    by_cases h : P (k+1)
    · exact ⟨k+1, h, by omega, fun _ _ ht => ht⟩
    obtain ⟨s,hs,hle,hm⟩ := ih
    refine ⟨s, hs, by omega, fun t ht hle' => hm t ht ?_⟩
    have : t ≠ k+1 := fun e => h (e ▸ ht)
    omega

theorem spanBound : SpanBound := by
  intro E q bound
  have ex (a b : ℕ) := maximum (earns E a b) (Or.inl ⟨0, rfl, trivial⟩) (2*q+1)
  choose score hs using ex
  have upgrade (a b s : ℕ) (edge : E a b) (h : earns E a b s) : s ≤ score a b := by
    refine (hs a b).2.2 s h ?_
    rcases h with ⟨i,rfl,hi⟩ | ⟨i,c,d,rfl,hcd,hi,_⟩
    · have := bound _ _ i edge hi
      omega
    · have := bound _ _ i hcd hi
      omega
  refine ⟨score, fun a b _ => (hs a b).2.1, ?_⟩
  intro a b x y hab hax hxb hay hyb hxb' hay'
  rcases (hs a b).1 with ⟨i,he,hi⟩ | ⟨i,c,d,he,hcd,hi,share⟩
  · have := upgrade x b (2*i+1) hxb' (Or.inr ⟨i,a,b,rfl,hab,hi,Or.inl ⟨hax,rfl⟩⟩)
    omega
  · rcases share with ⟨hca, rfl⟩ | ⟨rfl, hbd⟩
    · have ht : Above E a y (i+1) := ⟨c,b,hcd,hca,hyb,hi⟩
      have := upgrade a y (2*(i+1)) hay' (Or.inl ⟨i+1,rfl,ht⟩)
      omega
    · have ht : Above E x b (i+1) := ⟨c,d,hcd,hax,hbd,hi⟩
      have := upgrade x b (2*(i+1)) hxb' (Or.inl ⟨i+1,rfl,ht⟩)
      omega

end QueueTreewidth
