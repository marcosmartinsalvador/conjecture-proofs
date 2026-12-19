import conjectures.heffter_arrays.Defs
import conjectures.heffter_arrays.Statement

/-!
# From lists of rows to the statement

`c` blocks of size `m × k`, given as lists, whose labels are `1, …, m k c`, form an
`IHS(m, k; c)` in the sense of `Statement.lean`.
-/

namespace Heffter

theorem brg_sum_getD {α M : Type*} [AddCommMonoid M] (f : α → M) (d : α) :
    ∀ (l : List α) (n : ℕ), l.length = n → ∑ i : Fin n, f (l.getD i d) = (l.map f).sum := by
  intro l
  induction l with
  | nil => intro n hn; subst hn; simp
  | cons a l ih =>
    intro n hn
    subst hn
    show ∑ i : Fin (l.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp

theorem brg_labelsOf (B : Block) :
    labelsOf B = (B.map fun r => ((r.map Int.natAbs : List ℕ) : Multiset ℕ)).sum := by
  induction B with
  | nil => simp [labelsOf]
  | cons r B ih =>
    simp only [labelsOf] at ih ⊢
    rw [List.flatten_cons, List.map_append, ← Multiset.coe_add, ih]
    simp

theorem brg_row (r : List ℤ) (k : ℕ) (hr : r.length = k) :
    ∑ j : Fin k, ({(r.getD j 0).natAbs} : Multiset ℕ) = ((r.map Int.natAbs : List ℕ) : Multiset ℕ) := by
  rw [brg_sum_getD (fun x : ℤ => ({x.natAbs} : Multiset ℕ)) 0 r k hr]
  clear hr
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp

theorem brg_map_univ {α : Type*} [Fintype α] (g : α → ℕ) :
    Multiset.map g Finset.univ.val = ∑ p, ({g p} : Multiset ℕ) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Multiset.map g _),
    Multiset.map_map]
  rfl

theorem bridge (m k c : ℕ) (Bs : List Block) (hlen : Bs.length = c)
    (hB : ∀ B ∈ Bs, IsBlock m k B) (hlab : labels Bs = iv 1 (m * k * c)) :
    ∃ A : Fin c → Fin m → Fin k → ℤ, IsIHS m k c A := by
  let A : Fin c → Fin m → Fin k → ℤ := fun b i j => ((Bs.getD b []).getD i []).getD j 0
  have hmemB : ∀ b : Fin c, Bs.getD b [] ∈ Bs := by
    intro b
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hmemR : ∀ (B : Block), IsBlock m k B → ∀ i : Fin m, B.getD i [] ∈ B := by
    intro B hB i
    rw [List.getD_eq_getElem _ _ (by rw [hB.1]; exact i.2)]
    exact List.getElem_mem _
  have hcount : Multiset.map (fun p : Fin c × Fin m × Fin k => (A p.1 p.2.1 p.2.2).natAbs)
      Finset.univ.val = labels Bs := by
    rw [brg_map_univ, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [brg_sum_getD (fun B : Block => ∑ i : Fin m, ∑ j : Fin k,
      ({((B.getD i []).getD j 0).natAbs} : Multiset ℕ)) [] Bs c hlen]
    unfold labels
    congr 1
    apply List.map_congr_left
    intro B hBm
    have hBB := hB B hBm
    rw [brg_sum_getD (fun r : List ℤ => ∑ j : Fin k, ({(r.getD j 0).natAbs} : Multiset ℕ))
      [] B m hBB.1, brg_labelsOf]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact brg_row r k (hBB.2.1 r hr).1
  refine ⟨A, ?_, ?_, ?_⟩
  · intro b i
    have hBB := hB _ (hmemB b)
    have hr := hBB.2.1 _ (hmemR _ hBB i)
    have := brg_sum_getD (fun x : ℤ => x) 0 _ k hr.1
    simp only [List.map_id'] at this
    show ∑ j : Fin k, ((Bs.getD b []).getD i []).getD j 0 = 0
    rw [this, hr.2]
  · intro b j
    have hBB := hB _ (hmemB b)
    have := brg_sum_getD (fun r : List ℤ => r.getD j 0) [] _ m hBB.1
    simp only [A]
    rw [this]
    exact hBB.2.2 j j.2
  · intro n hn1 hn2
    rw [hlab, iv] at hcount
    have hnd : (Multiset.map (fun p : Fin c × Fin m × Fin k => (A p.1 p.2.1 p.2.2).natAbs)
        Finset.univ.val).Nodup := by
      rw [hcount]; exact List.nodup_range'
    have hmem : n ∈ Multiset.map (fun p : Fin c × Fin m × Fin k => (A p.1 p.2.1 p.2.2).natAbs)
        Finset.univ.val := by
      rw [hcount, Multiset.mem_coe, List.mem_range'_1]; omega
    obtain ⟨p, -, hp⟩ := Multiset.mem_map.1 hmem
    refine ⟨p, hp, ?_⟩
    intro q hq
    exact Multiset.inj_on_of_nodup_map hnd q (Finset.mem_univ _) p (Finset.mem_univ _)
      (hq.trans hp.symm)

end Heffter
