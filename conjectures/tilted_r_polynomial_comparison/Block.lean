import conjectures.tilted_r_polynomial_comparison.Moves

/-!
# Replacing a block: a matching of the block's marked paths gives one of the whole list
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- The marked walk over `L₁ ++ L₂` runs over `L₁`, then over `L₂` from the point reached. -/
theorem blk_app (L₁ L₂ : List (PosRoot n)) (S : Finset (PosRoot n))
    (m : PosRoot n → ℕ) (x : Perm n) :
    mwalk (L₁ ++ L₂) S m x =
      ((mwalk L₂ S m (mwalk L₁ S m x).1).1,
        (mwalk L₁ S m x).2.1 + (mwalk L₂ S m (mwalk L₁ S m x).1).2.1,
        (mwalk L₁ S m x).2.2 ∧ (mwalk L₂ S m (mwalk L₁ S m x).1).2.2) := by
  rw [mk_mwalk_eq, List.foldl_append, ← mk_mwalk_eq]
  obtain ⟨w, c, P⟩ := mwalk L₁ S m x
  exact mk_shift S m L₂ w c P

/-- The walk over `L` only sees the labels and marks of the roots of `L`. -/
theorem blk_congr (L : List (PosRoot n)) (S S' : Finset (PosRoot n)) (m m' : PosRoot n → ℕ)
    (h : ∀ β ∈ L, (β ∈ S ↔ β ∈ S') ∧ m β = m' β) (x : Perm n) :
    mwalk L S m x = mwalk L S' m' x := by
  induction L generalizing x with
  | nil => rfl
  | cons β L ih =>
    have hL : ∀ γ ∈ L, (γ ∈ S ↔ γ ∈ S') ∧ m γ = m' γ :=
      fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
    obtain ⟨h1, h2⟩ := h β (List.mem_cons_self ..)
    by_cases hβ : β ∈ S
    · rw [mk_mwalk_cons_mem m hβ, mk_mwalk_cons_mem m' (h1.1 hβ), ih hL, h2]
    · rw [mk_mwalk_cons_not_mem m hβ, mk_mwalk_cons_not_mem m' (fun h' => hβ (h1.2 h')), ih hL]

/-- Gluing three pieces. -/
theorem blk_glue (A M M' B : List (PosRoot n)) (S S' : Finset (PosRoot n))
    (m m' : PosRoot n → ℕ) (x : Perm n)
    (hA : mwalk A S m x = mwalk A S' m' x)
    (hM : mwalk M S m (mwalk A S m x).1 = mwalk M' S' m' (mwalk A S m x).1)
    (hB : mwalk B S m (mwalk M S m (mwalk A S m x).1).1 =
      mwalk B S' m' (mwalk M S m (mwalk A S m x).1).1) :
    mwalk (A ++ M ++ B) S m x = mwalk (A ++ M' ++ B) S' m' x := by
  rw [blk_app (A ++ M), blk_app A M, blk_app (A ++ M'), blk_app A M', ← hA, ← hM, ← hB]

/-- The block part of a marked path. -/
def blk_d (Mf : Finset (PosRoot n)) (p : Finset (PosRoot n) × (PosRoot n → ℕ)) :
    Finset (PosRoot n) × (PosRoot n → ℕ) :=
  (p.1 ∩ Mf, fun β => if β ∈ Mf then p.2 β else 0)

/-- Replace the block part of `p` by `e`. -/
def blk_g (Mf : Finset (PosRoot n)) (e p : Finset (PosRoot n) × (PosRoot n → ℕ)) :
    Finset (PosRoot n) × (PosRoot n → ℕ) :=
  ((p.1 \ Mf) ∪ e.1, fun β => if β ∈ Mf then e.2 β else p.2 β)

theorem blk_walk_d (M : List (PosRoot n)) (p : Finset (PosRoot n) × (PosRoot n → ℕ))
    (q : Perm n) :
    mwalk M (blk_d M.toFinset p).1 (blk_d M.toFinset p).2 q = mwalk M p.1 p.2 q := by
  apply blk_congr
  intro β hβ
  have hβ' : β ∈ M.toFinset := List.mem_toFinset.2 hβ
  simp [blk_d, hβ', hβ]

theorem blk_d_mem (A M B : List (PosRoot n)) (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ)
    (p : Finset (PosRoot n) × (PosRoot n → ℕ)) (hp : p ∈ markedPaths (A ++ M ++ B) x y lam r) :
    blk_d M.toFinset p ∈ locPaths M (mwalk A p.1 p.2 x).1
      (mwalk M p.1 p.2 (mwalk A p.1 p.2 x).1).1 (mwalk M p.1 p.2 (mwalk A p.1 p.2 x).1).2.1
      (p.1 ∩ M.toFinset).card := by
  obtain ⟨hoff, -, -, hv, -⟩ := hp
  rw [blk_app (A ++ M), blk_app A M] at hv
  refine ⟨inter_subset_right, ?_, ?_, ?_, ?_, rfl⟩
  · intro β hβ
    simp only [blk_d] at hβ ⊢
    split_ifs with h
    · exact hoff β (fun h' => hβ (mem_inter.2 ⟨h', h⟩))
    · rfl
  · rw [blk_walk_d]
  · rw [blk_walk_d]
  · rw [blk_walk_d]; exact hv.1.2

theorem blk_e_sub {M M' : List (PosRoot n)} (hperm : M.Perm M') {q y : Perm n} {δ : Fin n → ℤ}
    {s : ℕ} {e : Finset (PosRoot n) × (PosRoot n → ℕ)} (he : e ∈ locPaths M' q y δ s) :
    e.1 ⊆ M.toFinset := by
  intro β hβ
  have := he.1 hβ
  rw [List.mem_toFinset] at this ⊢
  exact hperm.mem_iff.2 this

theorem blk_g_mem (A M M' B : List (PosRoot n)) (hperm : M.Perm M')
    (hA : ∀ β ∈ A, β ∉ M) (hB : ∀ β ∈ B, β ∉ M) (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ)
    (p : Finset (PosRoot n) × (PosRoot n → ℕ)) (hp : p ∈ markedPaths (A ++ M ++ B) x y lam r)
    (e : Finset (PosRoot n) × (PosRoot n → ℕ))
    (he : e ∈ locPaths M' (mwalk A p.1 p.2 x).1
      (mwalk M p.1 p.2 (mwalk A p.1 p.2 x).1).1 (mwalk M p.1 p.2 (mwalk A p.1 p.2 x).1).2.1
      (p.1 ∩ M.toFinset).card) :
    blk_g M.toFinset e p ∈ markedPaths (A ++ M' ++ B) x y lam r := by
  have hsub := blk_e_sub hperm he
  have hvalid := hp.2.2.2.1
  rw [blk_app (A ++ M), blk_app A M] at hvalid
  have hout : ∀ β, β ∉ M → (β ∈ p.1 ↔ β ∈ (blk_g M.toFinset e p).1) ∧
      p.2 β = (blk_g M.toFinset e p).2 β := by
    intro β hβ
    have h1 : β ∉ M.toFinset := by rwa [List.mem_toFinset]
    have h2 : β ∉ e.1 := fun h => h1 (hsub h)
    simp [blk_g, h1, h2, hβ]
  have hwalk : mwalk (A ++ M ++ B) p.1 p.2 x =
      mwalk (A ++ M' ++ B) (blk_g M.toFinset e p).1 (blk_g M.toFinset e p).2 x := by
    apply blk_glue
    · exact blk_congr A _ _ _ _ (fun β hβ => hout β (hA β hβ)) x
    · rw [blk_congr M' (blk_g M.toFinset e p).1 e.1 (blk_g M.toFinset e p).2 e.2]
      · obtain ⟨-, -, h1, h2, h3, -⟩ := he
        exact Prod.ext h1.symm (Prod.ext h2.symm (propext (iff_of_true hvalid.1.2 h3)))
      · intro β hβ
        have h0 : β ∈ M := hperm.mem_iff.2 hβ
        have h1 : β ∈ M.toFinset := List.mem_toFinset.2 h0
        simp [blk_g, h1, h0]
    · exact blk_congr B _ _ _ _ (fun β hβ => hout β (hB β hβ)) _
  obtain ⟨hoff, hend, hwt, hv, hcard⟩ := hp
  refine ⟨?_, hwalk ▸ hend, hwalk ▸ hwt, hwalk ▸ hv, ?_⟩
  · intro β hβ
    simp only [blk_g, mem_union, mem_sdiff, not_or, not_and, not_not] at hβ ⊢
    split_ifs with h
    · exact he.2.1 β hβ.2
    · exact hoff β (fun h' => h (hβ.1 h'))
  · simp only [blk_g]
    rw [card_union_of_disjoint, he.2.2.2.2.2, card_sdiff_add_card_inter, hcard]
    rw [Finset.disjoint_left]
    intro β h1 h2
    exact (mem_sdiff.1 h1).2 (hsub h2)

theorem blk_off_eq (Mf : Finset (PosRoot n)) (e1 e2 p1 p2 : Finset (PosRoot n) × (PosRoot n → ℕ))
    (he1 : e1.1 ⊆ Mf) (he2 : e2.1 ⊆ Mf) (h : blk_g Mf e1 p1 = blk_g Mf e2 p2) (β : PosRoot n)
    (hβ : β ∉ Mf) : (β ∈ p1.1 ↔ β ∈ p2.1) ∧ p1.2 β = p2.2 β := by
  have h1 := congrArg (fun g => β ∈ g.1) h
  have h2 := congrFun (congrArg Prod.snd h) β
  have n1 : β ∉ e1.1 := fun h => hβ (he1 h)
  have n2 : β ∉ e2.1 := fun h => hβ (he2 h)
  simp only [blk_g, mem_union, mem_sdiff, hβ, n1, n2, not_false_eq_true, and_true, or_false,
    eq_iff_iff, ite_false] at h1 h2
  exact ⟨h1, h2⟩

theorem blk_in_eq (Mf : Finset (PosRoot n)) (e1 e2 p1 p2 : Finset (PosRoot n) × (PosRoot n → ℕ))
    (he1 : e1.1 ⊆ Mf) (he2 : e2.1 ⊆ Mf) (hz1 : ∀ β, β ∉ e1.1 → e1.2 β = 0)
    (hz2 : ∀ β, β ∉ e2.1 → e2.2 β = 0) (h : blk_g Mf e1 p1 = blk_g Mf e2 p2) : e1 = e2 := by
  have hS : e1.1 = e2.1 := by
    ext β
    by_cases hβ : β ∈ Mf
    · have h1 := congrArg (fun g => β ∈ g.1) h
      simpa [blk_g, hβ] using h1
    · exact iff_of_false (fun h => hβ (he1 h)) (fun h => hβ (he2 h))
  refine Prod.ext hS (funext fun β => ?_)
  by_cases hβ : β ∈ Mf
  · have h2 := congrFun (congrArg Prod.snd h) β
    simpa [blk_g, hβ] using h2
  · rw [hz1 β (fun h => hβ (he1 h)), hz2 β (fun h => hβ (he2 h))]

theorem blk_d_inj (Mf : Finset (PosRoot n)) (p1 p2 : Finset (PosRoot n) × (PosRoot n → ℕ))
    (hd : blk_d Mf p1 = blk_d Mf p2)
    (hout : ∀ β, β ∉ Mf → (β ∈ p1.1 ↔ β ∈ p2.1) ∧ p1.2 β = p2.2 β) : p1 = p2 := by
  refine Prod.ext ?_ (funext fun β => ?_)
  · ext β
    by_cases hβ : β ∈ Mf
    · have h1 := congrArg (fun g => β ∈ g.1) hd
      simpa [blk_d, hβ] using h1
    · exact (hout β hβ).1
  · by_cases hβ : β ∈ Mf
    · have h2 := congrFun (congrArg Prod.snd hd) β
      simpa [blk_d, hβ] using h2
    · exact (hout β hβ).2

/-- Let `M'` be a rearrangement of the block `M`, and for every start `q` let `f q` map the
marked paths of the block `M` injectively to those of `M'`, keeping end point, weight and
number of edges. Then the list with `M'` in place of `M` has at least as many marked paths. -/
theorem block_le (A B M M' : List (PosRoot n)) (hnd : (A ++ M ++ B).Nodup) (hperm : M.Perm M')
    (f : Perm n → Finset (PosRoot n) × (PosRoot n → ℕ) → Finset (PosRoot n) × (PosRoot n → ℕ))
    (hf : ∀ q y δ s, Set.MapsTo (f q) (locPaths M q y δ s) (locPaths M' q y δ s))
    (hinj : ∀ q y δ s, Set.InjOn (f q) (locPaths M q y δ s))
    (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ) :
    (markedPaths (A ++ M ++ B) x y lam r).encard ≤
      (markedPaths (A ++ M' ++ B) x y lam r).encard := by
  have hA : ∀ β ∈ A, β ∉ M := fun β hβA hβM =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 β hβA β hβM rfl
  have hB : ∀ β ∈ B, β ∉ M := fun β hβB hβM =>
    (List.nodup_append.1 hnd).2.2 β (List.mem_append_right A hβM) β hβB rfl
  apply Set.encard_le_encard_of_injOn (f := fun p =>
    blk_g M.toFinset (f (mwalk A p.1 p.2 x).1 (blk_d M.toFinset p)) p)
  · intro p hp
    exact blk_g_mem A M M' B hperm hA hB x y lam r p hp _
      (hf _ _ _ _ (blk_d_mem A M B x y lam r p hp))
  · intro p1 hp1 p2 hp2 h
    simp only at h
    have hm1 := blk_d_mem A M B x y lam r p1 hp1
    have hm2 := blk_d_mem A M B x y lam r p2 hp2
    have he1 := hf _ _ _ _ hm1
    have he2 := hf _ _ _ _ hm2
    have hout := blk_off_eq M.toFinset _ _ p1 p2 (blk_e_sub hperm he1) (blk_e_sub hperm he2) h
    have hq : (mwalk A p1.1 p1.2 x).1 = (mwalk A p2.1 p2.2 x).1 := by
      rw [blk_congr A p1.1 p2.1 p1.2 p2.2 (fun β hβ => hout β (by
        rw [List.mem_toFinset]; exact hA β hβ)) x]
    have hee := blk_in_eq M.toFinset _ _ p1 p2 (blk_e_sub hperm he1) (blk_e_sub hperm he2)
      he1.2.1 he2.2.1 h
    rw [← hq] at he2 hm2 hee
    obtain ⟨-, -, a1, b1, -, c1⟩ := he1
    obtain ⟨-, -, a2, b2, -, c2⟩ := he2
    rw [hee] at a1 b1 c1
    rw [a1] at a2; rw [b1] at b2; rw [c1] at c2
    rw [← a2, ← b2, ← c2] at hm2
    exact blk_d_inj M.toFinset p1 p2 (hinj _ _ _ _ hm1 hm2 hee) hout

end TiltedCore
