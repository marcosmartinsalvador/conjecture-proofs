import conjectures.tripartite_odd.Vec

/-!
# Lifts with prescribed clones (PROOF.md, sections 4 and 6)
-/

open Finset

namespace TripartiteOdd

private lemma lp_edge_comm {α : Type} [DecidableEq α] (x y a b : α) :
    edge x y a b = edge y x a b := by
  unfold edge
  by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rw [if_pos h1, if_pos (by tauto)]
  · rw [if_neg h1, if_neg (by tauto)]

/-- Relabelling the clones by an injective map at each type keeps a lift a lift. -/
private lemma lp_relabel {m L : ℕ} {e : ℕ → Ty} {w : ℕ → Lab m} (hw : IsLift m L e w)
    (F : Ty → ZMod m → ZMod m) (hF : ∀ t, Function.Injective (F t)) :
    IsLift m L e (fun i => ((w i).1, F (w i).1 (w i).2)) := by
  obtain ⟨hp, ht, hi⟩ := hw
  refine ⟨fun i => by simp only [hp i], fun i => ht i, fun i k hiL hkL h => ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact hi i k hiL hkL (Prod.ext h1 (hF _ h2))

private lemma lp_lift0 {m L : ℕ} {e : ℕ → Ty} (he : Per L e) (hv : ∀ x, vis L e x ≤ m) :
    IsLift m L e (lift m L e) :=
  ⟨lift_per m he, fun i => lift_fst m L e i, lift_inj he hv⟩

/-- A lift with one prescribed clone. -/
theorem lift_one {m L : ℕ} [NeZero m] (e : ℕ → Ty) (he : Per L e) (hL : 0 < L)
    (hv : ∀ x, vis L e x ≤ m) (p : ℕ) (c : ZMod m) :
    ∃ w : ℕ → Lab m, IsLift m L e w ∧ w p = (e p, c) := by
  have h0 := lp_lift0 (m := m) he hv
  let d : ZMod m := c - (lift m L e p).2
  let F : Ty → ZMod m → ZMod m := fun t x => if t = e p then x + d else x
  have hF : ∀ t, Function.Injective (F t) := by
    intro t x y h
    by_cases ht : t = e p
    · simp only [F, if_pos ht] at h
      exact add_right_cancel h
    · simpa only [F, if_neg ht] using h
  refine ⟨_, lp_relabel h0 F hF, ?_⟩
  simp only [F, lift_fst, if_true, d]
  ext <;> simp

private lemma lp_unused {m L : ℕ} {e : ℕ → Ty} {w : ℕ → Lab m} (hw : IsLift m L e w)
    (hL : 0 < L) (t : Ty) (hv : vis L e t + 1 ≤ m) :
    ∃ f : ZMod m, ∀ i, (w i).1 = t → (w i).2 ≠ f := by
  have : NeZero m := ⟨by omega⟩
  let S : Finset (ZMod m) := ((range L).filter fun i => e i = t).image fun i => (w i).2
  have hS : S.card < (univ : Finset (ZMod m)).card := by
    rw [card_univ, ZMod.card]
    have h1 : S.card ≤ ((range L).filter fun i => e i = t).card := card_image_le
    have h2 : ((range L).filter fun i => e i = t).card = vis L e t := by
      unfold vis
      rw [Finset.card_filter]
    omega
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hS
  refine ⟨f, fun i hi h => hf ?_⟩
  have hm : w (i % L) = w i := hw.1.mod i
  refine mem_image.2 ⟨i % L, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hL), ?_⟩, ?_⟩
  · rw [← hw.2.1, hm, hi]
  · rw [hm, h]

private lemma lp_wm {m L : ℕ} [NeZero m] (e : ℕ → Ty) (he : Per L e) (hL : 3 ≤ L)
    (hv : ∀ x, vis L e x + 1 ≤ m) (J : ℕ) (cv cw j : ZMod m) (hj : j ≠ 0)
    (h1 : e J ≠ e (J + 1)) (h2 : e (J + 1) ≠ e (J + 2)) (h3 : e J ≠ e (J + 2)) :
    ∃ wm : ℕ → Lab m, IsLift m L e wm ∧ wm J = (e J, cv) ∧ wm (J + 1) = (e (J + 1), 0) ∧
      wm (J + 2) = (e (J + 2), cw) ∧ ∀ i, wm i ≠ (e (J + 1), j) := by
  obtain ⟨w0, h0⟩ : ∃ w0 : ℕ → Lab m, IsLift m L e w0 :=
    ⟨_, lp_lift0 (m := m) he (fun x => by have := hv x; omega)⟩
  set t₀ := e J
  set t₁ := e (J + 1)
  set t₂ := e (J + 2)
  obtain ⟨f, hf⟩ := lp_unused h0 (by omega) t₁ (hv t₁)
  set a := (w0 (J + 1)).2 with ha
  have hfa : f ≠ a := fun h => hf (J + 1) (h0.2.1 _) (by rw [h])
  let g : ZMod m := Equiv.swap a 0 f
  have hg : g ≠ 0 := by
    intro h
    apply hfa
    have : Equiv.swap a 0 f = Equiv.swap a 0 a := by rw [Equiv.swap_apply_left]; exact h
    exact (Equiv.swap a 0).injective this
  let σ : Equiv.Perm (ZMod m) := (Equiv.swap a 0).trans (Equiv.swap j g)
  have hσa : σ a = 0 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hg)
  have hσj : ∀ x, σ x = j → x = f := by
    intro x hx
    simp only [σ, Equiv.trans_apply] at hx
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hx
    exact (Equiv.swap a 0).injective hx
  let F : Ty → ZMod m → ZMod m := fun t x =>
    if t = t₀ then x + (cv - (w0 J).2) else if t = t₁ then σ x
    else if t = t₂ then x + (cw - (w0 (J + 2)).2) else x
  have hF : ∀ t, Function.Injective (F t) := by
    intro t x y h
    simp only [F] at h
    split_ifs at h
    · exact add_right_cancel h
    · exact σ.injective h
    · exact add_right_cancel h
    · exact h
  have hwm := lp_relabel h0 F hF
  have e0 : (w0 J).1 = t₀ := h0.2.1 J
  have e1 : (w0 (J + 1)).1 = t₁ := h0.2.1 _
  have e2 : (w0 (J + 2)).1 = t₂ := h0.2.1 _
  refine ⟨_, hwm, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext e0 ?_
    show F (w0 J).1 (w0 J).2 = cv
    rw [e0]
    dsimp only [F]
    rw [if_pos rfl]
    ring
  · refine Prod.ext e1 ?_
    show F (w0 (J + 1)).1 (w0 (J + 1)).2 = 0
    rw [e1]
    dsimp only [F]
    rw [if_neg (Ne.symm h1), if_pos rfl]
    exact hσa
  · refine Prod.ext e2 ?_
    show F (w0 (J + 2)).1 (w0 (J + 2)).2 = cw
    rw [e2]
    dsimp only [F]
    rw [if_neg (Ne.symm h3), if_neg (Ne.symm h2), if_pos rfl]
    ring
  · intro i h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ht, hc⟩ := h
    have ht' : (w0 i).1 = t₁ := ht
    simp only [F, ht', if_neg (Ne.symm h1), if_true] at hc
    exact hf i ht' (hσj _ hc)

private lemma lp_ne_mod {L J i : ℕ} (hi0 : 0 < i) (hiL : i < L) :
    (J + 1 + i) % L ≠ (J + 1) % L := by
  intro h
  have h' : J + 1 + i ≡ J + 1 + 0 [MOD L] := by
    show (J + 1 + i) % L = (J + 1 + 0) % L
    rw [add_zero]
    exact h
  have := (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' (J + 1) h'))
  exact absurd (Nat.le_of_dvd hi0 this) (by omega)

/-- Two lifts of the same walk that differ at one position only: there the clone is `0` in
one and `j` in the other, and the two neighbours have prescribed clones. Every type is
visited fewer than `m` times, so a clone can be kept free. -/
theorem lift_prescribed {m L : ℕ} [NeZero m] (e : ℕ → Ty) (he : Per L e) (hL : 3 ≤ L)
    (hv : ∀ x, vis L e x + 1 ≤ m) (J : ℕ) (cv cw j : ZMod m) (hj : j ≠ 0)
    (h1 : e J ≠ e (J + 1)) (h2 : e (J + 1) ≠ e (J + 2)) (h3 : e J ≠ e (J + 2)) :
    ∃ wp wm : ℕ → Lab m, IsLift m L e wp ∧ IsLift m L e wm ∧
      ∀ a b, cntZ L wp a b - cntZ L wm a b =
        eU (e (J + 1), j) (e J, cv) a b + eU (e (J + 1), j) (e (J + 2), cw) a b
          - eU (e (J + 1), (0 : ZMod m)) (e J, cv) a b
          - eU (e (J + 1), (0 : ZMod m)) (e (J + 2), cw) a b := by
  obtain ⟨wm, hm, hJ, hJ1, hJ2, hnj⟩ := lp_wm e he hL hv J cv cw j hj h1 h2 h3
  set t₁ := e (J + 1)
  let F : Ty → ZMod m → ZMod m := fun t x => if t = t₁ then Equiv.swap 0 j x else x
  have hF : ∀ t, Function.Injective (F t) := by
    intro t x y h
    simp only [F] at h
    split_ifs at h
    · exact (Equiv.swap 0 j).injective h
    · exact h
  have hwp := lp_relabel hm F hF
  set wp : ℕ → Lab m := fun i => ((wm i).1, F (wm i).1 (wm i).2) with hwpd
  have hsame : ∀ k, wm k ≠ (t₁, 0) → wp k = wm k := by
    intro k hk
    refine Prod.ext rfl ?_
    show F (wm k).1 (wm k).2 = (wm k).2
    dsimp only [F]
    split_ifs with ht
    · refine Equiv.swap_apply_of_ne_of_ne (fun h => hk (Prod.ext ht h)) (fun h => hnj k (Prod.ext ht h))
    · rfl
  have hJ1p : wp (J + 1) = (t₁, j) := by
    refine Prod.ext (by show (wm (J + 1)).1 = t₁; rw [hJ1]) ?_
    show F (wm (J + 1)).1 (wm (J + 1)).2 = j
    rw [hJ1]
    dsimp only [F]
    rw [if_pos rfl, Equiv.swap_apply_left]
  have hJp : wp J = wm J := hsame J (by rw [hJ]; intro h; exact h1 (congrArg Prod.fst h))
  have hJ2p : wp (J + 2) = wm (J + 2) :=
    hsame _ (by rw [hJ2]; intro h; exact h2 (congrArg Prod.fst h).symm)
  have hzero : ∀ k, wm k = (t₁, 0) → k % L = (J + 1) % L := by
    intro k hk
    have hL0 : 0 < L := by omega
    refine hm.2.2 _ _ (Nat.mod_lt _ hL0) (Nat.mod_lt _ hL0) ?_
    rw [hm.1.mod, hm.1.mod, hk, hJ1]
  refine ⟨wp, wm, hwp, hm, fun a b => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 3 := ⟨L - 3, by omega⟩
  let f : ℕ → ℤ := fun i => (edge (wp i) (wp (i + 1)) a b : ℤ) - edge (wm i) (wm (i + 1)) a b
  have hf : ∀ i, f (i + (n + 3)) = f i := by
    intro i
    simp only [f, Nat.add_right_comm i (n + 3) 1, hwp.1 i, hwp.1 (i + 1), hm.1 i, hm.1 (i + 1)]
  have hsum : cntZ (n + 3) wp a b - cntZ (n + 3) wm a b = ∑ i ∈ range (n + 3), f i := by
    simp only [cntZ, ecnt, f]
    push_cast
    rw [sum_sub_distrib]
  rw [hsum, ← sum_range_shift f hf J, sum_range_succ', sum_range_succ', sum_eq_zero]
  · have e1 : 0 + 1 + J = J + 1 := by ring
    have e2 : J + 1 + 1 = J + 2 := by ring
    simp only [f, zero_add, add_comm 1 J, e2, hJp, hJ1p, hJ2p, hJ, hJ1, hJ2, eU]
    rw [lp_edge_comm (t₁, j) (e J, cv), lp_edge_comm (t₁, (0 : ZMod m)) (e J, cv)]
    ring
  · intro i hi
    rw [mem_range] at hi
    have ha : wm (i + 1 + 1 + J) ≠ (t₁, 0) := fun h => lp_ne_mod (L := n + 3) (J := J) (i := i + 1)
      (by omega) (by omega) (by rw [← hzero _ h]; congr 1; ring)
    have hb : wm (i + 1 + 1 + J + 1) ≠ (t₁, 0) := fun h => lp_ne_mod (L := n + 3) (J := J) (i := i + 2)
      (by omega) (by omega) (by rw [← hzero _ h]; congr 1; ring)
    simp only [f, hsame _ ha, hsame _ hb, sub_self]

end TripartiteOdd
