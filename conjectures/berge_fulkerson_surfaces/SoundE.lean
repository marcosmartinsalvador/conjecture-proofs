import conjectures.berge_fulkerson_surfaces.SoundD
import conjectures.berge_fulkerson_surfaces.Embed

/-!
The checker of `Check.lean` is right, part five: tools for the nine patches.
-/

namespace BFS

open Finset

/-- a mask, a shift up, a shift down -/
abbrev Mv := ℕ × ℕ × ℕ
/-- the bits in the masks, moved -/
def mvs (x : ℕ) : List Mv → ℕ
  | [] => 0
  | [t] => Nat.shiftRight (Nat.shiftLeft (Nat.land x t.1) t.2.1) t.2.2
  | t :: l => Nat.lor (Nat.shiftRight (Nat.shiftLeft (Nat.land x t.1) t.2.1) t.2.2) (mvs x l)

/-- the bit `q` of the result comes from the bit `q'` of `x`, for the move `t` -/
def mvt (q q' : ℕ) (t : Mv) : Bool := decide (t.2.1 ≤ q + t.2.2) && t.1.testBit (q + t.2.2 - t.2.1) && decide (q + t.2.2 - t.2.1 = q')
def mvn (q : ℕ) (t : Mv) : Bool := decide (t.2.1 ≤ q + t.2.2) && t.1.testBit (q + t.2.2 - t.2.1)
def mvc (l : List Mv) (q q' : ℕ) : Bool := l.any (mvt q q') && l.all fun t => !mvn q t || mvt q q' t

theorem mvs_bit (x q : ℕ) : ∀ l : List Mv, (mvs x l).testBit q = l.any fun t => mvn q t && x.testBit (q + t.2.2 - t.2.1) := by
  have key : ∀ t : Mv, (Nat.shiftRight (Nat.shiftLeft (Nat.land x t.1) t.2.1) t.2.2).testBit q = (mvn q t && x.testBit (q + t.2.2 - t.2.1)) := by
    intro t
    change (((x &&& t.1) <<< t.2.1) >>> t.2.2).testBit q = _
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.add_comm t.2.2 q]
    simp only [mvn, ge_iff_le]
    cases decide (t.2.1 ≤ q + t.2.2) <;> cases x.testBit (q + t.2.2 - t.2.1) <;> cases t.1.testBit (q + t.2.2 - t.2.1) <;> rfl
  intro l
  induction l with
  | nil => simp [mvs]
  | cons t l ih =>
    cases l with
    | nil => simp only [mvs, List.any_cons, List.any_nil, Bool.or_false]; exact key t
    | cons t' l =>
      rw [mvs]
      · change (_ ||| mvs x (t' :: l)).testBit q = _
        rw [Nat.testBit_or, ih, key]; simp only [List.any_cons]
      · simp

theorem mvs_eq (x q q' : ℕ) (l : List Mv) (h : mvc l q q' = true) : (mvs x l).testBit q = x.testBit q' := by
  simp only [mvc, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨t, h1, h2⟩, h3⟩ := h
  rw [mvs_bit, Bool.eq_iff_iff, List.any_eq_true]
  have hq : ∀ t, mvt q q' t = true → mvn q t = true ∧ q + t.2.2 - t.2.1 = q' := by
    intro t h
    simp only [mvt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [mvn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2⟩
  constructor
  · rintro ⟨u, h4, h5⟩
    rw [Bool.and_eq_true] at h5
    rcases h3 u h4 with h6 | h6
    · rw [h6] at h5; exact absurd h5.1 (by simp)
    · rw [(hq u h6).2] at h5; exact h5.2
  · intro h5
    refine ⟨t, h1, ?_⟩
    rw [Bool.and_eq_true, (hq t h2).2]; exact ⟨(hq t h2).1, h5⟩

variable {n k : ℕ}

theorem symOK_tab (F : Frame n k) (l : List Mv) (φ φ' : Fin n → Fin n) (ψ : Fin n → Fin 3 → Fin 3) (a : Fin k → Fin k)
    (h0 : ∀ p i j, ψ p i = ψ p j → i = j)
    (h1 : ∀ p, φ (φ' p) = p) (h1' : ∀ p, φ' (φ p) = p) (h2 : ∀ p i q j, F.P.pm p i = some (q, j) → F.P.pm (φ p) (ψ p i) = some (φ q, ψ q j))
    (h3 : ∀ e, (φ (F.en e).1, ψ (F.en e).1 (F.en e).2) = F.en (a e))
    (h4 : ∀ c : Fin 6, mvc l (10 * c.val + 9) (10 * c.val + 9) = true)
    (h5 : ∀ (c : Fin 6) (e : Fin k), mvc l (10 * c.val + e.val) (10 * c.val + (a e).val) = true) : SymOK F (fun x => mvs x l) := by
  refine symOK_of F _ φ φ' (fun p => Equiv.ofBijective (ψ p) (Finite.injective_iff_bijective.1 fun i j h => h0 p i j h)) a h1 h1' ?_ ?_ ?_ ?_
  · intro p i q j h; simp only [Equiv.ofBijective_apply]; exact h2 p i q j h
  · intro e; simp only [Equiv.ofBijective_apply]; exact h3 e
  · intro x c; exact mvs_eq _ _ _ _ (h4 c)
  · intro x c e; exact mvs_eq _ _ _ _ (h5 c e)

variable {V : Type} {F : Frame n k} {G : Cubic V}

/-- What is known about the numbers `q p i` of the pairs on the darts of the patch. -/
structure Lab (F : Frame n k) (G : Cubic V) (SP : Fin n → Option (Fin 3)) (q : Fin n → Fin 3 → ℕ) : Prop where
  lt : ∀ p i, SP p ≠ some i → q p i < 15
  mate : ∀ p i p' j, F.P.pm p i = some (p', j) → SP p ≠ some i → q p' j = q p i
  vt : ∀ p, SP p = none → ∀ i j l, i ≠ j → i ≠ l → j ≠ l → tri3 (q p i) (q p j) (q p l) = true
  del : ∀ p i, SP p = some i → ∀ j l, j ≠ i → l ≠ i → q p j = q p l
  fin : Win F G (Nat.lor mk6 (hor (List.ofFn fun e : Fin k => q (F.en e).1 (F.en e).2))) → G.BF

theorem lab_free [Finite V] (E : F.P.Emb G) (S : V → Option (Fin 3)) (SP : Fin n → Option (Fin 3)) (hF : F.P.Ok SP)
    (hS : ∀ p, S (E.f p) = (SP p).map (E.g p)) (hS' : ∀ v, v ∉ Set.range E.f → S v = none) (hk : k ≤ 9) (h : G.DelBF S) : ∃ q, Lab F G SP q := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  obtain ⟨q, -, a1, a2, a3, a4, a5⟩ := outer_of_del E S SP hF hS hS' hk L h1 h2 h3 h4
  exact ⟨q, a1, a2, a3, a4, a5⟩

/-- The same with the pairs 01, 23, 45 at the vertex `r`. -/
theorem lab_root [Finite V] (E : F.P.Emb G) (S : V → Option (Fin 3)) (SP : Fin n → Option (Fin 3)) (hF : F.P.Ok SP)
    (hS : ∀ p, S (E.f p) = (SP p).map (E.g p)) (hS' : ∀ v, v ∉ Set.range E.f → S v = none) (hk : k ≤ 9) (h : G.DelBF S) (r : Fin n) (hr : SP r = none) :
    ∃ q, Lab F G SP q ∧ q r 0 = 0 ∧ q r 1 = 9 ∧ q r 2 = 14 := by
  classical
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  have hsr : S (E.f r) = none := by rw [hS, hr]; rfl
  have hne : ∀ i j, i ≠ j → E.g r i ≠ E.g r j := fun i j h h' => h ((E.g r).injective h')
  have hcr : ∀ i, (L (E.d (r, i))).card = 2 := fun i => h2 _ (by change S (E.f r) ≠ _; rw [hsr]; simp)
  obtain ⟨g, g0, g1, g2⟩ := rename (L (E.d (r, 0))) (L (E.d (r, 1))) (L (E.d (r, 2))) (hcr 0) (hcr 1) (hcr 2)
    (h3 _ hsr _ _ (hne 0 1 (by decide))) (h3 _ hsr _ _ (hne 0 2 (by decide))) (h3 _ hsr _ _ (hne 1 2 (by decide)))
  obtain ⟨q, a0, a1, a2, a3, a4, a5⟩ := outer_of_del E S SP hF hS hS' hk (fun d => univ.filter (g · ∈ L d)) (fun d => by simp only [h1])
    (fun d hd => by
      rw [← h2 d hd]
      apply Finset.card_bij (fun c _ => g c)
      · intro c hc; simpa using hc
      · intro a _ b _ hab; exact g.injective hab
      · intro b hb; exact ⟨g.symm b, by simpa using hb, by simp⟩)
    (fun v hv i j hij => by
      rw [Finset.disjoint_left]
      intro c hc hc'
      simp only [mem_filter, mem_univ, true_and] at hc hc'
      exact Finset.disjoint_left.1 (h3 v hv i j hij) hc hc')
    (fun v i hv j l hj hl => by simp only [h4 v i hv j l hj hl])
  have hn : ∀ i, SP r ≠ some i := fun i => by rw [hr]; simp
  have he : ∀ i m, Num m (univ.filter (g · ∈ L (E.d (r, i)))) → q r i = m := by
    intro i m hm
    have := a0 r i (hn i)
    exact num_eq _ this.1 _ hm.1 fun c => by rw [this.2, hm.2]
  exact ⟨q, ⟨a1, a2, a3, a4, a5⟩, he 0 0 g0, he 1 9 g1, he 2 14 g2⟩

end BFS
