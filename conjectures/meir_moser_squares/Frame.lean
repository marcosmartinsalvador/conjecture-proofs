import conjectures.meir_moser_squares.Geometry

/-!
Moves with a frame: `FMove S A S'` says that the move works whatever other free boxes there are. Such moves
can be added. Then: filling a row, filling strips of one height, cutting strips from columns, cutting an end.
-/

namespace MeirMoser

open Finset

/-- A move that leaves any other free boxes alone. -/
def FMove (S : Multiset (ℝ × ℝ)) (A : Finset ℕ) (S' : Multiset (ℝ × ℝ)) : Prop := ∀ R, Move (S + R) A (S' + R)

theorem FMove.move {S A S'} (h : FMove S A S') : Move S A S' := by simpa using h 0

theorem FMove.refl (S) : FMove S ∅ S := fun _ => Move.refl _

theorem FMove.trans {S T V A A'} (h : FMove S A T) (k : FMove T A' V) (hd : Disjoint A A') : FMove S (A ∪ A') V :=
  fun R => (h R).trans (k R) hd

theorem FMove.trans_empty {S T V A} (h : FMove S A T) (k : FMove T ∅ V) : FMove S A V := by
  simpa using h.trans k (disjoint_empty_right _)

theorem FMove.empty_trans {S T V A} (h : FMove S ∅ T) (k : FMove T A V) : FMove S A V := by
  simpa using h.trans k (disjoint_empty_left _)

theorem FMove.frame {S A S'} (h : FMove S A S') (T) : FMove (S + T) A (S' + T) := fun R => by
  simpa [add_assoc] using h (T + R)

theorem FMove.add {S A S' T A' T'} (h : FMove S A S') (k : FMove T A' T') (hd : Disjoint A A') :
    FMove (S + T) (A ∪ A') (S' + T') := by
  refine (h.frame T).trans ?_ hd
  rw [add_comm S' T, add_comm S' T']
  exact k.frame S'

theorem FMove.sum {ι : Type*} (s : Finset ι) (S S' : ι → Multiset (ℝ × ℝ)) (A : ι → Finset ℕ)
    (h : ∀ i ∈ s, FMove (S i) (A i) (S' i)) (hd : (s : Set ι).PairwiseDisjoint A) :
    FMove (∑ i ∈ s, S i) (s.biUnion A) (∑ i ∈ s, S' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FMove.refl 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, biUnion_insert]
    refine (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi))
      (hd.subset (by simp))) ?_
    rw [disjoint_biUnion_right]
    exact fun i hi => hd (by simp) (by simp [hi]) (fun e => ha (e ▸ hi))

theorem Fill.fmove {w h A L} (hF : Fill w h A L) : FMove {(w, h)} A L := fun R => by
  simpa using hF.move R

/-- The free boxes may be thrown away when they have no area. -/
theorem FMove.drop {w h : ℝ} (h0 : w * h = 0) : FMove {(w, h)} ∅ 0 := fun R => by
  refine ⟨by simp [h0], fun C U p B _ hp hr => ?_⟩
  obtain ⟨c, B0, -, hr0, hB⟩ := Multiset.rel_cons_right.1 (by simpa using hr)
  obtain ⟨l0, rfl⟩ := Quot.exists_rep B0
  have hperm : B.Perm (c :: l0) := Multiset.coe_eq_coe.1 (by simpa using hB)
  refine ⟨p, l0, ⟨by simpa using hp.sqIn, fun d hd => hp.boxIn d (hperm.mem_iff.2 (List.mem_cons_of_mem _ hd)),
    by simpa using hp.sqSq, fun n hn d hd => hp.sqBox n (by simpa using hn) d (hperm.mem_iff.2 (List.mem_cons_of_mem _ hd)),
    (List.pairwise_cons.1 ((hperm.pairwise_iff (fun h => h.symm)).1 hp.boxBox)).2⟩, by simpa using hr0, fun _ _ => rfl⟩

theorem FMove.swap (w h : ℝ) : FMove {(w, h)} ∅ {(h, w)} := fun R => by simpa using Move.swap w h R

/-- Cut a box along its second side. -/
theorem FMove.cut_snd {w u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : FMove {(w, u + v)} ∅ {(w, u), (w, v)} := by
  have h1 := (FMove.swap w (u + v)).trans_empty (Fill.cut (h := w) hu hv).fmove
  refine h1.trans_empty ?_
  have := (FMove.swap u w).add (FMove.swap v w) (disjoint_empty_left _)
  simpa using this

theorem FMove.cut_fst {h u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : FMove {(u + v, h)} ∅ {(u, h), (v, h)} :=
  (Fill.cut (h := h) hu hv).fmove

/-- Cut a box in `n + 1` equal parts along its first side. -/
theorem FMove.split_fst (n : ℕ) {w h : ℝ} (hw : 0 ≤ w) : FMove {((n + 1 : ℕ) * w, h)} ∅ (Multiset.replicate (n + 1) (w, h)) := by
  induction n with
  | zero => simpa using FMove.refl {(w, h)}
  | succ n ih =>
    have h1 : FMove {((n + 1 : ℕ) * w + w, h)} ∅ {((n + 1 : ℕ) * w, h), (w, h)} := FMove.cut_fst (by positivity) hw
    have h2 := h1.trans_empty (ih.frame {(w, h)})
    convert h2 using 1
    · push_cast; ring_nf
    · rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]

/-- Fill a row with a finite set of squares: each leaves a gap above it. -/
theorem FMove.row {H : ℝ} (F : Finset ℕ) (hH : ∀ n ∈ F, 1 / (n : ℝ) ≤ H) :
    ∀ W : ℝ, ∑ n ∈ F, 1 / (n : ℝ) ≤ W →
      FMove {(W, H)} F ((W - ∑ n ∈ F, 1 / (n : ℝ), H) ::ₘ F.val.map fun n : ℕ => (1 / (n : ℝ), H - 1 / n)) := by
  classical
  induction F using Finset.induction_on with
  | empty => intro W _; simpa using FMove.refl {(W, H)}
  | insert a F ha ih =>
    intro W hW
    rw [sum_insert ha] at hW
    have h0 : 0 ≤ ∑ n ∈ F, 1 / (n : ℝ) := sum_nonneg fun _ _ => by positivity
    have h1 : FMove {(W, H)} {a} ((W - 1 / a, H) ::ₘ {(1 / (a : ℝ), H - 1 / a)}) := fun R => by
      simpa using Move.place a (by linarith) (hH a (mem_insert_self _ _)) R
    have h2 := (ih (fun n hn => hH n (mem_insert_of_mem hn)) (W - 1 / a) (by linarith)).frame {(1 / (a : ℝ), H - 1 / a)}
    have h3 := h1.trans (by simpa only [Multiset.singleton_add] using h2) (by simpa using ha)
    rw [← insert_eq] at h3
    convert h3 using 1
    rw [sum_insert ha, insert_val_of_notMem ha, Multiset.map_cons, sub_sub, Multiset.cons_add, add_comm (Multiset.map _ _),
      Multiset.singleton_add]

/-- Fill strips `v × H` with a finite set of squares. At most one strip keeps a free end longer than `H`. -/
theorem FMove.strips {H v : ℝ} (hv : H ≤ v) (hv0 : 0 ≤ v) (F : Finset ℕ) (hF : ∀ n ∈ F, 1 / (n : ℝ) ≤ H) :
    ∃ (r0 : ℝ) (E : Multiset ℝ), 0 ≤ r0 ∧ r0 ≤ v ∧ (∀ r ∈ E, 0 ≤ r ∧ r ≤ H) ∧
      FMove (Multiset.replicate (E.card + 1) (v, H)) F
        ((r0, H) ::ₘ E.map (fun r => (r, H)) + F.val.map fun n : ℕ => (1 / (n : ℝ), H - 1 / n)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨v, 0, hv0, le_rfl, by simp, by simpa using FMove.refl {(v, H)}⟩
  | insert a F ha ih =>
    obtain ⟨r0, E, h0, h1, hE, hm⟩ := ih fun n hn => hF n (mem_insert_of_mem hn)
    have haH := hF a (mem_insert_self _ _)
    have ha0 : 0 ≤ 1 / (a : ℝ) := by positivity
    have hd : Disjoint F {a} := by simpa using ha
    have hu : F ∪ {a} = insert a F := by rw [union_comm]; rfl
    have hmap : (insert a F).val.map (fun n : ℕ => (1 / (n : ℝ), H - 1 / n)) =
        (1 / (a : ℝ), H - 1 / a) ::ₘ F.val.map fun n : ℕ => (1 / (n : ℝ), H - 1 / n) := by
      rw [insert_val_of_notMem ha, Multiset.map_cons]
    by_cases hr : 1 / (a : ℝ) ≤ r0
    · refine ⟨r0 - 1 / a, E, by linarith, by linarith, hE, ?_⟩
      have h2 : FMove {(r0, H)} {a} ((r0 - 1 / a, H) ::ₘ {(1 / (a : ℝ), H - 1 / a)}) := fun R => by
        simpa using Move.place a hr haH R
      have h4 := h2.frame (E.map (fun r => (r, H)) + F.val.map fun n : ℕ => (1 / (n : ℝ), H - 1 / n))
      rw [Multiset.singleton_add, ← Multiset.cons_add] at h4
      have h3 := hm.trans h4 hd
      rw [hu] at h3
      convert h3 using 1
      rw [hmap]; simp only [← Multiset.singleton_add]; abel
    · push Not at hr
      refine ⟨v - 1 / a, r0 ::ₘ E, by linarith, by linarith, ?_, ?_⟩
      · intro r hr'
        rcases Multiset.mem_cons.1 hr' with rfl | h
        · exact ⟨h0, by linarith⟩
        · exact hE r h
      have h2 : FMove {(v, H)} {a} ((v - 1 / a, H) ::ₘ {(1 / (a : ℝ), H - 1 / a)}) := fun R => by
        simpa using Move.place a (by linarith) haH R
      have h3 := hm.add h2 hd
      rw [hu] at h3
      convert h3 using 1
      · rw [Multiset.card_cons, Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
      · rw [hmap, Multiset.map_cons]; simp only [← Multiset.singleton_add]; abel

/-- Cut strips from columns of width `v`. It works as long as the total height is larger by one strip per column. -/
theorem FMove.columns {v t : ℝ} (hs : Multiset ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h ≤ t) :
    ∀ Y : Multiset ℝ, (∀ y ∈ Y, 0 ≤ y) → Y ≠ 0 → hs.sum + Y.card * t ≤ Y.sum →
      ∃ Y' : Multiset ℝ, Y'.card = Y.card ∧ (∀ y ∈ Y', 0 ≤ y) ∧ Y'.sum = Y.sum - hs.sum ∧
        FMove (Y.map fun y => (v, y)) ∅ (Y'.map (fun y => (v, y)) + hs.map fun h => (v, h)) := by
  induction hs using Multiset.induction_on with
  | empty => intro Y hY _ _; exact ⟨Y, rfl, hY, by simp, by simpa using FMove.refl _⟩
  | cons h hs ih =>
    intro Y hY hne hsum
    rw [Multiset.sum_cons] at hsum
    have h1 := hh h (Multiset.mem_cons_self _ _)
    have hsn : 0 ≤ hs.sum := Multiset.sum_nonneg fun x hx => (hh x (Multiset.mem_cons_of_mem hx)).1
    obtain ⟨y, hy, hty⟩ : ∃ y ∈ Y, t ≤ y := by
      by_contra hcon
      push Not at hcon
      have := Multiset.sum_lt_sum_of_nonempty (s := Y) (f := fun y => y) (g := fun _ => t) hne hcon
      simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at this
      linarith [h1.1]
    obtain ⟨Z, rfl⟩ := Multiset.exists_cons_of_mem hy
    obtain ⟨Y', c1, c2, c3, c4⟩ := ih (fun x hx => hh x (Multiset.mem_cons_of_mem hx)) ((y - h) ::ₘ Z)
      (by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · linarith [h1.2]
        · exact hY x (Multiset.mem_cons_of_mem hx))
      (Multiset.cons_ne_zero) (by
        simp only [Multiset.sum_cons, Multiset.card_cons] at hsum ⊢; linarith)
    refine ⟨Y', by simpa using c1, c2, by rw [c3]; simp only [Multiset.sum_cons]; ring, ?_⟩
    have k1 : FMove {(v, (y - h) + h)} ∅ {(v, y - h), (v, h)} := FMove.cut_snd (by linarith [h1.2]) h1.1
    rw [sub_add_cancel] at k1
    have k2 := k1.frame (Z.map fun y => (v, y))
    have k3 := c4.frame {(v, h)}
    have k4 := FMove.trans_empty (T := (((y - h) ::ₘ Z).map fun y => (v, y)) + {(v, h)}) (by
      convert k2 using 1
      rw [Multiset.map_cons, Multiset.insert_eq_cons]; simp only [← Multiset.singleton_add]
      ac_rfl) k3
    convert k4 using 1
    · rw [Multiset.map_cons, Multiset.singleton_add]
    · rw [Multiset.map_cons, ← Multiset.singleton_add]; ac_rfl

/-- Halve the width of all columns. -/
theorem FMove.halve {v : ℝ} (hv : 0 ≤ v) (Y : Multiset ℝ) :
    FMove (Y.map fun y => (2 * v, y)) ∅ ((Y + Y).map fun y => (v, y)) := by
  induction Y using Multiset.induction_on with
  | empty => simpa using FMove.refl 0
  | cons y Y ih =>
    have h1 : FMove {(v + v, y)} ∅ {(v, y), (v, y)} := FMove.cut_fst hv hv
    have h2 := h1.add ih (disjoint_empty_left _)
    convert h2 using 1
    · simp [two_mul]
    · simp
    · rw [Multiset.map_add, Multiset.map_add, Multiset.map_cons, Multiset.insert_eq_cons]; simp only [← Multiset.singleton_add]
      ac_rfl

end MeirMoser
