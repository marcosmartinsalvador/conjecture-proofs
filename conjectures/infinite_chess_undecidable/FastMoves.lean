import conjectures.infinite_chess_undecidable.FastRay

namespace InfiniteChess
namespace Rays

theorem not_eq_false' {b : Bool} : Bool.not b = !b := rfl

/-- The first part of the test: no knight and no pawn attacks the king, and the border is full. -/
theorem guard_spec {w k : ℕ} (hk : Inner 2 k) (h1 : Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft HB (4 * k)) 260) = 0)
    (h2 : Nat.beq (Nat.land (Nat.shiftRight w (Nat.sub (4 * k) 132)) 15) 9 = false)
    (h3 : Nat.beq (nb (Nat.shiftRight w (Nat.sub (4 * k) 132)) 8) 9 = false) :
    (∀ D ∈ hops, cell w (stp D k) ≠ 10) ∧ ∀ D ∈ low, cell w (stp D k) ≠ 9 := by
  constructor
  · intro D hD h
    have h4 := t_and (tens w) (Nat.shiftRight (Nat.shiftLeft HB (4 * k)) 260) (4 * stp D k)
    have h5 : stp D k < 1024 := by
      unfold Inner at hk
      have h3 : ∀ D ∈ hops, (D.1 ≤ 65 ∧ D.2 ≤ 65) := by decide
      have := h3 D hD
      unfold stp; omega
    rw [h1, t_tens, decide_eq_true ⟨h5, h⟩, (hop_iff hk).2 ⟨D, hD, rfl⟩] at h4
    simp at h4
  · have hk' := hk
    unfold Inner at hk'
    have e1 : Nat.land (Nat.shiftRight w (Nat.sub (4 * k) 132)) 15 = cell w (k - 33) := by
      rw [← nb_eq, show 4 * (k - 33) = Nat.sub (4 * k) 132 by change _ = 4 * k - 132; omega]; rfl
    have e2 : nb (Nat.shiftRight w (Nat.sub (4 * k) 132)) 8 = cell w (k - 31) := by
      rw [← nb_eq, show 4 * (k - 31) = Nat.sub (4 * k) 132 + 8 by change _ = 4 * k - 132 + 8; omega]
      unfold nb
      change ((w >>> _) >>> 8) &&& 15 = (w >>> _) &&& 15
      rw [← Nat.shiftRight_add]
    rw [e1, beq_eq, decide_eq_false_iff_not] at h2
    rw [e2, beq_eq, decide_eq_false_iff_not] at h3
    intro D hD
    simp only [low, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · simpa [stp] using h2
    · simpa [stp] using h3

/-- What is asked of the first piece, seen from the king. -/
def Seen (L : Lines) (st : St) (l : ℕ) (D : Dir) (A : List St) : Prop :=
  D ∈ dirs → ∀ j, l = 4 * j → 8 ≤ cell st.w j → sees L st.w st.a st.b (4 * j) D = false ∧
    (cell st.w j = 8 → exitQ st (lineOf L j D) ⊆ A) ∧ (8 < cell st.w j → disc L st j D ⊆ A)

theorem Seen.mono {L : Lines} {st : St} (l : ℕ) (D : Dir) (A B : List St) (h : A ⊆ B) (h1 : Seen L st l D A) : Seen L st l D B :=
  fun hD j hj hc => by
    obtain ⟨h2, h3, h4⟩ := h1 hD j hj hc
    exact ⟨h2, fun h5 => List.Subset.trans (h3 h5) h, fun h5 => List.Subset.trans (h4 h5) h⟩

theorem seen_step {L : Lines} {w k a b u : ℕ} (hw : Full w) (l : ℕ) (D : Dir) (r : List St) :
    bad ∈ (bi (Nat.beq (nb w l) 8) (bi (Nat.beq (lnF L l D) 0) [bad] (bi (Nat.beq (lnF L l D) a) [bad]
        (bi (Nat.beq (lnF L l D) b) [bad] (exitQ ⟨w, k, a, b, u⟩ (lnF L l D) ++ r))))
      (bi (Nat.beq (nb w l) 13) [bad] (bi (bt I3 (Nat.div l 4)) (bi (look1 L w (occ w) (high8 w) a b l D)
        (disc L ⟨w, k, a, b, u⟩ (Nat.div l 4) D ++ r) r) [bad]))) ∨
    (r ⊆ (bi (Nat.beq (nb w l) 8) (bi (Nat.beq (lnF L l D) 0) [bad] (bi (Nat.beq (lnF L l D) a) [bad]
        (bi (Nat.beq (lnF L l D) b) [bad] (exitQ ⟨w, k, a, b, u⟩ (lnF L l D) ++ r))))
      (bi (Nat.beq (nb w l) 13) [bad] (bi (bt I3 (Nat.div l 4)) (bi (look1 L w (occ w) (high8 w) a b l D)
        (disc L ⟨w, k, a, b, u⟩ (Nat.div l 4) D ++ r) r) [bad]))) ∧
     Seen L ⟨w, k, a, b, u⟩ l D (bi (Nat.beq (nb w l) 8) (bi (Nat.beq (lnF L l D) 0) [bad] (bi (Nat.beq (lnF L l D) a) [bad]
        (bi (Nat.beq (lnF L l D) b) [bad] (exitQ ⟨w, k, a, b, u⟩ (lnF L l D) ++ r))))
      (bi (Nat.beq (nb w l) 13) [bad] (bi (bt I3 (Nat.div l 4)) (bi (look1 L w (occ w) (high8 w) a b l D)
        (disc L ⟨w, k, a, b, u⟩ (Nat.div l 4) D ++ r) r) [bad])))) := by
  simp only [bi_eq]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact Or.inl (List.mem_singleton.2 rfl)
  · exact Or.inl (List.mem_singleton.2 rfl)
  · exact Or.inl (List.mem_singleton.2 rfl)
  · refine Or.inr ⟨List.subset_append_right _ _, ?_⟩
    rintro hD j rfl hc
    rw [nb_eq, beq_eq, decide_eq_true_eq] at h1
    refine ⟨?_, fun _ => ?_, fun h5 => by simp only at h5; omega⟩
    · unfold sees
      simp only [fc, nb_eq, bi_eq, h1]
      simp [h2, h3, h4, beq_eq]
    · rw [lnF_eq]; exact List.subset_append_left _ _
  · exact Or.inl (List.mem_singleton.2 rfl)
  · refine Or.inr ⟨List.subset_append_right _ _, ?_⟩
    rintro hD j rfl hc
    rw [nb_eq, beq_eq, decide_eq_true_eq] at h1 h5
    refine ⟨?_, fun h8 => absurd h8 h1, fun _ => ?_⟩
    · unfold sees
      simp only [fc, nb_eq, bi_eq, beq_eq, h1, h5]; simp
    · rw [show Nat.div (4 * j) 4 = j from Nat.mul_div_cancel_left j (by norm_num)]; exact List.subset_append_left _ _
  · refine Or.inr ⟨List.Subset.refl _, ?_⟩
    rintro hD j rfl hc
    rw [nb_eq, beq_eq, decide_eq_true_eq] at h1 h5
    rw [show Nat.div (4 * j) 4 = j from Nat.mul_div_cancel_left j (by norm_num)] at h6
    have h8 := I3_spec h6
    refine ⟨?_, fun h8 => absurd h8 h1, fun _ => ?_⟩
    · unfold sees
      simp only [fc, nb_eq, bi_eq, beq_eq, h1, h5]; simp
    · unfold disc
      rw [if_neg (not_not.2 h8), if_neg]
      · exact List.nil_subset _
      · intro h9
        exact h7 (look1_of (st := ⟨w, k, a, b, u⟩) hw hD (by unfold Inner at h8 ⊢; omega) h9)
  · exact Or.inl (List.mem_singleton.2 rfl)

/-- **The fast list of checks holds all of them**, or it holds `bad`. -/
theorem movesF_sound (L : Lines) (w k a b u : ℕ) : bad ∈ movesF L w k a b u ∨
    (att L ⟨w, k, a, b, u⟩ true = false ∧ moves L ⟨w, k, a, b, u⟩ ⊆ movesF L w k a b u) := by
  unfold movesF
  simp only [fc]
  rw [show Nat.mul 4 k = 4 * k from rfl, bi_eq]
  split_ifs with g
  swap
  · exact Or.inl (List.mem_singleton.2 rfl)
  simp only [an_eq, Bool.and_eq_true] at g
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have hw := full_of g1
  have hk := I5_spec g2
  have hk1 : Inner 1 k := by unfold Inner at hk ⊢; omega
  have hk2 : Inner 2 k := by unfold Inner at hk ⊢; omega
  rw [beq_eq, decide_eq_true_eq] at g3
  obtain ⟨k1, k2⟩ := guard_spec hk2 g3 (by simpa using g4) (by simpa using g5)
  rw [bi_eq]
  split_ifs with g6
  swap
  · exact Or.inl (List.mem_singleton.2 rfl)
  rw [beq_eq, decide_eq_true_eq] at g6
  have lo : ∀ t, (Nat.xor (high8 w) O1).testBit (4 * t) = decide (t < 1024 ∧ cell w t < 8) := by
    intro t
    rw [t_xor, t_high8, t_O1]
    by_cases h1 : t < 1024 <;> by_cases h2 : 8 ≤ cell w t <;> simp [h1, h2] <;> omega
  -- pawns
  have H0 := (pawnF_mem (w := w) (k := k) (a := a) (b := b) (u := u) hk []).2
  generalize pawnF w k a b u (4 * k) [] = R0 at H0 ⊢
  -- knights
  have H1 : bad ∈ bi (Nat.beq (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft TB (4 * k)) 520)) 0) R0
      (bits (fun t r => bits (fun s r => List.cons ⟨putF (putF w s 0) t 10, k, a, b, u⟩ r)
        (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft HB t) 260)) r)
          (Nat.land (Nat.xor (high8 w) O1) (Nat.shiftRight (Nat.shiftLeft HB (4 * k)) 260)) R0) ∨
      (R0 ⊆ bi (Nat.beq (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft TB (4 * k)) 520)) 0) R0
      (bits (fun t r => bits (fun s r => List.cons ⟨putF (putF w s 0) t 10, k, a, b, u⟩ r)
        (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft HB t) 260)) r)
          (Nat.land (Nat.xor (high8 w) O1) (Nat.shiftRight (Nat.shiftLeft HB (4 * k)) 260)) R0) ∧
        knightM ⟨w, k, a, b, u⟩ ⊆ bi (Nat.beq (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft TB (4 * k)) 520)) 0) R0
      (bits (fun t r => bits (fun s r => List.cons ⟨putF (putF w s 0) t 10, k, a, b, u⟩ r)
        (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft HB t) 260)) r)
          (Nat.land (Nat.xor (high8 w) O1) (Nat.shiftRight (Nat.shiftLeft HB (4 * k)) 260)) R0)) := by
    have hop2 : ∀ D ∈ hops, Inner 2 (stp D k) := by
      unfold Inner at hk ⊢
      intro D hD
      simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [stp] <;> omega
    have hop0 : ∀ i, Inner 2 i → ∀ D ∈ hops, stp D i < 1024 := by
      unfold Inner
      intro i hi D hD
      simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [stp] <;> omega
    rw [bi_eq]
    split_ifs with h1
    · refine Or.inr ⟨List.Subset.refl _, fun x hx => ?_⟩
      exfalso
      rw [beq_eq, decide_eq_true_eq] at h1
      unfold knightM at hx
      rw [List.mem_flatMap] at hx
      obtain ⟨D, hD, hx⟩ := hx
      split_ifs at hx
      · rw [List.mem_flatMap] at hx
        obtain ⟨E, hE, hx⟩ := hx
        split_ifs at hx with h2
        · have h3 := t_and (tens w) (Nat.shiftRight (Nat.shiftLeft TB (4 * k)) 520) (4 * stp E (stp D k))
          rw [h1, two_hop hk hD hE, t_tens, decide_eq_true ⟨hop0 _ (hop2 D hD) E hE, h2⟩] at h3
          simp at h3
        · simp at hx
      · simp at hx
    · rcases bits_mem (f := fun t r => bits (fun s r => List.cons ⟨putF (putF w s 0) t 10, k, a, b, u⟩ r)
        (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft HB t) 260)) r)
        (G := fun t A => ∀ s, (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft HB t) 260)).testBit s = true →
          (⟨putF (putF w s 0) t 10, k, a, b, u⟩ : St) ∈ A) (fun _ _ _ h1 h2 s hs => h1 (h2 s hs)) (r := R0)
        (fun t r => bits_cons (g := fun s => ⟨putF (putF w s 0) t 10, k, a, b, u⟩) _)
        (Nat.land (Nat.xor (high8 w) O1) (Nat.shiftRight (Nat.shiftLeft HB (4 * k)) 260)) with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · refine Or.inr ⟨h2, fun x hx => ?_⟩
        unfold knightM at hx
        rw [List.mem_flatMap] at hx
        obtain ⟨D, hD, hx⟩ := hx
        split_ifs at hx with h5
        · rw [List.mem_flatMap] at hx
          obtain ⟨E, hE, hx⟩ := hx
          split_ifs at hx with h4
          · rw [List.mem_singleton] at hx
            have h6 := h3 (4 * stp D k) (by rw [t_and, lo, (hop_iff hk2).2 ⟨D, hD, rfl⟩, decide_eq_true ⟨hop0 k hk2 D hD, h5⟩]; rfl)
              (4 * stp E (stp D k)) (by
                rw [t_and, t_tens, (hop_iff (hop2 D hD)).2 ⟨E, hE, rfl⟩, decide_eq_true ⟨hop0 _ (hop2 D hD) E hE, h4⟩]; rfl)
            rw [putF_eq, putF_eq] at h6
            rw [hx]; exact h6
          · simp at hx
        · simp at hx
  generalize bi (Nat.beq (Nat.land (tens w) (Nat.shiftRight (Nat.shiftLeft TB (4 * k)) 520)) 0) R0 _ = R1 at H1 ⊢
  -- queens
  have H2 := bits_cons (g := fun l => (⟨putF (liftF w b) l 13, k, a, Nat.add 100 (Nat.div l 4), bi (Nat.beq u 0) 2 3⟩ : St)) (r := R1)
    (Nat.land (Nat.land (allR (occ w) (4 * k)) (Nat.xor (high8 w) O1)) (qR (occ w) w b L))
  generalize bits (fun l r => List.cons (⟨putF (liftF w b) l 13, k, a, Nat.add 100 (Nat.div l 4), bi (Nat.beq u 0) 2 3⟩ : St) r) _ R1 = R2 at H2 ⊢
  have H3 := bits_cons (g := fun l => (⟨putF (liftF w a) l 13, k, Nat.add 100 (Nat.div l 4), b, bi (Nat.beq u 0) 1 3⟩ : St)) (r := R2)
    (Nat.land (Nat.land (allR (occ w) (4 * k)) (Nat.xor (high8 w) O1)) (qR (occ w) w a L))
  generalize bits (fun l r => List.cons (⟨putF (liftF w a) l 13, k, Nat.add 100 (Nat.div l 4), b, bi (Nat.beq u 0) 1 3⟩ : St) r) _ R2 = R3 at H3 ⊢
  -- pieces that look at the king
  have H4 : ∀ R4, R4 = bi (Nat.beq (Nat.land (allR (occ w) (4 * k)) (high8 w)) 0) R3 (fst8 (occ w) (high8 w) (4 * k) (fun l D r =>
          (bi (Nat.beq (nb w l) 8) (bi (Nat.beq (lnF L l D) 0) [bad] (bi (Nat.beq (lnF L l D) a) [bad] (bi (Nat.beq (lnF L l D) b) [bad]
            (exitQ ⟨w, k, a, b, u⟩ (lnF L l D) ++ r))))
          (bi (Nat.beq (nb w l) 13) [bad] (bi (bt I3 (Nat.div l 4)) (bi (look1 L w (occ w) (high8 w) a b l D)
            (disc L ⟨w, k, a, b, u⟩ (Nat.div l 4) D ++ r) r) [bad])))) R3) →
      bad ∈ R4 ∨ (R3 ⊆ R4 ∧ ∀ D ∈ dirs, ∀ q, (ray (occ w) (4 * k) D).testBit q = true → (high8 w).testBit q = true →
        Seen L ⟨w, k, a, b, u⟩ q D R4) := by
    rintro R4 rfl
    rw [bi_eq]
    split_ifs with h1
    · refine Or.inr ⟨List.Subset.refl _, fun D hD q h2 h3 => ?_⟩
      exfalso
      rw [beq_eq, decide_eq_true_eq] at h1
      have h4 := t_and (allR (occ w) (4 * k)) (high8 w) q
      rw [h1, h3, (t_allR _ _ _).2 ⟨D, hD, h2⟩] at h4
      simp at h4
    · exact fst8_mem Seen.mono fun l D r => seen_step hw l D r
  specialize H4 _ rfl
  generalize bi (Nat.beq (Nat.land (allR (occ w) (4 * k)) (high8 w)) 0) R3 _ = R4 at H4 ⊢
  rcases H4 with H4 | ⟨H4, I4⟩
  · exact Or.inl H4
  rcases H3 with H3 | ⟨H3, I3⟩
  · exact Or.inl (H4 H3)
  rcases H2 with H2 | ⟨H2, I2⟩
  · exact Or.inl (H4 (H3 H2))
  rcases H1 with H1 | ⟨H1, I1⟩
  · exact Or.inl (H4 (H3 (H2 H1)))
  right
  constructor
  · unfold att
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false, List.any_eq_false]
    refine ⟨fun D hD h => ?_, fun D hD => by simpa using k1 D hD, fun D hD => by simpa using k2 D hD⟩
    obtain ⟨j, h1, h2, h3⟩ := sees_bit hw hD hk1 h
    have h4 := (I4 D hD _ h1 h2 hD j rfl (of_decide_eq_true ((t_high8 w j).symm.trans h2)).2).1
    simp only at h3 h4
    rw [h4] at h3; simp at h3
  · intro x hx
    unfold moves at hx
    rw [if_pos hk, List.mem_append, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | hx | ⟨D, hD, hx⟩
    · exact H4 (H3 (H2 (I1 hx)))
    · exact H4 (H3 (H2 (H1 (H0 hx))))
    · obtain ⟨t, m, ht, h1, h2⟩ := look_way hw hD hk1 hx
      have h3 := (ray_iff hD hk.lt).2 ⟨m, h1⟩
      have h4 : cell w t < 8 → (Nat.land (allR (occ w) (4 * k)) (Nat.xor (high8 w) O1)).testBit (4 * t) = true := by
        intro h4
        rw [t_and, lo, decide_eq_true ⟨ht, h4⟩, (t_allR _ _ _).2 ⟨D, hD, h3⟩]; rfl
      have h5 : cell w t < 8 → Inner 1 t := by
        intro h5
        by_contra h6
        have h7 := t_and (Nat.land (allR (occ w) (4 * k)) (Nat.xor (high8 w) O1)) BD (4 * t)
        rw [g6, h4 h5, t_BD ht h6] at h7
        simp at h7
      rcases h2 with ⟨h6, -, h7⟩ | ⟨h6, h7⟩ | ⟨h6, h7⟩ | ⟨h6, h8, h7⟩
      · unfold land at h7
        rw [List.mem_append, List.mem_ite_nil_right, List.mem_ite_nil_right, List.mem_singleton, List.mem_singleton] at h7
        rcases h7 with ⟨h8, h7⟩ | ⟨h8, h7⟩
        · have h9 := I3 (4 * t) (by rw [t_and, h4 h6, q_bit hw (h5 h6) h8.1 h8.2]; rfl)
          rw [putF_eq, liftF_eq, show Nat.div (4 * t) 4 = t from Nat.mul_div_cancel_left t (by norm_num), bi_eq, beq_eq] at h9
          simp only [decide_eq_true_eq] at h9
          rw [h7]; exact H4 h9
        · have h9 := I2 (4 * t) (by rw [t_and, h4 h6, q_bit hw (h5 h6) h8.1 h8.2]; rfl)
          rw [putF_eq, liftF_eq, show Nat.div (4 * t) 4 = t from Nat.mul_div_cancel_left t (by norm_num), bi_eq, beq_eq] at h9
          simp only [decide_eq_true_eq] at h9
          rw [h7]; exact H4 (H3 h9)
      · exact absurd (h5 h6) h7
      · have h6' : cell w t = 8 := h6
        exact (I4 D hD _ h3 (by rw [t_high8]; exact decide_eq_true ⟨ht, by omega⟩) hD t rfl (by simp only; omega)).2.1 h6 h7
      · have h6' : 8 < cell w t := h6
        exact (I4 D hD _ h3 (by rw [t_high8]; exact decide_eq_true ⟨ht, by omega⟩) hD t rfl (by simp only; omega)).2.2 h6 h7

end Rays
end InfiniteChess
