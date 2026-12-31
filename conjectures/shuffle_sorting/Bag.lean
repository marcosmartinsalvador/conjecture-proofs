import conjectures.shuffle_sorting.NumB

/-! What happens in one bag in one step: a few wires go up, the others are split in equal parts. -/

namespace ShuffleSort

open Finset

/-- The rules for one bag. `none` means up, `some e` means down to child `e`. -/
structure BagStep (K B U s E : ℕ) {P : Type} [Fintype P] (G : (P → Bool) → P → Bool) (dest : P → Option ℕ) : Prop where
  net : Net K 4 G
  up : #{w | dest w = none} = U
  down : ∀ e < B, #{w | dest w = some e} = s
  lt : ∀ w e, dest w = some e → e < B
  ones : ∀ y, on y * B ^ 2 ≤ E → #{w | G y w = true ∧ dest w ≠ none} * B ^ 6 ≤ on y
  zeros : ∀ y, zr y * B ^ 2 ≤ E → #{w | G y w = false ∧ dest w ≠ none} * B ^ 6 ≤ zr y
  split : ∃ err, err * B ^ 7 ≤ 3 * s ∧ ∀ c ≤ B, ∀ y, #{w | G y w = true ∧ (dest w).any (fun e => decide (e < c)) = true} ≤ err + U + (c * s - zr y) ∧
    #{w | G y w = false ∧ (dest w).any (fun e => decide (c ≤ e)) = true} ≤ err + (zr y - c * s)

lemma on_comp {W W' : Type*} [Fintype W] [Fintype W'] (e : W ≃ W') (x : W' → Bool) : on (x ∘ e) = on x := by
  unfold on; exact card_equiv e fun w => by simp

lemma BagStep.conj {K B U s E : ℕ} {P P' : Type} [Fintype P] [Fintype P'] {G : (P → Bool) → P → Bool} {dest : P → Option ℕ}
    (h : BagStep K B U s E G dest) (i : P' ≃ P) : BagStep K B U s E (fun y => G (y ∘ i.symm) ∘ i) (dest ∘ i) where
  net := h.net.conj i
  up := by rw [← h.up]; exact card_equiv i fun w => by simp
  down := fun e he => by rw [← h.down e he]; exact card_equiv i fun w => by simp
  lt := fun w e => h.lt (i w) e
  ones := fun y hy => by
    have h1 : on (y ∘ i.symm) = on y := on_comp i.symm y
    have := h.ones (y ∘ i.symm) (by rw [h1]; exact hy)
    rw [h1] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; exact card_equiv i fun w => by simp
  zeros := fun y hy => by
    have h1 : zr (y ∘ i.symm) = zr y := zr_comp i.symm y
    have := h.zeros (y ∘ i.symm) (by rw [h1]; exact hy)
    rw [h1] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; exact card_equiv i fun w => by simp
  split := by
    obtain ⟨err, h1, h2⟩ := h.split
    refine ⟨err, h1, fun c hc y => ?_⟩
    have h3 : zr (y ∘ i.symm) = zr y := zr_comp i.symm y
    have := h2 c hc (y ∘ i.symm)
    rw [h3] at this
    constructor
    · refine le_trans (le_of_eq ?_) this.1; exact card_equiv i fun w => by simp
    · refine le_trans (le_of_eq ?_) this.2; exact card_equiv i fun w => by simp

/-- A small bag goes up as a whole. -/
lemma bag_small {K B E : ℕ} {P : Type} [Fintype P] (h : 2 ^ K ∣ Fintype.card P) :
    BagStep K B (Fintype.card P) 0 E (id : (P → Bool) → P → Bool) (fun _ => none) where
  net := Net.nil.pad h 4 (by norm_num)
  up := by simp
  down := fun e _ => by simp
  lt := fun w e he => by simp at he
  ones := fun y _ => by simp
  zeros := fun y _ => by simp
  split := ⟨0, by simp, fun c _ y => by simp⟩

/-- The root sends nothing up. -/
lemma bag_root {β K s : ℕ} (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K) {P : Type} [Fintype P] (h : 2 ^ K ∣ Fintype.card P)
    (h0 : 0 < Fintype.card P) (hs : 2 ^ β * s = Fintype.card P) :
    ∃ G dest, BagStep K (2 ^ β) 0 s 0 (P := P) G dest := by
  classical
  obtain ⟨M, hM⟩ := h
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hM; omega
    · exact h
  obtain ⟨F, hF, part, h1, h2, err, h3, h4⟩ := gadgetB (Fin M) β K s hβ hK (by simpa using hM0) (by rw [hs, hM]; simp [mul_comm])
  have hW : 2 ^ K ∣ Fintype.card (Fin M × V K) := by simp
  have key : BagStep K (2 ^ β) 0 s 0 F (fun w => some (part w)) :=
    { net := hF.pad hW 4 (by norm_num)
      up := by simp
      down := fun e he => by simpa using h2 e he
      lt := fun w e he => by simp only [Option.some.injEq] at he; rw [← he]; exact h1 w
      ones := fun y hy => by
        have h5 : on y = 0 := by
          rcases Nat.eq_zero_or_pos (on y) with h | h
          · exact h
          · have : 0 < on y * (2 ^ β) ^ 2 := by positivity
            omega
        have h6 := hF.on y
        rw [h5, on, card_eq_zero, filter_eq_empty_iff] at h6
        rw [h5, Nat.le_zero, mul_eq_zero, card_eq_zero, filter_eq_empty_iff]
        exact Or.inl fun w hw h => h6 hw h.1
      zeros := fun y hy => by
        have h5 : zr y = 0 := by
          rcases Nat.eq_zero_or_pos (zr y) with h | h
          · exact h
          · have : 0 < zr y * (2 ^ β) ^ 2 := by positivity
            omega
        have h6 := hF.zr y
        rw [h5, zr, card_eq_zero, filter_eq_empty_iff] at h6
        rw [h5, Nat.le_zero, mul_eq_zero, card_eq_zero, filter_eq_empty_iff]
        exact Or.inl fun w hw h => h6 hw h.1
      split := ⟨err, h3, fun c hc y => by
        have := h4 c hc y
        constructor
        · refine le_trans (le_of_eq ?_) (this.1.trans (by omega))
          congr 1
        · refine le_trans (le_of_eq ?_) this.2
          congr 1⟩ }
  exact ⟨_, _, key.conj (Fintype.equivOfCardEq (by rw [hM]; simp [mul_comm]))⟩

/-- A large bag. -/
lemma bag_big {β K s M E : ℕ} (hβ : 50 ≤ β) (hK : (2 ^ β) ^ 150 ≤ K) {P : Type} [Fintype P] (hM : Fintype.card P = M * 2 ^ K)
    (hn : M * 2 ^ K ≤ 2 ^ (1000 * K)) (hE0 : 0 < E) (hE1 : 2 * E < M) (hE2 : M ≤ (2 ^ β) ^ 8 * E) (hs : 2 ^ β * s = (M - 2 * E) * 2 ^ K) :
    ∃ G dest, BagStep K (2 ^ β) (2 * E * 2 ^ K) s (E * 2 ^ K) (P := P) G dest := by
  classical
  obtain ⟨F1, hF1, up, hup, h1⟩ := gadgetA (Fin M) β K E hβ hK (by simpa using hn) (by simp; omega) hE0 (by simpa using hE2)
  obtain ⟨F2, hF2, part, hp1, hp2, err, hp3, hp4⟩ := gadgetB (Fin (M - 2 * E)) β K s hβ hK (by simp; omega) (by simpa using hs)
  let W := Fin M × V K
  have hW : 2 ^ K ∣ Fintype.card W := by simp [W]
  have cW : Fintype.card W = M * 2 ^ K := by simp [W]
  let bag : W → Bool := fun w => decide (w ∈ up)
  have c1 : Fintype.card {w : W // bag w = true} = 2 * E * 2 ^ K := by
    rw [Fintype.card_subtype, ← hup]; congr 1; ext w; simp [bag]
  have c2 : Fintype.card {w : W // bag w = false} = (M - 2 * E) * 2 ^ K := by
    have h2 : Fintype.card {w : W // bag w = false} = #upᶜ := by
      rw [Fintype.card_subtype]; congr 1; ext w; simp [bag]
    rw [h2, card_compl, hup, cW, Nat.sub_mul]
  let i : {w : W // bag w = false} ≃ Fin (M - 2 * E) × V K := Fintype.equivOfCardEq (by rw [c2]; simp)
  let G2 : (v : Bool) → ({w // bag w = v} → Bool) → {w // bag w = v} → Bool := fun v => match v with
    | true => id
    | false => fun x => F2 (x ∘ i.symm) ∘ i
  have hG2 : ∀ v, Net K 2 (G2 v) := by
    rintro (_ | _)
    · exact hF2.conj i
    · exact Net.nil.pad (by rw [c1]; exact dvd_mul_left _ _) 2 (by norm_num)
  let H := glue bag G2
  have hH : Net K 2 H := Net.glue bag G2 hG2
  let dest : W → Option ℕ := fun w => if h : bag w = false then some (part (i ⟨w, h⟩)) else none
  have dest_none : ∀ w, dest w = none ↔ w ∈ up := by
    intro w; by_cases h : w ∈ up <;> simp [dest, bag, h]
  have dest_some : ∀ (u : {w : W // bag w = false}), dest u.1 = some (part (i u)) := by
    intro u; simp only [dest]; rw [dite_eq_left u.2]
  -- the middle part, seen through `i`
  have mid : ∀ (y : W → Bool) (q : Bool → ℕ → Bool), #{w | (dest w).any (q (H y w)) = true} =
      #{u : Fin (M - 2 * E) × V K | q (F2 (fun u => y (i.symm u).1) u) (part u) = true} := by
    intro y q
    symm
    refine card_bij (fun u _ => (i.symm u).1) (fun u hu => ?_) (fun u _ v _ h => i.symm.injective (Subtype.ext h)) (fun w hw => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [Option.any_eq_true]
      refine ⟨_, dest_some _, ?_⟩
      have : H y (i.symm u).1 = F2 (fun u => y (i.symm u).1) u := by
        have := glue_apply bag G2 y false (i.symm u)
        change H y (i.symm u).1 = F2 _ (i (i.symm u)) at this
        rw [this, Equiv.apply_symm_apply]; rfl
      rw [this, Equiv.apply_symm_apply]; exact hu
    · simp only [mem_filter, mem_univ, true_and, Option.any_eq_true] at hw
      obtain ⟨e, he, hq⟩ := hw
      have hb : bag w = false := by
        by_contra hcon
        simp only [dest] at he
        rw [dite_eq_right hcon] at he
        simp at he
      refine ⟨i ⟨w, hb⟩, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      have h2 := dest_some ⟨w, hb⟩
      rw [he, Option.some.injEq] at h2
      rw [← h2]
      have := glue_apply bag G2 y false ⟨w, hb⟩
      change H y w = F2 _ (i ⟨w, hb⟩) at this
      rw [this] at hq; exact hq
  -- the zeros and ones that are not up
  have hdown : ∀ (y : W → Bool) b, #{w | H y w = b ∧ dest w ≠ none} = #{w | y w = b ∧ w ∉ up} := by
    intro y b
    let z : Fin (M - 2 * E) × V K → Bool := fun u => y (i.symm u).1
    have e1 : #{w | H y w = b ∧ dest w ≠ none} = #{u | F2 z u = b} := by
      refine Eq.trans ?_ ((mid y (fun a _ => a == b)).trans (by simp only [beq_iff_eq]; rfl))
      congr 1; ext w
      simp only [mem_filter, mem_univ, true_and, Option.ne_none_iff_exists', Option.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h, e, he⟩; exact ⟨e, he, h⟩
      · rintro ⟨e, he, h⟩; exact ⟨h, e, he⟩
    have e2 : #{u | F2 z u = b} = #{u | z u = b} := by
      cases b
      · exact hF2.zr z
      · exact hF2.on z
    refine (e1.trans e2).trans ?_
    refine card_bij (fun u _ => (i.symm u).1) (fun u hu => ?_) (fun u _ v _ h => i.symm.injective (Subtype.ext h)) (fun w hw => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      refine ⟨hu, ?_⟩
      have := (i.symm u).2
      simpa [bag] using this
    · simp only [mem_filter, mem_univ, true_and] at hw
      refine ⟨i ⟨w, by simp [bag, hw.2]⟩, ?_, by simp⟩
      simp [z, hw.1]
  have hzmid : ∀ y : W → Bool, zr (fun u : Fin (M - 2 * E) × V K => y (i.symm u).1) ≤ zr y ∧
      zr y ≤ zr (fun u : Fin (M - 2 * E) × V K => y (i.symm u).1) + 2 * E * 2 ^ K := by
    intro y
    refine ⟨zr_restrict _ (fun u v h => i.symm.injective (Subtype.ext h)) y, ?_⟩
    have e1 : zr (fun u : Fin (M - 2 * E) × V K => y (i.symm u).1) = #{w | y w = false ∧ w ∉ up} := by
      rw [← hdown y false, ← hF2.zr]
      refine Eq.symm (Eq.trans ?_ ((mid y (fun a _ => a == false)).trans (by simp only [beq_iff_eq]; rfl)))
      congr 1; ext w
      simp only [mem_filter, mem_univ, true_and, Option.ne_none_iff_exists', Option.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h, e, he⟩; exact ⟨e, he, h⟩
      · rintro ⟨e, he, h⟩; exact ⟨h, e, he⟩
    rw [e1, ← hup]
    refine le_trans (card_le_card fun w hw => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
    by_cases h : w ∈ up <;> simp [h, hw]
  have key : BagStep K (2 ^ β) (2 * E * 2 ^ K) s (E * 2 ^ K) (H ∘ F1) dest :=
    { net := hF1.comp hH
      up := by rw [← hup]; congr 1; ext w; simp [dest_none]
      down := fun e he => by
        rw [← hp2 e he]
        refine Eq.trans ?_ ((mid (fun _ => true) (fun _ e' => e' == e)).trans (by simp only [beq_iff_eq]))
        congr 1; ext w; simp [Option.any_eq_true]
      lt := fun w e he => by
        by_cases h : bag w = false
        · have := dest_some ⟨w, h⟩
          rw [he, Option.some.injEq] at this
          rw [this]; exact hp1 _
        · simp only [dest] at he; rw [dite_eq_right h] at he; simp at he
      ones := fun y hy => by
        have := (h1 y).2 hy
        simp only [Function.comp]
        rw [hdown (F1 y) true]; exact this
      zeros := fun y hy => by
        have := (h1 y).1 hy
        simp only [Function.comp]
        rw [hdown (F1 y) false]; exact this
      split := ⟨err, hp3, fun c hc y => by
        have h5 := hp4 c hc (fun u => F1 y (i.symm u).1)
        have h6 := hzmid (F1 y)
        rw [hF1.zr] at h6
        constructor
        · have e1 := mid (F1 y) (fun a e => a && decide (e < c))
          refine le_trans (le_of_eq ?_) ((le_of_eq (e1.trans (by simp only [Bool.and_eq_true, decide_eq_true_eq]))).trans (h5.1.trans (by omega)))
          congr 1; ext w
          simp only [mem_filter, mem_univ, true_and, Function.comp, Option.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨h, e, he, h'⟩; exact ⟨e, he, h, h'⟩
          · rintro ⟨e, h', h, he⟩; exact ⟨h, e, h', he⟩
        · have e1 := mid (F1 y) (fun a e => !a && decide (c ≤ e))
          refine le_trans (le_of_eq ?_) ((le_of_eq (e1.trans (by simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']))).trans (h5.2.trans (by omega)))
          congr 1; ext w
          simp only [mem_filter, mem_univ, true_and, Function.comp, Option.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨h, e, he, h'⟩; exact ⟨e, he, h, h'⟩
          · rintro ⟨e, h', h, he⟩; exact ⟨h, e, h', he⟩⟩ }
  exact ⟨_, _, key.conj (Fintype.equivOfCardEq (by rw [hM, cW]))⟩

end ShuffleSort
