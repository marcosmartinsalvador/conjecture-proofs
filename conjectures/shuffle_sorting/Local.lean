import conjectures.shuffle_sorting.Dual

/-! The rules of all bags at once, written on the wires. -/

namespace ShuffleSort

open Finset

variable {W : Type} [Fintype W]

lemma fib_card {A : Type} (bag : W → A) (v : A) [DecidablePred fun w => bag w = v] (p : W → Prop) [DecidablePred p]
    (p' : {w // bag w = v} → Prop) [DecidablePred p'] (h : ∀ u, p' u ↔ p u.1) :
    #{u : {w // bag w = v} | p' u} = #{w | bag w = v ∧ p w} := by
  refine card_bij (fun u _ => u.1) (fun u hu => ?_) (fun u _ v _ h => Subtype.ext h) (fun w hw => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact ⟨u.2, (h u).1 hu⟩
  · simp only [mem_filter, mem_univ, true_and] at hw; exact ⟨⟨w, hw.1⟩, by simpa using (h ⟨w, hw.1⟩).2 hw.2, rfl⟩

structure Local (K B t : ℕ) (F F' : (W → Bool) → W → Bool) (lev idx : W → ℕ) (dest : W → Option ℕ) (size U s E : ℕ → ℕ) : Prop where
  up : ∀ i a, a < B ^ i → #{w | lev w = i ∧ idx w = a ∧ dest w = none} = U i
  down : ∀ i a e, a < B ^ i → e < B → #{w | lev w = i ∧ idx w = a ∧ dest w = some e} = s i
  lt : ∀ w e, dest w = some e → e < B
  ones : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F' x w = true} = #{w | lev w = i ∧ idx w = a ∧ F x w = true}
  zeros : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F' x w = false} = #{w | lev w = i ∧ idx w = a ∧ F x w = false}
  fewOnes : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F x w = true} * B ^ 2 ≤ E i →
    #{w | lev w = i ∧ idx w = a ∧ F' x w = true ∧ dest w ≠ none} * B ^ 6 ≤ #{w | lev w = i ∧ idx w = a ∧ F x w = true}
  fewZeros : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F x w = false} * B ^ 2 ≤ E i →
    #{w | lev w = i ∧ idx w = a ∧ F' x w = false ∧ dest w ≠ none} * B ^ 6 ≤ #{w | lev w = i ∧ idx w = a ∧ F x w = false}
  split : ∀ i a, ∃ err, err * B ^ 7 ≤ 3 * s i ∧ ∀ x c, c ≤ B →
    #{w | lev w = i ∧ idx w = a ∧ F' x w = true ∧ (dest w).any (fun e => decide (e < c)) = true} ≤
      err + U i + (c * s i - #{w | lev w = i ∧ idx w = a ∧ F x w = false}) ∧
    #{w | lev w = i ∧ idx w = a ∧ F' x w = false ∧ (dest w).any (fun e => decide (c ≤ e)) = true} ≤
      err + (#{w | lev w = i ∧ idx w = a ∧ F x w = false} - c * s i)

lemma local_exists {K B t N : ℕ} {F : (W → Bool) → W → Bool} {T : ℕ} (hF : Net K T F) {lev idx : W → ℕ} {size : ℕ → ℕ}
    (hg : Geo B N t lev idx size) (hB : 0 < B) (U s E : ℕ → ℕ) (hU : ∀ i, U i ≤ size i) (hs : ∀ i, B * s i = size i - U i)
    (h : ∀ i (P : Type) [Fintype P], Fintype.card P = size i → 0 < Fintype.card P → ∃ G dest, BagStep K B (U i) (s i) (E i) (P := P) G dest) :
    ∃ F' dest, Net K (T + 4) F' ∧ Local K B t F F' lev idx dest size U s E := by
  classical
  let Node := Set.range (fun w => (lev w, idx w))
  let bag : W → Node := fun w => ⟨(lev w, idx w), w, rfl⟩
  have hbag : ∀ w w0, bag w = bag w0 ↔ lev w = lev w0 ∧ idx w = idx w0 := by
    intro w w0; exact Subtype.ext_iff.trans Prod.ext_iff
  have hsurj : ∀ v : Node, ∃ w0, v = bag w0 := by rintro ⟨_, w0, rfl⟩; exact ⟨w0, rfl⟩
  have hex : ∀ v : Node, ∃ (G : ({w // bag w = v} → Bool) → {w // bag w = v} → Bool) (dest : {w // bag w = v} → Option ℕ),
      BagStep K B (U v.1.1) (s v.1.1) (E v.1.1) G dest := by
    intro v
    obtain ⟨w0, rfl⟩ := hsurj v
    refine h (lev w0) _ ?_ (Fintype.card_pos_iff.2 ⟨⟨w0, rfl⟩⟩)
    rw [Fintype.card_subtype, ← hg.card (lev w0) (idx w0) (hg.idx_lt w0)]
    congr 1; ext w; simp [hbag]
  choose G d hbs using hex
  let F' := glue bag G ∘ F
  let dest : W → Option ℕ := fun w => d (bag w) ⟨w, rfl⟩
  have hdest : ∀ v (u : {w // bag w = v}), dest u.1 = d v u := by rintro v ⟨w, rfl⟩; rfl
  have hF' : ∀ x v (u : {w // bag w = v}), F' x u.1 = G v (fun u => F x u.1) u := fun x v u => glue_apply bag G (F x) v u
  -- from a bag to the wires
  have tr : ∀ (w0 : W) (p : W → Prop) [DecidablePred p] (p' : {w // bag w = bag w0} → Prop) [DecidablePred p'], (∀ u, p' u ↔ p u.1) →
      #{u : {w // bag w = bag w0} | p' u} = #{w | lev w = lev w0 ∧ idx w = idx w0 ∧ p w} := by
    intro w0 p _ p' _ hp
    rw [fib_card bag (bag w0) p p' hp]
    congr 1; ext w; simp only [mem_filter, mem_univ, true_and, hbag, and_assoc]
  have tron : ∀ (w0 : W) (x : W → Bool), on (fun u : {w // bag w = bag w0} => F x u.1) = #{w | lev w = lev w0 ∧ idx w = idx w0 ∧ F x w = true} :=
    fun w0 x => tr w0 _ _ fun u => Iff.rfl
  have trzr : ∀ (w0 : W) (x : W → Bool), zr (fun u : {w // bag w = bag w0} => F x u.1) = #{w | lev w = lev w0 ∧ idx w = idx w0 ∧ F x w = false} :=
    fun w0 x => tr w0 _ _ fun u => Iff.rfl
  -- empty bags
  have hemp : ∀ i a, (∃ w0, lev w0 = i ∧ idx w0 = a) ∨ ∀ (p : W → Prop) [DecidablePred p], #{w | lev w = i ∧ idx w = a ∧ p w} = 0 := by
    intro i a
    by_cases h1 : ∃ w0, lev w0 = i ∧ idx w0 = a
    · exact Or.inl h1
    · refine Or.inr fun p _ => ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun w _ h2 => h1 ⟨w, h2.1, h2.2.1⟩
  have hzero : ∀ i a, a < B ^ i → (∀ (p : W → Prop) [DecidablePred p], #{w | lev w = i ∧ idx w = a ∧ p w} = 0) → U i = 0 ∧ s i = 0 := by
    intro i a ha h1
    have h2 := h1 (fun _ => True)
    simp only [and_true] at h2
    rw [hg.card i a ha] at h2
    have h3 := hU i
    have h4 := hs i
    have h5 : U i = 0 := by omega
    refine ⟨h5, ?_⟩
    rw [h2, h5] at h4
    rcases Nat.mul_eq_zero.1 h4 with h6 | h6
    · omega
    · exact h6
  have hglue : Net K 4 (glue bag G) := Net.glue bag G fun v => (hbs v).net
  refine ⟨F', dest, hF.comp hglue, ?_⟩
  have hones : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F' x w = true} = #{w | lev w = i ∧ idx w = a ∧ F x w = true} := by
    intro x i a
    rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · rw [← tron w0 x, ← (hbs (bag w0)).net.on]
      exact (tr w0 _ _ fun u => by rw [hF']).symm
    · rw [h1, h1]
  have hzeros : ∀ x i a, #{w | lev w = i ∧ idx w = a ∧ F' x w = false} = #{w | lev w = i ∧ idx w = a ∧ F x w = false} := by
    intro x i a
    rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · rw [← trzr w0 x, ← (hbs (bag w0)).net.zr]
      exact (tr w0 _ _ fun u => by rw [hF']).symm
    · rw [h1, h1]
  refine ⟨fun i a ha => ?_, fun i a e ha he => ?_, fun w e he => (hbs (bag w)).lt _ e he, hones, hzeros, fun x i a hx => ?_, fun x i a hx => ?_, fun i a => ?_⟩
  · rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · rw [← (hbs (bag w0)).up]; exact (tr w0 _ _ fun u => by rw [hdest]).symm
    · rw [h1, (hzero i a ha h1).1]
  · rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · rw [← (hbs (bag w0)).down e he]; exact (tr w0 _ _ fun u => by rw [hdest]).symm
    · rw [h1, (hzero i a ha h1).2]
  · rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · have := (hbs (bag w0)).ones (fun u => F x u.1) (by rw [tron]; exact hx)
      rw [tron] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; exact (tr w0 _ _ fun u => by rw [hF', hdest]).symm
    · rw [h1]; simp
  · rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · have := (hbs (bag w0)).zeros (fun u => F x u.1) (by rw [trzr]; exact hx)
      rw [trzr] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; exact (tr w0 _ _ fun u => by rw [hF', hdest]).symm
    · rw [h1]; simp
  · rcases hemp i a with ⟨w0, rfl, rfl⟩ | h1
    · obtain ⟨err, h2, h3⟩ := (hbs (bag w0)).split
      refine ⟨err, h2, fun x c hc => ?_⟩
      have := h3 c hc (fun u => F x u.1)
      rw [trzr] at this
      constructor
      · refine le_trans (le_of_eq ?_) this.1; exact (tr w0 _ _ fun u => by rw [hF', hdest]).symm
      · refine le_trans (le_of_eq ?_) this.2; exact (tr w0 _ _ fun u => by rw [hF', hdest]).symm
    · exact ⟨0, by simp, fun x c _ => ⟨by rw [h1]; simp, by rw [h1]; simp⟩⟩

end ShuffleSort
