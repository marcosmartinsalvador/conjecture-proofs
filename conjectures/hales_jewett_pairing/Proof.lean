import conjectures.hales_jewett_pairing.Straight
import conjectures.hales_jewett_pairing.Diagonal
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-! The strong form of the Hales–Jewett conjecture on tic-tac-toe. -/

namespace HJ

open Finset

variable {n d : ℕ}

/-- The weight of the word `w` at its cell of time `v`. -/
def wt (w : Word n d) (v : Fin n) : ℚ :=
  if 2 ≤ (act w).card then bdiag w v else ∑ i ∈ act w, beta i (pt w v)

lemma wt_nonneg (hn : 2 * d ≤ n) (w : Word n d) (v : Fin n) : 0 ≤ wt w v := by
  unfold wt
  split_ifs
  · exact bdiag_nonneg w v
  · exact sum_nonneg fun i _ => beta_nonneg hn i _

/-- A word with one running coordinate, written as a cell and a direction. -/
lemma pt_of_act_eq {w : Word n d} {i : Fin d} {b : Bool} (hi : act w = {i}) (hb : w i = .inr b)
    (v v₀ : Fin n) : pt w v = Function.update (pt w v₀) i (ev v (.inr b)) := by
  funext j
  by_cases h : j = i
  · subst h; simp [pt, hb]
  · rw [Function.update_of_ne h]
    rcases hj : w j with c | b'
    · simp [pt, hj, ev]
    · exact absurd (by rw [← mem_singleton, ← hi]; exact mem_act.2 ⟨b', hj⟩) h

lemma sum_wt (hn : 2 * d ≤ n) {w : Word n d} (hw : w ∈ words n d) : ∑ v, wt w v = 1 := by
  have hpos : 0 < (act w).card := card_pos.2 (mem_words.1 hw)
  unfold wt
  by_cases h2 : 2 ≤ (act w).card
  · simp only [h2, ite_true]
    exact sum_bdiag (freeW_pos hn h2)
  · simp only [h2, ite_false]
    obtain ⟨i, hi⟩ := card_eq_one.1 (show (act w).card = 1 by omega)
    obtain ⟨b, hb⟩ := mem_act.1 (hi ▸ mem_singleton_self i : i ∈ act w)
    have hn0 : 0 < n := by have := i.pos; omega
    simp only [hi, sum_singleton]
    have h1 := sum_beta_line hn0 i (pt w ⟨0, hn0⟩)
    have h3 : ∀ v, pt w v = Function.update (pt w ⟨0, hn0⟩) i (ev v (.inr b)) :=
      fun v => pt_of_act_eq hi hb v _
    generalize pt w ⟨0, hn0⟩ = q at h1 h3
    rw [← h1]
    simp only [h3]
    cases b
    · exact Fintype.sum_equiv Fin.revPerm _ _ fun v => rfl
    · rfl

/-- The load of a cell from its straight lines: two directions for each coordinate. -/
lemma load_straight (p : Cell n d) :
    ∑ w ∈ univ.filter (fun w : Word n d => (act w).card = 1),
      ∑ v, (if pt w v = p then ∑ i ∈ act w, beta i (pt w v) else 0) = 2 * ∑ i, beta i p := by
  let W : Fin d → Bool → Word n d := fun i b =>
    Function.update (fun j => .inl (p j)) i (.inr b)
  let T : Fin d → Bool → Fin n := fun i b => if b then p i else Fin.rev (p i)
  have hact : ∀ i b, act (W i b) = {i} := by
    intro i b
    ext j
    by_cases h : j = i
    · subst h; simp [W]
    · simp [W, h]
  have hinj : Set.InjOn (fun x : Fin d × Bool => (W x.1 x.2, T x.1 x.2))
      (univ : Finset (Fin d × Bool)) := by
    rintro ⟨i, b⟩ _ ⟨i', b'⟩ _ h
    simp only [Prod.mk.injEq] at h
    have h1 : i = i' := by
      have := congrArg act h.1
      rw [hact, hact] at this
      exact singleton_injective this
    subst h1
    have h2 := congrFun h.1 i
    simp only [W, Function.update_self, Sum.inr.injEq] at h2
    rw [h2]
  have himg : ((univ.filter fun w : Word n d => (act w).card = 1) ×ˢ (univ : Finset (Fin n))).filter
      (fun x => pt x.1 x.2 = p)
        = (univ : Finset (Fin d × Bool)).image (fun x => (W x.1 x.2, T x.1 x.2)) := by
    ext ⟨w, v⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, and_true, mem_image, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := card_eq_one.1 h1
      obtain ⟨b, hb⟩ := mem_act.1 (hi ▸ mem_singleton_self i : i ∈ act w)
      refine ⟨i, b, ?_, ?_⟩
      · funext j
        by_cases h : j = i
        · subst h; simp [W, hb]
        · simp only [W, Function.update_of_ne h]
          rcases hj : w j with c | b'
          · rw [← h2]; simp [pt, hj, ev]
          · exact absurd (by rw [← mem_singleton, ← hi]; exact mem_act.2 ⟨b', hj⟩) h
      · have h3 : p i = ev v (w i) := by rw [← h2]; rfl
        simp only [T, h3, hb]
        cases b <;> simp [ev]
    · rintro ⟨i, b, rfl, rfl⟩
      refine ⟨by rw [hact, card_singleton], ?_⟩
      funext j
      by_cases h : j = i
      · subst h
        cases b <;> simp [pt, W, T, ev]
      · simp [pt, W, Function.update_of_ne h, ev]
  rw [← sum_product', ← sum_filter, himg, sum_image hinj, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp : ∀ b, pt (W i b) (T i b) = p := by
    intro b
    have : (W i b, T i b) ∈ (univ : Finset (Fin d × Bool)).image (fun x => (W x.1 x.2, T x.1 x.2)) :=
      mem_image.2 ⟨(i, b), mem_univ _, rfl⟩
    rw [← himg] at this
    exact (mem_filter.1 this).2
  simp only [hact, sum_singleton, hp, Fintype.sum_bool]
  ring

/-- Every cell carries the same load. -/
lemma load (hn : 0 < n) (p : Cell n d) :
    ∑ w ∈ words n d, ∑ v, (if pt w v = p then wt w v else 0)
      = 2 * d / n + avg (n := n) (d := d) G := by
  have hs : words n d = univ.filter (fun w : Word n d => 2 ≤ (act w).card) ∪
      univ.filter (fun w : Word n d => (act w).card = 1) := by
    ext w
    simp only [mem_words, mem_union, mem_filter, mem_univ, true_and, ← card_pos]
    omega
  have hdis : Disjoint (univ.filter fun w : Word n d => 2 ≤ (act w).card)
      (univ.filter fun w : Word n d => (act w).card = 1) := by
    rw [disjoint_left]; intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega
  have h1 : ∑ w ∈ univ.filter (fun w : Word n d => 2 ≤ (act w).card),
      ∑ v, (if pt w v = p then wt w v else 0) = G p := by
    rw [← load_diag p]
    refine sum_congr rfl fun w hw => ?_
    simp only [wt, (mem_filter.1 hw).2, ite_true]
  have h2 : ∑ w ∈ univ.filter (fun w : Word n d => (act w).card = 1),
      ∑ v, (if pt w v = p then wt w v else 0) = 2 * ∑ i, beta i p := by
    rw [← load_straight p]
    refine sum_congr rfl fun w hw => ?_
    have : ¬ 2 ≤ (act w).card := by rw [(mem_filter.1 hw).2]; omega
    simp only [wt, this, ite_false]
  rw [hs, sum_union hdis, h1, h2, sum_beta hn]
  ring

lemma sum_load (hn : 2 * d ≤ n) (s : Finset (Word n d)) (hs : s ⊆ words n d)
    (B : Finset (Cell n d)) (hB : ∀ w ∈ s, ∀ v, pt w v ∈ B) :
    ∑ p ∈ B, ∑ w ∈ s, ∑ v, (if pt w v = p then wt w v else 0) = s.card := by
  rw [sum_comm, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_comm, Nat.cast_one, ← sum_wt hn (hs hw)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq, ite_eq_left (hB w hw v)]

lemma two_mul_le (hd : 0 < d) (h : (words n d).card ≤ n ^ d) : 2 * d ≤ n := by
  have h0 := card_words (n := n) (d := d)
  have h1 : (n + 2) ^ d ≤ 2 * n ^ d := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_pow hd.ne'] at h1
    have : 0 < (0 + 2) ^ d := by positivity
    omega
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h2 : ((n : ℚ) + 2) ^ d ≤ 2 * (n : ℚ) ^ d := by exact_mod_cast h1
  have h3 : ((1 : ℚ) + 2 / n) ^ d ≤ 2 := by
    have e : (1 : ℚ) + 2 / n = (n + 2) / n := by field_simp
    rw [e, div_pow, div_le_iff₀ (by positivity)]
    exact h2
  have h4 := one_add_mul_le_pow (a := (2 : ℚ) / n) (by have : (0 : ℚ) ≤ 2 / n := by positivity
                                                       linarith) d
  have h5 : (d : ℚ) * (2 / n) ≤ 1 := by linarith
  rw [mul_div_assoc', div_le_one hn'] at h5
  have : (2 * d : ℚ) ≤ n := by linarith
  exact_mod_cast this

/-- If there are at most as many words as cells, every word gets a cell of its own on its line. -/
lemma exists_choice (h : (words n d).card ≤ n ^ d) :
    ∃ f : words n d → Cell n d, Function.Injective f ∧ ∀ w, f w ∈ line w.1 := by
  classical
  refine (all_card_le_biUnion_card_iff_exists_injective (fun w : words n d => line w.1)).1 ?_
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨w₀, _⟩
  · simp
  have hd : 0 < d := by
    obtain ⟨i, _⟩ := mem_words.1 w₀.2
    exact i.pos
  have hn := two_mul_le hd h
  have hn0 : 0 < n := by omega
  have hN : (0 : ℚ) < (n : ℚ) ^ d := by positivity
  set K : ℚ := 2 * d / n + avg (n := n) (d := d) G with hK
  -- the common load is at most one
  have hK1 : K ≤ 1 := by
    have h1 := sum_load hn (words n d) subset_rfl univ (fun _ _ _ => mem_univ _)
    simp only [load hn0, ← hK, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : ((words n d).card : ℚ) ≤ (n : ℚ) ^ d := by exact_mod_cast h
    rw [← h1] at h2
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, Nat.cast_pow] at h2
    exact le_of_mul_le_mul_left (by linarith) hN
  set s' : Finset (Word n d) := s.map ⟨Subtype.val, Subtype.val_injective⟩ with hs'
  have hsub : s' ⊆ words n d := by
    intro w hw
    simp only [hs', mem_map, Function.Embedding.coeFn_mk] at hw
    obtain ⟨x, _, rfl⟩ := hw
    exact x.2
  have hB : ∀ w ∈ s', ∀ v, pt w v ∈ s.biUnion fun w => line w.1 := by
    intro w hw v
    simp only [hs', mem_map, Function.Embedding.coeFn_mk] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_univ v)⟩
  have h1 := sum_load hn s' hsub _ hB
  have h2 : (s.card : ℚ) ≤ ((s.biUnion fun w => line w.1).card : ℚ) := by
    have e : s.card = s'.card := (card_map _).symm
    rw [e, ← h1]
    calc _ ≤ ∑ _p ∈ s.biUnion fun w => line w.1, (1 : ℚ) := by
          refine sum_le_sum fun p _ => ?_
          refine le_trans ?_ hK1
          rw [hK, ← load hn0 p]
          refine sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => ?_
          exact sum_nonneg fun v _ => by split_ifs <;> [exact wt_nonneg hn w v; exact le_rfl]
      _ = _ := by simp
  exact_mod_cast h2

lemma pairing_of_card (h : 2 * (winningLines n d).card ≤ n ^ d) : PairingDraw n d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨id, ?_, ?_⟩ <;>
    · have : winningLines n 0 = ∅ := by
        rw [winningLines_eq]
        ext L; simp [words, act]
      simp [this]
  -- the side is at least two
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hne : (winningLines n d).Nonempty := by
      rw [winningLines_eq]
      exact ⟨_, mem_image_of_mem _ (mem_words.2 ⟨⟨0, hd⟩, mem_act.2 ⟨true, rfl⟩⟩ :
        (fun _ => .inr true : Word n d) ∈ words n d)⟩
    have h1 : 0 < (winningLines n d).card := card_pos.2 hne
    have h2 : n ^ d ≤ 1 := by
      calc n ^ d ≤ 1 ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 1 := one_pow d
    omega
  obtain ⟨f, hf, hfl⟩ := exists_choice ((card_words_le hn2).trans h)
  -- a word for each line
  have hex : ∀ L : Finset (Cell n d), ∃ w, L ∈ winningLines n d → w ∈ words n d ∧ line w = L := by
    intro L
    by_cases hL : L ∈ winningLines n d
    · rw [winningLines_eq] at hL
      obtain ⟨w, h1, h2⟩ := mem_image.1 hL
      exact ⟨w, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => .inr true, fun h => absurd h hL⟩
  choose W hW using hex
  let c : Word n d → Cell n d := fun w => if hw : w ∈ words n d then f ⟨w, hw⟩ else pt w ⟨0, by omega⟩
  have hc : ∀ w ∈ words n d, c w ∈ line w := by
    intro w hw; simp only [c, hw, dite_true]; exact hfl ⟨w, hw⟩
  have hcinj : ∀ w ∈ words n d, ∀ w' ∈ words n d, c w = c w' → w = w' := by
    intro w hw w' hw' e
    simp only [c, hw, hw', dite_true] at e
    exact congrArg Subtype.val (hf e)
  have hflip : ∀ w ∈ words n d, flip w ∈ words n d := by
    intro w hw; rw [mem_words, act_flip]; exact mem_words.1 hw
  refine ⟨fun L => {c (W L), c (flip (W L))}, ?_, ?_⟩
  · intro L hL
    obtain ⟨h1, h2⟩ := hW L hL
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · have := hc _ h1; rwa [h2] at this
      · have := hc _ (hflip _ h1); rwa [line_flip, h2] at this
    · refine card_pair fun e => ?_
      exact flip_ne (mem_words.1 h1) (hcinj _ h1 _ (hflip _ h1) e).symm
  · intro L hL L' hL' hne
    obtain ⟨h1, h2⟩ := hW L hL
    obtain ⟨h1', h2'⟩ := hW L' hL'
    have key : ∀ x ∈ words n d, ∀ y ∈ words n d, line x = L → line y = L' → c x ≠ c y := by
      intro x hx y hy hxL hyL e
      exact hne (by rw [← hxL, ← hyL, hcinj x hx y hy e])
    have h3 : line (flip (W L)) = L := by rw [line_flip, h2]
    have h3' : line (flip (W L')) = L' := by rw [line_flip, h2']
    simp only [Function.onFun, disjoint_left, mem_insert, mem_singleton]
    rintro p (rfl | rfl) (e | e)
    · exact key _ h1 _ h1' h2 h2' e
    · exact key _ h1 _ (hflip _ h1') h2 h3' e
    · exact key _ (hflip _ h1) _ h1' h3 h2' e
    · exact key _ (hflip _ h1) _ (hflip _ h1') h3 h3' e

lemma card_of_pairing (h : PairingDraw n d) : 2 * (winningLines n d).card ≤ n ^ d := by
  classical
  obtain ⟨pair, h1, h2⟩ := h
  have h3 := card_biUnion (s := winningLines n d) (t := pair) fun L hL L' hL' hne => h2 hL hL' hne
  have h4 : ∑ L ∈ winningLines n d, (pair L).card = 2 * (winningLines n d).card := by
    rw [sum_congr rfl fun L hL => (h1 L hL).2, sum_const, smul_eq_mul, mul_comm]
  have h5 := card_le_univ ((winningLines n d).biUnion pair)
  rw [h3, h4] at h5
  simpa using h5

end HJ

theorem result : Claim := fun _ _ => ⟨HJ.card_of_pairing, HJ.pairing_of_card⟩
