import conjectures.simple_symmetric_venn.Moves

/-! Gaps of a set of whole numbers, and how they change when the picked point moves on by one. -/

open List

namespace SymmVenn

/-- Walking on from `x`, the gaps between the elements of `d` are those of the list. -/
def Seg (d : ℕ → Prop) : ℕ → List ℕ → Prop
  | _, [] => True
  | x, a :: l => 0 < a ∧ (∀ i, x < i → i < x + a → ¬ d i) ∧ d (x + a) ∧ Seg d (x + a) l

lemma Seg.append {d : ℕ → Prop} {x : ℕ} {l l' : List ℕ} : Seg d x (l ++ l') ↔ Seg d x l ∧ Seg d (x + l.sum) l' := by
  induction l generalizing x with
  | nil => simp [Seg]
  | cons a l ih => simp only [cons_append, Seg, ih, sum_cons, add_assoc]; tauto

lemma Seg.congr {d d' : ℕ → Prop} {x x' : ℕ} {l : List ℕ} (h : ∀ i, d (x + i) ↔ d' (x' + i)) (hs : Seg d x l) : Seg d' x' l := by
  induction l generalizing x x' with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine ⟨h1, fun i hi hi' hd => ?_, (h a).1 h3, ih (fun i => by rw [add_assoc, add_assoc]; exact h _) h4⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    exact h2 (x + (j + 1)) (by omega) (by omega) ((h (j + 1)).2 (by rwa [← add_assoc]))

lemma Seg.unique {d : ℕ → Prop} {x : ℕ} {l l' : List ℕ} (h : Seg d x l) (h' : Seg d x l') (hs : l.sum = l'.sum) : l = l' := by
  induction l generalizing x l' with
  | nil =>
    rcases l' with _ | ⟨b, l'⟩
    · rfl
    · have := h'.1; simp at hs; omega
  | cons a l ih =>
    rcases l' with _ | ⟨b, l'⟩
    · have := h.1; simp at hs; omega
    · obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨g1, g2, g3, g4⟩ := h'
      have : a = b := by
        rcases lt_trichotomy a b with hab | hab | hab
        · exact absurd h3 (g2 _ (by omega) (by omega))
        · exact hab
        · exact absurd g3 (h2 _ (by omega) (by omega))
      subst this
      simp only [sum_cons, add_right_inj] at hs
      rw [ih h4 g4 hs]

lemma Seg.exists (d : ℕ → Prop) {x y : ℕ} (hxy : x ≤ y) (hy : d y) : ∃ l, Seg d x l ∧ x + l.sum = y := by
  classical
  induction hk : y - x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rcases hxy.eq_or_lt with rfl | hlt
    · exact ⟨[], trivial, by simp⟩
    · have hex : ∃ a, 0 < a ∧ d (x + a) := ⟨y - x, by omega, by rwa [Nat.add_sub_cancel' hxy]⟩
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      have h3 : Nat.find hex ≤ y - x := Nat.find_min' hex ⟨by omega, by rwa [Nat.add_sub_cancel' hxy]⟩
      obtain ⟨l, h4, h5⟩ := ih (y - (x + Nat.find hex)) (by omega) (x := x + Nat.find hex) (by omega) rfl
      refine ⟨Nat.find hex :: l, ⟨h1, fun i hi hi' hd => ?_, h2, h4⟩, by simp; omega⟩
      exact Nat.find_min hex (m := i - x) (by omega) ⟨by omega, by rwa [Nat.add_sub_cancel' hi.le]⟩

/-- Parts are at least 3 when elements are at least 3 apart. -/
lemma Seg.three {d : ℕ → Prop} (hd : ∀ i, d i → ¬ d (i + 1) ∧ ¬ d (i + 2)) {x : ℕ} {l : List ℕ} (hx : d x) (h : Seg d x l) :
    ∀ a ∈ l, 3 ≤ a := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro b hb
    rcases mem_cons.1 hb with rfl | hb
    · by_contra hlt
      obtain ⟨g1, g2⟩ := hd x hx
      have : b = 1 ∨ b = 2 := by omega
      rcases this with rfl | rfl <;> tauto
    · exact ih h3 h4 b hb

/-- Moving the starting place. -/
lemma Seg.move {d : ℕ → Prop} {x x' a a' : ℕ} {l : List ℕ} (h : Seg d x (a :: l)) (hlt : x' < x + a) (he : x' + a' = x + a)
    (hno : ∀ i, x' < i → i ≤ x → ¬ d i) : Seg d x' (a' :: l) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, fun i hi hi' => ?_, by rwa [he], by rwa [he]⟩
  rcases Nat.lt_or_ge x i with h | h
  · exact h2 i h (by omega)
  · exact hno i hi h

/-- Where two sets agree from `x` on, only the last gap changes. -/
lemma Seg.agree {d d' : ℕ → Prop} {n x Y : ℕ} {R : List ℕ} (h : Seg d x (R ++ [Y])) (hn : x + (R ++ [Y]).sum = n)
    (hag : ∀ i, x < i → i < n → (d i ↔ d' i)) (h0 : ¬ d' n) (h1 : d' (n + 1)) : Seg d' x (R ++ [Y + 1]) := by
  induction R generalizing x with
  | nil =>
    obtain ⟨g1, g2, g3, -⟩ := h
    simp only [nil_append, sum_cons, sum_nil, add_zero] at hn
    refine ⟨by omega, fun i hi hi' => ?_, by rwa [← add_assoc, hn], trivial⟩
    rcases Nat.lt_or_ge i n with h | h
    · rw [← hag i hi h]; exact g2 i hi (by omega)
    · obtain rfl : i = n := by omega
      exact h0
  | cons a R ih =>
    obtain ⟨g1, g2, g3, g4⟩ := h
    have hpos : 0 < (R ++ [Y]).sum := by
      rcases R with _ | ⟨b, R⟩
      · have := g4.1; simpa using this
      · have := g4.1; simp only [cons_append, sum_cons]; omega
    simp only [cons_append, sum_cons] at hn
    refine ⟨g1, fun i hi hi' => ?_, (hag _ (by omega) (by omega)).1 g3, ih g4 (by omega) fun i hi hi' => hag i (by omega) hi'⟩
    rw [← hag i hi (by omega)]; exact g2 i hi hi'

section
variable {n : ℕ} {c c' d d' : ℕ → Prop}
  (hd : ∀ i, 2 ≤ i → (d i ↔ c i ∧ ¬ d (i - 2))) (hd' : ∀ i, 2 ≤ i → (d' i ↔ c' i ∧ ¬ d' (i - 2)))
  (hc : ∀ i, c i → ¬ c (i + 1)) (hcc : ∀ i, 3 ≤ i → i < n → (c' i ↔ c i))
  (hc2 : ¬ c 2) (hc2' : ¬ c' 2) (h1 : ¬ d 1) (hn : d n) (h1' : d' 1) (hn' : ¬ d' n) (hn1 : d' (n + 1))

include hd hd' hcc in
lemma agree_from {q : ℕ} (hq : 1 ≤ q) (h : q < n → (d q ↔ d' q)) (j : ℕ) (hj : q + 2 * j < n) : d (q + 2 * j) ↔ d' (q + 2 * j) := by
  induction j with
  | zero => exact h (by omega)
  | succ j ih =>
    have := ih (by omega)
    rw [hd _ (by omega), hd' _ (by omega), hcc _ (by omega) (by omega)]
    rw [show q + 2 * (j + 1) - 2 = q + 2 * j by omega, this]

include hd hd' hcc hc2 hc2' in
lemma agree_even (i : ℕ) (hi : 2 ≤ i) (he : Even i) (hin : i < n) : d i ↔ d' i := by
  obtain ⟨j, rfl⟩ := he
  have := agree_from hd hd' hcc (q := 2) (by omega) (fun _ => by
    rw [hd 2 le_rfl, hd' 2 le_rfl]; tauto) (j - 1) (by omega)
  rwa [show 2 + 2 * (j - 1) = j + j by omega] at this

include hd hd' hcc hc2 hc2' in
lemma agree_all {q : ℕ} (hq : 1 ≤ q) (ho : Odd q) (h : q < n → (d q ↔ d' q)) (i : ℕ) (hi : q ≤ i) (hin : i < n) :
    d i ↔ d' i := by
  rcases Nat.even_or_odd i with he | he
  · obtain ⟨t, ht⟩ := ho
    exact agree_even hd hd' hcc hc2 hc2' i (by obtain ⟨s, hs⟩ := he; omega) he hin
  · obtain ⟨t, ht⟩ := ho
    obtain ⟨s, hs⟩ := he
    have := agree_from hd hd' hcc hq h (s - t) (by omega)
    rwa [show q + 2 * (s - t) = i by omega] at this

/-- What becomes of the gaps `(Q, Y)` read from `q` on, when they are read from `q - 2` on. -/
def Tail (Y : ℕ) (Q : List ℕ) (Y' : ℕ) (Q' : List ℕ) : Prop :=
  (∃ k s R, Q = fours k ++ s :: R ∧ 3 ≤ s ∧ Y' = Y + 1 ∧ Q' = fours k ++ (s + 2) :: R) ∨
  (∃ k s R, Q = fours k ++ s :: R ∧ 5 ≤ s ∧ Y' = Y + 1 ∧ Q' = 4 :: (fours k ++ (s - 2) :: R)) ∨
  (∃ k, Q = fours k ∧ Y' = Y + 3 ∧ Q' = fours k) ∨
  (∃ k, Q = fours k ∧ 4 ≤ Y ∧ Y' = Y - 1 ∧ Q' = 4 :: fours k)

lemma Tail.four {Y Y' : ℕ} {Q Q' : List ℕ} (h : Tail Y Q Y' Q') : Tail Y (4 :: Q) Y' (4 :: Q') := by
  rcases h with ⟨k, s, R, rfl, h, rfl, rfl⟩ | ⟨k, s, R, rfl, h, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩ | ⟨k, rfl, h, rfl, rfl⟩
  · exact Or.inl ⟨k + 1, s, R, rfl, h, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨k + 1, s, R, rfl, h, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k + 1, rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k + 1, rfl, h, rfl, rfl⟩))

include hd hd' hc hcc hc2 hc2' hn hn' hn1 in
lemma tail_moves {Y : ℕ} {Q : List ℕ} (h3 : ∀ a ∈ Q ++ [Y], 3 ≤ a) {q : ℕ} (hq : 3 ≤ q) (ho : Odd q) (hdq : d q) (hdq' : ¬ d' q)
    (hs : Seg d q (Q ++ [Y])) (hsum : q + (Q ++ [Y]).sum = n) :
    ∃ Y' Q', Tail Y Q Y' Q' ∧ Seg d' (q - 2) (Q' ++ [Y']) ∧ (Q' ++ [Y']).sum = (Q ++ [Y]).sum + 3 := by
  induction Q generalizing q with
  | nil =>
    have hY : 3 ≤ Y := h3 Y (by simp)
    simp only [nil_append, sum_cons, sum_nil, add_zero] at hsum
    have cq : c q := ((hd q (by omega)).1 hdq).1
    have hback : ∀ i, q - 2 < i → i ≤ q → ¬ d' i := by
      intro i h1 h2
      rcases h2.eq_or_lt with rfl | h2
      · exact hdq'
      · intro h
        have h4 : 2 ≤ i := by omega
        have := ((hd' i h4).1 h).1
        by_cases hi2 : i = 2
        · subst hi2; exact hc2' this
        · rw [hcc i (by omega) (by omega)] at this
          have e : i + 1 = q := by omega
          exact hc i this (e ▸ cq)
    by_cases hcq : c (q + 2)
    · have e2 : d' (q + 2) := by
        rw [hd' _ (by omega), Nat.add_sub_cancel, hcc _ (by omega) (by omega)]; exact ⟨hcq, hdq'⟩
      have hY4 : 4 ≤ Y := by
        by_contra h
        have : q + 2 + 1 = n := by omega
        exact hc _ hcq (this ▸ ((hd n (by omega)).1 hn).1)
      have hag := agree_all hd hd' hcc hc2 hc2' (q := q + 4) (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 2, by omega⟩)
        (fun hlt => by
          have e3 : ¬ d (q + 4) := hs.2.1 _ (by omega) (by omega)
          have e4 : ¬ d' (q + 4) := by rw [hd' _ (by omega)]; exact fun h => h.2 e2
          tauto)
      have hag3 : q + 3 < n → (d (q + 3) ↔ d' (q + 3)) := fun h =>
        agree_even hd hd' hcc hc2 hc2' _ (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 2, by omega⟩) h
      have s1 : Seg d (q + 2) ([] ++ [Y - 2]) := hs.move (by omega) (by omega) fun i h1 h2 => by omega
      have s2 := s1.agree (d' := d') (n := n) (by simp; omega) (fun i h1 h2 => by
        rcases Nat.lt_or_ge i (q + 4) with h | h
        · obtain rfl : i = q + 3 := by omega
          exact hag3 h2
        · exact hag i h h2) hn' hn1
      refine ⟨Y - 1, [4], Or.inr (Or.inr (Or.inr ⟨0, rfl, hY4, rfl, rfl⟩)), ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
      · intro i h1 h2
        rcases Nat.lt_or_ge q i with h | h
        · obtain rfl : i = q + 1 := by omega
          intro h
          have := ((hd' _ (by omega)).1 h).1
          rw [hcc _ (by omega) (by omega)] at this
          exact hc q cq this
        · exact hback i h1 h
      · rwa [show q - 2 + 4 = q + 2 by omega]
      · rw [show q - 2 + 4 = q + 2 by omega]
        rwa [nil_append, show Y - 2 + 1 = Y - 1 by omega] at s2
      · simp; omega
    · have hag := agree_all hd hd' hcc hc2 hc2' (q := q + 2) (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 1, by omega⟩)
        (fun hlt => by
          rw [hd _ (by omega), hd' _ (by omega), hcc _ (by omega) hlt]; tauto)
      have s2 := hs.agree (d' := d') (n := n) (by simpa using hsum) (fun i h1 h2 => by
        rcases Nat.lt_or_ge i (q + 2) with h | h
        · obtain rfl : i = q + 1 := by omega
          exact agree_even hd hd' hcc hc2 hc2' _ (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 1, by omega⟩) h2
        · exact hag i h h2) hn' hn1
      refine ⟨Y + 3, [], Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl, rfl⟩)), ?_, by simp⟩
      exact s2.move (by omega) (by omega) hback
  | cons s R ih =>
    have hs3 : 3 ≤ s := h3 s (by simp)
    have hY : 3 ≤ Y := h3 Y (by simp)
    have hpos : 3 ≤ (R ++ [Y]).sum := by simp; omega
    simp only [cons_append, sum_cons] at hsum
    have cq : c q := ((hd q (by omega)).1 hdq).1
    have hback : ∀ i, q - 2 < i → i ≤ q → ¬ d' i := by
      intro i h1 h2
      rcases h2.eq_or_lt with rfl | h2
      · exact hdq'
      · intro h
        have h4 : 2 ≤ i := by omega
        have := ((hd' i h4).1 h).1
        by_cases hi2 : i = 2
        · subst hi2; exact hc2' this
        · rw [hcc i (by omega) (by omega)] at this
          have e : i + 1 = q := by omega
          exact hc i this (e ▸ cq)
    by_cases hcq : c (q + 2)
    · have e2 : d' (q + 2) := by
        rw [hd' _ (by omega), Nat.add_sub_cancel, hcc _ (by omega) (by omega)]; exact ⟨hcq, hdq'⟩
      have hmid : ∀ i, q - 2 < i → i < q - 2 + 4 → ¬ d' i := by
        intro i h1 h2
        rcases Nat.lt_or_ge q i with h | h
        · obtain rfl : i = q + 1 := by omega
          intro h
          have := ((hd' _ (by omega)).1 h).1
          rw [hcc _ (by omega) (by omega)] at this
          exact hc q cq this
        · exact hback i h1 h
      have hs4 : 4 ≤ s := by
        by_contra h
        obtain rfl : s = 3 := by omega
        exact hc _ hcq ((hd _ (by omega)).1 hs.2.2.1).1
      have e4 : ¬ d' (q + 4) := by rw [hd' _ (by omega)]; exact fun h => h.2 e2
      rcases hs4.eq_or_lt with rfl | hs5
      · -- the run goes on
        obtain ⟨Y', Q', t1, t2, t3⟩ := ih (fun a ha => h3 a (by simp only [cons_append, mem_cons]; exact Or.inr ha)) (q := q + 4)
          (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 2, by omega⟩) hs.2.2.1 e4 hs.2.2.2 (by omega)
        refine ⟨Y', 4 :: Q', t1.four, ⟨by omega, hmid, ?_, ?_⟩, ?_⟩
        · rwa [show q - 2 + 4 = q + 2 by omega]
        · rwa [show q - 2 + 4 = q + 4 - 2 by omega]
        · simp only [cons_append, sum_cons]; omega
      · have hag := agree_all hd hd' hcc hc2 hc2' (q := q + 4) (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 2, by omega⟩)
          (fun hlt => by
            have e3 : ¬ d (q + 4) := hs.2.1 _ (by omega) (by omega)
            tauto)
        have hag3 : q + 3 < n → (d (q + 3) ↔ d' (q + 3)) := fun h =>
          agree_even hd hd' hcc hc2 hc2' _ (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 2, by omega⟩) h
        have s1 : Seg d (q + 2) (((s - 2) :: R) ++ [Y]) := hs.move (by omega) (by omega) fun i h1 h2 => by omega
        have s2 := s1.agree (d' := d') (n := n) (by simp only [cons_append, sum_cons]; omega) (fun i h1 h2 => by
          rcases Nat.lt_or_ge i (q + 4) with h | h
          · obtain rfl : i = q + 3 := by omega
            exact hag3 h2
          · exact hag i h h2) hn' hn1
        refine ⟨Y + 1, 4 :: (s - 2) :: R, Or.inr (Or.inl ⟨0, s, R, rfl, hs5, rfl, rfl⟩), ⟨by omega, hmid, ?_, ?_⟩, ?_⟩
        · rwa [show q - 2 + 4 = q + 2 by omega]
        · rwa [show q - 2 + 4 = q + 2 by omega]
        · simp; omega
    · have hag := agree_all hd hd' hcc hc2 hc2' (q := q + 2) (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 1, by omega⟩)
        (fun hlt => by
          rw [hd _ (by omega), hd' _ (by omega), hcc _ (by omega) hlt]; tauto)
      have s2 := hs.agree (d' := d') (n := n) (by simpa using hsum) (fun i h1 h2 => by
        rcases Nat.lt_or_ge i (q + 2) with h | h
        · obtain rfl : i = q + 1 := by omega
          exact agree_even hd hd' hcc hc2 hc2' _ (by omega) (by obtain ⟨t, ht⟩ := ho; exact ⟨t + 1, by omega⟩) h2
        · exact hag i h h2) hn' hn1
      refine ⟨Y + 1, (s + 2) :: R, Or.inl ⟨0, s, R, rfl, hs3, rfl, rfl⟩, ?_, by simp; omega⟩
      exact Seg.move s2 (by omega) (by omega) hback

include hd hd' hc hcc hc2 hc2' h1 hn h1' hn' hn1 in
/-- The gaps after the move. -/
theorem seg_moves {Y : ℕ} {Q : List ℕ} (h3 : ∀ a ∈ Q ++ [Y], 3 ≤ a) (hs : Seg d 0 (Q ++ [Y])) (hsum : (Q ++ [Y]).sum = n) :
    ∃ Y' Q', Moves Y Q Y' Q' ∧ Seg d' 1 (Q' ++ [Y']) ∧ (Q' ++ [Y']).sum = n := by
  have hY : 3 ≤ Y := h3 Y (by simp)
  have d2 : ¬ d 2 := by rw [hd 2 le_rfl]; tauto
  -- if the next gap is at least 4 nothing changes further on
  have hag : ¬ d 3 → ∀ i, 1 < i → i < n → (d i ↔ d' i) := by
    intro h i hi hin
    rcases Nat.lt_or_ge i 3 with h' | h'
    · obtain rfl : i = 2 := by omega
      exact agree_even hd hd' hcc hc2 hc2' 2 le_rfl (by decide) hin
    · refine agree_all hd hd' hcc hc2 hc2' (q := 3) (by omega) (by decide) (fun hlt => ?_) i h' hin
      have : ¬ c 3 := fun h2 => h ((hd 3 (by omega)).2 ⟨h2, h1⟩)
      rw [hd 3 (by omega), hd' 3 (by omega), hcc 3 le_rfl hlt]; tauto
  rcases Q with _ | ⟨b, R⟩
  · simp only [nil_append, sum_cons, sum_nil, add_zero] at hsum
    subst hsum
    rcases hY.eq_or_lt with rfl | hY4
    · refine ⟨3, [], Or.inl ⟨rfl, rfl, rfl⟩, ⟨by omega, fun i h1 h2 => ?_, hn1, trivial⟩, by simp⟩
      rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
      · rw [hd' 2 le_rfl]; tauto
      · exact hn'
    · have h3' : ¬ d 3 := hs.2.1 3 (by omega) (by omega)
      have s1 : Seg d 1 ([] ++ [Y - 1]) := hs.move (by omega) (by omega) fun i h1 h2 => by omega
      have s2 := s1.agree (d' := d') (n := Y) (by simp; omega) (hag h3') hn' hn1
      refine ⟨Y, [], Or.inl ⟨rfl, rfl, rfl⟩, ?_, by simp⟩
      rwa [Nat.sub_add_cancel (by omega)] at s2
  · have hb : 3 ≤ b := h3 b (by simp)
    simp only [cons_append, sum_cons] at hsum
    rcases hb.eq_or_lt with rfl | hb4
    · obtain ⟨g1, g2, g3, g4⟩ := hs
      rw [Nat.zero_add] at g3 g4
      obtain ⟨Y', Q', t1, t2, t3⟩ := tail_moves hd hd' hc hcc hc2 hc2' hn hn' hn1
        (fun a ha => h3 a (by simp only [cons_append, mem_cons]; exact Or.inr ha)) (q := 3) le_rfl (by decide) g3
        (by rw [hd' 3 (by omega)]; exact fun h => h.2 h1') g4 hsum
      refine ⟨Y', Q', ?_, t2, by omega⟩
      rcases t1 with ⟨k, s, R, rfl, h, rfl, rfl⟩ | ⟨k, s, R, rfl, h, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩ | ⟨k, rfl, h, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨k, s, R, rfl, h, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, s, R, rfl, h, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl, h, rfl, rfl⟩))))
    · have h3' : ¬ d 3 := hs.2.1 3 (by omega) (by omega)
      have s1 : Seg d 1 (((b - 1) :: R) ++ [Y]) := hs.move (by omega) (by omega) fun i h1 h2 => by omega
      have s2 := s1.agree (d' := d') (n := n) (by simp only [cons_append, sum_cons]; omega) (hag h3') hn' hn1
      exact ⟨Y + 1, (b - 1) :: R, Or.inr (Or.inl ⟨b, R, rfl, hb4, rfl, rfl⟩), s2, by simp at hsum ⊢; omega⟩

end
end SymmVenn
