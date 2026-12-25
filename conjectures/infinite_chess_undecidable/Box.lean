import conjectures.infinite_chess_undecidable.Forced

/-!
# The corner of White's king: Black threatens mate all the time

White's king is walled in by his own blocked pawns; a black knight can jump to the square `(1, -2)` and
give mate. Whatever White plays, unless it is a check, the jump is legal and mates (`box_mates`).
So White has to give check at every move (`quiet`, in the form that `check_safe` wants).
-/

namespace InfiniteChess

/-- The eight directions of a king. -/
def kdirs : Finset Square := straight ∪ diagonal

/-- What stands on the squares of the corner, seen from White's king. -/
def boxVal (q : Square) : Option Piece :=
  if q = (0, 0) then some (true, .king)
  else if q = (0, -4) then some (false, .knight)
  else if q = (1, -2) then none
  else if (-1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1) ∨ ((q.1 = 2 ∨ q.1 = -2) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) then
    some (true, .pawn)
  else some (false, .pawn)

/-- The squares of the corner. -/
def boxSq : Finset Square := Finset.Icc (-5) 5 ×ˢ Finset.Icc (-7) 4

/-- The corner stands on the board `b`, with White's king on `c`, his only one. -/
structure Box (c : Square) (b : Board) : Prop where
  val : ∀ q ∈ boxSq, b (c + q) = boxVal q
  king : ∀ q, b q = some (true, .king) → q = c

/-- The squares that matter for the mate. -/
def coreSq : Finset Square :=
  {(0, 0), (0, -4), (1, -2)} ∪ kdirs ∪ kdirs.image (fun d => d + (1, 1)) ∪ kdirs.image (fun d => d + (-1, 1)) ∪
    kdirs.image (fun d => (1, -2) + d) ∪ jumps.image (fun d => (1, -2) + d) ∪ kdirs.image (fun d => (0, -4) + d)

/-- All that the mate needs. -/
structure Core (f : Square → Option Piece) : Prop where
  knight : f (0, -4) = some (false, .knight)
  goal : f (1, -2) = none
  king : f (0, 0) = some (true, .king)
  shut : ∀ d ∈ kdirs, (f d).any (·.1) ∨
    f (d + (1, 1)) = some (false, .pawn) ∨ f (d + (-1, 1)) = some (false, .pawn)
  near : ∀ d ∈ kdirs, f ((1, -2) + d) ≠ none ∧
    ∀ k, f ((1, -2) + d) = some (true, k) → k = .pawn ∧ d.2 ≠ -1
  jump : ∀ d ∈ jumps, f ((1, -2) + d) ≠ some (true, .knight)
  back : ∀ d ∈ kdirs, f ((0, -4) + d) ≠ none ∧ f ((0, -4) + d) ≠ some (false, .king)

instance (f : Square → Option Piece) : Decidable (Core f) :=
  decidable_of_iff ((f (0, -4) = some (false, .knight) ∧ f (1, -2) = none ∧ f (0, 0) = some (true, .king)) ∧
    (∀ d ∈ kdirs, (f d).any (·.1) ∨
      f (d + (1, 1)) = some (false, .pawn) ∨ f (d + (-1, 1)) = some (false, .pawn)) ∧
    (∀ d ∈ kdirs, f ((1, -2) + d) ≠ none ∧
      (f ((1, -2) + d) = some (true, .king) → False) ∧ (f ((1, -2) + d) = some (true, .queen) → False) ∧
      (f ((1, -2) + d) = some (true, .rook) → False) ∧ (f ((1, -2) + d) = some (true, .bishop) → False) ∧
      (f ((1, -2) + d) = some (true, .knight) → False) ∧ (f ((1, -2) + d) = some (true, .pawn) → d.2 ≠ -1)) ∧
    (∀ d ∈ jumps, f ((1, -2) + d) ≠ some (true, .knight)) ∧
    (∀ d ∈ kdirs, f ((0, -4) + d) ≠ none ∧ f ((0, -4) + d) ≠ some (false, .king)))
    ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, fun d hd => ⟨(h5 d hd).1, fun k hk => by
        obtain ⟨_, a1, a2, a3, a4, a5, a6⟩ := h5 d hd
        cases k
        exacts [(a1 hk).elim, (a2 hk).elim, (a3 hk).elim, (a4 hk).elim, (a5 hk).elim, ⟨rfl, a6 hk⟩]⟩, h6, h7⟩,
      fun h => ⟨⟨h.knight, h.goal, h.king⟩, h.shut, fun d hd => ⟨(h.near d hd).1, by
        have := (h.near d hd).2
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => (this _ e).2⟩ <;>
          exact absurd (this _ e).1 (by decide)⟩, h.jump, h.back⟩⟩

/-- `Core` looks only at the squares of `coreSq`. -/
theorem Core.congr {f g : Square → Option Piece} (h : Core g) (e : ∀ q ∈ coreSq, f q = g q) : Core f := by
  have a1 : ∀ d ∈ kdirs, d ∈ coreSq ∧ (1, -2) + d ∈ coreSq ∧ (0, -4) + d ∈ coreSq := by decide
  have a2 : ∀ d ∈ jumps, (1, -2) + d ∈ coreSq := by decide
  have a3 : ∀ d ∈ kdirs, (d + (1, 1) ∈ coreSq ∧ d + (-1, 1) ∈ coreSq) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e _ (by decide)]; exact h.knight
  · rw [e _ (by decide)]; exact h.goal
  · rw [e _ (by decide)]; exact h.king
  · intro d hd
    rw [e _ (a1 d hd).1, e _ (a3 d hd).1, e _ (a3 d hd).2]; exact h.shut d hd
  · intro d hd
    rw [e _ (a1 d hd).2.1]; exact h.near d hd
  · intro d hd
    rw [e _ (a2 d hd)]; exact h.jump d hd
  · intro d hd
    rw [e _ (a1 d hd).2.2]; exact h.back d hd

theorem mem_kdirs {d : Square} (h : d ∈ kdirs) :
    d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) ∨ d = (1, 1) ∨ d = (1, -1) ∨ d = (-1, 1) ∨ d = (-1, -1) := by
  simp only [kdirs, straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
  tauto

theorem move_at (b : Board) (s t q : Square) :
    move b s t q = if q = t then b s else if q = s then none else b q := by
  simp only [move, Function.update_apply]

/-- If the core is there and Black is not in check, the knight jumps and it is mate. -/
theorem Core.mates {c : Square} {b : Board} (h : Core fun q => b (c + q))
    (hking : ∀ q, b q = some (true, .king) → q = c) (hs : ¬ InCheck b false) :
    Legal b false (c + (0, -4)) (c + (1, -2)) ∧
      ∀ s t, ¬ Legal (move b (c + (0, -4)) (c + (1, -2))) true s t := by
  have hk : b (c + (0, -4)) = some (false, .knight) := h.knight
  have hg : b (c + (1, -2)) = none := h.goal
  have hK : b c = some (true, .king) := by
    have := h.king; simp only [Prod.mk_zero_zero, add_zero] at this; exact this
  have hne : c + (0, -4) ≠ c + (1, -2) := by simp
  set b' := move b (c + (0, -4)) (c + (1, -2)) with hb'
  have hat : ∀ q, b' q = if q = c + (1, -2) then some (false, .knight) else
      if q = c + (0, -4) then none else b q := by
    intro q; rw [hb', move_at, hk]
  -- what is not one of the two squares has not changed
  have hsame : ∀ q x, b q = some x → x ≠ (false, .knight) → b' q = some x := by
    intro q x hq hx
    rw [hat]
    split_ifs with h1 h2
    · rw [h1, hg] at hq; simp at hq
    · rw [h2, hk] at hq; exact absurd (Option.some.inj hq).symm hx
    · exact hq
  have hback : ∀ q k, b' q = some (true, k) → b q = some (true, k) := by
    intro q k hq
    rw [hat] at hq
    split_ifs at hq with h1 h2
    · simp at hq
    · exact hq
  refine ⟨⟨.knight, hk, fun k' => by rw [hg]; simp, ?_, ?_⟩, ?_⟩
  · rw [ite_eq_right (by decide)]
    show c + (1, -2) - (c + (0, -4)) ∈ jumps
    rw [add_sub_add_left_eq_sub]; decide
  · -- the jump does not open a line to Black's king
    rintro ⟨k, s, p, h1, h2, h3⟩
    have h1' : b k = some (false, .king) := by
      rw [← hb', hat] at h1
      split_ifs at h1 with e1 e2
      · simp at h1
      · exact h1
    have h2' := hback s p h2
    have hslide : ∀ d ∈ kdirs, Slides b' s d k → Slides b s d k := by
      rintro d hd ⟨n, hn, hk', hfree⟩
      refine ⟨n, hn, hk', fun m h0 hm => ?_⟩
      have h4 := hfree m h0 hm
      rw [hat] at h4
      split_ifs at h4 with e1 e2
      · exfalso
        have h5 : b' (s + (m + 1) • d) = b (c + ((0, -4) + d)) := by
          have h6 : s + (m + 1) • d = c + ((0, -4) + d) := by rw [succ_nsmul, ← add_assoc, e2, add_assoc]
          rw [h6, hat, ite_eq_right, ite_eq_right]
          · simp only [add_right_inj, add_eq_left]
            rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [add_right_inj]
            rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        obtain ⟨h7, h8⟩ := h.back d hd
        rcases Nat.lt_or_ge (m + 1) n with h9 | h9
        · exact h7 (h5 ▸ hfree (m + 1) (by omega) h9)
        · obtain rfl : n = m + 1 := by omega
          have h10 : b' k = some (false, .king) := h1
          rw [← hk', h10] at h5
          exact h8 h5.symm
      · exact h4
    refine hs ⟨k, s, p, h1', h2', ?_⟩
    cases p with
    | king => exact h3
    | knight => exact h3
    | pawn => exact h3
    | queen => obtain ⟨d, hd, h4⟩ := h3; exact ⟨d, hd, hslide d hd h4⟩
    | rook => obtain ⟨d, hd, h4⟩ := h3; exact ⟨d, hd, hslide d (Finset.mem_union_left _ hd) h4⟩
    | bishop => obtain ⟨d, hd, h4⟩ := h3; exact ⟨d, hd, hslide d (Finset.mem_union_right _ hd) h4⟩
  · -- mate
    rintro s t ⟨k, h1, h2, h3, h4⟩
    have hK' : b' c = some (true, .king) := hsame c _ hK (by simp)
    have h1' := hback s k h1
    apply h4
    by_cases hsc : s = c
    · -- the king moves
      subst hsc
      rw [hK'] at h1
      obtain rfl : k = .king := by simpa using (Option.some.inj h1).symm
      rw [ite_eq_right (by decide)] at h3
      have hd : t - s ∈ kdirs := h3
      obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by abel⟩
      rw [add_sub_cancel_left] at hd
      have hd0 : d ≠ 0 := by rintro rfl; revert hd; decide
      have key : ∀ e : Square, e ≠ d → e ≠ 0 → d - e ∈ ({(1, -1), (-1, -1)} : Finset Square) →
          b (s + e) = some (false, .pawn) → InCheck (move b' s (s + d)) true := by
        intro e he he0 hde hp
        refine ⟨s + d, s + e, .pawn, by rw [move_at, ite_eq_left rfl, hK'], ?_, ?_⟩
        · rw [move_at, ite_eq_right (by simpa using he), ite_eq_right (by simpa using he0)]
          exact hsame _ _ hp (by simp)
        · show s + d - (s + e) = (1, forward false) ∨ s + d - (s + e) = (-1, forward false)
          rw [add_sub_add_left_eq_sub]
          simpa [forward] using hde
      rcases h.shut d hd with h5 | h5 | h5
      · exfalso
        rcases h6 : b (s + d) with _ | ⟨x, y⟩
        · rw [h6] at h5; simp at h5
        · rw [h6] at h5
          obtain rfl : x = true := by simpa using h5
          exact h2 y (hsame _ _ h6 (by simp))
      · refine key (d + (1, 1)) (by simp) ?_ ?_ h5
        · intro e
          rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (revert e; decide)
          rw [e, add_zero, hK] at h5; simp at h5
        · rw [sub_add_cancel_left]; decide
      · refine key (d + (-1, 1)) (by simp) ?_ ?_ h5
        · intro e
          rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (revert e; decide)
          rw [e, add_zero, hK] at h5; simp at h5
        · rw [sub_add_cancel_left]; decide
    · -- another piece moves
      have htc : t ≠ c := by rintro rfl; exact h2 _ hK'
      have hv : b' (c + (1, -2)) = some (false, .knight) := by rw [hat, ite_eq_left rfl]
      by_cases htv : t = c + (1, -2)
      · -- nobody takes the knight
        exfalso
        have hatt : Attacks b' s t (true, k) := by
          split_ifs at h3 with e
          · rcases h3 with h3 | h3
            · exact h3.1
            · rw [htv, hv] at h3; simp at h3
          · exact h3
        have hnear : ∀ d ∈ kdirs, ∀ n : ℕ, 0 < n → t = s + n • d →
            (∀ m : ℕ, 0 < m → m < n → b' (s + m • d) = none) → k = .pawn ∧ d.2 ≠ 1 := by
          intro d hd n hn e hfree
          have hd' : -d ∈ kdirs := by
            rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          obtain ⟨h5, h6⟩ := h.near (-d) hd'
          obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have h7 : s + n • d = c + ((1, -2) + -d) := by
            rw [← add_assoc, ← htv, e, succ_nsmul]; abel
          rcases Nat.eq_zero_or_pos n with rfl | h8
          · rw [zero_smul, add_zero] at h7
            obtain ⟨h9, h10⟩ := h6 k (by rw [← h7]; exact h1')
            exact ⟨h9, fun e => h10 (by simp [e])⟩
          · exfalso
            have h9 := hfree n h8 (by omega)
            rw [h7, hat, ite_eq_right, ite_eq_right] at h9
            · exact h5 h9
            · simp only [add_right_inj]
              rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            · simp only [add_right_inj]
              rcases mem_kdirs hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hone : t - s ∈ kdirs → k = .pawn ∧ (t - s).2 ≠ 1 := fun hd =>
          hnear _ hd 1 one_pos (by rw [one_smul]; abel) (by intro m; omega)
        cases k with
        | king => exact absurd (hone hatt).1 (by decide)
        | queen => obtain ⟨d, hd, n, hn, e, hf⟩ := hatt; exact absurd (hnear d hd n hn e hf).1 (by decide)
        | rook =>
          obtain ⟨d, hd, n, hn, e, hf⟩ := hatt
          exact absurd (hnear d (Finset.mem_union_left _ hd) n hn e hf).1 (by decide)
        | bishop =>
          obtain ⟨d, hd, n, hn, e, hf⟩ := hatt
          exact absurd (hnear d (Finset.mem_union_right _ hd) n hn e hf).1 (by decide)
        | knight =>
          have hj : t - s ∈ jumps := hatt
          have hj' : -(t - s) ∈ jumps := by
            generalize t - s = d at hj
            revert d; decide
          refine h.jump _ hj' ?_
          have : c + ((1, -2) + -(t - s)) = s := by rw [← add_assoc, ← htv]; abel
          simp only [this]; exact h1'
        | pawn =>
          have hj : t - s = (1, 1) ∨ t - s = (-1, 1) := hatt
          rcases hj with e | e <;> exact (hone (by rw [e]; decide)).2 (by rw [e])
      · -- the knight stays and gives check
        refine ⟨c, c + (1, -2), .knight, ?_, ?_, ?_⟩
        · rw [move_at, ite_eq_right (Ne.symm htc), ite_eq_right (Ne.symm hsc)]; exact hK'
        · rw [move_at, ite_eq_right (Ne.symm htv), ite_eq_right]
          · exact hv
          · rintro rfl; rw [hv] at h1; simp at h1
        · show c - (c + (1, -2)) ∈ jumps
          rw [sub_add_cancel_left]; decide

/-- The white pieces of the corner. -/
def boxWhite : Finset Square := boxSq.filter fun q => (boxVal q).any (·.1)

/-- No move of White touches the core, but for the captures of his own pawns, and these do not matter. -/
theorem Box.core {c : Square} {b : Board} (h : Box c b) {s t : Square} (hst : Legal b true s t) :
    Core fun q => move b s t (c + q) := by
  obtain ⟨k, h1, h2, h3, -⟩ := hst
  obtain ⟨s, rfl⟩ : ∃ s', s = c + s' := ⟨s - c, by abel⟩
  obtain ⟨t, rfl⟩ : ∃ t', t = c + t' := ⟨t - c, by abel⟩
  have hcb : ∀ q ∈ coreSq, q ∈ boxSq := by decide
  have hval : ∀ q ∈ coreSq, b (c + q) = boxVal q := fun q hq => h.val q (hcb q hq)
  by_cases hs : s ∈ boxSq
  · -- a piece of the corner moves
    have h4 := h.val s hs
    rw [h1] at h4
    have hw : s ∈ boxWhite := by simp [boxWhite, hs, ← h4]
    have hfin : ∀ s ∈ boxWhite, ∀ d ∈ ({(0, 1), (1, 1), (-1, 1)} : Finset Square), s + d ∈ boxSq ∧
        (((boxVal (s + d)).any (·.1) = false ∧ (d = (0, 1) → boxVal (s + d) = none)) →
          Core fun q => if q = s + d then some (true, .pawn) else if q = s then none else boxVal q) := by
      decide +kernel
    have hkp : k = .king ∨ k = .pawn := by
      have : ∀ s ∈ boxWhite, boxVal s = some (true, .king) ∨ boxVal s = some (true, .pawn) := by decide
      rcases this s hw with e | e <;> rw [← h4] at e <;> simp at e <;> simp [e]
    rcases hkp with rfl | rfl
    · exfalso
      have hs0 : s = 0 := by have := h.king _ h1; simpa using this
      subst hs0
      rw [ite_eq_right (by decide)] at h3
      have hd : t ∈ kdirs := by
        have h5 : c + t - (c + 0) ∈ straight ∪ diagonal := h3
        rw [add_sub_add_left_eq_sub, sub_zero] at h5; exact h5
      have : ∀ t ∈ kdirs, t ∈ boxSq ∧ boxVal t = some (true, .pawn) := by decide
      obtain ⟨h5, h6⟩ := this t hd
      exact h2 .pawn (by rw [h.val t h5, h6])
    · rw [ite_eq_left rfl] at h3
      obtain ⟨d, hd, rfl, hd'⟩ : ∃ d ∈ ({(0, 1), (1, 1), (-1, 1)} : Finset Square), t = s + d ∧
          (d = (0, 1) → b (c + t) = none) := by
        rcases h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · have h7 : c + t - (c + s) = (1, 1) ∨ c + t - (c + s) = (-1, 1) := h5
          rw [add_sub_add_left_eq_sub] at h7
          refine ⟨t - s, ?_, by abel, ?_⟩
          · rcases h7 with e | e <;> rw [e] <;> decide
          · intro h8
            rw [h8] at h7
            exact absurd h7 (by decide)
        · refine ⟨(0, 1), by decide, ?_, fun _ => h6⟩
          rw [add_assoc] at h5; exact add_left_cancel h5
      obtain ⟨h5, h6⟩ := hfin s hw d hd
      rw [h.val _ h5] at h2 hd'
      refine (h6 ⟨?_, hd'⟩).congr fun q hq => ?_
      · rcases h7 : boxVal (s + d) with _ | ⟨x, y⟩
        · rfl
        · cases x
          · rfl
          · exact absurd h7 (h2 y)
      · simp only [move_at, add_right_inj, h1, hval q hq]
  · -- a piece from outside
    have ht : t ∉ coreSq := by
      intro ht
      have hj : ∀ q ∈ coreSq, ∀ d ∈ jumps ∪ kdirs, q - d ∈ boxSq := by decide +kernel
      have hj2 : ∀ q ∈ coreSq, ∀ d ∈ kdirs, q - d ∈ boxSq ∧ q - 2 • d ∈ boxSq ∧
          ¬ (boxVal (q - d) = none ∧ boxVal (q - 2 • d) = none) := by decide +kernel
      have hone : t - s ∉ jumps ∪ kdirs := fun h5 => hs (by simpa using hj t ht _ h5)
      have hsl : ∀ d ∈ kdirs, ¬ Slides b (c + s) d (c + t) := by
        rintro d hd ⟨n, hn, e, hfree⟩
        rw [add_assoc] at e
        have e' := add_left_cancel e
        obtain ⟨h5, h6, h7⟩ := hj2 t ht d hd
        obtain rfl | rfl | ⟨m, rfl⟩ : n = 1 ∨ n = 2 ∨ ∃ m, n = m + 3 := by
          rcases n with _ | _ | _ | m
          · omega
          · simp
          · simp
          · exact Or.inr (Or.inr ⟨m, rfl⟩)
        · exact hs (by rw [e'] at h5; simpa using h5)
        · exact hs (by rw [e'] at h6; simpa using h6)
        · apply h7
          constructor
          · rw [← h.val _ h5, show c + (t - d) = c + s + (m + 2) • d by rw [e']; module]
            exact hfree _ (by omega) (by omega)
          · rw [← h.val _ h6, show c + (t - 2 • d) = c + s + (m + 1) • d by rw [e']; module]
            exact hfree _ (by omega) (by omega)
      have hatt : ¬ Attacks b (c + s) (c + t) (true, k) := by
        intro h5
        cases k with
        | king =>
          apply hone
          have h6 : c + t - (c + s) ∈ kdirs := h5
          rw [add_sub_add_left_eq_sub] at h6; exact Finset.mem_union_right _ h6
        | knight =>
          apply hone
          have h6 : c + t - (c + s) ∈ jumps := h5
          rw [add_sub_add_left_eq_sub] at h6; exact Finset.mem_union_left _ h6
        | pawn =>
          apply hone
          have h6 : c + t - (c + s) = (1, 1) ∨ c + t - (c + s) = (-1, 1) := h5
          rw [add_sub_add_left_eq_sub] at h6
          rcases h6 with e | e <;> rw [e] <;> decide
        | queen => obtain ⟨d, hd, h6⟩ := h5; exact hsl d hd h6
        | rook => obtain ⟨d, hd, h6⟩ := h5; exact hsl d (Finset.mem_union_left _ hd) h6
        | bishop => obtain ⟨d, hd, h6⟩ := h5; exact hsl d (Finset.mem_union_right _ hd) h6
      split_ifs at h3 with e
      · rcases h3 with h3 | h3
        · exact hatt h3.1
        · apply hone
          have h6 := h3.1
          rw [add_assoc] at h6
          rw [add_left_cancel h6, add_sub_cancel_left]; decide
      · exact hatt h3
    refine Core.congr (g := boxVal) (by decide +kernel) fun q hq => ?_
    simp only [move_at, add_right_inj]
    rw [ite_eq_right, ite_eq_right, hval q hq]
    · rintro rfl; exact hs (hcb _ hq)
    · rintro rfl; exact ht hq

/-- White's king is safe behind his pawns, if no black knight is near. -/
theorem safe_of {c : Square} {b : Board} (hk : ∀ q, b q = some (true, .king) → q = c)
    (h1 : ∀ d ∈ kdirs, b (c + d) = some (true, .pawn)) (h2 : ∀ d ∈ jumps, b (c + d) ≠ some (false, .knight)) :
    ¬ InCheck b true := by
  rintro ⟨k, s, p, h3, h4, h5⟩
  obtain rfl := hk k h3
  have hn : ∀ d ∈ kdirs, -d ∈ kdirs := by decide
  have hj : ∀ d ∈ jumps, -d ∈ jumps := by decide
  have hstep : ∀ d ∈ kdirs, ∀ n : ℕ, 0 < n → k = s + n • d →
      (∀ m : ℕ, 0 < m → m < n → b (s + m • d) = none) → False := by
    intro d hd n hn0 e hfree
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h6 : s + n • d = k + -d := by
      conv_rhs => rw [e, succ_nsmul]
      abel
    have h7 := h1 _ (hn d hd)
    rw [← h6] at h7
    rcases Nat.eq_zero_or_pos n with rfl | h8
    · rw [zero_smul, add_zero, h4] at h7; simp at h7
    · rw [hfree n h8 (by omega)] at h7; simp at h7
  have hone : k - s ∈ kdirs → False := fun hd =>
    hstep _ hd 1 one_pos (by rw [one_smul]; abel) (by intro m; omega)
  cases p with
  | king => exact hone h5
  | queen => obtain ⟨d, hd, n, h4, e, hf⟩ := h5; exact hstep d hd n h4 e hf
  | rook => obtain ⟨d, hd, n, h4, e, hf⟩ := h5; exact hstep d (Finset.mem_union_left _ hd) n h4 e hf
  | bishop => obtain ⟨d, hd, n, h4, e, hf⟩ := h5; exact hstep d (Finset.mem_union_right _ hd) n h4 e hf
  | knight =>
    apply h2 _ (hj _ h5)
    rw [show k + -(k - s) = s by abel]; exact h4
  | pawn =>
    apply hone
    have h4 : k - s = (1, -1) ∨ k - s = (-1, -1) := h5
    rcases h4 with e | e <;> rw [e] <;> decide

/-- White's king is safe in the corner, whatever stands outside. -/
theorem Box.safe {c : Square} {b : Board} (h : Box c b) : ¬ InCheck b true := by
  have h1 : ∀ d ∈ kdirs, d ∈ boxSq ∧ boxVal d = some (true, .pawn) := by decide
  have h2 : ∀ d ∈ jumps, d ∈ boxSq ∧ boxVal d ≠ some (false, .knight) := by decide
  exact safe_of h.king (fun d hd => by rw [h.val d (h1 d hd).1, (h1 d hd).2])
    fun d hd => by rw [h.val d (h2 d hd).1]; exact (h2 d hd).2

/-- If the corner is part of the frame, White's king is safe all the time. -/
theorem Box.guard {c o : Square} {F : Board} (h : Box c F) : Guard F o := by
  intro b hF _
  have h1 : ∀ d ∈ kdirs, d ∈ boxSq ∧ boxVal d = some (true, .pawn) := by decide
  have h2 : ∀ d ∈ jumps, d ∈ boxSq ∧ boxVal d ≠ some (false, .knight) := by decide
  refine safe_of (fun q hq => h.king q (hF.king q hq)) (fun d hd => ?_) fun d hd hb => ?_
  · exact hF.sub _ _ (by rw [h.val d (h1 d hd).1, (h1 d hd).2])
  · have h3 := hF.black _ _ hb (by decide)
    rw [h.val d (h2 d hd).1] at h3
    exact (h2 d hd).2 h3

/-- Moves outside leave the corner as it is. -/
theorem Box.stays {c : Square} {b : Board} (h : Box c b) {s t : Square} (hs : ∀ q ∈ boxSq, c + q ≠ s)
    (ht : ∀ q ∈ boxSq, c + q ≠ t) : Box c (move b s t) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [move_at, ite_eq_right (ht q hq), ite_eq_right (hs q hq)]; exact h.val q hq
  · rw [move_at] at hq
    split_ifs at hq with e1 e2
    · exact absurd (h.king _ hq).symm (by simpa using hs 0 (by decide))
    · exact h.king _ hq

/-- **Black's standing threat.** If the corner stands on the board, then after every white move that gives no
check Black's knight has a legal jump, and White has no legal move any more, while his king is in check. -/
theorem box_mates {c : Square} {b : Board} (h : Box c b) {s t : Square} (hst : Legal b true s t)
    (hs : ¬ InCheck (move b s t) false) :
    Legal (move b s t) false (c + (0, -4)) (c + (1, -2)) ∧
      ∀ s' t', ¬ Legal (move (move b s t) (c + (0, -4)) (c + (1, -2))) true s' t' := by
  refine (h.core hst).mates ?_ hs
  intro q hq
  have h1 := (h.core hst).king
  simp only [add_zero, Prod.mk_zero_zero] at h1
  by_contra hqc
  rw [move_at] at hq h1
  split_ifs at hq with e1 e2
  · -- the king has moved
    have hsc := h.king _ hq
    split_ifs at h1 with e3
    · exact hqc (e1.trans e3.symm)
    · rename_i e4; exact e4 hsc.symm
  · exact hqc (h.king _ hq)

/-- The threat, in the form that `check_safe` wants. -/
theorem box_quiet {c : Square} {b : Board} (h : Box c b) (P : Board → Prop) {s t : Square}
    (hst : Legal b true s t) (hs : ¬ InCheck (move b s t) false) :
    ∃ u v, Legal (move b s t) false u v ∧ Safe P (move (move b s t) u v) := by
  obtain ⟨h1, h2⟩ := box_mates h hst hs
  exact ⟨_, _, h1, .intro _ fun s' t' h3 => (h2 s' t' h3).elim⟩

/-! ### The corner in the world of `check_safe` -/

/-- The corner stands somewhere in the unchanging part of the board, away from the open lines. -/
structure World.HasBox (W : World) (o c : Square) : Prop where
  val : ∀ q ∈ boxSq, W.β (c + q) = boxVal q
  goal : ¬ W.Z (c + (1, -2))
  away : ∀ i < 1024, ∀ q ∈ boxSq, pos o i ≠ c + q
  king : ∀ q, W.β q = some (true, .king) → q = c

theorem Rel.box {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb c : Square}
    (h : Rel W L o qa qb st b pa pb) (hW : W.HasBox o c) : Box c b := by
  have hslot : ∀ a p, a ≠ 0 → Slot W L o st.w b a p → (a < 100 → W.Z p) → ∀ q ∈ boxSq, c + q ≠ p := by
    rintro a p - hsl hz q hq rfl
    rcases Nat.lt_or_ge a 100 with h1 | h1
    · have h2 := W.empty _ (hz h1)
      rw [hW.val q hq] at h2
      have : ∀ q ∈ boxSq, boxVal q = none → q = (1, -2) := by decide +kernel
      rw [this q hq h2] at hz
      exact hW.goal (hz h1)
    · obtain ⟨h2, h3, -⟩ := hsl.at_ h1
      exact hW.away _ h2.lt q hq h3.symm
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [h.out, hW.val q hq]
    · exact fun i hi _ => hW.away i hi q hq
    · exact fun e => hslot _ _ e.1 (h.sa e.1) (h.za e.1) q hq e.2
    · exact fun e => hslot _ _ e.1 (h.sb e.1) (h.zb e.1) q hq e.2
  · by_cases h1 : ∃ i < 1024, cell st.w i ≠ 8 ∧ pos o i = q
    · obtain ⟨i, h2, h3, rfl⟩ := h1
      rw [h.win i h2 h3] at hq
      exact absurd hq (dec_king _)
    · refine hW.king q ?_
      rw [← hq, h.out]
      · exact fun i hi h3 e => h1 ⟨i, hi, h3, e⟩
      · rintro ⟨h2, rfl⟩
        rw [(h.sa h2).queen] at hq; simp at hq
      · rintro ⟨h2, rfl⟩
        rw [(h.sb h2).queen] at hq; simp at hq

/-- The hypothesis `quiet` of `check_safe`. -/
theorem World.HasBox.quiet {W : World} {L : Lines} {o qa qb c : Square} (hW : W.HasBox o c) (P : Board → Prop) :
    ∀ st b pa pb, Rel W L o qa qb st b pa pb → ¬ InCheck b false → ∀ s t, Legal b true s t →
      ¬ InCheck (move b s t) false → ∃ u v, Legal (move b s t) false u v ∧ Safe P (move (move b s t) u v) :=
  fun _ _ _ _ h _ _ _ hst hs => box_quiet (h.box hW) P hst hs

/-! ### Two small tests of the definitions -/

/-- The corner alone, as a finite list. -/
def boxList : List (Square × Piece) :=
  (List.range 132).filterMap fun n =>
    let q : Square := ((n % 11 : ℕ) - 5, (n / 11 : ℕ) - 7)
    (boxVal q).map fun p => (q, p)

theorem box_exists : Box (0, 0) (ofList boxList) := by
  have h1 : ∀ x ∈ boxList, x.2 = (true, .king) → x.1 = (0, 0) := by decide +kernel
  refine ⟨by decide +kernel, fun q hq => ?_⟩
  have h2 : ∀ l : List (Square × Piece), l.lookup q = some (true, .king) → (q, (true, Kind.king)) ∈ l := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x l ih =>
      obtain ⟨a, p⟩ := x
      rw [List.lookup_cons] at hl
      split at hl
      · rename_i h3
        rw [beq_iff_eq] at h3
        rw [h3, Option.some.inj hl]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hl)
  exact h1 _ (h2 _ hq) rfl

end InfiniteChess
