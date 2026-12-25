import conjectures.infinite_chess_undecidable.Plans

/-! # White's plan: checks that leave Black one answer -/

namespace InfiniteChess

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}
/-- The way of a black piece from `u` to `v`, without the rule about check. -/
def Way (b : Board) (u v : Square) (kd : Kind) : Prop :=
  if kd = .pawn then
    (Attacks b u v (false, kd) ∧ b v ≠ none) ∨ (v = u + (0, forward false) ∧ b v = none)
  else Attacks b u v (false, kd)

/-- Black, apart from his king, may be able to come to the square `t` of the window. -/
def hit (L : Lines) (w t : ℕ) : Bool :=
  (hops.any fun D => cell w (stp D t) = 2) ||
  ((dirs.any fun D => cell w (walk w D 32 t) = 5 ∨ (cell w (walk w D 32 t) = 3 ∧ D ∈ diag) ∨
      (cell w (walk w D 32 t) = 4 ∧ D ∈ orth) ∨ (cell w (walk w D 32 t) = 8 ∧ lineOf L (walk w D 32 t) D = 0)) ||
    if cell w t = 0 then (cell w (stp (32, 0) t) = 1 ∨ cell w (stp (32, 0) t) = 7 : Bool)
    else high.any fun D => cell w (stp D t) = 1 ∨ cell w (stp D t) = 7)

theorem dec_black_pawn {c : ℕ} (h : dec c = some (false, .pawn)) : c = 1 ∨ c = 7 := by
  rcases dec_black_kind h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
  · exact h1
  all_goals simp at h2

theorem hit_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) {t : ℕ} (ht : Inner 3 t) (hh : hit L st.w t = false)
    {u : Square} {kd : Kind} (hu : b u = some (false, kd)) (hk : kd ≠ .king) : ¬ Way b u (pos o t) kd := by
  unfold hit at hh
  set w := st.w with hw0
  simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at hh
  obtain ⟨h1, h2, h3⟩ := hh
  have ht1 : Inner 1 t := ht.mono (by norm_num)
  -- a sliding piece
  have slide : ∀ d ∈ straight ∪ diagonal, Slides b u d (pos o t) → ∃ D ∈ dirs, vec D = -d ∧
      ∃ c, c = cell w (walk w D 32 t) ∧ dec c = some (false, kd) ∧ c ≠ 8 := by
    intro d hd hsl
    obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hd)
    refine ⟨D, hD, hv, _, rfl, ?_⟩
    have h4 := slides_symm hsl
    rw [← hv] at h4
    obtain ⟨n, hw⟩ := walk32 o h.border hD ht1
    rcases h.source hw h4 (by rw [hu]; simp) with ⟨h5, h6⟩ | ⟨h5, r, h6⟩
    · exact ⟨by rw [← h.win _ hw.lt h5, ← h6, hu], h5⟩
    · exfalso
      by_cases h7 : lineOf L (walk w D 32 t) D = 0
      · exact h2 D hD (Or.inr (Or.inr (Or.inr ⟨h5, h7⟩)))
      · obtain ⟨-, h8⟩ := lineOf_spec h7
        obtain ⟨m, hm, e, hf⟩ := h4
        have e2 : m = n + r := by
          rw [h6, hw.sq, add_assoc, ← add_smul] at e
          exact (vec_inj hD (add_left_cancel e)).symm
        rcases h.vis hL (List.mem_of_getElem? h8) (n := r) (fun m' h12 => by
          simp only
          rw [hw.sq, add_assoc, ← add_smul]; exact hf (n + m') (by have := hw.pos; omega) (by omega)) with
          h9 | ⟨-, kd', -, h9⟩
        · rcases h.ext _ (List.mem_of_getElem? h8) _ h9 with h9 | h9 <;> simp only at h9 <;>
            rw [← h6, hu] at h9 <;> simp at h9
        · simp only at h9; rw [← h6, hu] at h9; simp at h9
  have dirD : ∀ (l : Finset Square) (S : List Dir), (∀ D ∈ dirs, -vec D ∈ l → D ∈ S) →
      ∀ d ∈ l, ∀ D ∈ dirs, vec D = -d → D ∈ S := by
    intro l S hS d hd D hD hv
    exact hS D hD (by rw [hv, neg_neg]; exact hd)
  unfold Way
  split_ifs with hp
  · subst hp
    rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
    · have h6 : cell w t ≠ 0 := by
        intro h6; exact h5 (by rw [h.win t ht.lt (by change cell w t ≠ 8; omega), h6]; rfl)
      rw [ite_eq_right h6, List.any_eq_false] at h3
      obtain ⟨D, hD, hv⟩ : ∃ D ∈ high, u = pos o t + vec D := by
        rcases h4 with h4 | h4
        · exact ⟨(31, 0), by decide, by rw [sub_eq_iff_eq_add'] at h4; rw [h4, add_assoc]; exact (add_zero u).symm⟩
        · exact ⟨(33, 0), by decide, by rw [sub_eq_iff_eq_add'] at h4; rw [h4, add_assoc]; exact (add_zero u).symm⟩
      have hDd : D ∈ dirs := (by decide : ∀ D ∈ high, D ∈ dirs) D hD
      have h7 : Inner 2 (stp D t) := stp_inner hDd ht
      rw [← pos_stp hDd ht1] at hv
      have h8 := h3 D hD
      rw [decide_eq_true_eq] at h8
      apply h8
      apply dec_black_pawn
      rw [← h.win _ h7.lt (h.inner _ h7.lt (h7.mono (by norm_num))), ← hv, hu]
    · have h6 : cell w t = 0 := by
        have h7 := h.inner _ ht1.lt ht1
        rw [h.win t ht.lt h7] at h5
        rcases dec_none h5 with h8 | h8
        · exact h8
        · exact absurd h8 h7
      rw [ite_eq_left h6, decide_eq_false_iff_not] at h3
      have h7 : Inner 2 (stp (32, 0) t) := stp_inner (by decide) ht
      have hv : u = pos o (stp (32, 0) t) := by
        rw [pos_stp (by decide) ht1, h4, add_assoc]; exact (add_zero u).symm
      apply h3
      apply dec_black_pawn
      rw [← h.win _ h7.lt (h.inner _ h7.lt (h7.mono (by norm_num))), ← hv, hu]
  · intro h4
    cases kd with
    | king => exact hk rfl
    | pawn => exact hp rfl
    | queen =>
      obtain ⟨d, hd, hsl⟩ := h4
      obtain ⟨D, hD, hv, c, hc, h5, h6⟩ := slide d hd hsl
      have h7 : c = 5 := by have := dec_black_kind h5; simp_all
      exact h2 D hD (Or.inl (by rw [← hc, h7]))
    | rook =>
      obtain ⟨d, hd, hsl⟩ := h4
      obtain ⟨D, hD, hv, c, hc, h5, h6⟩ := slide d (Finset.mem_union_left _ hd) hsl
      have h7 : c = 4 := by have := dec_black_kind h5; simp_all
      have h8 : D ∈ orth := dirD straight orth (by decide) d hd D hD hv
      exact h2 D hD (Or.inr (Or.inr (Or.inl ⟨by rw [← hc, h7], h8⟩)))
    | bishop =>
      obtain ⟨d, hd, hsl⟩ := h4
      obtain ⟨D, hD, hv, c, hc, h5, h6⟩ := slide d (Finset.mem_union_right _ hd) hsl
      have h7 : c = 3 := by have := dec_black_kind h5; simp_all
      have h8 : D ∈ diag := dirD diagonal diag (by decide) d hd D hD hv
      exact h2 D hD (Or.inr (Or.inl ⟨by rw [← hc, h7], h8⟩))
    | knight =>
      obtain ⟨D, hD, hv⟩ := mem_hops_of_vec (neg_jump h4)
      have h7 : Inner 1 (stp D t) := hop_inner hD ht
      have hv : u = pos o (stp D t) := by
        rw [pos_hop hD (ht.mono (by norm_num)), hv]; abel
      apply h1 D hD
      have h8 : dec (cell w (stp D t)) = some (false, .knight) := by
        rw [← h.win _ h7.lt (h.inner _ h7.lt h7), ← hv, hu]
      have := dec_black_kind h8; simp_all

/-- No black piece but the king can come to the open lines, from two squares before the border on. -/
def Far (L : Lines) (o : Square) (b : Board) : Prop :=
  ∀ l ∈ L, ∀ n : ℕ, ∀ q, q = pos o l.1 - 2 • vec l.2 + n • vec l.2 → (b q = none ∨ b q = some (true, .queen)) →
    ∀ u kd, b u = some (false, kd) → kd ≠ .king → ¬ Way b u q kd

/-- Nothing can step into the ray from `i` in direction `D`, up to the first piece on it. -/
def ray (L : Lines) (w : ℕ) (D : Dir) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, i => if Inner 3 (stp D i) then
      hit L w (stp D i) = false ∧ (cell w (stp D i) ≠ 0 ∨ ray L w D n (stp D i) = true)
    else Inner 2 (stp D i) ∧ lineOf L (stp D (stp D (stp D i))) D ≠ 0

theorem ray_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hf : Far L o b) {D : Dir} (hD : D ∈ dirs) :
    ∀ n i, Inner 1 i → ray L st.w D n i = true → ∀ m : ℕ, 0 < m →
      (∀ m', 0 < m' → m' < m → b (pos o i + m' • vec D) = none) →
      (b (pos o i + m • vec D) = none ∨ b (pos o i + m • vec D) = some (true, .queen)) →
      ∀ u kd, b u = some (false, kd) → kd ≠ .king → ¬ Way b u (pos o i + m • vec D) kd := by
  intro n
  induction n with
  | zero => intro i _ h; simp [ray] at h
  | succ n ih =>
    intro i hi hr m hm hfree hend u kd hu hk
    have hp := pos_stp (o := o) hD hi
    unfold ray at hr
    split_ifs at hr with h1
    · rw [decide_eq_true_eq] at hr
      obtain ⟨h2, h3⟩ := hr
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [zero_add, one_smul, ← hp]
        exact hit_sound hL h h1 h2 hu hk
      · have h4 : cell st.w (stp D i) = 0 := by
          have h5 := hfree 1 one_pos (by omega)
          rw [one_smul, ← hp, h.win _ h1.lt (h.inner _ h1.lt (h1.mono (by norm_num)))] at h5
          rcases dec_none h5 with h6 | h6
          · exact h6
          · exact absurd h6 (h.inner _ h1.lt (h1.mono (by norm_num)))
        have h5 := h3.resolve_left (by simp [h4])
        have h6 := ih _ (h1.mono (by norm_num)) h5 m hm0 (fun m' h7 h8 => by
          have := hfree (m' + 1) (by omega) (by omega)
          rw [← this, hp, add_smul, one_smul]; congr 1; abel) (by
            rw [hp, add_assoc, ← succ_nsmul']; exact hend) u kd hu hk
        rw [hp] at h6
        rwa [add_smul, one_smul, add_comm (m • vec D), ← add_assoc]
    · rw [decide_eq_true_eq] at hr
      obtain ⟨h2, h3⟩ := hr
      obtain ⟨-, h4⟩ := lineOf_spec h3
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h6 : Inner 1 (stp D (stp D i)) := stp_inner hD h2
      have e : pos o (stp D (stp D (stp D i))) - 2 • vec D + m • vec D = pos o i + (m + 1) • vec D := by
        rw [pos_stp hD h6, pos_stp hD (h2.mono (by norm_num)), hp, add_smul, one_smul, two_smul]; abel
      exact hf _ (List.mem_of_getElem? h4) m _ e.symm hend u kd hu hk

/-- A queen that the window shows for certain (`z = false`). -/
theorem seen_real (hL : Good L) (h : Rel W L o qa qb st b pa pb) {D : Dir} (hD : D ∈ dirs) {i : ℕ}
    (hi : Inner 1 i) (hs : seen L st false D i = true) :
    ∃ q, b q = some (true, .queen) ∧ Slides b (pos o i) (vec D) q := by
  classical
  obtain ⟨n, hw⟩ := walk32 o h.border hD hi
  have near : ∀ m : ℕ, 0 < m → b (pos o i + m • vec D) = some (true, .queen) →
      (∀ m', 0 < m' → m' < m → b (pos o i + m' • vec D) = none ∨ b (pos o i + m' • vec D) = some (true, .queen)) →
      ∃ q, b q = some (true, .queen) ∧ Slides b (pos o i) (vec D) q := by
    intro m hm hq hf
    have hex : ∃ m, 0 < m ∧ b (pos o i + m • vec D) = some (true, .queen) := ⟨m, hm, hq⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    refine ⟨_, h2, _, h1, rfl, fun m' h3 h4 => ?_⟩
    refine (hf m' h3 (h4.trans_le (Nat.find_min' hex ⟨hm, hq⟩))).resolve_right fun h5 => ?_
    exact Nat.find_min hex h4 ⟨h3, h5⟩
  unfold seen at hs
  rw [decide_eq_true_eq] at hs
  rcases hs with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · refine near n hw.pos ?_ fun m' h3 h4 => Or.inl (h.free hw h3 h4)
    rw [← hw.sq, h.win _ hw.lt (by omega), h1]; rfl
  · simp at h2
  · obtain ⟨h4, h5⟩ := lineOf_spec h2
    have key : ∀ a p, a ≠ 0 → Slot W L o st.w b a p → lineOf L (walk st.w D 32 i) D = a →
        ∃ q, b q = some (true, .queen) ∧ Slides b (pos o i) (vec D) q := by
      intro a p ha hs e
      have h98 : a < 100 := by
        have := (List.getElem?_eq_some_iff.1 h5).1
        have := hL.short
        omega
      obtain ⟨l, h6, r, h7, hz⟩ := hs.on (by omega) h98
      rw [← e, h5] at h6
      obtain rfl := Option.some.inj h6
      simp only at h7
      refine near (n + r) (by have := hw.pos; omega) ?_ ?_
      · rw [add_smul, ← add_assoc, ← hw.sq, ← h7]; exact hs.queen
      · intro m' h8 h9
        rcases Nat.lt_or_ge m' n with h10 | h10
        · exact Or.inl (h.free hw h8 h10)
        · obtain ⟨r', rfl⟩ : ∃ r', m' = n + r' := ⟨m' - n, by omega⟩
          refine h.ext _ (List.mem_of_getElem? h5) _ ⟨r', ?_, fun m h11 => hz m (by omega)⟩
          rw [add_smul, ← add_assoc, ← hw.sq]
    rcases h3 with h3 | h3
    · exact key _ _ (by omega) (h.sa (by omega)) h3
    · exact key _ _ (by omega) (h.sb (by omega)) h3

/-- If `att` says yes for certain, then Black's king is in check. -/
theorem att_real (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hk : Inner 3 st.k)
    (ha : att L st false = true) : InCheck b false := by
  have hK := (h.king _).2 rfl
  unfold att at ha
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at ha
  rcases ha with ⟨D, hD, h1⟩ | ⟨D, hD, h1⟩ | ⟨D, hD, h1⟩
  · obtain ⟨q, hq, hsl⟩ := seen_real hL h hD (hk.mono (by norm_num)) h1
    exact ⟨_, q, .queen, hK, hq, _, neg_vec (vec_mem hD), slides_symm hsl⟩
  · have it : Inner 1 (stp D st.k) := hop_inner hD hk
    refine ⟨_, pos o (stp D st.k), .knight, hK, by rw [h.win _ it.lt (h.inner _ it.lt it), h1]; rfl, ?_⟩
    change pos o st.k - pos o (stp D st.k) ∈ jumps
    rw [pos_hop hD (hk.mono (by norm_num)), sub_add_cancel_left]
    exact neg_jump (vec_mem_hops hD)
  · have hDd : D ∈ dirs := low_sub hD
    have it : Inner 2 (stp D st.k) := stp_inner hDd hk
    refine ⟨_, pos o (stp D st.k), .pawn, hK, by rw [h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num))), h1]; rfl, ?_⟩
    change pos o st.k - pos o (stp D st.k) = _ ∨ pos o st.k - pos o (stp D st.k) = _
    rw [pos_stp hDd (hk.mono (by norm_num)), sub_add_cancel_left]
    revert hD; clear * -; revert D; decide

/-- Black's king has exactly one square, `k'`, and nobody can help him. -/
def forced (L : Lines) (m : St) (k' : ℕ) : Bool :=
  (Inner 5 m.k ∧ ans L m m.k k' = true) &&
  ((dirs.all fun D => stp D m.k = k' ∨ (0 < cell m.w (stp D m.k) ∧ cell m.w (stp D m.k) < 8) ∨
      att L (rep m m.k (stp D m.k)) false = true) &&
    ((hops.any fun D => cell m.w (stp D m.k) = 10 ∧ hit L m.w (stp D m.k) = false) ||
      dirs.any fun D => seen L m false D m.k = true ∧ ray L m.w D 32 m.k = true))

/-- A check by a piece that is still there is still a check. -/
theorem still {b : Board} {K q u v : Square} {kd ku : Kind} (hK : b K = some (false, .king))
    (hq : b q = some (true, kd)) (hu : b u = some (false, ku)) (hk : ku ≠ .king)
    (hv : ∀ k', b v ≠ some (false, k')) (hvq : v ≠ q)
    (ha : Attacks (move b u v) q K (true, kd)) : InCheck (move b u v) false := by
  refine ⟨K, q, kd, ?_, ?_, ha⟩
  · rw [move_apply, ite_eq_right, ite_eq_right, hK]
    · rintro rfl; rw [hu] at hK; simp at hK; exact hk hK
    · rintro rfl; exact hv _ hK
  · rw [move_apply, ite_eq_right (fun e => hvq e.symm), ite_eq_right, hq]
    · rfl
    · rintro rfl; rw [hu] at hq; simp at hq

/-- One of the checks is given by a knight whom nobody but the king can take. -/
def knightly (L : Lines) (m : St) : Bool :=
  hops.any fun D => cell m.w (stp D m.k) = 10 ∧ hit L m.w (stp D m.k) = false

/-- **One answer.** After White's move, `forced` says that Black has the answer `k'` of his king and no other. If a knight
checks, the open lines do not matter. -/
theorem forced_sound' (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hf : Far L o b ∨ knightly L st = true) {k' : ℕ}
    (hh : forced L st k' = true) :
    Legal b false (pos o st.k) (pos o k') ∧
      Rel W L o qa qb (rep st st.k k') (move b (pos o st.k) (pos o k')) pa pb ∧
      ∀ u v, Legal b false u v → u = pos o st.k ∧ v = pos o k' := by
  unfold forced at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at hh
  obtain ⟨⟨h5, hans⟩, hall, hchk⟩ := hh
  replace hchk : (∃ D ∈ hops, cell st.w (stp D st.k) = 10 ∧ hit L st.w (stp D st.k) = false) ∨
      (Far L o b ∧ ∃ D ∈ dirs, seen L st false D st.k = true ∧ ray L st.w D 32 st.k = true) := by
    rcases hf with hf | hf
    · exact hchk.imp id fun h => ⟨hf, h⟩
    · left; simpa only [knightly, List.any_eq_true, decide_eq_true_eq] using hf
  obtain ⟨h1, h2, -⟩ := ans_sound hL h hans
  refine ⟨h1, h2, ?_⟩
  have hK := (h.king _).2 rfl
  have h4 : Inner 4 st.k := h5.mono (by norm_num)
  have h31 : Inner 1 st.k := h5.mono (by norm_num)
  rintro u v ⟨ku, hu, hv, hway, hsafe⟩
  have hway' : Way b u v ku := hway
  by_cases hku : ku = .king
  · subst hku
    obtain rfl := (h.king _).1 hu
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right (by simp)] at hway
    obtain ⟨D, hD, hvD⟩ := mem_dirs_of_vec hway
    have it : Inner 3 (stp D st.k) := stp_inner hD h4
    have ev : v = pos o (stp D st.k) := by rw [pos_stp hD h31, hvD]; abel
    subst ev
    rcases hall D hD with h6 | h6 | h6
    · rw [h6]
    · exfalso
      have h7 : ∃ k', dec (cell st.w (stp D st.k)) = some (false, k') := by
        generalize cell st.w (stp D st.k) = c at h6
        obtain ⟨h8, h9⟩ := h6
        interval_cases c <;> exact ⟨_, rfl⟩
      obtain ⟨k'', h7⟩ := h7
      exact hv k'' (by rw [h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num))), h7])
    · exfalso
      apply hsafe
      have hc6 := h.klt h5
      have hct : cell st.w (stp D st.k) = 0 ∨ 9 ≤ cell st.w (stp D st.k) := by
        by_contra h7
        push_neg at h7
        have h8 := h.inner _ it.lt (it.mono (by norm_num))
        have h9 : ∃ k', dec (cell st.w (stp D st.k)) = some (false, k') := by
          generalize cell st.w (stp D st.k) = c at h7 h8
          obtain ⟨h8, h9⟩ := h7
          interval_cases c <;> first | exact ⟨_, rfl⟩ | omega
        obtain ⟨k'', h9⟩ := h9
        exact hv k'' (by rw [h.win _ it.lt h8, h9])
      have hsh : shape st.w (cell st.w st.k) st.k (stp D st.k) = true := by
        rw [hc6]
        simp only [shape, OfNat.ofNat_ne_one, ↓reduceIte, decide_eq_true_eq, List.any_eq_true]
        norm_num
        exact ⟨D.1, D.2, hD, rfl⟩
      obtain ⟨-, h7⟩ := rep_sound hL h (h5.mono (by norm_num)) hct hsh
      refine att_real hL h7 ?_ h6
      simp only [rep, hc6, ↓reduceIte]
      exact it
  · exfalso
    rcases hchk with ⟨D, hD, h6, h7⟩ | ⟨hf, D, hD, h6, h7⟩
    · have it : Inner 3 (stp D st.k) := hop_inner hD h5
      have hq : b (pos o (stp D st.k)) = some (true, .knight) := by
        rw [h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num))), h6]; rfl
      by_cases hvq : v = pos o (stp D st.k)
      · subst hvq
        exact hit_sound hL h it h7 hu hku hway'
      · apply hsafe
        refine still hK hq hu hku hv hvq ?_
        change pos o st.k - pos o (stp D st.k) ∈ jumps
        rw [pos_hop hD (h5.mono (by norm_num)), sub_add_cancel_left]
        exact neg_jump (vec_mem_hops hD)
    · obtain ⟨q, hq, n, hn, eq, hfree⟩ := seen_real hL h hD h31 h6
      have hray := ray_sound hL h hf hD 32 st.k h31 h7
      by_cases hon : ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ v = pos o st.k + m • vec D
      · obtain ⟨m, h8, h9, rfl⟩ := hon
        refine hray m h8 (fun m' h10 h11 => hfree m' h10 (by omega)) ?_ u ku hu hku hway'
        rcases h9.lt_or_eq with h10 | rfl
        · exact Or.inl (hfree m h8 h10)
        · right; rw [← eq, hq]
      · apply hsafe
        refine still hK hq hu hku hv (fun e => hon ⟨n, hn, le_rfl, by rw [e, eq]⟩) ?_
        refine ⟨_, neg_vec (vec_mem hD), slides_symm ⟨n, hn, eq, fun m h8 h9 => ?_⟩⟩
        rw [move_apply, ite_eq_right (fun e => hon ⟨m, h8, h9.le, e.symm⟩), hfree m h8 h9, ite_self]

theorem forced_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hf : Far L o b) {k' : ℕ}
    (hh : forced L st k' = true) :
    Legal b false (pos o st.k) (pos o k') ∧
      Rel W L o qa qb (rep st st.k k') (move b (pos o st.k) (pos o k')) pa pb ∧
      ∀ u v, Legal b false u v → u = pos o st.k ∧ v = pos o k' := forced_sound' hL h (Or.inl hf) hh

/-- White checks, Black has one answer, and White wins after it. -/
theorem one_step' (hL : Good L) {S T : Square} (hST : Legal b true S T)
    (h : Rel W L o qa qb st (move b S T) pa pb) (hf : Far L o (move b S T) ∨ knightly L st = true) {k' : ℕ}
    (hh : forced L st k' = true) (win : WhiteWins (move (move b S T) (pos o st.k) (pos o k'))) :
    WhiteWins b := by
  obtain ⟨h1, -, h2⟩ := forced_sound' hL h hf hh
  exact wins_step b S T _ _ hST h1 h2 win

theorem one_step (hL : Good L) {S T : Square} (hST : Legal b true S T)
    (h : Rel W L o qa qb st (move b S T) pa pb) (hf : Far L o (move b S T)) {k' : ℕ}
    (hh : forced L st k' = true) (win : WhiteWins (move (move b S T) (pos o st.k) (pos o k'))) :
    WhiteWins b := one_step' hL hST h (Or.inl hf) hh win

/-! ### What never moves -/

/-- The board `b` contains the pieces of `F`, which never move, White's king among them, and Black has nothing
else but his king. -/
structure Frame (F b : Board) : Prop where
  sub : ∀ q p, F q = some p → b q = some p
  black : ∀ q kd, b q = some (false, kd) → kd ≠ .king → F q = some (false, kd)
  king : ∀ q, b q = some (true, .king) → F q = some (true, .king)

/-- What a position needs of its fixed pieces: White's king is safe behind them; no black piece can step
into the open lines; no black pawn takes a queen of White. -/
structure Calm (F : Board) (L : Lines) (o : Square) : Prop where
  kinds : ∀ q p, F q = some p → p ≠ (true, .knight) ∧ p ≠ (true, .queen) ∧ p ≠ (false, .king)
  lines : ∀ l ∈ L, ∀ n : ℕ, ∀ q, q = pos o l.1 - 2 • vec l.2 + n • vec l.2 →
    ∀ u kd, F u = some (false, kd) →
      if kd = .pawn then q ≠ u + (0, -1) else ¬ Attacks F u q (false, kd)

/-- No black pawn attacks a white queen. -/
def Unhit (F b : Board) : Prop :=
  ∀ q, b q = some (true, .queen) → ∀ u, F u = some (false, .pawn) → ¬ Attacks F u q (false, .pawn)

theorem Frame.empty {F b : Board} (h : Frame F b) {q : Square} (hq : b q = none) : F q = none := by
  rcases e : F q with _ | p
  · rfl
  · rw [h.sub q p e] at hq; simp at hq

theorem Frame.slides {F b : Board} (h : Frame F b) {s d t : Square} (hs : Slides b s d t) : Slides F s d t := by
  obtain ⟨n, hn, ht, hf⟩ := hs
  exact ⟨n, hn, ht, fun m h1 h2 => h.empty (hf m h1 h2)⟩

theorem Frame.attacks {F b : Board} (h : Frame F b) {s t : Square} {p : Piece} (hs : Attacks b s t p) :
    Attacks F s t p := by
  obtain ⟨c, kd⟩ := p
  cases kd
  · exact hs
  · obtain ⟨d, hd, hs⟩ := hs; exact ⟨d, hd, h.slides hs⟩
  · obtain ⟨d, hd, hs⟩ := hs; exact ⟨d, hd, h.slides hs⟩
  · obtain ⟨d, hd, hs⟩ := hs; exact ⟨d, hd, h.slides hs⟩
  · exact hs
  · exact hs

theorem Frame.far {F b : Board} (h : Frame F b) (hc : Calm F L o) (hu : Unhit F b) : Far L o b := by
  intro l hl n q hq hq' u kd hb hk hway
  have hF := h.black u kd hb hk
  have h1 := hc.lines l hl n q hq u kd hF
  unfold Way at hway
  split_ifs at h1 hway with hp
  · subst hp
    rcases hway with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact hu q (hq'.resolve_left h3) u hF h2
    · exact h1 h2
  · exact h1 (h.attacks hway)

/-- A move from a square that is not part of the frame to an empty one. -/
theorem Frame.move {F b : Board} (h : Frame F b) {S T : Square} (hS : F S = none) (hT : F T = none)
    (hp : ∀ kd, b S = some (false, kd) → kd = .king) : Frame F (move b S T) := by
  constructor
  · intro q p hq
    rw [move_apply, ite_eq_right (by rintro rfl; rw [hT] at hq; simp at hq),
      ite_eq_right (by rintro rfl; rw [hS] at hq; simp at hq)]
    exact h.sub q p hq
  · intro q kd hq hk
    rw [move_apply] at hq
    split_ifs at hq with h1 h2
    · exact absurd (hp kd hq) hk
    · exact h.black q kd hq hk
  · intro q hq
    rw [move_apply] at hq
    split_ifs at hq with h1 h2
    · rw [h.king S hq] at hS; simp at hS
    · exact h.king q hq

/-- The square of a white knight, a white queen or Black's king is not part of the frame. -/
theorem Frame.loose {F b : Board} (h : Frame F b) (hc : Calm F L o) {q : Square} {p : Piece} (hq : b q = some p)
    (hp : p = (true, .knight) ∨ p = (true, .queen) ∨ p = (false, .king)) : F q = none := by
  rcases e : F q with _ | p'
  · rfl
  · exfalso
    have h1 := h.sub q p' e
    rw [hq] at h1
    obtain rfl := Option.some.inj h1
    obtain ⟨h2, h3, h4⟩ := hc.kinds q p e
    rcases hp with h5 | h5 | h5
    · exact h2 h5
    · exact h3 h5
    · exact h4 h5

/-! ### White's way with his knights -/

/-- One step: the white knight goes from `x.1` to `x.2.1` with check, Black's king goes to `x.2.2`. -/
def kstep (L : Lines) (st : St) (x : ℕ × ℕ × ℕ) : Option St :=
  if (Inner 2 x.1 ∧ Inner 1 x.2.1 ∧ cell st.w x.1 = 10 ∧ cell st.w x.2.1 = 0 ∧ x.2.1 ≠ st.k ∧
      cell (mvAt st x.1 x.2.1 10).w x.2.2 = 0 ∧ (hops.any fun D => stp D x.1 = x.2.1) = true) ∧
      forced L (mvAt st x.1 x.2.1 10) x.2.2 = true then
    some (rep (mvAt st x.1 x.2.1 10) st.k x.2.2) else none

def kwalk (L : Lines) (st : St) : List (ℕ × ℕ × ℕ) → Option St
  | [] => some st
  | x :: r => (kstep L st x).bind fun st' => kwalk L st' r

/-- White's king is safe as long as the frame stands and Black's king is not beside him. -/
def Guard (F : Board) (o : Square) : Prop :=
  ∀ b, Frame F b → (∃ k, Inner 1 k ∧ ∀ q, b q = some (false, .king) ↔ q = pos o k) → ¬ InCheck b true

/-- `Lines` for which `Calm` says something: all of them, or none if every check is given by a knight. -/
def calmLines (L : Lines) (only : Bool) : Lines := if only then [] else L

/-- `kwalk` where every check is given by a knight whom nobody but the king can take: then nothing is asked of the open lines. -/
def kwalkN (L : Lines) (st : St) : List (ℕ × ℕ × ℕ) → Option St
  | [] => some st
  | x :: r => if knightly L (mvAt st x.1 x.2.1 10) = true then (kstep L st x).bind fun st' => kwalkN L st' r else none

theorem kstep_sound' (hL : Good L) {F : Board} {only : Bool} (hc : Calm F (calmLines L only) o) (hg : Guard F o)
    (h : Rel W L o qa qb st b pa pb) (hF : Frame F b) (hu : Unhit F b) {x : ℕ × ℕ × ℕ} {st' : St}
    (hk : only = true → knightly L (mvAt st x.1 x.2.1 10) = true) (hx : kstep L st x = some st') :
    ∃ b', Rel W L o qa qb st' b' pa pb ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) := by
  obtain ⟨s, t, k'⟩ := x
  unfold kstep at hx
  split_ifs at hx with h1
  obtain ⟨⟨h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := h1
  simp only at h2 h3 h4 h5 h6 h7 h8 h9
  obtain rfl := Option.some.inj hx
  have hs1 : Inner 1 s := h2.mono (by norm_num)
  have hbs : b (pos o s) = some (true, .knight) := by
    rw [h.win s hs1.lt (h.inner s hs1.lt hs1), h4]; rfl
  have hbt : b (pos o t) = none := by
    rw [h.win t h3.lt (h.inner t h3.lt h3), h5]; rfl
  have hr := h.mv hL hs1 h3 (Or.inr rfl) h4 (by omega) h6
  have hF' : Frame F (move b (pos o s) (pos o t)) :=
    hF.move (hF.loose hc hbs (Or.inl rfl)) (hF.empty hbt) (by rw [hbs]; simp)
  have hf0 := h9
  unfold forced at hf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf0
  have hk5 : Inner 5 st.k := hf0.1.1
  have hu' : Unhit F (move b (pos o s) (pos o t)) := by
    intro q hq
    rw [move_apply] at hq
    split_ifs at hq with e1 e2
    · rw [hbs] at hq; simp at hq
    · exact hu q hq
  have hf : Far L o (move b (pos o s) (pos o t)) ∨ knightly L (mvAt st s t 10) = true := by
    cases only with
    | true => exact Or.inr (hk rfl)
    | false => exact Or.inl (hF'.far (L := L) hc hu')
  obtain ⟨h10, h11, h12⟩ := forced_sound' hL hr hf h9
  have hleg : Legal b true (pos o s) (pos o t) := by
    refine ⟨.knight, hbs, by rw [hbt]; simp, ?_, hg _ hF' ⟨st.k, hk5.mono (by norm_num), hr.king⟩⟩
    rw [ite_eq_right (by simp)]
    rw [List.any_eq_true] at h8
    obtain ⟨D, hD, h8⟩ := h8
    rw [decide_eq_true_eq] at h8
    change pos o t - pos o s ∈ jumps
    rw [← h8, pos_hop hD h2, add_sub_cancel_left]
    exact vec_mem_hops hD
  have hKb : move b (pos o s) (pos o t) (pos o st.k) = some (false, .king) := (hr.king _).2 rfl
  have hk'lt : k' < 1024 := by
    obtain ⟨h13, h14⟩ := hf0.1
    unfold ans at h14
    rw [decide_eq_true_eq] at h14
    obtain ⟨h15, h16, -⟩ := h14
    have hc6 := hr.klt hk5
    simp only [rep, hc6, ↓reduceIte] at h16
    exact h16.lt
  have hk0 : move b (pos o s) (pos o t) (pos o k') = none := by
    rw [hr.win k' hk'lt (by omega), h7]; rfl
  refine ⟨_, h11, hF'.move (hF'.loose hc hKb (Or.inr (Or.inr rfl))) (hF'.empty hk0) ?_, ?_, ?_⟩
  · intro kd hq
    change move b (pos o s) (pos o t) (pos o st.k) = _ at hq
    rw [hKb] at hq; simpa using hq.symm
  · intro q hq
    rw [move_apply] at hq
    split_ifs at hq with e1 e2
    · change move b (pos o s) (pos o t) (pos o st.k) = _ at hq
      rw [hKb] at hq; simp at hq
    · exact hu' q hq
  · exact one_step' hL hleg hr hf h9

theorem kstep_sound (hL : Good L) {F : Board} (hc : Calm F L o) (hg : Guard F o) (h : Rel W L o qa qb st b pa pb)
    (hF : Frame F b) (hu : Unhit F b) {x : ℕ × ℕ × ℕ} {st' : St} (hx : kstep L st x = some st') :
    ∃ b', Rel W L o qa qb st' b' pa pb ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) :=
  kstep_sound' (only := false) hL hc hg h hF hu (by simp) hx

theorem kwalkN_sound (hL : Good L) {F : Board} (hc : Calm F [] o) (hg : Guard F o) :
    ∀ (l : List (ℕ × ℕ × ℕ)) {st st' : St} {b : Board}, Rel W L o qa qb st b pa pb → Frame F b → Unhit F b →
      kwalkN L st l = some st' →
      ∃ b', Rel W L o qa qb st' b' pa pb ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) := by
  intro l
  induction l with
  | nil =>
    intro st st' b h hF hu hx
    obtain rfl := Option.some.inj hx
    exact ⟨b, h, hF, hu, id⟩
  | cons x r ih =>
    intro st st' b h hF hu hx
    unfold kwalkN at hx
    split at hx
    · rename_i hk
      obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨b1, h3, h4, h5, h6⟩ := kstep_sound' (only := true) hL hc hg h hF hu (fun _ => hk) h1
      obtain ⟨b2, h7, h8, h9, h10⟩ := ih h3 h4 h5 h2
      exact ⟨b2, h7, h8, h9, fun hw => h6 (h10 hw)⟩
    · simp at hx

theorem kwalk_sound (hL : Good L) {F : Board} (hc : Calm F L o) (hg : Guard F o) :
    ∀ (l : List (ℕ × ℕ × ℕ)) {st st' : St} {b : Board}, Rel W L o qa qb st b pa pb → Frame F b → Unhit F b →
      kwalk L st l = some st' →
      ∃ b', Rel W L o qa qb st' b' pa pb ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) := by
  intro l
  induction l with
  | nil =>
    intro st st' b h hF hu hx
    obtain rfl := Option.some.inj hx
    exact ⟨b, h, hF, hu, id⟩
  | cons x r ih =>
    intro st st' b h hF hu hx
    unfold kwalk at hx
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨b1, h3, h4, h5, h6⟩ := kstep_sound hL hc hg h hF hu h1
    obtain ⟨b2, h7, h8, h9, h10⟩ := ih h3 h4 h5 h2
    exact ⟨b2, h7, h8, h9, fun hw => h6 (h10 hw)⟩

end InfiniteChess
