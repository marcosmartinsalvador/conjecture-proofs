import conjectures.infinite_chess_undecidable.Zero

/-! # White's way with his queens

`qout L st n k'`: the first queen goes to the line number `n` and gives check there, Black's king has only the
square `k'`. `qout_sound` is the counterpart of `kstep_sound`; `qout'` is the same for the second queen. -/

namespace InfiniteChess

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}

/-- Forget the way so far: the queens now start where they stand. -/
theorem Rel.reset (h : Rel W L o qa qb st b pa pb) : Rel W L o pa pb ⟨st.w, st.k, st.a, st.b, 0⟩ b pa pb :=
  ⟨h.toBase, h.queens, h.sa, h.sb, h.ne, h.out, h.ends, h.za, h.zb, fun _ => ⟨rfl, rfl⟩, by simp, by simp⟩

/-- White has given a check that leaves Black one answer. -/
theorem after_check (hL : Good L) {F : Board} (hc : Calm F L o) {S T : Square} (hleg : Legal b true S T)
    (hr : Rel W L o qa qb st (move b S T) pa pb) (hF : Frame F (move b S T)) (hu : Unhit F (move b S T)) {k' : ℕ}
    (h9 : forced L st k' = true) (h7 : cell st.w k' = 0) :
    ∃ b', Rel W L o qa qb (rep st st.k k') b' pa pb ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) := by
  have hf := hF.far hc hu
  obtain ⟨h10, h11, h12⟩ := forced_sound hL hr hf h9
  have hf0 := h9
  unfold forced at hf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf0
  have hk5 : Inner 5 st.k := hf0.1.1
  have hKb : move b S T (pos o st.k) = some (false, .king) := (hr.king _).2 rfl
  have hk'lt : k' < 1024 := by
    obtain ⟨h13, h14⟩ := hf0.1
    unfold ans at h14
    rw [decide_eq_true_eq] at h14
    obtain ⟨h15, h16, -⟩ := h14
    have hc6 := hr.klt hk5
    simp only [rep, hc6, ↓reduceIte] at h16
    exact h16.lt
  have hk0 : move b S T (pos o k') = none := by
    rw [hr.win k' hk'lt (by omega), h7]; rfl
  refine ⟨_, h11, hF.move (hF.loose hc hKb (Or.inr (Or.inr rfl))) (hF.empty hk0) ?_, ?_, ?_⟩
  · intro kd hq
    rw [hKb] at hq; simpa using hq.symm
  · intro q hq
    rw [move_apply] at hq
    split_ifs at hq with e1 e2
    · rw [hKb] at hq; simp at hq
    · exact hu q hq
  · exact one_step hL hleg hr hf h9

/-- The first queen goes to the line number `n` with check, and Black's king to `k'`. -/
def qout (L : Lines) (st : St) (n k' : ℕ) : Option St :=
  let m : St := ⟨lift st.w st.a, st.k, n, st.b, 0⟩
  if (st.a ≠ 0 ∧ 2 ≤ n ∧ Inner 1 st.k ∧ cell m.w k' = 0) ∧ forced L m k' = true then some (rep m st.k k') else none

theorem qout_sound (hL : Good L) {F : Board} (hc : Calm F L o) (hg : Guard F o) (h : Rel W L o qa qb st b pa pb)
    (hF : Frame F b) (hu : Unhit F b) {n k' : ℕ} {st' : St} (hx : qout L st n k' = some st')
    {l : ℕ × Dir} (hl : L[n - 2]? = some l) {q d : Square} (hon : onLine W o l q) (hd : d ∈ straight ∪ diagonal)
    (hsl : Slides b pa d q) (hqb : st.b ≠ 0 → q ≠ pb)
    (hhit : ∀ u, F u = some (false, .pawn) → ¬ Attacks F u q (false, .pawn)) :
    ∃ b', Rel W L o q pb st' b' q pb ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) := by
  unfold qout at hx
  simp only at hx
  split_ifs at hx with h1
  obtain ⟨⟨ha, hn, hk1, h7⟩, h9⟩ := h1
  obtain rfl := Option.some.inj hx
  have hlL := List.mem_of_getElem? hl
  have hpa := (h.sa ha).queen
  have hpq : pa ≠ q := by
    obtain ⟨m, hm, e, -⟩ := hsl
    rintro rfl
    have hd0 : d ≠ 0 := by rintro rfl; revert hd; decide
    have h2 : (m : ℤ) • d = 0 := by rw [natCast_zsmul]; simpa using e.symm
    rcases smul_eq_zero.1 h2 with h3 | h3
    · omega
    · exact hd0 h3
  have hbq : b q = none := by
    refine (h.ext l hlL q hon).resolve_right fun h2 => ?_
    rcases h.queens q h2 with ⟨-, h3⟩ | ⟨h3, h4⟩
    · exact hpq h3.symm
    · exact hqb h3 h4
  have hQ : QM W o pa q := by
    obtain ⟨m, h2, h3, h4⟩ := hsl
    exact ⟨d, hd, m, h2, h3, fun i h5 h6 h7 => h.static (h4 i h5 h6) h7⟩
  have hr := (h.reset.exit hL ha hn hl hon (by rw [hbq]; simp) hQ).reset
  have hF' : Frame F (move b pa q) :=
    hF.move (hF.loose hc hpa (Or.inr (Or.inl rfl))) (hF.empty hbq) (by rw [hpa]; simp)
  have hu' : Unhit F (move b pa q) := by
    intro q' hq
    rw [move_apply] at hq
    split_ifs at hq with e1 e2
    · rw [e1]; exact hhit
    · exact hu q' hq
  refine after_check hL hc ?_ hr hF' hu' h9 h7
  refine ⟨.queen, hpa, by rw [hbq]; simp, ?_, hg _ hF' ⟨st.k, hk1, hr.king⟩⟩
  rw [ite_eq_right (by simp)]
  exact ⟨d, hd, hsl⟩

/-- The same for the second queen. -/
def qout' (L : Lines) (st : St) (n k' : ℕ) : Option St := (qout L st.swap n k').map St.swap

theorem qout'_sound (hL : Good L) {F : Board} (hc : Calm F L o) (hg : Guard F o) (h : Rel W L o qa qb st b pa pb)
    (hF : Frame F b) (hu : Unhit F b) {n k' : ℕ} {st' : St} (hx : qout' L st n k' = some st')
    {l : ℕ × Dir} (hl : L[n - 2]? = some l) {q d : Square} (hon : onLine W o l q) (hd : d ∈ straight ∪ diagonal)
    (hsl : Slides b pb d q) (hqa : st.a ≠ 0 → q ≠ pa)
    (hhit : ∀ u, F u = some (false, .pawn) → ¬ Attacks F u q (false, .pawn)) :
    ∃ b', Rel W L o pa q st' b' pa q ∧ Frame F b' ∧ Unhit F b' ∧ (WhiteWins b' → WhiteWins b) := by
  unfold qout' at hx
  obtain ⟨st1, h1, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨b', h2, h3⟩ := qout_sound hL hc hg h.swap hF hu h1 hl hon hd hsl hqa hhit
  exact ⟨b', h2.swap, h3⟩

/-- A far queen's way is free if no fixed piece, no part of the window and not the other queen is on it. -/
theorem Rel.slides_far (h : Rel W L o qa qb st b pa pb) {p q d : Square} {n : ℕ} (hn : 0 < n) (hq : q = p + n • d)
    (hf : ∀ m : ℕ, 0 < m → m < n → W.β (p + m • d) = none ∧ (∀ i < 1024, pos o i ≠ p + m • d) ∧
      p + m • d ≠ pa ∧ p + m • d ≠ pb) : Slides b p d q := by
  refine ⟨n, hn, hq, fun m h1 h2 => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := hf m h1 h2
  rw [h.out _ (fun i hi _ => h4 i hi) (fun e => h5 e.2) (fun e => h6 e.2), h3]

/-- The last room: White gives check and Black has no answer. `forced` with a square `k'` that is closed does not
hold, so this is a test of its own. -/
def mated (L : Lines) (m : St) : Bool :=
  Inner 5 m.k ∧
  ((dirs.all fun D => (0 < cell m.w (stp D m.k) ∧ cell m.w (stp D m.k) < 8) ∨
      att L (rep m m.k (stp D m.k)) false = true) &&
    ((hops.any fun D => cell m.w (stp D m.k) = 10 ∧ hit L m.w (stp D m.k) = false) ||
      dirs.any fun D => seen L m false D m.k = true ∧ ray L m.w D 32 m.k = true)) = true

theorem mated_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hf : Far L o b) (hh : mated L st = true) :
    InCheck b false ∧ ∀ u v, ¬ Legal b false u v := by
  unfold mated at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at hh
  obtain ⟨h5, hall, hchk⟩ := hh
  refine ⟨att_real hL h (h5.mono (by norm_num)) ?_, ?_⟩
  · unfold att
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    rcases hchk with ⟨D, hD, h6, -⟩ | ⟨D, hD, h6, -⟩
    · exact Or.inr (Or.inl ⟨D, hD, h6⟩)
    · exact Or.inl ⟨D, hD, h6⟩
  have hK := (h.king _).2 rfl
  have h4 : Inner 4 st.k := h5.mono (by norm_num)
  have h31 : Inner 1 st.k := h5.mono (by norm_num)
  rintro u v ⟨ku, hu, hv, hway, hsafe⟩
  have hway' : Way b u v ku := hway
  by_cases hku : ku = .king
  · subst hku
    obtain rfl := (h.king _).1 hu
    exfalso
    rw [ite_eq_right (by simp)] at hway
    obtain ⟨D, hD, hvD⟩ := mem_dirs_of_vec hway
    have it : Inner 3 (stp D st.k) := stp_inner hD h4
    have ev : v = pos o (stp D st.k) := by rw [pos_stp hD h31, hvD]; abel
    subst ev
    rcases hall D hD with h6 | h6
    · have h7 : ∃ k', dec (cell st.w (stp D st.k)) = some (false, k') := by
        generalize cell st.w (stp D st.k) = c at h6
        obtain ⟨h8, h9⟩ := h6
        interval_cases c <;> exact ⟨_, rfl⟩
      obtain ⟨k'', h7⟩ := h7
      exact hv k'' (by rw [h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num))), h7])
    · apply hsafe
      have hc6 := h.klt h5
      have hct : cell st.w (stp D st.k) = 0 ∨ 9 ≤ cell st.w (stp D st.k) := by
        by_contra h7
        push Not at h7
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
    rcases hchk with ⟨D, hD, h6, h7⟩ | ⟨D, hD, h6, h7⟩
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

/-- White mates in one. -/
theorem mated_wins (hL : Good L) {F : Board} (hc : Calm F L o) {S T : Square} (hleg : Legal b true S T)
    (hr : Rel W L o qa qb st (move b S T) pa pb) (hF : Frame F (move b S T)) (hu : Unhit F (move b S T))
    (h : mated L st = true) : WhiteWins b := by
  obtain ⟨h1, h2⟩ := mated_sound hL hr (hF.far hc hu) h
  exact wins_mate b S T hleg h1 h2

end InfiniteChess
