import conjectures.infinite_chess_undecidable.White

/-!
# White's plan, one leg at a time

A leg is a walk with the knights in one window, or one planned step of a queen with check. `leg_sound`: from the
first position of a leg White can force the second.
-/

namespace InfiniteChess

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ} {D : ℕ}
  {zr : List (Bool × ℕ)} {rows : List (Bool × ℕ × ℕ)} {x y : ℕ} {ls : TLines} {b : Board} {r : Bool → ℤ}

/-- The position can be shown in the window `(x, y)`. -/
def WP.Sh (g : Geo) (E : Pic) (x y : ℕ) (p : WP) : Prop :=
  p.Tame g E ∧ placeOk g E x y p.k p.X ∧ placeOk g E x y p.k p.Y ∧ p.l.Ok x y p.k

instance (g : Geo) (E : Pic) (x y : ℕ) (p : WP) : Decidable (p.Sh g E x y) := by unfold WP.Sh; infer_instance

theorem num_main (hW : Win g E x y ls) {z : Bool} {q : QK} (hq : q.main = true) :
    num g x y ls z q ≠ 0 ∧ num g x y ls z q < 100 := by
  have h1 : ∀ p, pick ls p ≠ 0 ∧ pick ls p < 100 := by
    intro p; have := hW.short; rcases pick_spec ls p with ⟨h1, -⟩ | ⟨h1, h2, -⟩ <;> omega
  cases q <;> simp [QK.main] at hq <;> exact h1 _

/-- The board of a position on White's way: queens on `pa` and `pb`. -/
def WP.board (H : Board) (h : ℤ) (p : WP) (pa pb : Square) : Board :=
  brd H h ((p.k.1, p.k.2, 6) :: p.l) (some pa) (some pb)

/-- Everything that holds for the boards of White's way. -/
structure Live (H : Board) (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (h w : ℤ) (r : Bool → ℤ) (p : WP) (b : Board)
    (pa pb : Square) : Prop where
  X : Placed H g r0 zs h w true (r true) p.X (some pa)
  Y : Placed H g r0 zs h w false (r false) p.Y (some pb)
  ne : pa ≠ pb
  eq : b = brd H h ((p.k.1, p.k.2, 6) :: p.l) (some pa) (some pb)

theorem Live.real {p : WP} {pa pb : Square} (hb : Live H g r0 zs h w r p b pa pb) :
    Real H g r0 zs h w r p.k p.l p.X p.Y b :=
  ⟨_, _, hb.X, hb.Y, fun _ h1 h2 => hb.ne ((Option.some.inj h1).trans (Option.some.inj h2).symm), hb.eq⟩

theorem live_of {p : WP} (hX : p.X.main = true) (hY : p.Y.main = true)
    (hb : Real H g r0 zs h w r p.k p.l p.X p.Y b) : ∃ pa pb, Live H g r0 zs h w r p b pa pb := by
  obtain ⟨pa, pb, h1, h2, h3, h4⟩ := hb
  obtain ⟨sa, rfl⟩ := h1.at_.some_of (by rintro e; rw [e] at hX; simp [QK.main] at hX)
  obtain ⟨sb, rfl⟩ := h2.at_.some_of (by rintro e; rw [e] at hY; simp [QK.main] at hY)
  exact ⟨sa, sb, h1, h2, fun e => h3 sa rfl (by rw [e]), h4⟩

theorem rows_lt {k : ℕ × ℕ} {q : QK} (hq : placeOk g E x y k q) : ∀ c ∈ q.rows, c < E.length := by
  cases q <;> simp only [placeOk] at hq <;> simp [QK.rows, hq]

theorem Live.frame (S : Field H g r0 D zs E h w zr rows) {p : WP} (hp : p.Tame g E) {pa pb : Square}
    (hb : Live H g r0 zs h w r p b pa pb) : Frame (fr H) b := by
  rw [hb.eq]
  have key : ∀ z q s, Placed H g r0 zs h w z (r z) q (some s) → q.main = true → H s = none := by
    intro z q s h1 h2
    refine (h1.z s rfl ?_).1
    rintro a b rfl; simp [QK.main] at h2
  refine frame_of S.site hp (fun q e => ?_) (fun q e => ?_)
  · obtain rfl := Option.some.inj e; exact key _ _ _ hb.X hp.1
  · obtain rfl := Option.some.inj e; exact key _ _ _ hb.Y hp.2.1

theorem Live.unhit (S : Field H g r0 D zs E h w zr rows) (hr : ∀ z, r0 z ≤ r z) {p : WP} (hp : p.Sh g E x y)
    {pa pb : Square} (hb : Live H g r0 zs h w r p b pa pb) : Unhit (fr H) b := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, -⟩ := hp
  intro q hq
  refine S.far_pawn ?_
  rw [hb.eq] at hq
  unfold brd at hq
  split_ifs at hq with h7
  · rcases h7 with h7 | h7 <;> obtain rfl := Option.some.inj h7
    · exact main_far S.site (hr _) h1 (rows_lt h5) hb.X.at_
    · exact main_far S.site (hr _) h2 (rows_lt h6) hb.Y.at_
  · exfalso
    split at hq
    · rename_i c hc
      obtain ⟨d, h8, -, h9⟩ := Dif.look_mem hc
      rcases List.mem_cons.1 h8 with rfl | h8
      · subst h9; simp [dec] at hq
      · rcases (h4 d h8).1 with h10 | h10 <;> rw [h10] at h9 <;> subst h9 <;> simp [dec] at hq
    · exact S.site.plain.queen q hq

/-- What the window shows. -/
def WP.st (g : Geo) (E : Pic) (x y : ℕ) (ls : TLines) (p : WP) : St :=
  view E x y p.l p.k (num g x y ls true p.X) (num g x y ls false p.Y) 0

theorem Live.rel (S : Field H g r0 D zs E h w zr rows) (hr : ∀ z, r0 z ≤ r z) (hW : Win g E x y ls) {p : WP}
    (hp : p.Sh g E x y) {pa pb : Square} (hb : Live H g r0 zs h w r p b pa pb) :
    Rel (Wd H g r0 zs) ls.raw (corner h x y) pa pb (p.st g E x y ls) b pa pb := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hp
  obtain ⟨ha0, ha⟩ := num_main (z := true) hW h1
  obtain ⟨hb0, hb'⟩ := num_main (z := false) hW h2
  have q0 : ∀ n, n < 100 → qof x y n = [] := fun n hn => by unfold qof; rw [ite_eq_right (by omega)]
  have hs : Seen g E x y ls p.k p.l p.X p.Y := by
    refine ⟨hW, ?_, ?_, h5, h6⟩
    · rw [q0 _ ha, q0 _ hb']; exact h7
    · intro d hd e; rcases (h4 d hd).1 with h8 | h8 <;> omega
  obtain ⟨pa', pb', h8, h9, h10, h11⟩ := hb.real.rel S.site hs hr
  have e : ∀ z q s s', q.main = true → Placed H g r0 zs h w z (r z) q (some s) → Placed H g r0 zs h w z (r z) q s' →
      s' = some s := by
    intro z q s s' h12 h13 h14
    obtain ⟨l, hl⟩ := main_line (z := z) h12
    obtain ⟨s'', rfl⟩ := h14.at_.some_of (by rintro e; rw [e] at h12; simp [QK.main] at h12)
    rw [h13.at_.main h12 hl, h14.at_.main h12 hl]
  obtain rfl := e _ _ _ _ h1 hb.X h8
  obtain rfl := e _ _ _ _ h2 hb.Y h9
  have h12 : p.st g E x y ls = vw E x y p.k p.l (num g x y ls true p.X) (num g x y ls false p.Y) 0 := by
    unfold WP.st vw; rw [q0 _ ha, q0 _ hb']; rfl
  rw [h12]
  exact h11

/-- Back from the window to the board. -/
theorem live_back (S : Field H g r0 D zs E h w zr rows) (hW : Win g E x y ls) {p : WP}
    (hp : p.Sh g E x y) {qa qb pa pb : Square}
    (hR : Rel (Wd H g r0 zs) ls.raw (corner h x y) qa qb (p.st g E x y ls) b pa pb)
    (hX : Placed H g r0 zs h w true (r true) p.X (some pa)) (hY : Placed H g r0 zs h w false (r false) p.Y (some pb)) :
    Live H g r0 zs h w r p b pa pb := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hp
  obtain ⟨ha0, ha⟩ := num_main (z := true) hW h1
  obtain ⟨hb0, hb'⟩ := num_main (z := false) hW h2
  refine ⟨hX, hY, hR.ne ha0 hb0, ?_⟩
  have h8 := board_eq S.site.fits hW.lies.1 hW.lies.2 h7 hR
  rw [h8]
  unfold farOf
  rw [ite_eq_left ⟨ha0, ha⟩, ite_eq_left ⟨hb0, hb'⟩]

/-! ### Knights -/

theorem knights (S : Field H g r0 D zs E h w zr rows) (hr : ∀ z, r0 z ≤ r z) (hW : Win g E x y ls)
    (hl : ∀ e ∈ ls, shutLine rows x e = true) {p q : WP} (hp : p.Sh g E x y) (hq : q.Sh g E x y)
    (eX : q.X = p.X) (eY : q.Y = p.Y) {m : List (ℕ × ℕ × ℕ)}
    (hm : kwalk ls.raw (p.st g E x y ls) m = some (q.st g E x y ls)) {pa pb : Square}
    (hb : Live H g r0 zs h w r p b pa pb) :
    ∃ b', Live H g r0 zs h w r q b' pa pb ∧ (WhiteWins b' → WhiteWins b) := by
  obtain ⟨b', h1, h2, h3, h4⟩ := kwalk_sound hW.good (S.calm hW hl) (S.guard _) m (hb.rel S hr hW hp)
    (hb.frame S hp.1) (hb.unhit S hr hp) hm
  exact ⟨b', live_back S hW hq h1 (by rw [eX]; exact hb.X) (by rw [eY]; exact hb.Y), h4⟩

/-- The same where all checks are given by knights: then the lines of the window may be any, for example a row that crosses
White's lane. -/
theorem knightsN (S : Field H g r0 D zs E h w zr rows) (hr : ∀ z, r0 z ≤ r z) (hW : Win g E x y ls)
    {p q : WP} (hp : p.Sh g E x y) (hq : q.Sh g E x y)
    (eX : q.X = p.X) (eY : q.Y = p.Y) {m : List (ℕ × ℕ × ℕ)}
    (hm : kwalkN ls.raw (p.st g E x y ls) m = some (q.st g E x y ls)) {pa pb : Square}
    (hb : Live H g r0 zs h w r p b pa pb) :
    ∃ b', Live H g r0 zs h w r q b' pa pb ∧ (WhiteWins b' → WhiteWins b) := by
  have hc : Calm (fr H) [] (corner h x y) := ⟨fun q p hq => by
    obtain ⟨h1, h2⟩ := fr_some.1 hq
    exact ⟨h2, by rintro rfl; exact S.site.plain.queen q h1, by rintro rfl; exact S.site.plain.king q h1⟩, by simp⟩
  obtain ⟨b', h1, h2, h3, h4⟩ := kwalkN_sound hW.good hc (S.guard _) m (hb.rel S hr hW hp)
    (hb.frame S hp.1) (hb.unhit S hr hp) hm
  exact ⟨b', live_back S hW hq h1 (by rw [eX]; exact hb.X) (by rw [eY]; exact hb.Y), h4⟩

/-- White mates with a knight. -/
def kmate (L : Lines) (st : St) (s t : ℕ) : Bool :=
  (Inner 2 s ∧ Inner 1 t ∧ cell st.w s = 10 ∧ cell st.w t = 0 ∧ t ≠ st.k ∧ Inner 1 st.k ∧
    (hops.any fun D => stp D s = t) = true) && mated L (mvAt st s t 10)

theorem mate_leg (S : Field H g r0 D zs E h w zr rows) (hr : ∀ z, r0 z ≤ r z) (hW : Win g E x y ls)
    (hl : ∀ e ∈ ls, shutLine rows x e = true) {p : WP} (hp : p.Sh g E x y) {s t : ℕ}
    (hm : kmate ls.raw (p.st g E x y ls) s t = true) {pa pb : Square}
    (hb : Live H g r0 zs h w r p b pa pb) : WhiteWins b := by
  have hc := S.calm hW hl
  have hL := hW.good
  have hF := hb.frame S hp.1
  have hu := hb.unhit S hr hp
  have hR := hb.rel S hr hW hp
  unfold kmate at hm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := hm
  have hs1 : Inner 1 s := h2.mono (by norm_num)
  have hbs : b (pos (corner h x y) s) = some (true, .knight) := by
    rw [hR.win s hs1.lt (hR.inner s hs1.lt hs1), h4]; rfl
  have hbt : b (pos (corner h x y) t) = none := by
    rw [hR.win t h3.lt (hR.inner t h3.lt h3), h5]; rfl
  have hr' := hR.mv hL hs1 h3 (Or.inr rfl) h4 (by omega) h6
  have hF' : Frame (fr H) (move b (pos (corner h x y) s) (pos (corner h x y) t)) :=
    hF.move (hF.loose hc hbs (Or.inl rfl)) (hF.empty hbt) (by rw [hbs]; simp)
  have hu' : Unhit (fr H) (move b (pos (corner h x y) s) (pos (corner h x y) t)) := by
    intro q hq
    rw [move_apply] at hq
    split_ifs at hq with e1 e2
    · rw [hbs] at hq; simp at hq
    · exact hu q hq
  refine mated_wins hL hc ?_ hr' hF' hu' h9
  refine ⟨.knight, hbs, by rw [hbt]; simp, ?_, S.guard _ _ hF' ⟨_, h7, hr'.king⟩⟩
  rw [ite_eq_right (by simp)]
  rw [List.any_eq_true] at h8
  obtain ⟨D, hD, h8⟩ := h8
  rw [decide_eq_true_eq] at h8
  change pos _ t - pos _ s ∈ jumps
  rw [← h8, pos_hop hD h2, add_sub_cancel_left]
  exact vec_mem_hops hD

/-! ### Queens -/

/-- The row on which she lands is open where she lands. -/
def rowFree (zs : List (Bool × ℤ)) (h : ℤ) (r0 : Bool → ℤ) (z : Bool) (r : ℤ) : QK → Prop
  | .l1 c => (z, (c : ℤ) + h) ∈ zs → r = r0 z
  | .l2 _ c' => (z, (c' : ℤ) + h) ∉ zs
  | _ => True

theorem main_z (S : Site H g r0 zs E h w) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {q : QK} (hq : q.main = true)
    (hrow : ∀ c ∈ q.rows, c < E.length) (hf : rowFree zs h r0 z r q) {p : Square} (hp : q.At g h w z r (some p)) :
    (Wd H g r0 zs).Z p := by
  have h1 := S.w_pos
  have h2 := S.len
  have h3 := (S.wide z).mono hr
  have h4 := h3.far
  have h5 := h3.h0
  have h6 := h3.col_lt z
  have h7 := g.col_nonneg z
  cases q <;> simp [QK.main] at hq
  · rw [hp.main rfl rfl]; exact S.z_col z _
  · rename_i c
    rw [hp.main rfl rfl]
    have hc := hrow c (by simp [QK.rows])
    refine S.row_free (left := z) (by omega) (by omega) ?_ ?_
    · cases z <;> simp only [QK.dist, sg, Bool.false_eq_true, ↓reduceIte] <;> have := h3.mw <;> omega
    · rintro ⟨z1, y⟩ hz hy rfl
      simp only at hy
      subst hy
      have h8 := hf hz
      cases z1 <;> simp only [QK.dist, zcol, sg, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · rw [hp.main rfl rfl]; exact S.z_col z _
  · rename_i c c'
    rw [hp.main rfl rfl]
    have hc := hrow c (by simp [QK.rows])
    have hc' := hrow c' (by simp [QK.rows])
    refine S.row_free (left := z) (by omega) (by omega) ?_ ?_
    · cases z <;> simp only [QK.dist, sg, Bool.false_eq_true, ↓reduceIte] <;> have := h3.mw <;> omega
    · rintro ⟨z1, y⟩ hz hy rfl
      simp only at hy
      subst hy
      exact absurd hz hf
  · rw [hp.main rfl rfl]; exact S.z_col z _

/-- **The planned step is free.** -/
theorem next_slides (S : Field H g r0 D zs E h w zr rows) (hr : ∀ z, r0 z ≤ r z) (hpar : ∀ z, (r z - r0 z) % 2 = 0)
    (hW : Win g E x y ls) {o : Square} (ho : o = corner h x y) {st : St} {qa qb pa pb : Square}
    (hR : Rel (Wd H g r0 zs) ls.raw o qa qb st b pa pb) {z : Bool} {q q' q0 : QK} {e : LT} (hn : q.next z e = some q')
    (hrow0 : ∀ c ∈ q.rows, c < E.length) (hrow : ∀ c ∈ q'.rows, c < E.length)
    {p p' s : Square} (hs : pa = p ∧ pb = s ∨ pa = s ∧ pb = p) (hp : q.At g h w z (r z) (some p))
    (hp' : q'.At g h w z (r z) (some p')) (h0 : q0.main = true) (hs0 : q0.At g h w (!z) (r !z) (some s))
    (hsh : ∀ c c', q' = .sh c c' → r0 z ≤ r z + 2 * sg z * ((c' : ℤ) - c)) (hq' : q'.main = true) :
    ∃ d ∈ straight ∪ diagonal, Slides b p d p' ∧ p' ≠ s := by
  have h1 := S.site.w_pos
  have h2 := S.site.len
  have h3 := (S.site.wide z).mono (hr z)
  have h4 := (S.site.wide z).far
  have h5 := S.pos
  have h6 := S.Dw
  have hpr := S.wild.par
  have hl := hW.lies
  unfold Lies at hl
  have hmw := h3.mw
  have hh := h3.h0
  have hst := h3.st
  have hpp := hpar z
  have hpp' := hpar !z
  have hpz : ((g.col z : ℤ) + r z + g.col (!z) + r (!z)) % 2 = 1 := by
    cases z <;> simp only [Geo.col, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  have hcs := main_par h0 hs0
  obtain ⟨d, hd, n, hn0, e1, hm⟩ := next_way h3 hn (fun c hc => by have := hrow0 c hc; omega)
    (fun c hc => by have := hrow c hc; omega) hp hp' (hr z) h5 h6 h4 (hpar z) hsh
  have hd0 : d ≠ 0 := by rintro rfl; revert hd; decide
  refine ⟨d, hd, hR.slides_far hn0 e1 fun m h7 h8 => ?_, ?_⟩
  · obtain ⟨m1, m2, m3, m4, m5⟩ := hm m h7 h8
    have n1 : p + m • d ≠ s := by
      intro e2
      rw [← e2] at hcs
      omega
    have n2 : p + m • d ≠ p := by
      intro e2
      have h9 : (m : ℤ) • d = 0 := by rw [natCast_zsmul]; simpa using e2
      rcases smul_eq_zero.1 h9 with h9 | h9
      · omega
      · exact hd0 h9
    refine ⟨?_, fun i hi e2 => ?_, ?_⟩
    · change H _ = none
      by_contra h9
      rcases S.wild.rest _ h9 with h10 | ⟨⟨z1, y1⟩, hz1, h10⟩ | ⟨z1, h10⟩
      · omega
      · have h11 := S.site.zs_le _ hz1
        have h12 := S.site.zcol_far hz1
        have h13 := h3.col_lt z
        have h14 := g.col_nonneg z
        by_cases h15 : z1 = z
        · subst h15
          exact m3 y1 h11.1 h11.2 h10
        · rw [h10] at m5
          simp only at m5 h12
          cases z <;> cases z1 <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at * <;> first | omega | exact h15 trivial
      · by_cases h15 : z1 = z
        · subst h15; exact m4 h10
        · obtain rfl : z1 = !z := by cases z <;> cases z1 <;> simp_all
          rw [h10] at m2
          simp only at m2
          clear hm m1 m3 m4 m5 h10 h9
          cases z <;> simp only [sg, Geo.col, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;> omega
    · rw [ho, pos_corner] at e2
      rw [← e2] at m1
      simp only at m1
      omega
    · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨n2, n1⟩
      · exact ⟨n1, n2⟩
  · intro e2
    have h9 := main_par hq' hp'
    rw [e2] at h9
    omega

/-- What a planned step means for the counters: she lands on `X'`, afterwards the place is called `X''`. -/
def QK.eff (D : ℕ) (zr : List (Bool × ℕ)) (z : Bool) (X' X'' : QK) (ef : Option Slab) : Bool :=
  match X' with
  | .home | .dn _ => X'' = X' ∧ ef = none
  | .l1 c => X'' = X' ∧ ef = if (z, c) ∈ zr then some (if z then .xz else .yz) else none
  | .l2 _ c' => X'' = X' ∧ (z, c') ∉ zr ∧ ef = none
  | .sh c c' => X'' = .home ∧
      if z then (c' = c + D ∧ ef = some .xp) ∨ (c = c' + D ∧ ef = some .xm)
      else (c = c' + D ∧ ef = some .yp) ∨ (c' = c + D ∧ ef = some .ym)
  | _ => false

theorem eff_sound {z : Bool} {X' X'' : QK} {ef : Option Slab} (he : QK.eff D zr z X' X'' ef = true) {v v' : Cnt}
    (hv : Eff ef v v') (hzr : ∀ z : Bool, ∀ c : ℕ, c < E.length → (z, (c : ℤ) + h) ∈ zs → (z, c) ∈ zr)
    (hrow : ∀ c ∈ X'.rows, c < E.length) :
    X'.main = true ∧ X''.main = true ∧ rowFree zs h r0 z (dist r0 D v z) X' ∧ dist r0 D v' (!z) = dist r0 D v (!z) ∧
      (∀ c c', X' = .sh c c' → r0 z ≤ dist r0 D v z + 2 * sg z * ((c' : ℤ) - c)) ∧
      ∀ p, Placed H g r0 zs h w z (dist r0 D v z) X' p → Placed H g r0 zs h w z (dist r0 D v' z) X'' p := by
  unfold QK.eff at he
  cases X' with
  | home =>
    simp only [decide_eq_true_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain rfl : v' = v := hv
    exact ⟨rfl, rfl, trivial, rfl, by simp, fun _ => id⟩
  | dn c =>
    simp only [decide_eq_true_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain rfl : v' = v := hv
    exact ⟨rfl, rfl, trivial, rfl, by simp, fun _ => id⟩
  | l1 c =>
    simp only [decide_eq_true_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hc := hrow c (by simp [QK.rows])
    split_ifs at hv with h1 h2
    · subst h2
      obtain ⟨h3, rfl⟩ := hv
      refine ⟨rfl, rfl, fun _ => ?_, rfl, by simp, fun _ => id⟩
      simp [dist, h3]
    · have h2 : z = false := by simpa using h2
      subst h2
      obtain ⟨h3, rfl⟩ := hv
      refine ⟨rfl, rfl, fun _ => ?_, rfl, by simp, fun _ => id⟩
      simp [dist, h3]
    · obtain rfl : v' = v := hv
      exact ⟨rfl, rfl, fun h4 => absurd (hzr z c hc h4) h1, rfl, by simp, fun _ => id⟩
  | l2 c c' =>
    simp only [decide_eq_true_eq] at he
    obtain ⟨rfl, h1, rfl⟩ := he
    obtain rfl : v' = v := hv
    have hc := hrow c' (by simp [QK.rows])
    exact ⟨rfl, rfl, fun h4 => absurd (hzr z c' hc h4) h1, rfl, by simp, fun _ => id⟩
  | sh c c' =>
    simp only [decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    suffices key : dist r0 D v' (!z) = dist r0 D v (!z) ∧ dist r0 D v' z = dist r0 D v z + 2 * sg z * ((c' : ℤ) - c) by
      refine ⟨rfl, rfl, trivial, key.1, ?_, fun p hp => hp.home_of_sh key.2⟩
      intro c1 c1' h1
      obtain ⟨rfl, rfl⟩ := QK.sh.inj h1
      rw [← key.2]; exact dist_le _ _ _
    cases z <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> rcases he with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      obtain ⟨h2, h3⟩ := hv <;> simp only [dist, h1, h2, h3, sg, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      push_cast <;> refine ⟨?_, ?_⟩ <;> first | trivial | ring
  | _ => simp at he

theorem dist_par (D : ℕ) (v : Cnt) (z : Bool) : (dist r0 D v z - r0 z) % 2 = 0 := by
  unfold dist
  rw [add_sub_cancel_left, mul_assoc]
  exact Int.mul_emod_right _ _

/-- Queen `z` goes to the line number `n` of the window with check; Black's king goes to `k'`. -/
def queenOk (g : Geo) (E : Pic) (D : ℕ) (zr : List (Bool × ℕ)) (x y : ℕ) (ls : TLines) (p q : WP) (ef : Option Slab)
    (z : Bool) (n k' : ℕ) : Bool :=
  (2 ≤ n : Bool) && match ls[n - 2]? with
  | none => false
  | some e => if z then
      (match p.X.next true e.2 with
        | none => false
        | some X' => (placeOk g E x y p.k X' : Bool) && (QK.eff D zr true X' q.X ef && ((q.Y = p.Y : Bool) &&
            (qout ls.raw (p.st g E x y ls) n k' = some (view E x y q.l q.k n (num g x y ls false p.Y) 0) : Bool))))
    else
      (match p.Y.next false e.2 with
        | none => false
        | some Y' => (placeOk g E x y p.k Y' : Bool) && (QK.eff D zr false Y' q.Y ef && ((q.X = p.X : Bool) &&
            (qout' ls.raw (p.st g E x y ls) n k' = some (view E x y q.l q.k (num g x y ls true p.X) n 0) : Bool))))

theorem next_line {z : Bool} {q q' : QK} {e : LT} (hn : q.next z e = some q') : q'.line z = some e := by
  cases q <;> cases e <;> simp only [QK.next, reduceCtorEq] at hn <;> split_ifs at hn <;> obtain rfl := Option.some.inj hn <;>
    simp_all [QK.line]
  exact Bool.eq_not_of_ne (fun e => by simp_all)

theorem land_on (S : Field H g r0 D zs E h w zr rows) (hW : Win g E x y ls) {z : Bool} {r : ℤ} (hr : r0 z ≤ r)
    {q' : QK} (hq : q'.main = true) (hrow : ∀ c ∈ q'.rows, c < E.length) {e : ℕ × LT} (he : e ∈ ls)
    (hl : q'.line z = some e.2) {p' : Square} (hp : q'.At g h w z r (some p')) (hz : (Wd H g r0 zs).Z p') :
    onLine (Wd H g r0 zs) (corner h x y) (e.1, e.2.dir) p' := by
  have h1 := S.site.w_pos
  have h2 := S.site.len
  have h3 := (S.site.wide z).mono hr
  have hn : q'.Near h w := by
    cases q' <;> simp [QK.main] at hq <;> simp only [QK.Near] <;> simp [QK.rows] at hrow <;> omega
  obtain ⟨d, h4, h5, h6, -⟩ := hp.far h3 hn hl
  have hd : 50 * w ≤ d := by
    have := h3.far
    have h7 : q'.lvl = 6 := by cases q' <;> simp [QK.main] at hq <;> rfl
    rw [h7, abs_le] at h4; push_cast at h4; omega
  rw [on_line_iff S.site hW.lies (hW.ok e he), h5, holds_far S.site hW.lies (hW.ok e he) h6 ?_ hd (by rw [← h5]; exact hz)]
  intro b c h7
  rw [h7] at hl
  refine hrow c ?_
  cases q' <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.row.injEq] at hl <;> simp [QK.rows, hl] 
  simp [QK.main] at hq

theorem queens (S : Field H g r0 D zs E h w zr rows) (hW : Win g E x y ls)
    (hl : ∀ e ∈ ls, shutLine rows x e = true) {p q : WP} (hp : p.Sh g E x y) (hq : q.Sh g E x y) {ef : Option Slab}
    {z : Bool} {n k' : ℕ} (hm : queenOk g E D zr x y ls p q ef z n k' = true) {v v' : Cnt} (hv : Eff ef v v') {pa pb : Square}
    (hb : Live H g r0 zs h w (dist r0 D v) p b pa pb) :
    ∃ b' pa' pb', Live H g r0 zs h w (dist r0 D v') q b' pa' pb' ∧ (WhiteWins b' → WhiteWins b) := by
  have hr : ∀ z, r0 z ≤ dist r0 D v z := dist_le D v
  have hc := S.calm hW hl
  have hF := hb.frame S hp.1
  have hu := hb.unhit S hr hp
  have hR := hb.rel S hr hW hp
  unfold queenOk at hm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨hn2, hm⟩ := hm
  split at hm
  · simp at hm
  rename_i e he
  have hel := List.mem_of_getElem? he
  have hraw : ls.raw[n - 2]? = some (e.1, e.2.dir) := by rw [TLines.raw, List.getElem?_map, he]; rfl
  have hn : n < 100 := by
    have := (List.getElem?_eq_some_iff.1 he).1; have := hW.short; omega
  have hp0 := hp
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hp0
  cases z with
  | true =>
    simp only [↓reduceIte] at hm
    split at hm
    · simp at hm
    rename_i X' hX'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨m1, m2, m3, m4⟩ := hm
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eff_sound (H := H) (g := g) (w := w) m2 hv S.zr (rows_lt m1)
    obtain ⟨p', hp'⟩ : ∃ p', X'.At g h w true (dist r0 D v true) (some p') := by
      cases X' <;> simp [QK.main] at e1 <;> exact ⟨_, _, rfl, rfl⟩
    have hz := main_z S.site (hr true) e1 (rows_lt m1) e3 hp'
    obtain ⟨d, h8, h9, h10⟩ := next_slides S hr (dist_par D v) hW rfl hR hX' (rows_lt h5) (rows_lt m1) (Or.inl ⟨rfl, rfl⟩)
      hb.X.at_ hp' h2 hb.Y.at_ e5 e1
    obtain ⟨b', h11, -, -, h12⟩ := qout_sound hW.good hc (S.guard _) hR hF hu m4 hraw
      (land_on S hW (hr true) e1 (rows_lt m1) hel (next_line hX') hp' hz) h8 h9 (fun _ => h10)
      (S.far_pawn (main_far S.site (hr true) e1 (rows_lt m1) hp'))
    refine ⟨b', p', pb, ⟨e6 _ ⟨hp', fun s hs _ => ?_⟩, ?_, ?_, ?_⟩, h12⟩
    · obtain rfl := Option.some.inj hs; exact hz
    · rw [m3]; change Placed H g r0 zs h w false (dist r0 D v' (!true)) _ _; rw [e4]; exact hb.Y
    · exact h10
    · have h13 := board_eq S.site.fits hW.lies.1 hW.lies.2 hq.2.2.2 h11
      rw [h13]
      obtain ⟨n1, n2⟩ := num_main (z := false) hW h2
      unfold farOf
      rw [ite_eq_left ⟨by omega, hn⟩, ite_eq_left ⟨n1, n2⟩]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    split at hm
    · simp at hm
    rename_i Y' hY'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨m1, m2, m3, m4⟩ := hm
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := eff_sound (H := H) (g := g) (w := w) m2 hv S.zr (rows_lt m1)
    obtain ⟨p', hp'⟩ : ∃ p', Y'.At g h w false (dist r0 D v false) (some p') := by
      cases Y' <;> simp [QK.main] at e1 <;> exact ⟨_, _, rfl, rfl⟩
    have hz := main_z S.site (hr false) e1 (rows_lt m1) e3 hp'
    obtain ⟨d, h8, h9, h10⟩ := next_slides S hr (dist_par D v) hW rfl hR hY' (rows_lt h6) (rows_lt m1) (Or.inr ⟨rfl, rfl⟩)
      hb.Y.at_ hp' h1 hb.X.at_ e5 e1
    obtain ⟨b', h11, -, -, h12⟩ := qout'_sound hW.good hc (S.guard _) hR hF hu m4 hraw
      (land_on S hW (hr false) e1 (rows_lt m1) hel (next_line hY') hp' hz) h8 h9 (fun _ => h10)
      (S.far_pawn (main_far S.site (hr false) e1 (rows_lt m1) hp'))
    refine ⟨b', pa, p', ⟨?_, e6 _ ⟨hp', fun s hs _ => ?_⟩, ?_, ?_⟩, h12⟩
    · rw [m3]; change Placed H g r0 zs h w true (dist r0 D v' (!false)) _ _; rw [e4]; exact hb.X
    · obtain rfl := Option.some.inj hs; exact hz
    · exact h10.symm
    · have h13 := board_eq S.site.fits hW.lies.1 hW.lies.2 hq.2.2.2 h11
      rw [h13]
      obtain ⟨n1, n2⟩ := num_main (z := true) hW h1
      unfold farOf
      rw [ite_eq_left ⟨n1, n2⟩, ite_eq_left ⟨by omega, hn⟩]

end InfiniteChess
