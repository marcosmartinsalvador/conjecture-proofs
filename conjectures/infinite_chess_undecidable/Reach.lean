import conjectures.infinite_chess_undecidable.Spot

/-!
# Where the queens can be after one move of White

`possQ` lists the places that a queen from the place `q` can have when the checker's number for her is `a`.
-/

namespace InfiniteChess

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ} {x y : ℕ}
  {k : ℕ × ℕ} {l : Dif} {ls : TLines}

theorem Pic.free_of {E : Pic} {c a n : ℕ} (hE : ∀ x, a ≤ x → x < a + n → E.sq x c = 0) : E.free c a n = true := by
  unfold Pic.free
  rw [decide_eq_true_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit]
  unfold Pic.sq at hE
  generalize E.getD c 0 = w at *
  by_cases hj : j < 4 * n
  · have h1 := hE (a + j / 4) (by omega) (by omega)
    have h2 := congrArg (fun z : ℕ => z.testBit (j % 4)) h1
    simp only [testBit_cell, Nat.zero_testBit] at h2
    rw [decide_eq_true (by omega : j % 4 < 4), Bool.true_and, show 4 * (a + j / 4) + j % 4 = 4 * a + j by omega] at h2
    simp [h2]
  · simp [hj]

/-- The square where two lines cross, if the queen can get there. -/
def crossL (g : Geo) (E : Pic) (x y : ℕ) (l0 : LT) (e : ℕ × LT) : List QK :=
  match l0, e.2 with
  | .col z _, .row _ c | .col z _, .blk _ c _ => if onSeg g x y e (g.col z) c = true then [.loc (g.col z) c] else []
  | .row left c, .col z _ => if onSeg g x y e (g.col z) c = true ∧ (c < y ∨ y + 32 ≤ c →
      (if left then E.free c 0 (g.col z) else E.free c (g.col z + 1) (g.m - (g.col z + 1))) = true) then [.loc (g.col z) c] else []
  | _, _ => []

/-- She can come to the square `(a, b)` of the picture. -/
def possW (g : Geo) (l0 : LT) (a b : ℕ) : Bool :=
  match l0 with
  | .col z _ => a = g.col z
  | .row _ c => b = c
  | .blk _ _ _ => true

/-- The places of a queen that has moved and has now the number `a`; `none` where nothing is claimed. -/
def possQ (g : Geo) (E : Pic) (x y : ℕ) (ls : TLines) (z : Bool) (q : QK) (a : ℕ) : Option (List QK) :=
  if a = 0 then some [.dead] else
  if 100 ≤ a then
    match q with
    | .dead => none
    | .loc _ _ => some [.loc (x + (a - 100) % 32) (y + (a - 100) / 32)]
    | q => match q.line z with
      | none => none
      | some l0 => if possW g l0 (x + (a - 100) % 32) (y + (a - 100) / 32) then
          some [.loc (x + (a - 100) % 32) (y + (a - 100) / 32)] else some []
  else match q.line z, (if a = 1 then none else ls[a - 2]?) with
    | some l0, some e => if l0.Fine e.2 then some (possF z q e.2 ++ crossL g E x y l0 e) else none
    | _, _ => none

/-- The same for a queen that has not moved. -/
def possS (q : QK) (a : ℕ) : Option (List QK) :=
  if a = 0 then some [.dead] else if q = .dead then none else some [q]

/-- A far queen that comes to a square near the tower stays on her line. -/
theorem far_near (S : Site H g r0 zs E h w) {l0 : LT} (hl : ∀ b c p, l0 ≠ .blk b c p) {d : ℤ} (hd : 50 * w ≤ d)
    {a b : ℕ} (ha : a < g.m) (hb : b < E.length) (hc : ∀ b c, l0 = .row b c → c < E.length)
    (hq : Aims (l0.pt g h d) ((a : ℤ), (b : ℤ) + h)) : possW g l0 a b = true := by
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  have h3 := (S.wide true).h0
  have h4 := S.len
  have hcol := fun z => (S.wide true).col_lt z
  have hcol' := fun z => g.col_nonneg z
  cases l0 with
  | blk b c p => exact absurd rfl (hl b c p)
  | col z up =>
    have := hcol z; have := hcol' z
    simp only [possW, decide_eq_true_eq]
    cases up <;> simp only [LT.pt, Aims, Bool.false_eq_true, ↓reduceIte] at hq <;> omega
  | row left c =>
    have := hc left c rfl
    simp only [possW, decide_eq_true_eq]
    cases left <;> simp only [LT.pt, Aims, Bool.false_eq_true, ↓reduceIte] at hq <;> omega

theorem lvl_le {q : QK} (hq : placeOk g E x y k q) : q.lvl ≤ 40 := by
  cases q with
  | ap l1 n => cases l1 <;> simp only [placeOk, QK.lvl] at hq ⊢ <;> omega
  | _ => simp [QK.lvl]

theorem Placed.far (S : Site H g r0 zs E h w) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {q : QK} {p : Square}
    (hp : Placed H g r0 zs h w z r q (some p)) (hq : placeOk g E x y k q) {l0 : LT} (hl : q.line z = some l0) :
    ∃ d, 50 * w ≤ d ∧ p = l0.pt g h d ∧ (∀ b c p, l0 ≠ .blk b c p) ∧ (∀ b c, l0 = .row b c → c < E.length) := by
  have hw := (S.wide z).mono hr
  obtain ⟨d, h5, h6, h7, -⟩ := hp.at_.far hw (hq.near S.len) hl
  refine ⟨d, ?_, h6, h7, ?_⟩
  · have := hw.far
    have := S.w_pos
    have hlv := lvl_le hq
    have hlw : (q.lvl : ℤ) * w ≤ 40 * w := by nlinarith
    rw [abs_le] at h5; omega
  · rintro b c rfl
    cases q <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.row.injEq] at hl <;> simp only [placeOk] at hq
    · omega
    · omega
    · subst hl; simp only at hq; omega

/-- **The list is complete.** -/
theorem possQ_sound (S : Site H g r0 zs E h w) (hW : Win g E x y ls) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {q : QK}
    {p p' : Square} (hp : Placed H g r0 zs h w z r q (some p)) (hq : placeOk g E x y k q)
    (hm : QM (Wd H g r0 zs) (corner h x y) p p') {a : ℕ} (ha : a ≠ 0)
    (hz : a < 100 → (Wd H g r0 zs).Z p')
    (hon : 2 ≤ a → a < 100 → ∃ l, ls.raw[a - 2]? = some l ∧ onLine (Wd H g r0 zs) (corner h x y) l p')
    (hat : 100 ≤ a → Inner 1 (a - 100) ∧ p' = pos (corner h x y) (a - 100)) {L : List QK}
    (hL : possQ g E x y ls z q a = some L) : ∃ q' ∈ L, Placed H g r0 zs h w z r q' (some p') := by
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  have h3 := (S.wide true).h0
  have h4 := S.len
  have hLi := hW.lies
  unfold Lies at hLi
  unfold possQ at hL
  rw [ite_eq_right ha] at hL
  by_cases h100 : 100 ≤ a
  · rw [ite_eq_left h100] at hL
    obtain ⟨h5, h6⟩ := hat h100
    rw [pos_corner] at h6
    have hloc : Placed H g r0 zs h w z r (.loc (x + (a - 100) % 32) (y + (a - 100) / 32)) (some p') :=
      ⟨by rw [h6]; rfl, fun s _ h7 => absurd rfl (h7 _ _)⟩
    unfold Inner at h5
    have far : ∀ l0, q.line z = some l0 → possW g l0 (x + (a - 100) % 32) (y + (a - 100) / 32) = true := by
      intro l0 hl0
      obtain ⟨d, h7, h8, h9, h10⟩ := hp.far S hr hq hl0
      refine far_near S h9 h7 (by omega) (by omega) h10 ?_
      rw [← h8, ← h6]; exact hm.aims
    cases q with
    | dead => simp at hL
    | loc a0 b0 =>
      simp only [Option.some.injEq] at hL
      subst hL
      exact ⟨_, List.mem_singleton_self _, hloc⟩
    | _ =>
      simp only [QK.line] at hL far
      rw [ite_eq_left (far _ rfl)] at hL
      simp only [Option.some.injEq] at hL
      subst hL
      exact ⟨_, List.mem_singleton_self _, hloc⟩
  · rw [ite_eq_right h100] at hL
    have h5 : a ≠ 1 := by
      rintro rfl
      simp only [↓reduceIte] at hL
      split at hL <;> simp_all
    rw [ite_eq_right h5] at hL
    cases e0 : q.line z with
    | none => rw [e0] at hL; simp at hL
    | some l0 =>
    cases e1 : ls[a - 2]? with
    | none => rw [e0, e1] at hL; simp at hL
    | some e =>
      rw [e0, e1] at hL
      simp only at hL
      split_ifs at hL with hf
      simp only [Option.some.injEq] at hL
      subst hL
      have he : e ∈ ls := List.mem_of_getElem? e1
      have hz' := hz (by omega)
      obtain ⟨l', h6, h7⟩ := hon (by omega) (by omega)
      rw [TLines.raw, List.getElem?_map, e1] at h6
      simp only [Option.map_some, Option.some.injEq] at h6
      subst h6
      rw [on_line_iff S hW.lies (hW.ok e he)] at h7
      have hok := hW.ok e he
      have hlt := hok.1
      have hcol' := fun z => g.col_nonneg z
      have hcm : ∀ z, g.col z < g.m := by
        intro z; have := (S.wide true).st; have := (S.wide true).tm
        cases z <;> simp only [Geo.col, Bool.false_eq_true, ↓reduceIte] <;> omega
      obtain ⟨d, h8, h9, h10, h11⟩ := hp.far S hr hq e0
      have hcc : ∀ b c p, e.2 = .row b c ∨ e.2 = .blk b c p → c = y + e.1 / 32 := by
        obtain ⟨-, -, -, h12⟩ := hok
        rintro b c p (h13 | h13) <;> rw [h13] at h12 <;> simp only at h12 <;> omega
      have hin : ∀ b c p0, e.2 = .blk b c p0 → 0 ≤ p'.1 ∧ p'.1 ≤ w := by
        intro b c p0 e2
        rw [e2] at h7
        obtain ⟨-, -, -, h12⟩ := hok
        rw [e2] at h12
        simp only [LT.Holds, LT.Beyond, start] at h7 h12
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 h12 <;> omega
      rcases possF_sound ((S.wide z).mono hr) (hq.near S.len) hp.at_ e0 hf
          (fun b c p hbc => by have := hcc b c p hbc; omega)
          (e := start h x y e) (by simp only [start]; omega) (by simp only [start]; omega) h7.1 hin hm.aims with
        ⟨q', h12, h13⟩ | ⟨z', c, h12, h13⟩
      · exact ⟨q', List.mem_append_left _ h12, h13, fun s hs _ => by
          obtain rfl := Option.some.inj hs; exact hz'⟩
      · -- where the lines cross
        have hc : c < E.length := by
          cases l0 <;> cases e2 : e.2 <;> rw [e2] at h12 <;> simp only [LT.cross, Option.some.injEq, reduceCtorEq,
            Prod.mk.injEq] at h12
          · have := hcc _ _ 0 (Or.inl e2); omega
          · have := hcc _ _ _ (Or.inr e2); omega
          · have := h11 _ _ rfl; omega
        have hseg : onSeg g x y e (g.col z') c = true := by
          rw [h13] at h7 hz'
          exact (holds_seg S hz').1 h7
        have hpl : Placed H g r0 zs h w z r (.loc (g.col z') c) (some p') :=
          ⟨by rw [h13]; rfl, fun s _ h7 => absurd rfl (h7 _ _)⟩
        refine ⟨_, List.mem_append_right _ ?_, hpl⟩
        unfold crossL
        cases l0 <;> cases e2 : e.2 <;> rw [e2] at h12 <;> simp only [LT.cross, Option.some.injEq, reduceCtorEq,
          Prod.mk.injEq] at h12 <;> obtain ⟨rfl, rfl⟩ := h12
        · simp [hseg]
        · simp [hseg]
        · rename_i left c z' up
          simp only
          rw [ite_eq_left]
          · exact List.mem_singleton_self _
          refine ⟨hseg, fun h14 => ?_⟩
          -- the way along the row
          have hd2 : p.2 = (c : ℤ) + h := by rw [h9]; rfl
          obtain ⟨dv, hdv, n, hn, h15, h16⟩ := hm
          have hdp := hcol' z'
          have hcz := hcm z'
          have hway : ∀ a : ℕ, a < g.m → (if left then a < g.col z' else g.col z' < a) → E.sq a c = 0 := by
            intro a ha1 ha2
            rw [← S.sq ha1 hc]
            have h17 : dv = ((if left then 1 else -1 : ℤ), 0) ∧ (n : ℤ) = if left then g.col z' + d else d - g.col z' := by
              rw [h13, h9] at h15
              simp only [straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hdv
              cases left <;> rcases hdv with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
                simp only [LT.pt, Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq,
                  nsmul_eq_mul, mul_zero, mul_one, mul_neg] at h15 ⊢ <;> first | omega | exact ⟨by simp, by omega⟩
            obtain ⟨rfl, h18⟩ := h17
            have h19 := h16 (if left then a + d else d - a).toNat
            have h20 : p + (if left then a + d else d - a).toNat • ((if left then 1 else -1 : ℤ), (0 : ℤ)) =
                ((a : ℤ), (c : ℤ) + h) := by
              rw [h9]
              cases left <;> simp only [LT.pt, Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, Prod.mk_add_mk,
                Prod.mk.injEq, nsmul_eq_mul, mul_zero, mul_one, mul_neg] at ha2 ⊢ <;> constructor <;> omega
            rw [h20] at h19
            refine h19 ?_ ?_ ?_
            · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha2 ⊢ <;> omega
            · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha2 h18 ⊢ <;> omega
            · intro i hi h21
              rw [pos_corner, Prod.mk.injEq] at h21
              omega
          cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at hway ⊢
          · exact Pic.free_of fun a ha1 ha2 => hway a (by omega) (by omega)
          · exact Pic.free_of fun a ha1 ha2 => hway a (by omega) (by omega)

/-- The pawn beside the column stops the step home from a counter that is zero. -/
theorem no_step_home (S : Site H g r0 zs E h w) {o : Square} {z : Bool} {r D : ℤ} (hr : r0 z ≤ r) {c c' : ℕ}
    (hc : c < E.length) (hc' : c' < E.length)
    (hN : H ((g.col z : ℤ) - sg z, sg z * (r0 z - 2 * D - 1)) ≠ none) {p p' : Square}
    (hp : (QK.l2 c c').At g h w z r (some p)) (hp' : (QK.sh c c').At g h w z r (some p'))
    (hm : QM (Wd H g r0 zs) o p p') (e : r + 2 * sg z * (c' - c) = r0 z - 2 * D)
    (ho : ∀ i < 1024, (pos o i).2 ≤ w ∧ 0 ≤ (pos o i).2) : False := by
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  have h3 := (S.wide true).h0
  have h4 := S.len
  have h5 := (S.wide z).far
  obtain ⟨l1, e1, e2⟩ := hp
  obtain ⟨l2, e3, e4⟩ := hp'
  simp only [QK.line, Option.some.injEq] at e1 e3
  subst e1 e3
  simp only [Option.some.injEq] at e2 e4
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = r + sg z * (c' - 2 * c - h) := by
    refine ⟨(r + sg z * (c' - 2 * c - h)).toNat, ?_⟩
    cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h6 : (sg z, sg z) ∈ kdirs := by cases z <;> decide
  have h7 : p' = p + n • ((sg z, sg z) : Square) := by
    rw [e2, e4]
    cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk.injEq, nsmul_eq_mul] at hn ⊢ <;> constructor <;> linarith
  have hn1 : 1 < n := by
    cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at hn <;> omega
  have h8 : p + (n - 1) • ((sg z, sg z) : Square) = ((g.col z : ℤ) - sg z, sg z * (r0 z - 2 * D - 1)) := by
    have h9 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
    rw [e2]
    cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk.injEq, nsmul_eq_mul, h9] at hn e ⊢ <;> constructor <;> linarith
  refine hN ?_
  rw [← h8]
  refine hm.clear h6 h7 (by omega) (by omega) fun i hi h9 => ?_
  have h10 := ho i hi
  rw [h9, h8] at h10
  simp only at h10
  cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at h10 e <;> omega

/-- On a row that ends at a pawn a queen from home can stand only if her counter is zero. -/
theorem zero_row (S : Site H g r0 zs E h w) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {c : ℕ} (hc : c < E.length)
    (hz : (z, (c : ℤ) + h) ∈ zs) {p : Square} (hp : Placed H g r0 zs h w z r (.l1 c) (some p)) : r = r0 z := by
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  have h3 := (S.wide true).h0
  have h4 := S.len
  have h5 := (S.wide z).far
  have h6 := (hp.z p rfl (by simp)).2
  obtain ⟨l1, e1, e2⟩ := hp.at_
  simp only [QK.line, Option.some.injEq] at e1
  subst e1
  simp only [Option.some.injEq] at e2
  by_contra h7
  refine h6 (Or.inr ⟨_, hz, by rw [e2]; rfl, ?_⟩)
  rw [e2]
  cases z <;> simp only [LT.pt, QK.dist, zcol, sg, Bool.false_eq_true, ↓reduceIte] <;> omega

end InfiniteChess
