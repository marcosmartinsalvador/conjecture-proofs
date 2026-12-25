import conjectures.infinite_chess_undecidable.Reach

/-!
# From a plan to the next positions

A plan for a window ends in known positions `Tgt`. `goals` lists the places of the queens that belong to such a
position, and `known_goal` says that nothing is missing in the list.
-/

namespace InfiniteChess

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ} {x y : ℕ}
  {k : ℕ × ℕ} {l : Dif} {ls : TLines}

/-- One known position of a plan: king, changes, numbers of the queens; `u` says which queen has moved. -/
structure Tgt where
  k : ℕ × ℕ
  l : Dif
  a : ℕ
  b : ℕ
  u : ℕ
  deriving DecidableEq

def Tgt.st (E : Pic) (x y : ℕ) (t : Tgt) : St := vw E x y t.k t.l t.a t.b t.u

/-- The position may be shown in the window. -/
def Tgt.Ok (x y : ℕ) (t : Tgt) : Prop :=
  Dif.Ok x y (qof x y t.a ++ (qof x y t.b ++ t.l)) t.k ∧ ∀ d ∈ t.l, d.2.2 ≠ 13

instance (x y : ℕ) (t : Tgt) : Decidable (t.Ok x y) := by unfold Tgt.Ok; infer_instance

def pairs : Option (List QK) → Option (List QK) → Option (List (QK × QK))
  | some l, some l' => some (l.flatMap fun x => l'.map fun y => (x, y))
  | _, _ => none

theorem mem_pairs {l l' : Option (List QK)} {L L' : List QK} {G : List (QK × QK)} (h : pairs l l' = some G)
    (hl : l = some L) (hl' : l' = some L') {a b : QK} (ha : a ∈ L) (hb : b ∈ L') : (a, b) ∈ G := by
  subst hl hl'
  simp only [pairs, Option.some.injEq] at h
  subst h
  rw [List.mem_flatMap]
  exact ⟨a, ha, List.mem_map_of_mem hb⟩

/-- The places of the two queens in the known position. -/
def goals (g : Geo) (E : Pic) (x y : ℕ) (ls : TLines) (X Y : QK) (t : Tgt) : Option (List (QK × QK)) :=
  if t.u = 0 then pairs (possS X t.a) (possS Y t.b)
  else if t.u = 1 then pairs (possQ g E x y ls true X t.a) (possS Y t.b)
  else if t.u = 2 then pairs (possS X t.a) (possQ g E x y ls false Y t.b)
  else none

/-- She has not made the step below zero. -/
def Held (r0 : Bool → ℤ) (D : ℤ) (r : Bool → ℤ) (z : Bool) (q q' : QK) : Prop :=
  ∀ c c', q = .l2 c c' → q' = .sh c c' → sg z * ((c' : ℤ) - c) = -D → r z ≠ r0 z

/-- What the plan tells about one queen. -/
structure Now (H : Board) (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (h w D : ℤ) (r : Bool → ℤ) (z : Bool)
    (q q' : QK) (p : Option Square) : Prop where
  placed : Placed H g r0 zs h w z (r z) q' p
  held : Held r0 D r z q q'

theorem possS_sound {D : ℤ} {r : Bool → ℤ} {z : Bool} {q : QK} {p : Option Square}
    (hp : Placed H g r0 zs h w z (r z) q p) {a : ℕ} {L : List QK} (hL : possS q a = some L) :
    ∃ q' ∈ L, Now H g r0 zs h w D r z q q' (opt a (p.getD 0)) := by
  unfold possS at hL
  split_ifs at hL with h1 h2
  · simp only [Option.some.injEq] at hL; subst hL
    exact ⟨_, List.mem_singleton_self _, ⟨by unfold opt; simp [h1, QK.At], by unfold opt; simp [h1]⟩,
      by intro c c' _ h3; simp at h3⟩
  · simp only [Option.some.injEq] at hL; subst hL
    obtain ⟨s, rfl⟩ := hp.at_.some_of h2
    refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩
    · unfold opt; rw [ite_eq_left h1]; exact hp
    · intro c c' h3 h4; rw [h3] at h4; simp at h4

theorem possQ_now (S : Site H g r0 zs E h w) (hW : Win g E x y ls) {D : ℤ}
    (hN : ∀ z, H ((g.col z : ℤ) - sg z, sg z * (r0 z - 2 * D - 1)) ≠ none) {r : Bool → ℤ} {z : Bool}
    (hr : r0 z ≤ r z) {q : QK} {p : Option Square} {p' : Square} (hp : Placed H g r0 zs h w z (r z) q p)
    (hq : placeOk g E x y k q) (hm : QM (Wd H g r0 zs) (corner h x y) (p.getD 0) p') {a : ℕ}
    (hz : a ≠ 0 → a < 100 → (Wd H g r0 zs).Z p')
    (hon : 2 ≤ a → a < 100 → ∃ l, ls.raw[a - 2]? = some l ∧ onLine (Wd H g r0 zs) (corner h x y) l p')
    (hat : 100 ≤ a → Inner 1 (a - 100) ∧ p' = pos (corner h x y) (a - 100)) {L : List QK}
    (hL : possQ g E x y ls z q a = some L) : ∃ q' ∈ L, Now H g r0 zs h w D r z q q' (opt a p') := by
  by_cases ha : a = 0
  · unfold possQ at hL
    rw [ite_eq_left ha, Option.some.injEq] at hL
    subst hL
    exact ⟨_, List.mem_singleton_self _, ⟨by unfold opt; simp [ha, QK.At], by unfold opt; simp [ha]⟩,
      by intro c c' _ h3; simp at h3⟩
  · by_cases hd : q = .dead
    · subst hd
      unfold possQ at hL
      rw [ite_eq_right ha] at hL
      split_ifs at hL <;> simp [QK.line] at hL
    obtain ⟨s, rfl⟩ := hp.at_.some_of hd
    obtain ⟨q', h1, h2⟩ := possQ_sound S hW hr hp hq hm ha (hz ha) hon hat hL
    refine ⟨q', h1, ?_, ?_⟩
    · unfold opt; rw [ite_eq_left ha]; exact h2
    · rintro c c' rfl rfl h3 h4
      have h5 := hW.lies
      unfold Lies at h5
      have h6 := S.len
      refine no_step_home S hr hq.1 hq.2 (hN z) hp.at_ h2.at_ hm (by rw [h4]; linarith) fun i hi => ?_
      rw [pos_corner]
      have := (S.wide true).h0
      simp only
      omega

/-- **The list of goals is complete.** -/
theorem known_goal (S : Site H g r0 zs E h w) {D : ℤ}
    (hN : ∀ z, H ((g.col z : ℤ) - sg z, sg z * (r0 z - 2 * D - 1)) ≠ none) {X Y : QK}
    (hs : Seen g E x y ls k l X Y) {r : Bool → ℤ} (hr : ∀ z, r0 z ≤ r z) {pa pb : Option Square}
    (hX : Placed H g r0 zs h w true (r true) X pa) (hY : Placed H g r0 zs h w false (r false) Y pb)
    {t : Tgt} (ht : t.Ok x y) {b : Board} {pa' pb' : Square}
    (hR : Rel (Wd H g r0 zs) ls.raw (corner h x y) (pa.getD 0) (pb.getD 0) (t.st E x y) b pa' pb')
    {G : List (QK × QK)} (hG : goals g E x y ls X Y t = some G) :
    ∃ X' Y', (X', Y') ∈ G ∧ Real H g r0 zs h w r t.k t.l X' Y' b ∧ Held r0 D r true X X' ∧ Held r0 D r false Y Y' := by
  have hl := hs.win.lies
  unfold Lies at hl
  have hb := board_eq S.fits hl.1 hl.2 ht.1 hR
  have hat : ∀ a p, (a ≠ 0 → Slot (Wd H g r0 zs) ls.raw (corner h x y) (t.st E x y).w b a p) → 100 ≤ a →
      Inner 1 (a - 100) ∧ p = pos (corner h x y) (a - 100) := fun a p h1 h2 => by
    obtain ⟨h3, h4, -⟩ := (h1 (by omega)).at_ h2; exact ⟨h3, h4⟩
  have hk : ∀ a p, (a ≠ 0 → Slot (Wd H g r0 zs) ls.raw (corner h x y) (t.st E x y).w b a p) → 100 ≤ a →
      p = (((x + (a - 100) % 32 : ℕ) : ℤ), ((y + (a - 100) / 32 : ℕ) : ℤ) + h) ∧ p ≠ ((t.k.1 : ℤ), (t.k.2 : ℤ) + h) := by
    intro a p h1 h2
    refine ⟨by rw [(hat a p h1 h2).2, pos_corner], ?_⟩
    intro h3
    have h4 := (h1 (by omega)).queen
    rw [(hR.king p).2 ?_] at h4
    · simp at h4
    rw [h3]
    obtain ⟨h5, h6, h7, h8, -⟩ := ht.1.1 _ List.mem_cons_self
    simp only at h5 h6 h7 h8
    change _ = pos (corner h x y) ((t.k.2 - y) * 32 + (t.k.1 - x))
    rw [pos_corner, Prod.mk.injEq]
    constructor
    · congr 1; omega
    · congr 2; omega
  have hb' : b = brd H h ((t.k.1, t.k.2, 6) :: t.l) (opt t.a pa') (opt t.b pb') := by
    rw [hb]
    exact brd_qof (hk t.a pa' hR.sa) (hk t.b pb' hR.sb)
  have hne : ∀ s, opt t.a pa' = some s → opt t.b pb' ≠ some s := by
    intro s h1 h2
    unfold opt at h1 h2
    split_ifs at h1 h2 with h3 h4
    exact hR.ne h3 h4 ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  suffices fin : ∃ X' Y', (X', Y') ∈ G ∧ Now H g r0 zs h w D r true X X' (opt t.a pa') ∧
      Now H g r0 zs h w D r false Y Y' (opt t.b pb') by
    obtain ⟨X', Y', h1, h2, h3⟩ := fin
    exact ⟨X', Y', h1, ⟨_, _, h2.placed, h3.placed, hne, hb'⟩, h2.held, h3.held⟩
  unfold goals at hG
  have hon : ∀ a p, (a ≠ 0 → Slot (Wd H g r0 zs) ls.raw (corner h x y) (t.st E x y).w b a p) → 2 ≤ a → a < 100 →
      ∃ l, ls.raw[a - 2]? = some l ∧ onLine (Wd H g r0 zs) (corner h x y) l p :=
    fun a p h1 h2 h3 => (h1 (by omega)).on h2 h3
  split_ifs at hG with h0 h1 h2
  · obtain ⟨rfl, rfl⟩ := hR.t0 h0
    cases e1 : possS X t.a with
    | none => rw [e1] at hG; simp [pairs] at hG
    | some L =>
      cases e2 : possS Y t.b with
      | none => rw [e1, e2] at hG; simp [pairs] at hG
      | some L' =>
        obtain ⟨X', h3, h4⟩ := possS_sound hX e1
        obtain ⟨Y', h5, h6⟩ := possS_sound hY e2
        exact ⟨X', Y', mem_pairs hG e1 e2 h3 h5, h4, h6⟩
  · obtain ⟨h7, rfl⟩ := hR.t1 h1
    cases e1 : possQ g E x y ls true X t.a with
    | none => rw [e1] at hG; simp [pairs] at hG
    | some L =>
      cases e2 : possS Y t.b with
      | none => rw [e1, e2] at hG; simp [pairs] at hG
      | some L' =>
        obtain ⟨X', h3, h4⟩ := possQ_now S hs.win hN (hr true) hX hs.px h7 hR.za (hon _ _ hR.sa) (hat _ _ hR.sa) e1
        obtain ⟨Y', h5, h6⟩ := possS_sound hY e2
        exact ⟨X', Y', mem_pairs hG e1 e2 h3 h5, h4, h6⟩
  · obtain ⟨rfl, h7⟩ := hR.t2 h2
    cases e1 : possS X t.a with
    | none => rw [e1] at hG; simp [pairs] at hG
    | some L =>
      cases e2 : possQ g E x y ls false Y t.b with
      | none => rw [e1, e2] at hG; simp [pairs] at hG
      | some L' =>
        obtain ⟨X', h3, h4⟩ := possS_sound hX e1
        obtain ⟨Y', h5, h6⟩ := possQ_now S hs.win hN (hr false) hY hs.py h7 hR.zb (hon _ _ hR.sb) (hat _ _ hR.sb) e2
        exact ⟨X', Y', mem_pairs hG e1 e2 h3 h5, h4, h6⟩

end InfiniteChess
