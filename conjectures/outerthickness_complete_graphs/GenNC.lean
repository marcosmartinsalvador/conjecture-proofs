import conjectures.outerthickness_complete_graphs.Nine

/-!
# Generic pieces for Theorem A: positions of items, and the graphs `H_i` with up to three
tripods (one of them possibly at the wrap-around pair of positions `4m-1, 0`).
-/

namespace OTG
open OT

theorem nc_mono {E E' : ℕ → ℕ → Prop} (h : NC E) (hs : ∀ a b, E' a b → E a b) : NC E' :=
  fun a b c d h1 h2 => h a b c d (hs a b h1) (hs c d h2)

theorem nc_topedge {E : ℕ → ℕ → Prop} (h : NC E) (T : ℕ) (hb : ∀ a b, E a b → b ≤ T) :
    NC (fun a b => E a b ∨ (a = 0 ∧ b = T)) := by
  intro a b c d h1 h2 hac hcb hbd
  rcases h2 with h2 | ⟨h2, -⟩
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact h a b c d h1 h2 hac hcb hbd
    · have := hb c d h2; omega
  · omega

/-- Inserting a point after the last position `T`, deleting the edge `(0, T)` and joining the
new point to `0`, `T` (by consecutiveness, added later) and an apex `z` joined to `0` and `T`. -/
theorem nc_top {E : ℕ → ℕ → Prop} (h : NC E) (z T : ℕ) (hz0 : 0 < z) (hzT : z < T)
    (hb : ∀ a b, E a b → b ≤ T) (h1 : E 0 z) (h2 : E z T) :
    NC (fun a b => (E a b ∧ ¬ (a = 0 ∧ b = T)) ∨ (a = z ∧ b = T + 1) ∨ (a = 0 ∧ b = T + 1)) := by
  intro a b c d e1 e2 hac hcb hbd
  rcases e1 with ⟨e1, n1⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · rcases e2 with ⟨e2, n2⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact h a b c d e1 e2 hac hcb hbd
    · have := hb a b e1
      by_cases hbT : b < T
      · exact h a b z T e1 h2 (by omega) (by omega) hbT
      · have hbT' : b = T := by omega
        have ha0 : a ≠ 0 := fun ha0 => n1 ⟨ha0, hbT'⟩
        rw [hbT'] at e1
        exact h 0 z a T h1 e1 (by omega) (by omega) (by omega)
    · omega
  · rcases e2 with ⟨e2, -⟩ | ⟨-, hd⟩ | ⟨-, hd⟩
    · have := hb c d e2; omega
    · omega
    · omega
  · rcases e2 with ⟨e2, -⟩ | ⟨-, hd⟩ | ⟨-, hd⟩
    · have := hb c d e2; omega
    · omega
    · omega

/-! ## Positions in the base order -/

def ps (m c v : ℕ) : ℕ := pr m (rr m c v)

theorem posj {m c h j : ℕ} (hc : c < m) (hh : h < 4) (hj : j < m) :
    ps m c ((c + h * m + m + j) % (4 * m)) = (h * m + m - tt m j) % (4 * m) := by
  have htt := tt_bd hj
  unfold ps
  interval_cases h
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have e : rr m c (c + 0 * m + m + j) = m + j := by unfold rr; rw [if_pos (by omega)]; omega
    rw [e, pr1 hj]; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have e : rr m c (c + 1 * m + m + j) = 2 * m + j := by unfold rr; rw [if_pos (by omega)]; omega
    rw [e, pr2 hj]; omega
  · rw [Nat.mod_eq_of_lt (b := 4 * m) (a := 2 * m + m - tt m j) (by omega)]
    have e : rr m c ((c + 2 * m + m + j) % (4 * m)) = 3 * m + j := by
      by_cases h1 : c + 2 * m + m + j < 4 * m
      · rw [Nat.mod_eq_of_lt h1]; unfold rr; rw [if_pos (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        unfold rr; rw [if_neg (by omega)]; omega
    rw [e, pr3 hj]; omega
  · have e : rr m c ((c + 3 * m + m + j) % (4 * m)) = j := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      unfold rr; rw [if_pos (by omega)]; omega
    rw [e, pr0 hj]
    split_ifs with h0
    · subst h0; rw [htt.2.1 rfl, Nat.sub_zero, show 3 * m + m = 4 * m by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem pos_corner {m c h : ℕ} (hc : c < m) (hh : h < 4) : ps m c (c + h * m) = h * m := by
  unfold ps
  have hm : 0 < m := by omega
  have e : rr m c (c + h * m) = h * m := by unfold rr; rw [if_pos (by omega)]; omega
  rw [e]
  have t0 := (tt_bd hm).2.1 rfl
  interval_cases h
  · rw [Nat.zero_mul, pr0 hm, if_pos rfl]
  · have := pr1 (j := 0) hm; rw [t0] at this; simpa using this
  · have := pr2 (j := 0) hm; rw [t0] at this; simpa using this
  · have := pr3 (j := 0) hm; rw [t0] at this; simpa using this

theorem ps_lt {m c v : ℕ} (hc : c < m) (hv : v < 4 * m) : ps m c v < 4 * m :=
  pr_lt (by omega) (rr_lt hc hv)

theorem ps_inj {m c v w : ℕ} (hc : c < m) (hv : v < 4 * m) (hw : w < 4 * m)
    (h : ps m c v = ps m c w) : v = w :=
  rr_inj hc hv hw (pr_inj (by omega) (rr_lt hc hv) (rr_lt hc hw) h)

/-- the ends of an item and their positions (kind `kd`: 0 tripod, 1 ear, 2 middle ear) -/
def ie1 (m c h p kd : ℕ) : ℕ :=
  if kd = 2 then c + h * m else (c + h * m + m + p) % (4 * m)
def ie2 (m c h p e kd : ℕ) : ℕ :=
  if kd = 2 then (c + h * m + m + m / 2) % (4 * m) else (c + h * m + 2 * m - p - e) % (4 * m)
def islot (m h p e kd : ℕ) : ℕ := if kd = 2 then h * m else h * m + m - 2 * p - e

theorem item_pos {m c h p e kd : ℕ} (hm : 2 ≤ m) (hc : c < m) (hh : h < 4) (hk : kd ≤ 2)
    (he : e ≤ 1) (hs : kd ≤ 1 → 1 ≤ 2 * p + e ∧ 2 * p + e + 1 ≤ m) :
    islot m h p e kd + 1 ≤ 4 * m ∧ ie1 m c h p kd < 4 * m ∧ ie2 m c h p e kd < 4 * m ∧
    ((ps m c (ie1 m c h p kd) = islot m h p e kd ∧
        ps m c (ie2 m c h p e kd) = (islot m h p e kd + 1) % (4 * m)) ∨
      (ps m c (ie2 m c h p e kd) = islot m h p e kd ∧
        ps m c (ie1 m c h p kd) = (islot m h p e kd + 1) % (4 * m))) ∧
    (kd = 0 → h * m < islot m h p e kd ∧ islot m h p e kd + 1 ≤ h * m + m) := by
  have h4 : h * m ≤ 3 * m := Nat.mul_le_mul_right _ (by omega)
  have hpos : 0 < 4 * m := by omega
  by_cases k2 : kd = 2
  · have hj : m / 2 < m := by omega
    have e2 : ie2 m c h p e kd = (c + h * m + m + m / 2) % (4 * m) := by unfold ie2; rw [if_pos k2]
    have e1 : ie1 m c h p kd = c + h * m := by unfold ie1; rw [if_pos k2]
    have esl : islot m h p e kd = h * m := by unfold islot; rw [if_pos k2]
    have ett : tt m (m / 2) = m - 1 := by unfold tt; split_ifs <;> omega
    rw [e1, e2, esl]
    refine ⟨by omega, by omega, Nat.mod_lt _ hpos, Or.inl ⟨pos_corner hc hh, ?_⟩, by omega⟩
    rw [posj hc hh hj, ett]
    congr 1; omega
  · obtain ⟨s1, s2⟩ := hs (by omega)
    have hp : p < m := by omega
    have hq : m - p - e < m := by omega
    have e1 : ie1 m c h p kd = (c + h * m + m + p) % (4 * m) := by unfold ie1; rw [if_neg k2]
    have e2 : ie2 m c h p e kd = (c + h * m + m + (m - p - e)) % (4 * m) := by
      unfold ie2; rw [if_neg k2]; congr 1; omega
    have esl : islot m h p e kd = h * m + m - 2 * p - e := by unfold islot; rw [if_neg k2]
    have t1 : tt m p = 2 * p := tt_lo (by omega)
    have t2 : tt m (m - p - e) = 2 * p + 2 * e - 1 := by rw [tt_hi (by omega)]; omega
    rw [e1, e2, esl]
    refine ⟨by omega, Nat.mod_lt _ hpos, Nat.mod_lt _ hpos, ?_, fun _ => by omega⟩
    rw [posj hc hh hp, posj hc hh hq, t1, t2]
    rcases (show e = 0 ∨ e = 1 by omega) with he0 | he1
    · subst he0
      left
      constructor
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · subst he1
      right
      constructor
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · congr 1; omega

/-! ## The graph `H` with up to three tripods -/

/-- the pair of doubled positions deleted for a tripod whose slot is `s` -/
def isDel (m s a b : ℕ) : Prop :=
  (s + 1 < 4 * m ∧ a = 2 * s ∧ b = 2 * s + 2) ∨ (s + 1 = 4 * m ∧ a = 0 ∧ b = 8 * m - 2)

/-- the graph after the tripods of the letters `X < k` have been inserted -/
def Ek (m d : ℕ) (T : ℕ → Prop) (SL Z : ℕ → ℕ) (k a b : ℕ) : Prop :=
  (DB m d a b ∧ ∀ X < k, T X → ¬ isDel m (SL X) a b) ∨
  (∃ X < k, T X ∧ ((a = 2 * Z X ∧ b = 2 * SL X + 1) ∨ (SL X + 1 = 4 * m ∧ a = 0 ∧ b = 8 * m - 1)))

/-- `H`: base graph on doubled positions, letters at odd positions `2 SL X + 1`, the tripods
`X` (those with `T X`) with apex position `Z X`, all consecutive pairs and the pair `(0, 8m-1)`. -/
def HEg (m d : ℕ) (T : ℕ → Prop) (SL Z : ℕ → ℕ) (a b : ℕ) : Prop :=
  b = a + 1 ∨ (a = 0 ∧ b = 8 * m - 1) ∨
    (DB m d a b ∧ ∀ X < 3, T X → ¬ isDel m (SL X) a b) ∨
    (∃ X < 3, T X ∧ a = 2 * Z X ∧ b = 2 * SL X + 1)

def TOK (m : ℕ) (T : ℕ → Prop) (SL Z : ℕ → ℕ) : Prop :=
  (∀ X < 3, T X → (Z X = 0 ∨ Z X = m ∨ Z X = 2 * m ∨ Z X = 3 * m) ∧ Z X < SL X ∧
    SL X + 1 ≤ Z X + m) ∧
  (∀ X < 3, ∀ Y < 3, T X → T Y → SL X = SL Y → X = Y)

theorem slot_ne_corner {m : ℕ} {T : ℕ → Prop} {SL Z : ℕ → ℕ} (h : TOK m T SL Z) {X Y : ℕ}
    (hX : X < 3) (hY : Y < 3) (tX : T X) (tY : T Y) : SL X ≠ Z Y := by
  obtain ⟨a1, b1, c1⟩ := h.1 X hX tX
  obtain ⟨a2, -, -⟩ := h.1 Y hY tY
  rcases a1 with a1 | a1 | a1 | a1 <;> rcases a2 with a2 | a2 | a2 | a2 <;> omega

theorem Ek_nc {m d : ℕ} {T : ℕ → Prop} {SL Z : ℕ → ℕ} (hm : 2 ≤ m) (hT : TOK m T SL Z) :
    ∀ k, k ≤ 3 → NC (Ek m d T SL Z k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine nc_mono (nc_DB m d) (fun a b h => ?_)
    rcases h with ⟨h, -⟩ | ⟨X, hX, -⟩
    · exact h
    · omega
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    by_cases hTk : T k
    · obtain ⟨hz, hzs, hsz⟩ := hT.1 k (by omega) hTk
      by_cases hw : SL k + 1 < 4 * m
      · have hfan1 : Ek m d T SL Z k (2 * Z k) (2 * SL k) := by
          left
          refine ⟨fan_base hz hzs (by omega) (by omega), fun X hX tX hdel => ?_⟩
          have := slot_ne_corner hT (by omega : X < 3) (by omega : k < 3) tX hTk
          unfold isDel at hdel; omega
        have hfan2 : Ek m d T SL Z k (2 * Z k) (2 * SL k + 2) := by
          left
          refine ⟨fan_base' hz hzs hsz (by omega), fun X hX tX hdel => ?_⟩
          have := slot_ne_corner hT (by omega : X < 3) (by omega : k < 3) tX hTk
          unfold isDel at hdel; omega
        have hq : ∀ a b, Ek m d T SL Z k a b → a ≠ 2 * SL k + 1 ∧ b ≠ 2 * SL k + 1 := by
          intro a b h
          rcases h with ⟨h, -⟩ | ⟨X, hX, tX, h⟩
          · unfold DB at h; omega
          · have := hT.2 X (by omega) k (by omega) tX hTk
            have : SL X ≠ SL k := fun e => by have := this e; omega
            omega
        have N1 := nc_ins IH (2 * Z k) (2 * SL k) (by omega) hfan1 hfan2 hq
        refine nc_mono N1 (fun a b h => ?_)
        rcases h with ⟨hdb, hnd⟩ | ⟨X, hX, hTX, hab⟩
        · left
          refine ⟨Or.inl ⟨hdb, fun X hX hTX => hnd X (by omega) hTX⟩, ?_⟩
          rintro ⟨h1, h2⟩
          exact hnd k (by omega) hTk (Or.inl ⟨hw, h1, h2⟩)
        · by_cases hXk : X = k
          · rw [hXk] at hab
            rcases hab with ⟨h1, h2⟩ | ⟨h1, -⟩
            · right; exact ⟨h1, h2⟩
            · omega
          · left
            refine ⟨Or.inr ⟨X, by omega, hTX, hab⟩, ?_⟩
            rintro ⟨h1, h2⟩
            rcases hab with ⟨-, h3⟩ | ⟨-, -, h3⟩ <;> omega
      · -- the tripod of `k` sits at the wrap-around pair
        have hZ : Z k = 3 * m := by rcases hz with h | h | h | h <;> omega
        have hSL : SL k = 4 * m - 1 := by omega
        have hb : ∀ a b, Ek m d T SL Z k a b → b ≤ 8 * m - 2 := by
          intro a b h
          rcases h with ⟨h, -⟩ | ⟨X, hX, tX, h⟩
          · unfold DB BaseE at h; omega
          · have h1 := hT.2 X (by omega) k (by omega) tX hTk
            have h2 := hT.1 X (by omega) tX
            have : SL X ≠ SL k := fun e => by have := h1 e; omega
            rcases h2.1 with h3 | h3 | h3 | h3 <;> omega
        have h0z : Ek m d T SL Z k 0 (2 * Z k) := by
          left
          refine ⟨⟨by omega, by omega, ?_⟩, fun X hX tX hdel => ?_⟩
          · have e1 : 0 / 2 = 0 := rfl
            have e2 : 2 * Z k / 2 = 3 * m := by omega
            rw [e1, e2]
            exact ⟨by omega, by omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
          · have h2 := hT.1 X (by omega) tX
            have h1 := hT.2 X (by omega) k (by omega) tX hTk
            have : SL X ≠ SL k := fun e => by have := h1 e; omega
            unfold isDel at hdel; omega
        have hzT : Ek m d T SL Z k (2 * Z k) (8 * m - 2) := by
          left
          refine ⟨?_, fun X hX tX hdel => ?_⟩
          · have := fan_base (m := m) (d := d) (z := 3 * m) (p := 4 * m - 1) (by omega) (by omega)
              (by omega) (by omega)
            rw [hZ]; rwa [show 2 * (4 * m - 1) = 8 * m - 2 by omega] at this
          · have := slot_ne_corner hT (by omega : X < 3) (by omega : k < 3) tX hTk
            unfold isDel at hdel; omega
        have N1 := nc_top IH (2 * Z k) (8 * m - 2) (by omega) (by omega) hb h0z hzT
        refine nc_mono N1 (fun a b h => ?_)
        rcases h with ⟨hdb, hnd⟩ | ⟨X, hX, hTX, hab⟩
        · left
          refine ⟨Or.inl ⟨hdb, fun X hX hTX => hnd X (by omega) hTX⟩, ?_⟩
          rintro ⟨h1, h2⟩
          exact hnd k (by omega) hTk (Or.inr ⟨by omega, h1, h2⟩)
        · by_cases hXk : X = k
          · rw [hXk] at hab
            rcases hab with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
            · right; left; exact ⟨h1, by omega⟩
            · right; right; exact ⟨h1, by omega⟩
          · left
            refine ⟨Or.inr ⟨X, by omega, hTX, hab⟩, ?_⟩
            rintro ⟨h1, h2⟩
            rcases hab with ⟨-, h3⟩ | ⟨-, -, h3⟩ <;> omega
    · refine nc_mono IH (fun a b h => ?_)
      rcases h with ⟨hdb, hnd⟩ | ⟨X, hX, hTX, hab⟩
      · exact Or.inl ⟨hdb, fun X hX hTX => hnd X (by omega) hTX⟩
      · have : X ≠ k := fun e => hTk (e ▸ hTX)
        exact Or.inr ⟨X, by omega, hTX, hab⟩

theorem nc_HEg {m d : ℕ} {T : ℕ → Prop} {SL Z : ℕ → ℕ} (hm : 2 ≤ m) (hT : TOK m T SL Z) :
    NC (HEg m d T SL Z) := by
  have N3 := Ek_nc (d := d) hm hT 3 le_rfl
  have hb : ∀ a b, Ek m d T SL Z 3 a b → b ≤ 8 * m - 1 := by
    intro a b h
    rcases h with ⟨h, -⟩ | ⟨X, hX, tX, h⟩
    · unfold DB BaseE at h; omega
    · have h2 := hT.1 X hX tX
      rcases h2.1 with h3 | h3 | h3 | h3 <;> omega
  refine nc_mono (nc_cons (nc_topedge N3 (8 * m - 1) hb)) (fun a b h => ?_)
  rcases h with h | h | h | ⟨X, hX, tX, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr ⟨X, hX, tX, Or.inl h⟩))

theorem HEg_lt {m d : ℕ} {T : ℕ → Prop} {SL Z : ℕ → ℕ} (hm : 2 ≤ m) (hT : TOK m T SL Z)
    {a b : ℕ} (h : HEg m d T SL Z a b) : a < b := by
  rcases h with h | h | ⟨h, -⟩ | ⟨X, hX, tX, h⟩
  · omega
  · omega
  · unfold DB BaseE at h; omega
  · have := hT.1 X hX tX; omega

end OTG
