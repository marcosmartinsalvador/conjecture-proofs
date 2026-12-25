import conjectures.heawood_empire.Rep
import conjectures.heawood_empire.Small
import conjectures.heawood_empire.Mask
import conjectures.heawood_empire.TwoSided

/-!
# Ordinary surfaces, single sizes

A table of triangles for one `n`, with rows of flips, tubes and glued borders, and a list of corners
to turn.  Everything is checked by putting sets of numbers into the binary digits of one number.
-/

open Function

namespace HeawoodEmpire
open Num TubeTab Cyc
open Head (HS hnx hnx3)

/-- A directed border: the place where it starts and the side. -/
abbrev Dn (k : ℕ) := ℤ × HS k

/-- `(place, side, step, how often)`. -/
abbrev Row := ℤ × ℕ × ℤ × ℕ

structure Tw2 where
  fl : List Row
  /-- the two sides of a tube, how the second place differs from the first, the kind -/
  tu : List (Row × ℕ × ℤ × ℕ)
  /-- the border that is glued and the border it is glued to, and how the second place differs -/
  gl : List (Row × ℕ × ℤ)
  /-- the steps that are missing in the table -/
  mis : List ℕ
  tn : List (ℕ × ℕ × ℕ × ℕ)

namespace Tw2
variable (T : Num) (W : Tw2)

section
variable (k0 : 0 < T.k)
def sd (s : ℕ) : HS T.k := ⟨s % (3 * T.k), Nat.mod_lt _ (by omega)⟩
def run (r : Row) : List ℤ := (List.range r.2.2.2).map fun i => r.1 + r.2.2.1 * i
def F : List (Dn T.k) := W.fl.flatMap fun r => (run r).map fun x => (x, sd T k0 r.2.1)
def B : List (Dn T.k × Dn T.k × Fin 3) := W.tu.flatMap fun r => (run r.1).map fun x =>
  ((x, sd T k0 r.1.2.1), (x + r.2.2.1, sd T k0 r.2.1), ⟨r.2.2.2 % 3, Nat.mod_lt _ (by omega)⟩)
def G : List (Dn T.k × Dn T.k) := W.gl.flatMap fun r => (run r.1).map fun x =>
  ((x, sd T k0 r.1.2.1), (x + r.2.2, sd T k0 r.2.1))
def turnsL : List (Tn (HS T.k)) := W.tn.map fun t => ⟨sd T k0 t.1, t.2.1, t.2.2.1, t.2.2.2⟩
end

variable {T}
def rz (d : Dn T.k) : Dn T.k := (d.1 + T.cu d.2, T.g d.2)
def tA (d : Dn T.k) : ℤ := d.1 - T.cu (hnx (hnx d.2))
def tB (d : Dn T.k) : ℤ := d.1 + T.cu d.2 - T.cu (hnx (hnx (T.g d.2)))
def pz (a b : Dn T.k) : Fin 6 → ℤ := ![a.1, a.1 + T.cu a.2, tA a, b.1, b.1 + T.cu b.2, tA b]
variable (T) in
/-- A place as a number below `n`. -/
def pc (x : ℤ) : ℕ := (x % T.n).toNat
def tc (d : Dn T.k) : ℕ := pc T (d.1 - T.hpos d.2) + T.n * (d.2.1 / 3)
variable (T) in
def jc (x y : ℤ) : ℕ := pc T x + T.n * pc T y
variable (T) in
def jc2 (p : ℤ × ℤ) : List ℕ := [jc T p.1 p.2, jc T p.2 p.1]

variable (F : List (Dn T.k)) (B : List (Dn T.k × Dn T.k × Fin 3)) (G : List (Dn T.k × Dn T.k))

def useF (d : Dn T.k) : List ℕ := [tc d, tc (rz d)]
def useB (t : Dn T.k × Dn T.k × Fin 3) : List ℕ := [tc t.1, tc t.2.1]
def useG (g : Dn T.k × Dn T.k) : List ℕ := [tc g.1, tc (rz g.1), tc g.2]
/-- all triangles that are used -/
def used : List ℕ := F.flatMap useF ++ (B.flatMap useB ++ G.flatMap useG)
/-- all corners that are used -/
def crn : List ℕ := F.flatMap (fun d => [d.2.1 / 3, (T.g d.2).1 / 3]) ++ (B.flatMap (fun t => [t.1.2.1 / 3, t.2.1.2.1 / 3]) ++
  G.flatMap fun g => [g.1.2.1 / 3, (T.g g.1.2).1 / 3, g.2.2.1 / 3])
/-- all joins that are made -/
def made : List (ℤ × ℤ) := F.map (fun d => (tA d, tB d)) ++
  (B.flatMap (fun t => (List.finRange 6).map fun i => (pz t.1 t.2.1 (cA t.2.2 i), pz t.1 t.2.1 (cB t.2.2 i))) ++
  G.map fun g => (tA g.2, g.1.1))
/-- all joins that have to be made -/
def need (mis : List ℕ) : List ℕ := F.map (fun d => jc T d.1 (d.1 + T.cu d.2)) ++ (G.map (fun g => jc T g.1.1 (g.1.1 + T.cu g.1.2)) ++
  mis.flatMap fun (m : ℕ) => (List.range T.n).map fun (x : ℕ) => jc T x (x + m))
def vert (c : HS T.k → ℕ) (g : Dn T.k × Dn T.k) : List ℕ :=
  [pc T g.2.1 + T.n * c g.2.2, pc T (tA g.1) + T.n * c (hnx (hnx g.1.2)),
    pc T (g.2.1 + T.cu g.2.2) + T.n * c (T.g g.2.2), pc T (tB g.1) + T.n * c (hnx (hnx (T.g g.1.2)))]

/-- The turns are good. -/
def tOk (cr : List ℕ) : (HS T.k → ℕ) → List (Tn (HS T.k)) → Prop
  | _, [] => True
  | c, t :: l => ((t.s.1 / 3 ∉ cr) ∧ c t.s = t.x ∧ c (hnx t.s) = t.y ∧ c (hnx (hnx t.s)) = t.z ∧ t.x ≠ t.y ∧
      t.y ≠ t.z ∧ t.x ≠ t.z ∧ ∀ u ∈ l, t.s.1 / 3 ≠ u.s.1 / 3) ∧ tOk cr (fun s => mrg1 t.x t.y t.z (c s)) l
instance tOk.dec (cr : List ℕ) : ∀ (l : List (Tn (HS T.k))) (c : HS T.k → ℕ), Decidable (tOk cr c l)
  | [], _ => isTrue trivial
  | _ :: l, _ => @instDecidableAnd _ _ inferInstance (tOk.dec cr l _)

variable (T)
/-- Everything about the table of triangles that `Num` does not say. -/
def OkA : Prop := T.M = 1 ∧ 0 < T.n ∧ (∀ s, T.tw s = false) ∧ T.Ok1 ∧ T.Ok2 ∧ T.Ok3
instance : Decidable (OkA T) := by unfold OkA; infer_instance

variable {T}
def OkB (mis : List ℕ) (l : List (Tn (HS T.k))) : Prop :=
  orM (used F B G) = adM (used F B G) ∧
  orM (need F G mis) ||| orM ((made F B G).flatMap (jc2 T)) = orM ((made F B G).flatMap (jc2 T)) ∧
  (orM (List.range T.n) ||| orM (0 :: ((List.finRange (3 * T.k)).map (fun s => pc T (T.cu s)) ++ mis.flatMap fun (m : ℕ) => [pc T m, pc T (-m)])) =
    orM (0 :: ((List.finRange (3 * T.k)).map (fun s => pc T (T.cu s)) ++ mis.flatMap fun (m : ℕ) => [pc T m, pc T (-m)]))) ∧
  tOk (crn F B G) T.ka l
instance (mis l) : Decidable (OkB F B G mis l) := by unfold OkB; infer_instance

def OkG (l : List (Tn (HS T.k))) : Prop :=
  (∀ g ∈ G, (g.2.1 - tA g.1) % T.n = 0 ∧ (g.2.1 + T.cu g.2.2 - tB g.1) % T.n = 0) ∧
  (orM (List.range T.n) ||| orM (G.flatMap fun g => [pc T g.2.1, pc T (g.2.1 + T.cu g.2.2)]) =
    orM (G.flatMap fun g => [pc T g.2.1, pc T (g.2.1 + T.cu g.2.2)])) ∧
  ∀ j < l.length + 1, orM (G.flatMap (vert (after T.ka (l.take j)))) = adM (G.flatMap (vert (after T.ka (l.take j))))
instance (l) : Decidable (OkG G l) := by unfold OkG; infer_instance

/-! ## From the numbers to the drawing -/

section
variable {T : Num}
theorem hn3 (s : HS T.k) : (hnx s).1 / 3 = s.1 / 3 := by
  simp only [hnx]; split_ifs <;> omega

theorem pc_inj (hn : 0 < T.n) {x y : ℤ} (h : pc T x = pc T y) : (x : ZMod T.n) = y := by
  have h0 : (T.n : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_nonneg x h0
  have h2 := Int.emod_nonneg y h0
  rw [ZMod.intCast_eq_intCast_iff']
  simp only [pc] at h; omega
theorem pc_eq {x y : ℤ} (h : (x : ZMod T.n) = y) : pc T x = pc T y := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  simp only [pc, h]
theorem pc_lt (hn : 0 < T.n) (x : ℤ) : pc T x < T.n := by
  have h0 : (T.n : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_nonneg x h0
  have h2 := Int.emod_lt_of_pos x (b := T.n) (by omega)
  simp only [pc]; omega
theorem pc_val [NeZero T.n] (x : ZMod T.n) : pc T (x.val : ℤ) = x.val := by
  simp only [pc]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast ZMod.val_lt _)]
  exact Int.toNat_natCast _
theorem code_inj {n a b c d : ℕ} (h1 : a < n) (h2 : c < n) (h : a + n * b = c + n * d) : a = c ∧ b = d := by
  have e1 := congrArg (· % n) h
  have e2 := congrArg (· / n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e1
  simp only [Nat.add_mul_div_left _ _ (show 0 < n by omega), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at e2
  omega

/-- the borders of the table as borders of the drawing -/
def cs (d : Dn T.k) : ZMod T.n × HS T.k := (d.1, d.2)
def kc (s : HS T.k) : ℕ := s.1 / 3
end

variable {T : Num} {F : List (Dn T.k)} {B : List (Dn T.k × Dn T.k × Fin 3)} {G : List (Dn T.k × Dn T.k)}
  {mis : List ℕ} {l : List (Tn (HS T.k))}

theorem rep (hA : OkA T) (k0 : 0 < T.k) (hB : OkB F B G mis l)
    (hG : ∀ g ∈ G, (g.2.1 - tA g.1) % T.n = 0 ∧ (g.2.1 + T.cu g.2.2 - tB g.1) % T.n = 0) :
    (cyc k0 hA.2.2.2.1).Rep kc (fun c => c ∈ crn F B G)
      (fun d : {d // d ∈ F} => cs d.1) (fun t : {t // t ∈ B} => cs t.1.1) (fun t => cs t.1.2.1) (fun t => t.1.2.2)
      (fun g : {g // g ∈ G} => cs g.1.1) (fun g => cs g.1.2) := by
  obtain ⟨hM, hn, htw, o1, o2, o3⟩ := hA
  obtain ⟨u1, u2, u3, -⟩ := hB
  have : NeZero T.n := ⟨by omega⟩
  set E := cyc k0 o1 with hE
  have crv : ∀ d : Dn T.k, E.rv (cs d) = cs (rz d) := fun d => by
    simp only [Cyc.rv, cs, rz]; push_cast; rfl
  have ctA : ∀ d : Dn T.k, E.tipA (cs d) = ((tA d : ℤ) : ZMod T.n) := fun d => by
    simp only [Cyc.tipA, cs, tA]; push_cast; rfl
  have ctB : ∀ d : Dn T.k, E.tipB (cs d) = ((tB d : ℤ) : ZMod T.n) := fun d => by
    simp only [Cyc.tipB, cs, tB]; push_cast; rfl
  have cpt : ∀ (a b : Dn T.k) i, E.pt (cs a) (cs b) i = ((pz a b i : ℤ) : ZMod T.n) := fun a b i => by
    fin_cases i <;> first
      | exact ctA _
      | rfl
      | (simp only [Cyc.pt, pz, cs]; exact (Int.cast_add _ _).symm)
  have ctr : ∀ d : Dn T.k, E.tri kc (cs d) = (((d.1 - T.hpos d.2 : ℤ) : ZMod T.n), d.2.1 / 3) := fun d => by
    simp only [Cyc.tri, cs, kc]; push_cast; rfl
  have tci : ∀ d d' : Dn T.k, E.tri kc (cs d) = E.tri kc (cs d') → tc d = tc d' := fun d d' h => by
    rw [ctr, ctr, Prod.mk.injEq] at h
    simp only [tc, pc_eq h.1, h.2]
  have nd := nodup_of_mask u1
  rw [used, List.nodup_append'] at nd
  obtain ⟨nF, nd, dF⟩ := nd
  rw [List.nodup_append'] at nd
  obtain ⟨nB, nG, dB⟩ := nd
  have pF : ∀ d ∈ F, ∀ x ∈ useF d, x ∈ F.flatMap useF := fun d hd x hx => List.mem_flatMap.2 ⟨d, hd, hx⟩
  have pB : ∀ d ∈ B, ∀ x ∈ useB d, x ∈ B.flatMap useB := fun d hd x hx => List.mem_flatMap.2 ⟨d, hd, hx⟩
  have pG : ∀ d ∈ G, ∀ x ∈ useG d, x ∈ G.flatMap useG := fun d hd x hx => List.mem_flatMap.2 ⟨d, hd, hx⟩
  have iF := (List.nodup_flatMap.1 nF).1
  have iB := (List.nodup_flatMap.1 nB).1
  have iG := (List.nodup_flatMap.1 nG).1
  have gG : ∀ (g : Dn T.k × Dn T.k) (i : Fin 3), ∃ d ∈ [g.1, rz g.1, g.2],
      (![cs g.1, E.rv (cs g.1), cs g.2] i) = cs d ∧ tc d ∈ useG g := fun g i => by
    fin_cases i
    · exact ⟨g.1, by simp, rfl, by simp [useG]⟩
    · exact ⟨rz g.1, by simp, crv _, by simp [useG]⟩
    · exact ⟨g.2, by simp, rfl, by simp [useG]⟩
  -- the joins that are made
  have mk : ∀ x y : ℤ, jc T x y ∈ (made F B G).flatMap (jc2 T) →
      E.MadeM (fun d : {d // d ∈ F} => cs d.1) (fun t : {t // t ∈ B} => cs t.1.1) (fun t => cs t.1.2.1) (fun t => t.1.2.2)
      (fun g : {g // g ∈ G} => cs g.1.1) (fun g => cs g.1.2) x y := by
    intro x y h
    have jinj : ∀ a b, jc T x y = jc T a b → (x : ZMod T.n) = a ∧ (y : ZMod T.n) = b := fun a b e => by
      obtain ⟨e1, e2⟩ := code_inj (pc_lt hn _) (pc_lt hn _) e
      exact ⟨pc_inj hn e1, pc_inj hn e2⟩
    obtain ⟨⟨a, b⟩, hp, h⟩ := List.mem_flatMap.1 h
    have key : ((x : ZMod T.n) = a ∧ (y : ZMod T.n) = b) ∨ ((x : ZMod T.n) = b ∧ (y : ZMod T.n) = a) := by
      simp only [jc2, List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.imp (jinj _ _) (jinj _ _)
    have main : E.MadeM (fun d : {d // d ∈ F} => cs d.1) (fun t : {t // t ∈ B} => cs t.1.1) (fun t => cs t.1.2.1) (fun t => t.1.2.2)
      (fun g : {g // g ∈ G} => cs g.1.1) (fun g => cs g.1.2) a b := by
      rw [made, List.mem_append, List.mem_append] at hp
      rcases hp with hp | hp | hp
      · obtain ⟨d, hd, e⟩ := List.mem_map.1 hp
        rw [Prod.mk.injEq] at e
        exact .inl (.inl ⟨⟨d, hd⟩, .inl ⟨by rw [ctA, e.1], by rw [ctB, e.2]⟩⟩)
      · obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨i, -, e⟩ := List.mem_map.1 hp
        rw [Prod.mk.injEq] at e
        exact .inl (.inr ⟨⟨t, ht⟩, i, .inl ⟨by rw [cpt, e.1], by rw [cpt, e.2]⟩⟩)
      · obtain ⟨g, hg, e⟩ := List.mem_map.1 hp
        rw [Prod.mk.injEq] at e
        exact .inr ⟨⟨g, hg⟩, .inl ⟨by rw [ctA, e.1], by simp only [cs, e.2]⟩⟩
    rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact main
    · rw [e1, e2]; exact main.symm
  have nm : ∀ c ∈ need F G mis, c ∈ (made F B G).flatMap (jc2 T) := fun c => sub_of_mask u2
  refine ⟨fun s => hn3 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    have : ∀ x ∈ [d.2.1 / 3, (T.g d.2).1 / 3], x ∈ crn F B G := fun x hx =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, hx⟩)
    exact ⟨this _ (by simp [kc, cs]), this _ (by simp [kc, cs]; exact .inr rfl)⟩
  · rintro ⟨d, hd⟩
    have : ∀ x ∈ [d.1.2.1 / 3, d.2.1.2.1 / 3], x ∈ crn F B G := fun x hx =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, hx⟩))
    exact ⟨this _ (by simp [kc, cs]), this _ (by simp [kc, cs])⟩
  · rintro ⟨d, hd⟩
    have : ∀ x ∈ [d.1.2.1 / 3, (T.g d.1.2).1 / 3, d.2.2.1 / 3], x ∈ crn F B G := fun x hx =>
      List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, hx⟩))
    exact ⟨this _ (by simp [kc, cs]), this _ (by simp [kc, cs]; exact .inr (.inl rfl)), this _ (by simp [kc, cs])⟩
  · rintro ⟨⟨d, hd⟩, i⟩ ⟨⟨d', hd'⟩, i'⟩ h
    have i0 := iF d hd
    simp only [useF, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at i0
    cases i <;> cases i' <;> simp only [Bool.false_eq_true, if_false, if_true, crv] at h <;> have h := tci _ _ h
    · obtain rfl := pick nF hd hd' (c := tc d) (by simp [useF]) (by simp [useF, h])
      rfl
    · obtain rfl := pick nF hd hd' (c := tc d) (by simp [useF]) (by simp [useF, h])
      exact absurd h i0.1
    · obtain rfl := pick nF hd hd' (c := tc d') (by simp [useF, h]) (by simp [useF])
      exact absurd h.symm i0.1
    · obtain rfl := pick nF hd hd' (c := tc (rz d)) (by simp [useF]) (by simp [useF, h])
      rfl
  · rintro ⟨⟨d, hd⟩, i⟩ ⟨⟨d', hd'⟩, i'⟩ h
    have i0 := iB d hd
    simp only [useB, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at i0
    cases i <;> cases i' <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;> have h := tci _ _ h
    · obtain rfl := pick nB hd hd' (c := tc d.1) (by simp [useB]) (by simp [useB, h])
      rfl
    · obtain rfl := pick nB hd hd' (c := tc d.1) (by simp [useB]) (by simp [useB, h])
      exact absurd h i0.1
    · obtain rfl := pick nB hd hd' (c := tc d'.1) (by simp [useB, h]) (by simp [useB])
      exact absurd h.symm i0.1
    · obtain rfl := pick nB hd hd' (c := tc d.2.1) (by simp [useB]) (by simp [useB, h])
      rfl
  · rintro ⟨d, hd⟩ ⟨t, ht⟩
    have ap : ∀ a b : Dn T.k, tc a ∈ useF d → tc b ∈ useB t → E.tri kc (cs a) ≠ E.tri kc (cs b) := fun a b h1 h2 e =>
      dF (pF d hd _ h1) (List.mem_append_left _ (pB t ht _ (tci _ _ e ▸ h2)))
    refine ⟨ap _ _ ?_ ?_, ap _ _ ?_ ?_, ?_, ?_⟩
    · simp [useF]
    · simp [useB]
    · simp [useF]
    · simp [useB]
    · rw [crv]; exact ap _ _ (by simp [useF]) (by simp [useB])
    · rw [crv]; exact ap _ _ (by simp [useF]) (by simp [useB])
  · rintro ⟨⟨g, hg⟩, i⟩ ⟨⟨g', hg'⟩, i'⟩ h
    have i0 := iG g hg
    simp only [useG, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at i0
    have h' : E.tri kc (![cs g.1, E.rv (cs g.1), cs g.2] i) = E.tri kc (![cs g'.1, E.rv (cs g'.1), cs g'.2] i') := h
    obtain ⟨d, -, e1, e2⟩ := gG g i
    obtain ⟨d', -, e1', e2'⟩ := gG g' i'
    have h2 := h'
    rw [e1, e1'] at h2
    obtain rfl := pick nG hg hg' e2 (tci _ _ h2 ▸ e2')
    have dg : ∀ i, E.tri kc (![cs g.1, E.rv (cs g.1), cs g.2] i) = E.tri kc (cs (![g.1, rz g.1, g.2] i)) := fun i => by
      fin_cases i <;> first | rfl | exact congrArg _ (crv _)
    rw [dg, dg] at h'
    have h3 := tci _ _ h'
    congr 1
    fin_cases i <;> fin_cases i' <;> first
      | rfl
      | exact absurd h3 i0.1.1
      | exact absurd h3.symm i0.1.1
      | exact absurd h3 i0.1.2
      | exact absurd h3.symm i0.1.2
      | exact absurd h3 i0.2.1
      | exact absurd h3.symm i0.2.1
  · rintro ⟨g, hg⟩ ⟨d, hd⟩ i
    obtain ⟨x, -, e1, e2⟩ := gG g i
    have ap : ∀ a : Dn T.k, tc a ∈ useF d → E.tri kc (![cs g.1, E.rv (cs g.1), cs g.2] i) ≠ E.tri kc (cs a) := fun a h1 e => by
      rw [e1] at e
      exact dF (pF d hd _ h1) (List.mem_append_right _ (pG g hg _ (tci _ _ e ▸ e2)))
    refine ⟨ap _ (by simp [useF]), ?_⟩
    rw [crv d]; exact ap (rz d) (by simp [useF])
  · rintro ⟨g, hg⟩ ⟨d, hd⟩ i
    obtain ⟨x, -, e1, e2⟩ := gG g i
    have ap : ∀ a : Dn T.k, tc a ∈ useB d → E.tri kc (![cs g.1, E.rv (cs g.1), cs g.2] i) ≠ E.tri kc (cs a) := fun a h1 e => by
      rw [e1] at e
      exact dB (pB d hd _ h1) (pG g hg _ (tci _ _ e ▸ e2))
    exact ⟨ap _ (by simp [useB]), ap _ (by simp [useB])⟩
  · rintro ⟨g, hg⟩
    obtain ⟨h1, h2⟩ := hG g hg
    refine ⟨?_, ?_⟩
    · rw [ctA]; exact Num.cast_eq h1
    · rw [ctB]; have := Num.cast_eq h2; push_cast at this ⊢; exact this
  · rintro ⟨d, hd⟩
    have := mk _ _ (nm _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)))
    push_cast at this; exact this
  · rintro ⟨g, hg⟩
    have := mk _ _ (nm _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))))
    push_cast at this; exact this
  · have mm : ∀ m ∈ mis, ∀ x : ZMod T.n, E.MadeM (fun d : {d // d ∈ F} => cs d.1) (fun t : {t // t ∈ B} => cs t.1.1) (fun t => cs t.1.2.1) (fun t => t.1.2.2)
        (fun g : {g // g ∈ G} => cs g.1.1) (fun g => cs g.1.2) x (x + (m : ℕ)) := fun m hm x => by
      have := mk _ _ (nm _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, hm,
        List.mem_map.2 ⟨x.val, List.mem_range.2 (ZMod.val_lt x), rfl⟩⟩))))
      push_cast at this
      rwa [ZMod.natCast_zmod_val] at this
    intro x y hxy
    have h0 := sub_of_mask u3 (List.mem_range.2 (ZMod.val_lt (y - x)))
    have hv := pc_val (T := T) (y - x)
    rcases List.mem_cons.1 h0 with h | h
    · exact absurd ((ZMod.val_eq_zero _).1 h) (sub_ne_zero.2 hxy.symm)
    rcases List.mem_append.1 h with h | h
    · obtain ⟨s, -, h⟩ := List.mem_map.1 h
      rw [← hv] at h
      have := pc_inj hn h
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
      exact .inl ⟨s, this⟩
    · obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 h
      rw [← hv] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> have h := pc_inj hn h <;> push_cast at h <;> rw [ZMod.natCast_zmod_val] at h
      · have := mm m hm x
        rw [← h] at this
        exact .inr (.inr (by simpa using this))
      · have := mm m hm y
        rw [show ((m : ℕ) : ZMod T.n) = x - y by linear_combination h] at this
        exact .inr (.inr (by simpa using this.symm))

theorem fac (hA : OkA T) (k0 : 0 < T.k) : (cyc k0 hA.2.2.2.1).Fac T.ka T.m := by
  obtain ⟨hM, hn, htw, o1, o2, o3⟩ := hA
  have : NeZero T.n := ⟨by omega⟩
  have hM' : T.M ∣ T.n := by rw [hM]; exact one_dvd _
  have ss : ∀ a b : ZMod T.M, a = b := by rw [hM]; decide
  refine ⟨fun s => ?_, fun φ h1 x x' h => ?_, ?_, fun Φ hF d => ?_⟩
  · have := (o2.2.1 (T.g s) true).1
    simp only [link, (o1.2 s).1, (o1.2 s).2.1, htw s, Bool.false_eq_true, if_false] at this
    exact this.symm
  · refine sep o2 φ (link_inv o1 φ (fun s _ => h1 s) (fun s h => ?_) fun s h => ?_) h ?_
    · exact absurd ((htw s).symm.trans h) (by decide)
    · exact absurd ((htw s).symm.trans h) (by decide)
    · rw [hM]; simp [Int.emod_one]
  · rw [show Finset.univ.image T.ka = Finset.range T.m from ?_, Finset.card_range]
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨s, rfl⟩; exact o2.1 s
    · intro hc
      obtain ⟨h, h', -⟩ := o2.2.2.2 ⟨c, hc⟩ ⟨0, by rw [hM]; exact one_pos⟩
      exact ⟨⟨_, h⟩, h'⟩
  · exact F_const k0 o1 o3 hM' (F := Φ) ⟨fun x s _ => hF.1 x s, fun x s _ => hF.2 x s⟩ d (ss _ _)

theorem turns_of (k0 : 0 < T.k) (o1 : T.Ok1) (cr : List ℕ) : ∀ (l : List (Tn (HS T.k))) (c : HS T.k → ℕ), tOk cr c l →
    (cyc k0 o1).Turns kc (fun x => x ∈ cr) c l
  | [], _, _ => trivial
  | _ :: l, _, h => ⟨h.1, turns_of k0 o1 cr l _ h.2⟩

theorem cardB (hB : OkB F B G mis l) : Fintype.card {t // t ∈ B} = B.length ∧ Fintype.card {t // t ∈ G} = G.length := by
  have nd := nodup_of_mask hB.1
  rw [used, List.nodup_append'] at nd
  have nd := nd.2.1
  rw [List.nodup_append'] at nd
  have key : ∀ {α : Type} [DecidableEq α] (L : List α) (h : α → List ℕ), (∀ x, h x ≠ []) → (L.flatMap h).Nodup →
      Fintype.card {t // t ∈ L} = L.length := by
    intro α _ L h h0 hn
    have hL : L.Nodup := by
      refine List.Pairwise.imp ?_ (List.nodup_flatMap.1 hn).2
      rintro a b hab rfl
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h0 a)
      exact hab hx hx
    rw [Fintype.card_of_subtype L.toFinset (by simp), List.toFinset_card_of_nodup hL]
  exact ⟨key B useB (by simp [useB]) nd.1, key G useG (by simp [useG]) nd.2.1⟩

theorem best0 (hA : OkA T) (k0 : 0 < T.k) (hB : OkB F B ([] : List (Dn T.k × Dn T.k)) mis l)
    (hc0 : 3 < T.n * (3 * T.k))
    (hc : 3 * T.k * T.n + 12 * B.length < T.n * (T.n - 1) + 12)
    (hd : 12 ∣ 3 * T.k * T.n + 6 * (T.n * T.m)) (hl : 2 * l.length ≤ T.m) {j : ℕ} (hj : j ≤ l.length) : Best2 (T.m - 2 * j) T.n := by
  have : NeZero T.n := ⟨by have := hA.2.1; omega⟩
  have : IsEmpty {g // g ∈ ([] : List (Dn T.k × Dn T.k))} := ⟨fun g => by simpa using g.2⟩
  obtain ⟨E', a1, a2, a3, a4, a5, a6⟩ := Rep.turns (E0 := cyc k0 hA.2.2.2.1) l (cyc k0 hA.2.2.2.1) T.ka T.m
    (rep hA k0 hB (by simp)) hA.2.2.1 (fun s => hn3 s) rfl rfl (fac hA k0) (fun _ _ => rfl)
    (turns_of k0 _ _ l _ hB.2.2.2) j hj
  have := a1.tq0 a2 a6
  rw [(cardB hB).1, Fintype.card_fin] at this
  refine ⟨_, _, this, ?_, ?_, ?_⟩
  · change 3 < T.n * (3 * T.k) + 12 * B.length
    omega
  · obtain ⟨q, hq⟩ := hd
    obtain ⟨m', hm'⟩ : ∃ m', T.m = m' + 2 * j := ⟨T.m - 2 * j, by omega⟩
    rw [hm', Nat.add_sub_cancel]
    rw [hm', show T.n * (m' + 2 * j) = T.n * m' + 2 * (T.n * j) by ring] at hq
    rw [show T.n * (3 * T.k) = 3 * T.k * T.n by ring]
    omega
  · rw [show T.n * (3 * T.k) = 3 * T.k * T.n by ring, show (T.m - 2 * j) * T.n = T.n * (T.m - 2 * j) by ring]
    omega

theorem best1 (hA : OkA T) (k0 : 0 < T.k) (hB : OkB F B G mis l) (hG : OkG G l) (hc0 : 3 < T.n * (3 * T.k))
    (hc : 3 * T.k * T.n + 12 * B.length + 12 * G.length < T.n * (T.n - 1) + 6 * T.n + 12) (hs : 2 * G.length ≤ T.n * 2)
    (hd : 12 ∣ 3 * T.k * T.n + 6 * (T.n * T.m))
    {j : ℕ} (hj : j ≤ l.length) (hm : 2 * j + 1 < T.m) :
    Best2 (T.m - 1 - 2 * j) T.n := by
  have : NeZero T.n := ⟨by have := hA.2.1; omega⟩
  obtain ⟨E', a1, a2, a3, a4, a5, a6⟩ := Rep.turns (E0 := cyc k0 hA.2.2.2.1) l (cyc k0 hA.2.2.2.1) T.ka T.m
    (rep hA k0 hB hG.1) hA.2.2.1 (fun s => hn3 s) rfl rfl (fac hA k0) (fun _ _ => rfl)
    (turns_of k0 _ _ l _ hB.2.2.2) j hj
  have hn := hA.2.1
  rw [show T.m - 2 * j = (T.m - 1 - 2 * j) + 1 by omega] at a6
  have uu : ∀ z, kc z ∈ crn F B G → E'.nx (E'.nx z) = hnx (hnx z) := fun z hz => by
    rw [a5 z hz]
    exact a5 _ (by rw [show kc ((cyc k0 hA.2.2.2.1).nx z) = kc z from hn3 z]; exact hz)
  have := a1.tq1 a2 a6 (by
    rintro ⟨⟨g, hg⟩, i⟩ ⟨⟨g', hg'⟩, i'⟩ h
    have nd := nodup_of_mask (hG.2.2 j (by omega))
    set c := after T.ka (l.take j)
    let q : Dn T.k × Dn T.k → Fin 4 → ℤ × HS T.k := fun g => ![g.2, (tA g.1, hnx (hnx g.1.2)), (g.2.1 + T.cu g.2.2, T.g g.2.2),
      (tB g.1, hnx (hnx (T.g g.1.2)))]
    have ctA : ∀ d : Dn T.k, kc d.2 ∈ crn F B G → E'.tipA (cs d) = ((tA d : ℤ) : ZMod T.n) := fun d hd => by
      have : E'.nx (E'.nx (cs d).2) = hnx (hnx d.2) := uu _ hd
      simp only [Cyc.tipA, this, a4, tA]; push_cast; rfl
    have ctB : ∀ d : Dn T.k, kc (T.g d.2) ∈ crn F B G → E'.tipB (cs d) = ((tB d : ℤ) : ZMod T.n) := fun d hd => by
      have : E'.nx (E'.nx (E'.g (cs d).2)) = hnx (hnx (T.g d.2)) := by rw [a3]; exact uu _ hd
      simp only [Cyc.tipB, this, a4, tB]; push_cast; rfl
    have q0 : ∀ (g : {g // g ∈ G}) (i : Fin 4), (![((cs g.1.2).1, c (cs g.1.2).2), (E'.tipA (cs g.1.1), c (E'.nx (E'.nx (cs g.1.1).2))),
      ((cs g.1.2).1 + E'.c (cs g.1.2).2, c (E'.g (cs g.1.2).2)),
      (E'.tipB (cs g.1.1), c (E'.nx (E'.nx (E'.g (cs g.1.1).2))))] i : ZMod T.n × ℕ) = (((q g.1 i).1 : ZMod T.n), c (q g.1 i).2) := by
      rintro ⟨g, hg⟩ i
      obtain ⟨w1, w2, -⟩ := a1.uw ⟨g, hg⟩
      rw [a3] at w2
      fin_cases i
      · rfl
      · exact Prod.ext (ctA _ w1) (congrArg c (uu _ w1))
      · refine Prod.ext ?_ (by rw [a3]; rfl)
        change _ = ((g.2.1 + T.cu g.2.2 : ℤ) : ZMod T.n)
        rw [Int.cast_add]
        exact congrArg (((g.2.1 : ℤ) : ZMod T.n) + ·) (congrFun a4 _)
      · exact Prod.ext (ctB _ w2) (by rw [a3]; exact congrArg c (uu _ w2))
    have h' := (q0 _ _).symm.trans (h.trans (q0 _ _))
    rw [Prod.mk.injEq] at h'
    have qm : ∀ g i, pc T (q g i).1 + T.n * c (q g i).2 ∈ vert c g := fun g i => by
      fin_cases i <;> simp [q, vert]
    have e : pc T (q g i).1 + T.n * c (q g i).2 = pc T (q g' i').1 + T.n * c (q g' i').2 := by
      rw [pc_eq h'.1, h'.2]
    obtain rfl := pick nd hg hg' (qm g i) (e ▸ qm g' i')
    congr 1
    have n4 := (List.nodup_flatMap.1 nd).1 g hg
    simp only [vert, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n4
    obtain ⟨⟨m1, m2, m3⟩, ⟨m4, m5⟩, m6, -⟩ := n4
    fin_cases i <;> fin_cases i' <;> first
      | rfl
      | exact absurd e m1
      | exact absurd e m2
      | exact absurd e m3
      | exact absurd e m4
      | exact absurd e m5
      | exact absurd e m6
      | exact absurd e.symm m1
      | exact absurd e.symm m2
      | exact absurd e.symm m3
      | exact absurd e.symm m4
      | exact absurd e.symm m5
      | exact absurd e.symm m6) (by
    intro x
    have h := sub_of_mask hG.2.1 (List.mem_range.2 (ZMod.val_lt x))
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
    have hv := pc_val (T := T) x
    rw [← hv] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    refine ⟨⟨g, hg⟩, ?_⟩
    rcases h with h | h <;> have h := pc_inj hn h <;> rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    · exact .inl h
    · refine .inr ?_
      rw [h, Int.cast_add]
      exact congrArg (((g.2.1 : ℤ) : ZMod T.n) + ·) (congrFun a4 _).symm)
  rw [(cardB hB).1, (cardB hB).2, Fintype.card_fin] at this
  obtain ⟨m', hm'⟩ : ∃ m', m' = T.m - 1 - 2 * j := ⟨_, rfl⟩
  rw [← hm'] at this ⊢
  refine ⟨_, _, this, by omega, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hd
    have h1 : 1 ≤ m' := by omega
    have h3 : T.n * 1 ≤ T.n * m' := Nat.mul_le_mul_left _ h1
    rw [show T.m = m' + 1 + 2 * j by omega, show T.n * (m' + 1 + 2 * j) = T.n * m' + T.n + 2 * (T.n * j) by ring] at hq
    rw [show T.n * (3 * T.k) = 3 * T.k * T.n by ring, show T.n * (m' + 1) = T.n * m' + T.n by ring]
    omega
  have h1 : 1 ≤ m' := by omega
  have h2 : T.n * (m' + 1) = m' * T.n + T.n := by ring
  have h3 : T.n * 1 ≤ m' * T.n := by rw [mul_comm m']; exact Nat.mul_le_mul_left _ h1
  rw [h2, show T.n * (3 * T.k) = 3 * T.k * T.n by ring]
  omega

end Tw2
end HeawoodEmpire
