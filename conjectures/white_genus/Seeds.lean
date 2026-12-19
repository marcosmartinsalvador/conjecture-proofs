import conjectures.white_genus.Orbits
import conjectures.white_genus.Lower

/-!
# The six finite starting maps (PROOF.md, section 5)

For `m = n + 2` with `m = 5, 7, 9` the construction of section 3 does not apply, and the
written proof gives six explicit rotation systems, stored in `seeds.json` (key `"l,m"`,
`n = m - 2`; one cyclic list of neighbours per vertex; the vertices are numbered with the
part of size `m` first, `0, …, m - 1`, then the part of size `n`, `m, …, m + n - 1`, then the
part of size `l`, `m + n, …, m + n + l - 1`). So the vertex `inl a` of `V l m n` has the
number `m + n + a`, `inr (inl b)` the number `b`, and `inr (inr c)` the number `m + c`;
`rot v u` is the entry that follows `u` in the list of `v` (cyclically).

Face counts (by the tracing rule `Rot.next` of `Statement.lean`; checked with `verify.py` and
again by an independent script):

| `l, m, n` | faces | lengths                         |
|-----------|-------|---------------------------------|
| 5, 5, 3   | 34    | 30 triangles, 2 quadrangles, 2 hexagons |
| 6, 5, 3   | 39    | 30 triangles, 9 quadrangles     |
| 7, 7, 5   | 76    | 68 triangles, 7 quadrangles, 1 hexagon |
| 8, 7, 5   | 83    | 70 triangles, 13 quadrangles    |
| 9, 9, 7   | 134   | 124 triangles, 9 quadrangles, 1 hexagon |
| 10, 9, 7  | 143   | 126 triangles, 17 quadrangles   |

Way to count in Lean: `faces_eq` and `norb_len` (`Orbits.lean`) with `L = 12` and `len d` the
length of the face of the dart `d` (`3`, `4` or `6`): `12 * faces = ∑ d, 12 / len d`; the
hypotheses of `norb_len` are finite checks over the darts.
-/

namespace WhiteGenus

/-! ## The generic tool

A rotation is given by one cyclic list of neighbour numbers per vertex (numbering as above);
`seedRot` is the successor in that list, read back in `V l m n`. `nbr` is checked directly,
`cyc` through the certificate of `seed_cyc_of` (every neighbour is an iterate of the first
entry of the list, which comes back after `deg` steps). Faces: `seed_faces` (from `norb_len`
with `L = 12`). All the finite checks are done by `decide +kernel`. -/

def seedNextIn (first : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [x], u => if x = u then first else 0
  | x :: y :: t, u => if x = u then y else seedNextIn first (y :: t) u

def seedCode {l m n : ℕ} : V l m n → ℕ
  | Sum.inl a => m + n + a.val
  | Sum.inr (Sum.inl b) => b.val
  | Sum.inr (Sum.inr c) => m + c.val

def seedDecode (l m n : ℕ) (hl : 0 < l) (k : ℕ) : V l m n :=
  if h : k < m then Sum.inr (Sum.inl ⟨k, h⟩)
  else if h2 : k - m < n then Sum.inr (Sum.inr ⟨k - m, h2⟩)
  else Sum.inl ⟨(k - m - n) % l, Nat.mod_lt _ hl⟩

def seedRow {l m n : ℕ} (L : List (List ℕ)) (v : V l m n) : List ℕ := L.getD (seedCode v) []

def seedRot (l m n : ℕ) (hl : 0 < l) (L : List (List ℕ)) (v u : V l m n) : V l m n :=
  seedDecode l m n hl (seedNextIn ((seedRow L v).headD 0) (seedRow L v) (seedCode u))

def seedBase (l m n : ℕ) (hl : 0 < l) (L : List (List ℕ)) (v : V l m n) : V l m n :=
  seedDecode l m n hl ((seedRow L v).headD 0)

def seedIdx {l m n : ℕ} (L : List (List ℕ)) (v w : V l m n) : ℕ := (seedRow L v).idxOf (seedCode w)

theorem seed_cyc_of {α : Type} (f : α → α) (b : α) (d : ℕ) (idx : α → ℕ) (P : α → Prop)
    (hd : 0 < d) (hb : f^[d] b = b) (hw : ∀ w, P w → f^[idx w] b = w) :
    ∀ u w, P u → P w → ∃ i, f^[i] u = w := by
  intro u w hu hw'
  refine ⟨idx w + d * idx u - idx u, ?_⟩
  have hle : idx u ≤ d * idx u := Nat.le_mul_of_pos_left _ hd
  have e : f^[idx w + d * idx u - idx u] u = f^[idx w + d * idx u - idx u] (f^[idx u] b) := by
    rw [hw u hu]
  rw [e, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), Function.iterate_add_apply,
    Function.iterate_mul, Function.iterate_fixed hb, hw w hw']

def seedMk (l m n : ℕ) (hl : 0 < l) (L : List (List ℕ))
    (hnbr : ∀ v u : V l m n, part u ≠ part v → part (seedRot l m n hl L v u) ≠ part v)
    (hcyc : ∀ v : V l m n, 0 < (seedRow L v).length ∧
      (seedRot l m n hl L v)^[(seedRow L v).length] (seedBase l m n hl L v) = seedBase l m n hl L v ∧
      ∀ w, part w ≠ part v → (seedRot l m n hl L v)^[seedIdx L v w] (seedBase l m n hl L v) = w) :
    Rot l m n where
  rot := seedRot l m n hl L
  nbr := hnbr
  cyc := fun v => seedCyc_aux v
where seedCyc_aux (v : V l m n) := seed_cyc_of _ _ _ _ (fun w => part w ≠ part v) (hcyc v).1 (hcyc v).2.1 (hcyc v).2.2

def seedLen {α : Type} [DecidableEq α] (f : α → α) (d : α) : ℕ :=
  if f^[3] d = d then 3 else if f^[4] d = d then 4 else 6

theorem seed_faces {l m n : ℕ} (R : Rot l m n) (F : ℕ)
    (h2 : ∀ d, R.next^[seedLen R.next d] d = d)
    (h3 : ∀ d, ∀ j : Fin 6, 0 < j.val → j.val < seedLen R.next d → R.next^[j.val] d ≠ d)
    (hs : ∑ d, 12 / seedLen R.next d = 12 * F) : R.faces = F := by
  rw [faces_eq]
  have h1 : ∀ d, 0 < seedLen R.next d := by
    intro d; unfold seedLen; split_ifs <;> norm_num
  have hL : ∀ d, seedLen R.next d ∣ 12 := by
    intro d; unfold seedLen; split_ifs <;> norm_num
  have h3' : ∀ d j, 0 < j → j < seedLen R.next d → R.next^[j] d ≠ d := by
    intro d j hj hj'
    have : seedLen R.next d ≤ 6 := by unfold seedLen; split_ifs <;> norm_num
    exact h3 d ⟨j, by omega⟩ hj hj'
  have := norb_len (next_inj R) (seedLen R.next) 12 h1 h2 h3' hL
  omega


/-! ## The six systems -/

/-- `seeds.json`, key `"5,5"`. -/
def seedL5_5 : List (List ℕ) :=
  [[12,5,8,6,9,11,7,10],[8,5,9,6,10,7,12,11],[9,5,10,6,11,12,8,7],[10,5,11,6,12,7,8,9],[11,5,12,6,8,10,9,7],[12,4,11,3,10,2,9,1,8,0],[8,4,12,3,11,2,10,1,9,0],[11,4,9,2,8,3,12,1,10,0],[0,5,1,3,7,2,4,6],[1,5,2,7,4,3,0,6],[2,5,3,4,0,7,1,6],[3,5,4,7,0,1,2,6],[4,5,0,2,1,7,3,6]]

/-- The rotation system of `seeds.json`, key `"5,5"`. -/
def seedR5_5 : Rot 5 5 3 :=
  seedMk 5 5 3 (by norm_num) seedL5_5 (by decide +kernel) (by decide +kernel)

theorem seedR5_5_faces : seedR5_5.faces = 34 :=
  seed_faces seedR5_5 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `seeds.json`, key `"6,5"`. -/
def seedL6_5 : List (List ℕ) :=
  [[5,10,9,6,11,7,13,8,12],[5,12,7,10,6,9,11,8,13],[5,8,11,13,7,12,6,10,9],[5,9,10,7,8,6,12,13,11],[5,11,6,13,12,8,7,9,10],[0,12,1,13,8,2,9,3,11,4,10],[0,9,1,10,2,12,3,8,13,4,11],[0,11,9,4,8,3,10,1,12,2,13],[0,1,2,5,6,3,7,4],[0,3,5,2,4,7,1,6],[0,5,4,2,6,1,7,3],[0,6,4,5,3,2,1,7],[0,4,3,6,2,7,1,5],[0,7,2,3,4,6,5,1]]

/-- The rotation system of `seeds.json`, key `"6,5"`. -/
def seedR6_5 : Rot 6 5 3 :=
  seedMk 6 5 3 (by norm_num) seedL6_5 (by decide +kernel) (by decide +kernel)

theorem seedR6_5_faces : seedR6_5.faces = 39 :=
  seed_faces seedR6_5 39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `seeds.json`, key `"7,7"`. -/
def seedL7_7 : List (List ℕ) :=
  [[7,12,11,13,14,9,18,10,15,8,16,17],[7,13,11,18,8,14,10,17,16,9,15,12],[7,18,17,9,14,11,16,8,13,10,12,15],[7,17,18,15,11,14,8,12,9,13,10,16],[7,16,11,17,8,15,18,9,12,10,13,14],[7,15,9,17,11,12,16,10,14,13,8,18],[7,14,13,9,16,12,8,17,10,18,11,15],[0,17,3,16,4,14,6,15,5,18,2,13,1,12],[0,15,4,17,6,12,3,14,1,18,5,13,2,16],[0,14,2,17,5,15,1,16,6,13,3,12,4,18],[0,18,6,17,1,14,5,16,3,13,4,12,2,15],[0,12,5,17,4,16,2,14,3,15,6,18,1,13],[0,7,1,2,10,4,9,3,8,6,5,11],[1,7,2,8,5,4,10,3,9,6,0,11],[2,9,0,6,7,4,5,10,1,8,3,11],[3,4,8,0,10,2,1,9,5,7,6,11],[4,7,3,10,5,6,9,1,0,8,2,11],[5,9,2,3,7,0,1,10,6,8,4,11],[6,10,0,9,4,3,2,7,5,8,1,11]]

/-- The rotation system of `seeds.json`, key `"7,7"`. -/
def seedR7_7 : Rot 7 7 5 :=
  seedMk 7 7 5 (by norm_num) seedL7_7 (by decide +kernel) (by decide +kernel)

theorem seedR7_7_faces : seedR7_7.faces = 76 :=
  seed_faces seedR7_7 76 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `seeds.json`, key `"8,7"`. -/
def seedL8_7 : List (List ℕ) :=
  [[7,12,19,11,13,14,9,18,10,15,8,16,17],[7,19,12,11,18,8,14,10,17,16,9,15,13],[7,18,17,9,14,11,16,8,13,15,10,12,19],[7,17,18,15,11,14,8,12,19,9,13,10,16],[7,16,11,17,8,15,18,9,12,19,10,13,14],[7,15,9,17,11,19,12,16,10,14,13,8,18],[7,14,13,9,16,12,19,8,17,10,18,11,15],[0,17,3,16,4,14,6,15,5,18,2,19,1,13,12],[0,15,4,17,6,19,12,3,14,1,18,5,13,2,16],[0,14,2,17,5,15,1,16,6,13,3,19,12,4,18],[0,18,6,17,1,14,5,16,3,13,4,19,12,2,15],[0,19,5,17,4,16,2,14,3,15,6,18,1,12,13],[0,7,11,1,6,5,2,10,3,8,4,9],[11,7,1,2,8,5,4,10,3,9,6,0],[2,9,0,6,7,4,5,10,1,8,3,11],[3,4,8,0,10,2,1,9,5,7,6,11],[4,7,3,10,5,6,9,1,0,8,2,11],[5,9,2,3,7,0,1,10,6,8,4,11],[6,10,0,9,4,3,2,7,5,8,1,11],[11,0,9,3,10,4,8,6,1,7,2,5]]

/-- The rotation system of `seeds.json`, key `"8,7"`. -/
def seedR8_7 : Rot 8 7 5 :=
  seedMk 8 7 5 (by norm_num) seedL8_7 (by decide +kernel) (by decide +kernel)

theorem seedR8_7_faces : seedR8_7.faces = 83 :=
  seed_faces seedR8_7 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `seeds.json`, key `"9,9"`. -/
def seedL9_9 : List (List ℕ) :=
  [[9,24,18,15,17,10,23,13,21,12,20,11,19,14,22,16],[9,16,22,12,21,17,10,24,13,23,11,20,14,19,15,18],[9,17,21,11,23,18,10,16,12,22,13,24,14,20,15,19],[9,18,23,14,24,12,16,19,10,17,13,22,11,21,15,20],[9,19,16,13,17,14,23,12,24,20,10,18,11,22,15,21],[9,20,24,11,18,13,16,14,17,21,10,19,12,23,15,22],[9,21,17,12,19,22,10,20,13,18,14,16,11,24,15,23],[9,22,19,13,20,23,10,21,14,18,12,17,11,16,15,24],[9,23,20,12,18,24,10,22,14,21,13,19,11,17,15,16],[0,17,2,19,4,21,6,23,8,16,1,18,3,20,5,22,7,24],[0,16,2,18,4,20,6,22,8,24,1,17,3,19,5,21,7,23],[0,20,1,23,2,21,3,22,4,18,5,24,6,16,7,17,8,19],[0,21,1,22,2,16,3,24,4,23,5,19,6,17,7,18,8,20],[0,23,1,24,2,22,3,17,4,16,5,18,6,20,7,19,8,21],[0,19,1,20,2,24,3,23,4,17,5,16,6,18,7,21,8,22],[0,18,1,19,2,20,3,21,4,22,5,23,6,24,7,16,8,17],[0,1,9,8,15,7,11,6,14,5,13,4,3,12,2,10],[4,13,3,10,1,2,9,0,15,8,11,7,12,6,5,14],[4,10,2,3,9,1,15,0,8,12,7,14,6,13,5,11],[3,4,9,2,15,1,14,0,11,8,13,7,6,12,5,10],[4,5,9,3,15,2,14,1,11,0,12,8,7,13,6,10],[5,6,9,4,15,3,11,2,1,12,0,13,8,14,7,10],[6,7,9,5,15,4,11,3,13,2,12,1,0,14,8,10],[7,8,9,6,15,5,12,4,14,3,2,11,1,13,0,10],[3,14,2,13,1,10,8,0,9,7,15,6,11,5,4,12]]

/-- The rotation system of `seeds.json`, key `"9,9"`. -/
def seedR9_9 : Rot 9 9 7 :=
  seedMk 9 9 7 (by norm_num) seedL9_9 (by decide +kernel) (by decide +kernel)

theorem seedR9_9_faces : seedR9_9.faces = 134 :=
  seed_faces seedR9_9 134 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `seeds.json`, key `"10,9"`. -/
def seedL10_9 : List (List ℕ) :=
  [[9,23,13,21,12,20,11,19,14,22,16,10,25,24,18,15,17],[9,16,22,12,21,17,10,24,25,13,23,11,20,14,19,15,18],[9,17,21,11,23,18,10,16,12,22,13,24,25,14,20,15,19],[9,18,23,14,24,25,12,16,19,10,17,13,22,11,21,15,20],[9,19,16,13,17,14,23,12,24,25,20,10,18,11,22,15,21],[9,20,25,24,11,18,13,16,14,17,21,10,19,12,23,15,22],[9,21,17,12,19,22,10,20,13,18,14,16,11,25,15,23,24],[9,22,19,13,20,25,10,21,14,18,12,17,11,16,15,24,23],[9,25,20,12,18,24,23,10,22,14,21,13,19,11,17,15,16],[0,17,2,19,4,21,6,24,25,8,16,1,18,3,20,5,22,7,23],[0,16,2,18,4,20,6,22,8,23,24,1,17,3,19,5,21,7,25],[0,20,1,23,2,21,3,22,4,18,5,24,25,6,16,7,17,8,19],[0,21,1,22,2,16,3,25,24,4,23,5,19,6,17,7,18,8,20],[0,23,1,25,24,2,22,3,17,4,16,5,18,6,20,7,19,8,21],[0,19,1,20,2,25,24,3,23,4,17,5,16,6,18,7,21,8,22],[0,18,1,19,2,20,3,21,4,22,5,23,6,25,24,7,16,8,17],[0,1,9,8,15,7,11,6,14,5,13,4,3,12,2,10],[4,13,3,10,1,2,9,0,15,8,11,7,12,6,5,14],[4,10,2,3,9,1,15,0,8,12,7,14,6,13,5,11],[3,4,9,2,15,1,14,0,11,8,13,7,6,12,5,10],[4,5,9,3,15,2,14,1,11,0,12,8,7,13,6,10],[5,6,9,4,15,3,11,2,1,12,0,13,8,14,7,10],[6,7,9,5,15,4,11,3,13,2,12,1,0,14,8,10],[0,9,7,10,8,6,15,5,12,4,14,3,2,11,1,13],[3,14,1,10,7,15,4,12,11,5,9,6,8,0,2,13],[3,13,1,14,2,0,10,7,8,9,5,4,15,6,11,12]]

/-- The rotation system of `seeds.json`, key `"10,9"`. -/
def seedR10_9 : Rot 10 9 7 :=
  seedMk 10 9 7 (by norm_num) seedL10_9 (by decide +kernel) (by decide +kernel)

theorem seedR10_9_faces : seedR10_9.faces = 143 :=
  seed_faces seedR10_9 143 (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem seed_5_5 : ∃ R : Rot 5 5 3, 2 * R.faces + 2 = 5 * (5 + 3) + 2 * (5 * 3) := by
  refine ⟨seedR5_5, ?_⟩
  rw [seedR5_5_faces]

theorem seed_6_5 : ∃ R : Rot 6 5 3, 2 * R.faces = 6 * (5 + 3) + 2 * (5 * 3) := by
  refine ⟨seedR6_5, ?_⟩
  rw [seedR6_5_faces]

theorem seed_7_7 : ∃ R : Rot 7 7 5, 2 * R.faces + 2 = 7 * (7 + 5) + 2 * (7 * 5) := by
  refine ⟨seedR7_7, ?_⟩
  rw [seedR7_7_faces]

theorem seed_8_7 : ∃ R : Rot 8 7 5, 2 * R.faces = 8 * (7 + 5) + 2 * (7 * 5) := by
  refine ⟨seedR8_7, ?_⟩
  rw [seedR8_7_faces]

theorem seed_9_9 : ∃ R : Rot 9 9 7, 2 * R.faces + 2 = 9 * (9 + 7) + 2 * (9 * 7) := by
  refine ⟨seedR9_9, ?_⟩
  rw [seedR9_9_faces]

theorem seed_10_9 : ∃ R : Rot 10 9 7, 2 * R.faces = 10 * (9 + 7) + 2 * (9 * 7) := by
  refine ⟨seedR10_9, ?_⟩
  rw [seedR10_9_faces]

end WhiteGenus
