import conjectures.white_genus.Seeds
import conjectures.white_genus.TabGood

/-!
# Three finite starting maps for `n = 1` and even `m`

The maps of `rotations.py` for the sizes `m = 4, 6, 8` that the tables of `TablesM.lean` and
`TablesN.lean` do not reach.  Everything is as in `Seeds.lean`: one cyclic list of neighbours per
vertex, all checks by `decide +kernel`.

| `l, m, n` | faces |
|-----------|-------|
| 6, 6, 1 | 27 |
| 6, 4, 1 | 19 |
| 10, 8, 1 | 53 |
-/

namespace WhiteGenus

def oneL6_6_1 : List (List ℕ) :=
  [[6,7,10,9,8,11,12],[6,8,9,12,11,10,7],[6,9,12,7,10,11,8],[6,10,7,12,11,8,9],[6,11,12,9,8,7,10],[6,12,9,10,7,8,11],[12,5,11,4,10,3,9,2,8,1,7,0],[6,1,4,5,2,3,0],[6,2,5,4,3,0,1],[6,3,4,1,0,5,2],[6,4,1,2,5,0,3],[6,5,2,1,0,3,4],[6,0,1,4,3,2,5]]

def oneR6_6_1 : Rot 6 6 1 :=
  seedMk 6 6 1 (by norm_num) oneL6_6_1 (by decide +kernel) (by decide +kernel)

theorem oneR6_6_1_faces : oneR6_6_1.faces = 27 :=
  seed_faces oneR6_6_1 27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem good_6_6_1 : Good 6 6 1 0 :=
  ⟨oneR6_6_1, by rw [oneR6_6_1_faces]⟩

def oneL6_4_1 : List (List ℕ) :=
  [[4,6,7,9,5,8,10],[4,9,10,8,5,6,7],[4,5,8,10,9,7,6],[4,7,6,5,9,10,8],[0,10,9,1,7,3,8,5,2,6],[0,3,1,2,4],[0,4,2,1,3],[0,3,4,1,2],[0,4,3,2,1],[0,2,1,4,3],[0,1,2,3,4]]

def oneR6_4_1 : Rot 6 4 1 :=
  seedMk 6 4 1 (by norm_num) oneL6_4_1 (by decide +kernel) (by decide +kernel)

theorem oneR6_4_1_faces : oneR6_4_1.faces = 19 :=
  seed_faces oneR6_4_1 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem good_6_4_1 : Good 6 4 1 0 :=
  ⟨oneR6_4_1, by rw [oneR6_4_1_faces]⟩

def oneL10_8_1 : List (List ℕ) :=
  [[10,8,14,11,13,17,16,9,18,15,12],[12,14,18,9,15,17,16,8,10,13,11],[14,12,8,11,9,15,16,18,17,10,13],[11,8,9,16,15,18,17,13,10,12,14],[15,9,16,17,18,14,8,13,11,12,10],[13,8,12,11,14,10,17,15,9,18,16],[12,11,14,13,16,9,18,17,8,15,10],[15,8,16,17,18,9,11,13,10,14,12],[0,10,1,16,7,15,6,17,18,9,3,11,2,12,5,13,4,14],[8,6,4,1,5,2,7,0,3],[1,8,0,6,4,3,2,5,7],[2,8,3,6,1,0,5,4,7],[3,4,5,8,2,1,6,0,7],[4,8,5,6,2,3,0,1,7],[5,0,8,4,1,2,6,3,7],[8,7,0,3,2,5,1,4,6],[8,1,4,6,5,2,3,0,7],[8,6,4,1,5,2,7,0,3],[3,0,7,2,5,1,4,6,8]]

def oneR10_8_1 : Rot 10 8 1 :=
  seedMk 10 8 1 (by norm_num) oneL10_8_1 (by decide +kernel) (by decide +kernel)

theorem oneR10_8_1_faces : oneR10_8_1.faces = 53 :=
  seed_faces oneR10_8_1 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem good_10_8_1 : Good 10 8 1 0 :=
  ⟨oneR10_8_1, by rw [oneR10_8_1_faces]⟩

end WhiteGenus
