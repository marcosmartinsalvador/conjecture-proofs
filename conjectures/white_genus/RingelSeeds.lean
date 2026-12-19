import conjectures.white_genus.Seeds

/-!
# Seven small maps of complete bipartite graphs

Rotation systems of `K_{p,s}` (as `Rot p s 0`: the third part is empty) of minimum genus, for
`(p, s) = (3,3), (3,4), (3,5), (4,4), (4,5), (5,5)` and `(3,6)`. They were found by a computer
search (hill climbing on the number of faces); every face has four or six sides. The lists
are read as in `Seeds.lean` (the `s` symbols are numbered `0, …, s - 1`, the `p` rows
`s, …, s + p - 1`; one cyclic list of neighbours per vertex), and the Lean kernel checks
that each is a rotation system and counts its faces.

| `p, s` | faces | `p s - 2 F` |
|--------|-------|-------------|
| 3, 3   | 3     | 3           |
| 3, 4   | 5     | 2           |
| 3, 5   | 7     | 1           |
| 4, 4   | 8     | 0           |
| 4, 5   | 9     | 2           |
| 5, 5   | 11     | 3           |
| 3, 6   | 9     | 0           |

These are the starting points of `Ringel.lean`.
-/

namespace WhiteGenus

def bipL3_3 : List (List ℕ) :=
  [[3,5,4],[3,5,4],[5,4,3],[1,0,2],[2,1,0],[2,1,0]]

def bipR3_3 : Rot 3 3 0 :=
  seedMk 3 3 0 (by norm_num) bipL3_3 (by decide +kernel) (by decide +kernel)

theorem bipR3_3_faces : bipR3_3.faces = 3 :=
  seed_faces bipR3_3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_3_3 : ∃ Q : Rot 3 3 0, Q.faces = 3 := ⟨bipR3_3, bipR3_3_faces⟩

def bipL3_4 : List (List ℕ) :=
  [[6,5,4],[4,6,5],[6,4,5],[5,4,6],[1,3,2,0],[3,0,1,2],[2,1,3,0]]

def bipR3_4 : Rot 3 4 0 :=
  seedMk 3 4 0 (by norm_num) bipL3_4 (by decide +kernel) (by decide +kernel)

theorem bipR3_4_faces : bipR3_4.faces = 5 :=
  seed_faces bipR3_4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_3_4 : ∃ Q : Rot 3 4 0, Q.faces = 5 := ⟨bipR3_4, bipR3_4_faces⟩

def bipL3_5 : List (List ℕ) :=
  [[7,6,5],[7,6,5],[6,7,5],[5,6,7],[5,7,6],[2,1,3,0,4],[0,2,4,3,1],[4,1,2,0,3]]

def bipR3_5 : Rot 3 5 0 :=
  seedMk 3 5 0 (by norm_num) bipL3_5 (by decide +kernel) (by decide +kernel)

theorem bipR3_5_faces : bipR3_5.faces = 7 :=
  seed_faces bipR3_5 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_3_5 : ∃ Q : Rot 3 5 0, Q.faces = 7 := ⟨bipR3_5, bipR3_5_faces⟩

def bipL4_4 : List (List ℕ) :=
  [[4,6,5,7],[5,7,4,6],[6,4,7,5],[6,4,7,5],[2,1,3,0],[3,0,2,1],[3,1,2,0],[0,3,1,2]]

def bipR4_4 : Rot 4 4 0 :=
  seedMk 4 4 0 (by norm_num) bipL4_4 (by decide +kernel) (by decide +kernel)

theorem bipR4_4_faces : bipR4_4.faces = 8 :=
  seed_faces bipR4_4 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_4_4 : ∃ Q : Rot 4 4 0, Q.faces = 8 := ⟨bipR4_4, bipR4_4_faces⟩

def bipL4_5 : List (List ℕ) :=
  [[8,6,5,7],[8,7,5,6],[8,7,5,6],[8,5,7,6],[7,8,5,6],[4,1,3,2,0],[3,4,0,2,1],[2,4,3,1,0],[2,0,1,3,4]]

def bipR4_5 : Rot 4 5 0 :=
  seedMk 4 5 0 (by norm_num) bipL4_5 (by decide +kernel) (by decide +kernel)

theorem bipR4_5_faces : bipR4_5.faces = 9 :=
  seed_faces bipR4_5 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_4_5 : ∃ Q : Rot 4 5 0, Q.faces = 9 := ⟨bipR4_5, bipR4_5_faces⟩

def bipL5_5 : List (List ℕ) :=
  [[7,9,8,6,5],[6,7,8,5,9],[7,8,6,9,5],[5,9,6,8,7],[6,7,5,8,9],[0,3,2,1,4],[2,3,1,0,4],[1,0,4,2,3],[0,4,1,3,2],[2,4,0,3,1]]

def bipR5_5 : Rot 5 5 0 :=
  seedMk 5 5 0 (by norm_num) bipL5_5 (by decide +kernel) (by decide +kernel)

theorem bipR5_5_faces : bipR5_5.faces = 11 :=
  seed_faces bipR5_5 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_5_5 : ∃ Q : Rot 5 5 0, Q.faces = 11 := ⟨bipR5_5, bipR5_5_faces⟩

def bipL3_6 : List (List ℕ) :=
  [[7,6,8],[6,7,8],[8,6,7],[8,7,6],[8,6,7],[6,8,7],[5,2,0,4,3,1],[4,0,1,3,2,5],[0,2,3,4,5,1]]

def bipR3_6 : Rot 3 6 0 :=
  seedMk 3 6 0 (by norm_num) bipL3_6 (by decide +kernel) (by decide +kernel)

theorem bipR3_6_faces : bipR3_6.faces = 9 :=
  seed_faces bipR3_6 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bip_3_6 : ∃ Q : Rot 3 6 0, Q.faces = 9 := ⟨bipR3_6, bipR3_6_faces⟩

end WhiteGenus
