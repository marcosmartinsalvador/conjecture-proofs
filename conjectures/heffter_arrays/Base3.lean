import conjectures.heffter_arrays.Defs

/-!
# Certificates for the six bases of width three and height seven or nine

Generated from `bases.json` by `lean_data.py` (in this folder). Each certificate is a finite
check, done by the kernel.
-/

namespace Heffter

/-- The gap counts of the base `3-7-7-7` of `bases.json`. -/
def base_3_7_7_7_g : List ℕ := [0, 0, 3, 0, 26, 0, 0, 3, 17, 0, 1, 3, 10]

/-- The tables of height 7 of the base `3-7-7-7`. -/
def base_3_7_7_7_t : List Block :=
  [[[-57, 15, 42], [38, -14, -24], [-34, 7, 27], [-36, 10, 26], [55, -11, -44], [5, 28, -33],
    [29, -35, 6]],
   [[-52, 20, 32], [61, -45, -16], [-63, 23, 40], [-58, 39, 19], [60, -17, -43], [30, -51, 21],
    [22, 31, -53]],
   [[-59, 18, 41], [-9, -47, 56], [50, -2, -48], [1, 3, -4], [12, 25, -37], [-8, -46, 54], [13,
    49, -62]]]

/-- The tables of height four of the base `3-7-7-7`. -/
def base_3_7_7_7_f : List Block :=
  []

theorem base_3_7_7_7_cert :
    Cert 3 7 base_3_7_7_7_t base_3_7_7_7_f (baseSpec base_3_7_7_7_g) := by
  decide +kernel

/-- The gap counts of the base `3-7-7-7-4` of `bases.json`. -/
def base_3_7_7_7_4_g : List ℕ := [0, 0, 4, 0, 31, 2, 0, 2, 20, 2, 1, 2, 11]

/-- The tables of height 7 of the base `3-7-7-7-4`. -/
def base_3_7_7_7_4_t : List Block :=
  [[[-5, 1, 4], [3, 59, -62], [-42, 7, 35], [-60, 23, 37], [63, -2, -61], [11, -43, 32], [30,
    -45, 15]],
   [[-74, 36, 38], [25, 39, -64], [-66, 12, 54], [-44, 13, 31], [69, -14, -55], [68, -16, -52],
    [22, -70, 48]],
   [[-75, 17, 58], [-18, -28, 46], [19, 53, -72], [49, -20, -29], [51, -24, -27], [21, -71, 50],
    [-47, 73, -26]]]

/-- The tables of height four of the base `3-7-7-7-4`. -/
def base_3_7_7_7_4_f : List Block :=
  [[[-41, 8, 33], [10, -67, 57], [40, -6, -34], [-9, 65, -56]]]

theorem base_3_7_7_7_4_cert :
    Cert 3 7 base_3_7_7_7_4_t base_3_7_7_7_4_f (baseSpec base_3_7_7_7_4_g) := by
  decide +kernel

/-- The gap counts of the base `3-7-7-7-7` of `bases.json`. -/
def base_3_7_7_7_7_g : List ℕ := [0, 0, 4, 0, 35, 3, 0, 1, 22, 3, 1, 1, 14]

/-- The tables of height 7 of the base `3-7-7-7-7`. -/
def base_3_7_7_7_7_t : List Block :=
  [[[-72, 9, 63], [62, -76, 14], [-56, 25, 31], [-74, 10, 64], [78, -20, -58], [16, 59, -75],
    [46, -7, -39]],
   [[-77, 23, 54], [51, -19, -32], [-49, 15, 34], [-82, 30, 52], [26, 29, -55], [48, -13, -35],
    [83, -65, -18]],
   [[-71, 2, 69], [-33, 50, -17], [-45, 8, 37], [70, -3, -67], [73, -12, -61], [66, -24, -42],
    [-60, -21, 81]],
   [[-44, 6, 38], [57, 22, -79], [4, -5, 1], [-40, -28, 68], [-47, 36, 11], [43, -84, 41], [27,
    53, -80]]]

/-- The tables of height four of the base `3-7-7-7-7`. -/
def base_3_7_7_7_7_f : List Block :=
  []

theorem base_3_7_7_7_7_cert :
    Cert 3 7 base_3_7_7_7_7_t base_3_7_7_7_7_f (baseSpec base_3_7_7_7_7_g) := by
  decide +kernel

/-- The gap counts of the base `3-9` of `bases.json`. -/
def base_3_9_g : List ℕ := [0, 0, 3, 0, 8, 3, 0, 0, 4, 3, 1, 0, 5]

/-- The tables of height 9 of the base `3-9`. -/
def base_3_9_t : List Block :=
  [[[-4, 1, 3], [22, -24, 2], [7, 12, -19], [-13, 21, -8], [-20, 6, 14], [-23, 5, 18], [25, -16,
    -9], [17, 10, -27], [-11, -15, 26]]]

/-- The tables of height four of the base `3-9`. -/
def base_3_9_f : List Block :=
  []

theorem base_3_9_cert :
    Cert 3 9 base_3_9_t base_3_9_f (baseSpec base_3_9_g) := by
  decide +kernel

/-- The gap counts of the base `3-9-4` of `bases.json`. -/
def base_3_9_4_g : List ℕ := [0, 0, 3, 0, 14, 3, 0, 0, 8, 3, 1, 0, 7]

/-- The tables of height 9 of the base `3-9-4`. -/
def base_3_9_4_t : List Block :=
  [[[-23, 6, 17], [33, -7, -26], [27, -35, 8], [-11, 29, -18], [-31, 12, 19], [30, -20, -10],
    [-38, 13, 25], [28, -37, 9], [-15, 39, -24]]]

/-- The tables of height four of the base `3-9-4`. -/
def base_3_9_4_f : List Block :=
  [[[-34, 2, 32], [14, 22, -36], [4, -3, -1], [16, -21, 5]]]

theorem base_3_9_4_cert :
    Cert 3 9 base_3_9_4_t base_3_9_4_f (baseSpec base_3_9_4_g) := by
  decide +kernel

/-- The gap counts of the base `3-9-9-9-9` of `bases.json`. -/
def base_3_9_9_9_9_g : List ℕ := [0, 0, 5, 0, 49, 2, 0, 3, 30, 2, 1, 3, 13]

/-- The tables of height 9 of the base `3-9-9-9-9`. -/
def base_3_9_9_9_9_t : List Block :=
  [[[-6, 1, 5], [79, 23, -102], [-65, 16, 49], [-75, 37, 38], [-56, 90, -34], [106, -29, -77],
    [9, -61, 52], [-47, -20, 67], [55, -57, 2]],
   [[-104, 28, 76], [-108, 89, 19], [-96, 10, 86], [-60, 7, 53], [98, -11, -87], [25, -103, 78],
    [71, -31, -40], [73, 32, -105], [101, -21, -80]],
   [[-100, 15, 85], [48, -66, 18], [-74, 30, 44], [69, -24, -45], [41, 42, -83], [-33, 72, -39],
    [-62, 8, 54], [97, -13, -84], [14, -64, 50]],
   [[-63, 12, 51], [-70, 43, 27], [-93, 35, 58], [91, -94, 3], [92, -4, -88], [99, -82, -17],
    [-36, -59, 95], [-46, 68, -22], [26, 81, -107]]]

/-- The tables of height four of the base `3-9-9-9-9`. -/
def base_3_9_9_9_9_f : List Block :=
  []

theorem base_3_9_9_9_9_cert :
    Cert 3 9 base_3_9_9_9_9_t base_3_9_9_9_9_f (baseSpec base_3_9_9_9_9_g) := by
  decide +kernel

end Heffter
