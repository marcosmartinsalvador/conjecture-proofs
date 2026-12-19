import conjectures.heffter_arrays.Defs

/-!
# Certificates for the seven patterns

Generated from `patterns.json` by `lean_data.py` (in this folder). Each certificate is a finite
check, done by the kernel.
-/

namespace Heffter

/-- The pattern `3-4` of `patterns.json`, with its indices renumbered to the order of
`regionSpec 3 2`. -/
def pat_3_4 : List Block :=
  [[[1, 6, -7], [-3, -5, 8], [-2, -10, 11], [4, 9, -12]]]

theorem pat_3_4_cert : Cert 3 4 [] pat_3_4 (regionSpec 3 2) := by
  decide +kernel

/-- The pattern `5-4` of `patterns.json`, with its indices renumbered to the order of
`regionSpec 5 2`. -/
def pat_5_4 : List Block :=
  [[[20, 5, -7, -19, 1], [-17, -6, 8, 18, -3], [-16, -11, 14, 10, 4], [13, 12, -15, -9, -2]]]

theorem pat_5_4_cert : Cert 5 4 [] pat_5_4 (regionSpec 5 2) := by
  decide +kernel

/-- The pattern `3-7` of `patterns.json`, with its indices renumbered to the order of
`regionSpec 3 7`. -/
def pat_3_7 : List Block :=
  [[[1, 21, -22], [20, 3, -23], [19, -24, 5], [-25, 18, 7], [-17, 26, -9], [-11, -16, 27], [13,
    -28, 15]],
   [[2, 35, -36], [34, 4, -37], [33, -38, 6], [-39, 32, 8], [-31, 40, -10], [-12, -30, 41], [14,
    -42, 29]]]

theorem pat_3_7_cert : Cert 3 7 pat_3_7 [] (regionSpec 3 7) := by
  decide +kernel

/-- The pattern `3-9` of `patterns.json`, with its indices renumbered to the order of
`regionSpec 3 9`. -/
def pat_3_9 : List Block :=
  [[[1, 27, -28], [3, 26, -29], [-5, -25, 30], [-7, -24, 31], [23, 9, -32], [22, -33, 11], [-34,
    21, 13], [-20, 35, -15], [17, -36, 19]],
   [[2, 45, -46], [4, 44, -47], [-6, -43, 48], [-8, -42, 49], [41, 10, -50], [40, -51, 12], [-52,
    39, 14], [-38, 53, -16], [18, -54, 37]]]

theorem pat_3_9_cert : Cert 3 9 pat_3_9 [] (regionSpec 3 9) := by
  decide +kernel

/-- The pattern `5-7` of `patterns.json`, with its indices renumbered to the order of
`regionSpec 5 7`. -/
def pat_5_7 : List Block :=
  [[[3, 16, -23, 52, -48], [17, -25, 53, -54, 9], [-26, 51, -55, 11, 19], [57, -49, 5, 15, -28],
    [-50, 13, 18, -27, 46], [20, 1, 45, -44, -22], [-21, -7, -43, 47, 24]],
   [[4, 31, -38, 64, -60], [35, -40, 63, -67, 10], [-42, 68, -70, 12, 33], [56, -66, 14, 34,
    -37], [-58, 6, 29, -41, 65], [8, 32, -36, -62, 59], [-2, -30, 39, 61, -69]]]

theorem pat_5_7_cert : Cert 5 7 pat_5_7 [] (regionSpec 5 7) := by
  decide +kernel

/-- The pattern `5-9` of `patterns.json`, with its indices renumbered to the order of
`regionSpec 5 9`. -/
def pat_5_9 : List Block :=
  [[[11, 22, -29, 63, -67], [19, -36, 73, -69, 13], [-35, 61, -58, 9, 23], [59, -56, 7, 21, -31],
    [-70, 15, 27, -34, 62], [71, 24, -65, -33, 3], [-60, -26, 57, 30, -1], [25, -32, 5, 68, -66],
    [-20, 28, -17, -55, 64]],
   [[2, 44, -49, 90, -86], [40, -46, 80, -89, 16], [-51, 78, -82, 18, 38], [79, -75, 12, 37,
    -52], [-83, 4, 42, -50, 88], [14, -87, -48, 81, 41], [-6, 85, 47, -84, -43], [45, -74, 76, 8,
    -54], [-39, 72, -77, -10, 53]]]

theorem pat_5_9_cert : Cert 5 9 pat_5_9 [] (regionSpec 5 9) := by
  decide +kernel

/-- The pattern `3-5` of `patterns.json` (four tables of height five). -/
def pat_3_5 : List Block :=
  [[[9, 25, -35], [24, -39, 14], [-36, 12, 23], [19, -58, 41], [-17, 59, -44]],
   [[4, 27, -32], [50, -51, 3], [-54, 7, 49], [10, -37, 26], [-8, 53, -47]],
   [[2, 30, -33], [21, -40, 18], [-38, 15, 22], [20, 42, -60], [-6, -48, 52]],
   [[1, 29, -31], [46, -55, 11], [-56, 13, 45], [16, 43, -57], [-5, -28, 34]]]

theorem pat_3_5_cert : Cert 3 5 pat_3_5 [] (region5Spec 10) := by
  decide +kernel

end Heffter
