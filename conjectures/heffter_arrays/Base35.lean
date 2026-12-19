import conjectures.heffter_arrays.Defs

/-!
# Certificates for the four bases of height five

Generated from `bases.json` by `lean_data.py` (in this folder). Each certificate is a finite
check, done by the kernel.
-/

namespace Heffter

/-- The gap counts of the base `3-5` of `bases.json`. -/
def base_3_5_g : List ℕ := [1, 0, 2, 0, 3, 0, 0, 2, 1, 1, 3, 1, 1]

/-- The tables of height 5 of the base `3-5`. -/
def base_3_5_t : List Block :=
  [[[-14, 6, 8], [-7, -3, 10], [15, -13, -2], [-5, 9, -4], [11, 1, -12]]]

/-- The tables of height four of the base `3-5`. -/
def base_3_5_f : List Block :=
  []

theorem base_3_5_cert :
    Cert 3 5 base_3_5_t base_3_5_f (baseSpec base_3_5_g) := by
  decide +kernel

/-- The gap counts of the base `3-5-5-5-5` of `bases.json`. -/
def base_3_5_5_5_5_g : List ℕ := [1, 0, 3, 0, 23, 3, 0, 0, 14, 3, 3, 0, 10]

/-- The tables of height 5 of the base `3-5-5-5-5`. -/
def base_3_5_5_5_5_t : List Block :=
  [[[-6, 1, 5], [36, -57, 21], [51, -2, -49], [-44, 48, -4], [-37, 10, 27]],
   [[-53, 3, 50], [19, -59, 40], [17, 28, -45], [47, -18, -29], [-30, 46, -16]],
   [[-31, 7, 24], [22, -35, 13], [8, 25, -33], [-54, 15, 39], [55, -12, -43]],
   [[-32, 9, 23], [52, -11, -41], [60, -34, -26], [-38, -20, 58], [-42, 56, -14]]]

/-- The tables of height four of the base `3-5-5-5-5`. -/
def base_3_5_5_5_5_f : List Block :=
  []

theorem base_3_5_5_5_5_cert :
    Cert 3 5 base_3_5_5_5_5_t base_3_5_5_5_5_f (baseSpec base_3_5_5_5_5_g) := by
  decide +kernel

/-- The gap counts of the base `3-5-5-5-5-5` of `bases.json`. -/
def base_3_5_5_5_5_5_g : List ℕ := [1, 0, 3, 0, 32, 0, 0, 3, 21, 0, 3, 3, 9]

/-- The tables of height 5 of the base `3-5-5-5-5-5`. -/
def base_3_5_5_5_5_5_t : List Block :=
  [[[-6, 1, 5], [16, 55, -71], [2, -61, 59], [3, -63, 60], [-15, 68, -53]],
   [[-62, 4, 58], [-14, 44, -30], [64, -37, -27], [38, 28, -66], [-26, -39, 65]],
   [[-40, 7, 33], [-72, 22, 50], [8, 34, -42], [35, -45, 10], [69, -18, -51]],
   [[-41, 9, 32], [-70, 24, 46], [47, -11, -36], [12, -43, 31], [52, 21, -73]],
   [[-67, 13, 54], [17, 57, -74], [56, -75, 19], [-29, -20, 49], [23, 25, -48]]]

/-- The tables of height four of the base `3-5-5-5-5-5`. -/
def base_3_5_5_5_5_5_f : List Block :=
  []

theorem base_3_5_5_5_5_5_cert :
    Cert 3 5 base_3_5_5_5_5_5_t base_3_5_5_5_5_5_f (baseSpec base_3_5_5_5_5_5_g) := by
  decide +kernel

/-- The gap counts of the base `3-5-5-5-5-5-5-5-5` of `bases.json`. -/
def base_3_5_5_5_5_5_5_5_5_g : List ℕ := [1, 0, 4, 0, 51, 2, 0, 2, 34, 2, 3, 2, 19]

/-- The tables of height 5 of the base `3-5-5-5-5-5-5-5-5`. -/
def base_3_5_5_5_5_5_5_5_5_t : List Block :=
  [[[-6, 2, 4], [8, 55, -63], [-3, 97, -94], [-58, -38, 96], [59, -116, 57]],
   [[-99, 1, 98], [77, -42, -35], [95, -100, 5], [-101, 60, 41], [28, 81, -109]],
   [[-61, 7, 54], [-87, 105, -18], [62, -9, -53], [102, -11, -91], [-16, -92, 108]],
   [[-66, 10, 56], [-80, 110, -30], [64, -12, -52], [106, -20, -86], [-24, -88, 112]],
   [[-103, 13, 90], [-82, 115, -33], [65, -14, -51], [50, -67, 17], [70, -47, -23]],
   [[-104, 15, 89], [32, -111, 79], [68, -19, -49], [-21, 69, -48], [25, 46, -71]],
   [[-107, 22, 85], [40, -118, 78], [26, 93, -119], [-34, 117, -83], [75, -114, 39]],
   [[-72, 27, 45], [73, -29, -44], [-74, 31, 43], [36, 84, -120], [37, -113, 76]]]

/-- The tables of height four of the base `3-5-5-5-5-5-5-5-5`. -/
def base_3_5_5_5_5_5_5_5_5_f : List Block :=
  []

theorem base_3_5_5_5_5_5_5_5_5_cert :
    Cert 3 5 base_3_5_5_5_5_5_5_5_5_t base_3_5_5_5_5_5_5_5_5_f (baseSpec base_3_5_5_5_5_5_5_5_5_g) := by
  decide +kernel

end Heffter
