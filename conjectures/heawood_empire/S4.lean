import conjectures.heawood_empire.NumStrip

/-! # The sphere: 4, 5, 6, 7, 8, 9, 10 pieces -/

set_option maxRecDepth 100000
namespace HeawoodEmpire

def g4T : Num :=
  { M := 1, n := 25, m := 4, k := 8, cur := [-7,-1,8,9,11,5,-3,12,-9,1,-5,4,-11,-8,-6,-4,6,-2,10,-12,2,7,-10,3], gl := [21,9,13,8,12,10,23,19,3,1,5,15,4,2,16,11,14,20,22,7,17,0,18,6], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,2,1,0,3,1,2,0,2,1,3,3,0,2,2,3,2,2,0,2,1,0,2], rk := [0,0,0,2,2,0,2,4,3,1,1,1,1,1,1,2,2,2,3,2,3,1,1,4], roots := [0,1,2,5], pot := [0,-7,-7,-8,11,-8,-10,-7], ent := [0,5,6,9,13,15,18,21], ht := [0,2,2,1,1,2,2,1], cmb := [(4,-12)], L := [], wk := [] }

def g4 : Stn g4T.k 51 where
  nm := ![(⟨18, by decide⟩, 0), (⟨4, by decide⟩, 10), (⟨11, by decide⟩, -4), (⟨9, by decide⟩, 0), (⟨6, by decide⟩, 1), (⟨20, by decide⟩, -2), (⟨7, by decide⟩, 0), (⟨8, by decide⟩, 12), (⟨6, by decide⟩, 3), (⟨19, by decide⟩, 12), (⟨20, by decide⟩, 0), (⟨18, by decide⟩, 2), (⟨1, by decide⟩, 1), (⟨2, by decide⟩, 0), (⟨0, by decide⟩, 8), (⟨6, by decide⟩, 0), (⟨7, by decide⟩, -3), (⟨8, by decide⟩, 9), (⟨23, by decide⟩, -3), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, 7), (⟨9, by decide⟩, 2), (⟨10, by decide⟩, 3), (⟨11, by decide⟩, -2), (⟨1, by decide⟩, 3), (⟨2, by decide⟩, 2), (⟨0, by decide⟩, 10), (⟨18, by decide⟩, -2), (⟨19, by decide⟩, 8), (⟨20, by decide⟩, -4), (⟨22, by decide⟩, 8), (⟨23, by decide⟩, -2), (⟨21, by decide⟩, 1), (⟨20, by decide⟩, 7), (⟨18, by decide⟩, 9), (⟨19, by decide⟩, -6), (⟨17, by decide⟩, 9), (⟨15, by decide⟩, 7), (⟨16, by decide⟩, 3), (⟨3, by decide⟩, -6), (⟨4, by decide⟩, 3), (⟨5, by decide⟩, -11), (⟨8, by decide⟩, 3), (⟨6, by decide⟩, -6), (⟨7, by decide⟩, -9), (⟨20, by decide⟩, -11), (⟨18, by decide⟩, -9), (⟨19, by decide⟩, 1), (⟨17, by decide⟩, -9), (⟨15, by decide⟩, -11), (⟨16, by decide⟩, 10)]
  dd := ![(⟨10, by decide⟩, 1), (⟨5, by decide⟩, -4), (⟨3, by decide⟩, 1), (⟨8, by decide⟩, 10), (⟨7, by decide⟩, -2), (⟨19, by decide⟩, 10)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48]
  fl := [⟨45, 46, 47, 48, 49, 50⟩, ⟨39, 40, 41, 42, 43, 44⟩, ⟨33, 34, 35, 36, 37, 38⟩, ⟨27, 28, 29, 30, 31, 32⟩, ⟨21, 22, 23, 24, 25, 26⟩, ⟨15, 16, 17, 18, 19, 20⟩, ⟨3, 4, 5, 12, 13, 14⟩, ⟨6, 7, 8, 9, 10, 11⟩]
  w1 := ![(27, 30), (27, 30), (45, 48), (45, 48), (21, 24), (21, 24)]
  w2 := [(39, 42), (33, 36), (15, 18), (3, 12), (6, 9), (0, 0), (0, 0), (0, 0)]
  wt := [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1]
  al := [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, true]
theorem sphere_4 : Possible true 2 4 (6 * 4) :=
  Stn.poss (W := g4) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def g5T : Num :=
  { M := 1, n := 31, m := 5, k := 10, cur := [-13,7,6,1,3,-4,-5,-15,-11,4,13,14,-9,-6,15,2,-12,10,12,11,8,9,-1,-8,5,-2,-3,-7,-10,-14], gl := [10,27,13,22,26,9,24,14,19,5,0,29,21,2,7,25,18,28,16,8,23,12,3,20,6,15,4,1,17,11], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,0,2,3,1,4,3,0,2,1,0,3,0,0,1,4,2,2,4,0,0,3,2,3,4,1,0,1,2], rk := [0,0,3,0,0,2,0,2,4,1,1,1,2,1,4,2,2,3,2,1,3,2,1,1,1,1,3,2,1,2], roots := [0,1,3,4,6], pot := [0,14,14,14,9,-13,8,0,15,-6], ent := [0,5,7,10,13,17,18,21,26,27], ht := [0,2,2,1,1,2,3,2,3,1], cmb := [(3,-5)], L := [], wk := [] }

def g5 : Stn g5T.k 57 where
  nm := ![(⟨29, by decide⟩, 0), (⟨14, by decide⟩, -14), (⟨22, by decide⟩, 1), (⟨23, by decide⟩, 0), (⟨0, by decide⟩, -8), (⟨28, by decide⟩, 10), (⟨1, by decide⟩, 0), (⟨2, by decide⟩, 7), (⟨0, by decide⟩, 13), (⟨27, by decide⟩, 7), (⟨28, by decide⟩, 0), (⟨29, by decide⟩, -10), (⟨0, by decide⟩, 0), (⟨1, by decide⟩, -13), (⟨2, by decide⟩, -6), (⟨10, by decide⟩, -13), (⟨11, by decide⟩, 0), (⟨9, by decide⟩, 14), (⟨13, by decide⟩, 0), (⟨14, by decide⟩, -6), (⟨12, by decide⟩, 9), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, 9), (⟨23, by decide⟩, 8), (⟨29, by decide⟩, 14), (⟨27, by decide⟩, 0), (⟨28, by decide⟩, -7), (⟨2, by decide⟩, 8), (⟨0, by decide⟩, 14), (⟨1, by decide⟩, 1), (⟨13, by decide⟩, 14), (⟨14, by decide⟩, 8), (⟨12, by decide⟩, -8), (⟨20, by decide⟩, 13), (⟨18, by decide⟩, -10), (⟨19, by decide⟩, 2), (⟨23, by decide⟩, -10), (⟨21, by decide⟩, 13), (⟨22, by decide⟩, -9), (⟨19, by decide⟩, -9), (⟨20, by decide⟩, 2), (⟨18, by decide⟩, 10), (⟨8, by decide⟩, 2), (⟨6, by decide⟩, -9), (⟨7, by decide⟩, -14), (⟨14, by decide⟩, -7), (⟨12, by decide⟩, 8), (⟨13, by decide⟩, -1), (⟨7, by decide⟩, 8), (⟨8, by decide⟩, -7), (⟨6, by decide⟩, 13), (⟨11, by decide⟩, -1), (⟨9, by decide⟩, 13), (⟨10, by decide⟩, -14), (⟨29, by decide⟩, 13), (⟨27, by decide⟩, -1), (⟨28, by decide⟩, -8)]
  dd := ![(⟨21, by decide⟩, -8), (⟨12, by decide⟩, 1), (⟨13, by decide⟩, -8), (⟨2, by decide⟩, -14), (⟨1, by decide⟩, 10), (⟨27, by decide⟩, -14)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51, 55, 56, 54]
  fl := [⟨51, 52, 53, 54, 55, 56⟩, ⟨45, 46, 47, 48, 49, 50⟩, ⟨39, 40, 41, 42, 43, 44⟩, ⟨33, 34, 35, 36, 37, 38⟩, ⟨27, 28, 29, 30, 31, 32⟩, ⟨16, 20, 23, 24, 25, 26⟩, ⟨21, 22, 23, 20, 16, 14⟩, ⟨18, 19, 20, 14, 16, 15⟩, ⟨12, 13, 14, 15, 16, 17⟩, ⟨6, 7, 8, 9, 10, 11⟩]
  w1 := ![(27, 30), (27, 30), (51, 54), (51, 54), (39, 42), (39, 42)]
  w2 := [(45, 48), (16, 24), (33, 36), (6, 9), (20, 21), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  wt := [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1]
  al := [false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]
theorem sphere_5 : Possible true 2 5 (6 * 5) :=
  Stn.poss (W := g5) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def g6T : Num :=
  { M := 1, n := 37, m := 6, k := 12, cur := [11,5,-16,-5,17,-12,-18,14,4,18,12,7,3,-4,1,-11,13,-2,-17,8,9,-1,16,-15,-7,-3,10,-9,-6,15,-8,2,6,-10,-13,-14], gl := [15,3,22,1,18,10,9,35,13,6,5,24,25,8,21,0,34,31,4,30,27,14,2,29,11,12,33,20,32,23,19,17,28,26,16,7], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,2,2,1,2,2,3,0,3,2,2,4,2,0,1,0,4,2,1,5,4,0,2,3,2,4,2,5,4,5,1,4,3,4,0], rk := [0,0,0,1,1,4,3,0,3,1,2,5,0,4,2,1,1,3,3,2,0,1,1,1,2,5,1,2,1,2,1,2,3,1,2,2], roots := [0,1,2,7,12,20], pot := [0,16,4,-2,1,11,-9,1,-14,16,-18,-14], ent := [0,3,7,10,14,15,18,22,26,29,31,34], ht := [0,1,3,2,2,1,2,1,3,2,2,2], cmb := [(6,3)], L := [], wk := [] }

def g6 : Stn g6T.k 51 where
  nm := ![(⟨25, by decide⟩, 0), (⟨17, by decide⟩, -3), (⟨1, by decide⟩, -5), (⟨2, by decide⟩, 0), (⟨35, by decide⟩, -16), (⟨24, by decide⟩, 7), (⟨6, by decide⟩, 0), (⟨7, by decide⟩, -18), (⟨8, by decide⟩, -4), (⟨9, by decide⟩, -18), (⟨10, by decide⟩, 0), (⟨11, by decide⟩, 12), (⟨22, by decide⟩, -16), (⟨23, by decide⟩, 0), (⟨21, by decide⟩, -15), (⟨11, by decide⟩, 0), (⟨9, by decide⟩, 7), (⟨10, by decide⟩, -12), (⟨29, by decide⟩, 0), (⟨27, by decide⟩, 15), (⟨28, by decide⟩, 6), (⟨23, by decide⟩, 15), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -1), (⟨32, by decide⟩, 0), (⟨30, by decide⟩, 6), (⟨31, by decide⟩, -2), (⟨12, by decide⟩, -15), (⟨13, by decide⟩, -12), (⟨14, by decide⟩, -16), (⟨25, by decide⟩, -12), (⟨26, by decide⟩, -15), (⟨24, by decide⟩, -5), (⟨14, by decide⟩, -2), (⟨12, by decide⟩, -1), (⟨13, by decide⟩, 2), (⟨21, by decide⟩, -1), (⟨22, by decide⟩, -2), (⟨23, by decide⟩, 14), (⟨10, by decide⟩, 2), (⟨11, by decide⟩, 14), (⟨9, by decide⟩, -16), (⟨5, by decide⟩, 14), (⟨3, by decide⟩, 2), (⟨4, by decide⟩, -3), (⟨22, by decide⟩, -4), (⟨23, by decide⟩, 12), (⟨21, by decide⟩, -3), (⟨2, by decide⟩, 12), (⟨0, by decide⟩, -4), (⟨1, by decide⟩, 7)]
  dd := ![(⟨0, by decide⟩, -16), (⟨15, by decide⟩, -5), (⟨16, by decide⟩, -16), (⟨34, by decide⟩, -3), (⟨33, by decide⟩, 7), (⟨26, by decide⟩, -3)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48]
  fl := [⟨45, 46, 47, 48, 49, 50⟩, ⟨39, 40, 41, 42, 43, 44⟩, ⟨33, 34, 35, 36, 37, 38⟩, ⟨27, 28, 29, 30, 31, 32⟩, ⟨24, 25, 26, 20, 22, 21⟩, ⟨18, 19, 20, 21, 22, 23⟩, ⟨15, 16, 17, 5, 13, 12⟩, ⟨3, 4, 5, 12, 13, 14⟩, ⟨6, 7, 8, 9, 10, 11⟩]
  w1 := ![(27, 30), (27, 30), (39, 42), (39, 42), (45, 48), (45, 48)]
  w2 := [(6, 9), (33, 36), (20, 24), (5, 15), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  wt := [0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  al := [false, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false]
theorem sphere_6 : Possible true 2 6 (6 * 6) :=
  Stn.poss (W := g6) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def g7T : Num :=
  { M := 1, n := 43, m := 7, k := 14, cur := [-7,-2,9,-11,17,-6,21,14,8,5,20,18,-15,-20,-8,-1,15,-14,-21,-5,-17,7,-19,12,4,-10,6,-9,-4,13,19,-3,-16,2,-18,16,-13,10,3,1,11,-12], gl := [21,33,27,40,20,26,18,17,14,19,13,34,16,10,8,39,12,7,6,9,4,0,30,41,28,37,5,2,24,36,22,38,35,1,11,32,29,25,31,15,3,23], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,2,1,3,1,4,3,5,1,4,6,5,6,4,3,6,5,3,4,1,1,0,6,1,2,1,0,2,1,6,0,2,2,1,6,0,1,2,6,3,1], rk := [0,0,0,3,0,4,0,2,0,2,2,0,1,1,1,2,2,1,1,1,3,1,1,3,5,2,4,1,1,6,2,2,2,1,1,1,2,5,3,3,1,2], roots := [0,1,2,4,6,8,11], pot := [0,-7,4,-7,-10,-18,19,-7,-13,0,-19,-9,0,-19], ent := [0,3,7,11,13,15,19,21,24,27,30,33,36,41], ht := [0,3,4,2,3,3,3,1,2,1,2,1,2,2], cmb := [(4,-7)], L := [], wk := [] }

def g7 : Stn g7T.k 42 where
  nm := ![(⟨24, by decide⟩, 0), (⟨32, by decide⟩, 4), (⟨23, by decide⟩, -12), (⟨21, by decide⟩, 0), (⟨36, by decide⟩, 7), (⟨26, by decide⟩, -6), (⟨41, by decide⟩, 0), (⟨39, by decide⟩, -12), (⟨40, by decide⟩, -11), (⟨37, by decide⟩, 0), (⟨38, by decide⟩, 10), (⟨36, by decide⟩, 13), (⟨25, by decide⟩, 10), (⟨26, by decide⟩, 0), (⟨24, by decide⟩, 6), (⟨0, by decide⟩, 7), (⟨1, by decide⟩, 0), (⟨2, by decide⟩, -2), (⟨16, by decide⟩, -11), (⟨17, by decide⟩, 4), (⟨15, by decide⟩, -10), (⟨12, by decide⟩, 4), (⟨13, by decide⟩, -11), (⟨14, by decide⟩, 12), (⟨6, by decide⟩, 12), (⟨7, by decide⟩, -10), (⟨8, by decide⟩, 4), (⟨18, by decide⟩, -10), (⟨19, by decide⟩, 12), (⟨20, by decide⟩, 7), (⟨21, by decide⟩, 6), (⟨22, by decide⟩, 13), (⟨23, by decide⟩, -6), (⟨0, by decide⟩, 13), (⟨1, by decide⟩, 6), (⟨2, by decide⟩, 4), (⟨24, by decide⟩, -6), (⟨25, by decide⟩, -2), (⟨26, by decide⟩, -12), (⟨28, by decide⟩, -2), (⟨29, by decide⟩, -6), (⟨27, by decide⟩, 7)]
  dd := ![(⟨22, by decide⟩, 7), (⟨30, by decide⟩, -12), (⟨31, by decide⟩, 7), (⟨38, by decide⟩, 4), (⟨37, by decide⟩, -6), (⟨25, by decide⟩, 4)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39]
  fl := [⟨36, 37, 38, 39, 40, 41⟩, ⟨30, 31, 32, 33, 34, 35⟩, ⟨24, 25, 26, 27, 28, 29⟩, ⟨18, 19, 20, 21, 22, 23⟩, ⟨3, 4, 5, 15, 16, 17⟩, ⟨9, 10, 11, 12, 13, 14⟩, ⟨6, 7, 8, 2, 0, 1⟩]
  w1 := ![(36, 39), (36, 39), (24, 27), (24, 27), (30, 33), (30, 33)]
  w2 := [(3, 15), (9, 12), (18, 21), (2, 6), (0, 0), (0, 0), (0, 0)]
  wt := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0]
  al := [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true]
theorem sphere_7 : Possible true 2 7 (6 * 7) :=
  Stn.poss (W := g7) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def g8T : Num :=
  { M := 1, n := 49, m := 8, k := 16, cur := [-9,16,-7,-15,18,-3,23,-10,-13,-17,-11,-21,-8,10,-2,1,-14,13,5,24,20,-4,22,-18,-5,-16,21,-22,19,3,-1,7,-6,14,6,-20,15,9,-24,11,-23,12,2,17,-19,8,4,-12], gl := [37,25,31,36,23,29,40,13,17,43,39,26,45,7,42,30,33,8,24,38,35,46,27,4,18,1,11,22,44,5,15,2,34,16,32,20,3,0,19,10,6,47,14,9,28,12,21,41], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,2,1,3,4,0,5,0,1,5,3,6,0,5,0,7,0,2,3,0,3,6,4,3,2,1,4,6,1,7,0,2,0,7,2,3,1,0,3,5,0,6,5,1,0,6,3], rk := [0,0,0,2,0,0,5,0,3,2,2,4,0,4,1,2,0,4,2,2,2,1,2,1,3,1,1,1,2,3,1,1,1,3,1,2,1,1,1,3,1,6,1,2,3,5,1,2], roots := [0,1,2,4,5,7,12,16], pot := [0,-9,-13,-9,21,0,20,-24,12,-6,1,-13,-24,12,21,13], ent := [0,3,8,11,14,15,19,23,25,29,31,34,37,39,43,46], ht := [0,2,3,2,4,2,2,3,1,3,1,2,1,3,3,4], cmb := [(6,15)], L := [], wk := [] }

def g8 : Stn g8T.k 51 where
  nm := ![(⟨41, by decide⟩, 0), (⟨24, by decide⟩, 12), (⟨2, by decide⟩, 7), (⟨0, by decide⟩, 0), (⟨9, by decide⟩, -9), (⟨40, by decide⟩, 23), (⟨33, by decide⟩, 0), (⟨34, by decide⟩, 14), (⟨35, by decide⟩, 20), (⟨16, by decide⟩, 14), (⟨17, by decide⟩, 0), (⟨15, by decide⟩, 13), (⟨4, by decide⟩, 0), (⟨5, by decide⟩, 18), (⟨3, by decide⟩, 15), (⟨23, by decide⟩, 18), (⟨21, by decide⟩, 0), (⟨22, by decide⟩, -4), (⟨36, by decide⟩, 0), (⟨37, by decide⟩, 15), (⟨38, by decide⟩, 24), (⟨26, by decide⟩, 24), (⟨24, by decide⟩, -4), (⟨25, by decide⟩, -9), (⟨11, by decide⟩, -4), (⟨9, by decide⟩, 24), (⟨10, by decide⟩, 7), (⟨31, by decide⟩, 13), (⟨32, by decide⟩, 20), (⟨30, by decide⟩, 14), (⟨2, by decide⟩, 20), (⟨0, by decide⟩, 13), (⟨1, by decide⟩, 4), (⟨13, by decide⟩, 4), (⟨14, by decide⟩, 14), (⟨12, by decide⟩, 12), (⟨7, by decide⟩, 14), (⟨8, by decide⟩, 4), (⟨6, by decide⟩, -9), (⟨28, by decide⟩, -4), (⟨29, by decide⟩, 15), (⟨27, by decide⟩, 18), (⟨44, by decide⟩, 15), (⟨42, by decide⟩, -4), (⟨43, by decide⟩, -2), (⟨20, by decide⟩, -2), (⟨18, by decide⟩, 18), (⟨19, by decide⟩, 23), (⟨35, by decide⟩, 18), (⟨33, by decide⟩, -2), (⟨34, by decide⟩, 12)]
  dd := ![(⟨1, by decide⟩, -9), (⟨25, by decide⟩, 7), (⟨26, by decide⟩, -9), (⟨11, by decide⟩, 12), (⟨10, by decide⟩, 23), (⟨39, by decide⟩, 12)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48]
  fl := [⟨45, 46, 47, 48, 49, 50⟩, ⟨39, 40, 41, 42, 43, 44⟩, ⟨33, 34, 35, 36, 37, 38⟩, ⟨27, 28, 29, 30, 31, 32⟩, ⟨21, 22, 23, 24, 25, 26⟩, ⟨18, 19, 20, 14, 16, 15⟩, ⟨12, 13, 14, 15, 16, 17⟩, ⟨6, 7, 8, 9, 10, 11⟩]
  w1 := ![(21, 24), (21, 24), (33, 36), (33, 36), (45, 48), (45, 48)]
  w2 := [(39, 42), (12, 15), (27, 30), (6, 9), (14, 18), (0, 0), (0, 0), (0, 0)]
  wt := [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  al := [false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false]
theorem sphere_8 : Possible true 2 8 (6 * 8) :=
  Stn.poss (W := g8) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def g9T : Num :=
  { M := 1, n := 55, m := 9, k := 18, cur := [19,-26,7,-2,-6,8,-11,-4,15,17,-7,-10,-25,-14,-16,-12,-9,21,26,-27,1,20,24,11,-5,-22,27,2,16,-18,10,13,-23,-8,-17,25,-15,12,3,-13,9,4,5,-19,14,18,6,-24,22,-21,-1,23,-20,-3], gl := [43,18,10,27,46,33,23,41,36,34,2,30,35,44,28,37,40,49,1,26,50,52,47,6,42,48,19,3,14,45,11,39,51,5,9,12,8,15,53,31,16,7,24,0,13,29,4,22,25,17,20,32,21,38], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,2,3,4,0,5,4,6,7,0,2,3,7,0,7,6,2,2,1,8,5,4,4,1,7,8,4,3,0,7,2,4,3,0,7,5,6,7,4,2,6,7,1,0,4,0,4,8,7,2,7,4,5], rk := [0,0,0,0,0,3,0,3,0,0,1,1,2,2,2,4,2,3,1,1,0,1,3,2,2,4,1,1,1,3,1,2,5,1,2,1,1,1,3,4,3,1,3,1,1,2,4,1,1,5,2,2,4,2], roots := [0,1,2,3,4,6,8,9,20], pot := [0,8,17,-17,-16,14,-7,-14,19,-18,-17,8,17,6,14,-18,-8,-17], ent := [0,5,7,10,13,17,18,21,24,28,30,34,37,39,43,45,50,51], ht := [0,3,4,1,2,3,1,4,2,3,2,2,4,3,1,4,2,3], cmb := [(3,-16)], L := [], wk := [] }

def g9 : Stn g9T.k 69 where
  nm := ![(⟨32, by decide⟩, 0), (⟨35, by decide⟩, -23), (⟨3, by decide⟩, 2), (⟨4, by decide⟩, 0), (⟨10, by decide⟩, -6), (⟨31, by decide⟩, -13), (⟨1, by decide⟩, 0), (⟨2, by decide⟩, -26), (⟨0, by decide⟩, -19), (⟨18, by decide⟩, -26), (⟨19, by decide⟩, 0), (⟨20, by decide⟩, -27), (⟨13, by decide⟩, 0), (⟨14, by decide⟩, -14), (⟨12, by decide⟩, 25), (⟨44, by decide⟩, -14), (⟨42, by decide⟩, 0), (⟨43, by decide⟩, 5), (⟨0, by decide⟩, 0), (⟨1, by decide⟩, 19), (⟨2, by decide⟩, -7), (⟨43, by decide⟩, 19), (⟨44, by decide⟩, 0), (⟨42, by decide⟩, 14), (⟨10, by decide⟩, 0), (⟨11, by decide⟩, -7), (⟨9, by decide⟩, -17), (⟨22, by decide⟩, 14), (⟨23, by decide⟩, -17), (⟨21, by decide⟩, -6), (⟨47, by decide⟩, -17), (⟨45, by decide⟩, 14), (⟨46, by decide⟩, -23), (⟨5, by decide⟩, -27), (⟨3, by decide⟩, -19), (⟨4, by decide⟩, -21), (⟨33, by decide⟩, -19), (⟨34, by decide⟩, -27), (⟨35, by decide⟩, 11), (⟨51, by decide⟩, 11), (⟨52, by decide⟩, -21), (⟨53, by decide⟩, 14), (⟨32, by decide⟩, -21), (⟨30, by decide⟩, 11), (⟨31, by decide⟩, 21), (⟨2, by decide⟩, 14), (⟨0, by decide⟩, 21), (⟨1, by decide⟩, -15), (⟨10, by decide⟩, 21), (⟨11, by decide⟩, 14), (⟨9, by decide⟩, 4), (⟨0, by decide⟩, -15), (⟨1, by decide⟩, 4), (⟨2, by decide⟩, -22), (⟨43, by decide⟩, 4), (⟨44, by decide⟩, -15), (⟨42, by decide⟩, -1), (⟨17, by decide⟩, -22), (⟨15, by decide⟩, -1), (⟨16, by decide⟩, -13), (⟨49, by decide⟩, -1), (⟨50, by decide⟩, -22), (⟨48, by decide⟩, -23), (⟨21, by decide⟩, 5), (⟨22, by decide⟩, 25), (⟨23, by decide⟩, -6), (⟨52, by decide⟩, 25), (⟨53, by decide⟩, 5), (⟨51, by decide⟩, 2)]
  dd := ![(⟨5, by decide⟩, -6), (⟨33, by decide⟩, 2), (⟨34, by decide⟩, -6), (⟨9, by decide⟩, -23), (⟨11, by decide⟩, -13), (⟨30, by decide⟩, -23)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51, 55, 56, 54, 58, 59, 57, 61, 62, 60, 64, 65, 63, 67, 68, 66]
  fl := [⟨63, 64, 65, 66, 67, 68⟩, ⟨57, 58, 59, 60, 61, 62⟩, ⟨51, 52, 53, 54, 55, 56⟩, ⟨45, 46, 47, 48, 49, 50⟩, ⟨39, 40, 41, 42, 43, 44⟩, ⟨33, 34, 35, 36, 37, 38⟩, ⟨27, 28, 29, 30, 31, 32⟩, ⟨24, 25, 26, 20, 22, 21⟩, ⟨18, 19, 20, 21, 22, 23⟩, ⟨12, 13, 14, 15, 16, 17⟩, ⟨6, 7, 8, 9, 10, 11⟩]
  w1 := ![(63, 66), (63, 66), (27, 30), (27, 30), (57, 60), (57, 60)]
  w2 := [(12, 15), (51, 54), (45, 48), (39, 42), (33, 36), (6, 9), (20, 24), (0, 0), (0, 0), (0, 0), (0, 0)]
  wt := [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0]
  al := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false]
theorem sphere_9 : Possible true 2 9 (6 * 9) :=
  Stn.poss (W := g9) (by decide +kernel) (by decide +kernel) (by decide +kernel)


def g10T : Num :=
  { M := 1, n := 61, m := 10, k := 20, cur := [19,24,18,2,16,-18,-8,7,1,-14,-16,30,-19,-7,26,-29,-30,-2,9,25,27,-4,-1,5,12,10,-22,-13,-15,28,-17,-24,-20,-25,22,3,15,-12,-3,-26,6,20,-21,8,13,-9,-5,14,-10,-23,-28,-27,23,4,-11,17,-6,11,21,29], gl := [12,31,5,17,10,2,43,13,22,47,4,16,0,7,39,59,11,3,45,33,51,53,8,46,37,48,34,44,36,50,55,1,41,19,26,38,28,24,35,14,56,32,58,6,27,18,23,9,25,52,29,20,49,21,57,30,40,54,42,15], twl := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], kap := [0,1,2,2,3,0,4,5,0,6,0,3,1,0,5,2,6,3,7,6,6,7,4,0,6,4,8,6,4,8,9,2,1,6,6,8,8,4,6,1,5,9,6,5,4,6,7,0,8,4,6,7,6,4,5,2,9,2,5,6], rk := [0,0,0,1,0,1,0,0,2,0,2,1,1,1,1,2,1,1,0,2,7,2,1,3,4,4,0,4,2,2,0,1,1,6,3,1,2,3,5,2,2,1,3,1,1,1,1,3,1,3,5,1,6,2,3,2,1,3,2,2], roots := [0,1,2,4,6,7,9,18,26,30], pot := [0,-18,1,14,19,-18,5,5,-11,14,-1,-22,-14,19,14,14,-14,5,-7,-18], ent := [0,5,7,10,12,17,18,22,24,27,31,33,36,39,43,47,50,53,55,57], ht := [0,1,2,2,1,2,4,3,6,4,1,5,5,2,3,3,5,4,2,3], cmb := [(25,22)], L := [], wk := [] }

def g10 : Stn g10T.k 60 where
  nm := ![(⟨33, by decide⟩, 0), (⟨38, by decide⟩, -25), (⟨29, by decide⟩, -28), (⟨27, by decide⟩, 0), (⟨25, by decide⟩, -13), (⟨35, by decide⟩, -3), (⟨47, by decide⟩, 0), (⟨45, by decide⟩, 14), (⟨46, by decide⟩, 5), (⟨9, by decide⟩, 14), (⟨10, by decide⟩, 0), (⟨11, by decide⟩, -16), (⟨2, by decide⟩, 0), (⟨0, by decide⟩, 18), (⟨1, by decide⟩, -24), (⟨5, by decide⟩, 18), (⟨3, by decide⟩, 0), (⟨4, by decide⟩, 2), (⟨15, by decide⟩, 0), (⟨16, by decide⟩, -29), (⟨17, by decide⟩, 2), (⟨59, by decide⟩, -29), (⟨57, by decide⟩, 0), (⟨58, by decide⟩, 11), (⟨58, by decide⟩, -16), (⟨59, by decide⟩, 5), (⟨57, by decide⟩, -27), (⟨42, by decide⟩, 5), (⟨43, by decide⟩, -16), (⟨44, by decide⟩, -8), (⟨0, by decide⟩, -27), (⟨1, by decide⟩, -8), (⟨2, by decide⟩, 16), (⟨12, by decide⟩, -8), (⟨13, by decide⟩, -27), (⟨14, by decide⟩, 27), (⟨57, by decide⟩, 16), (⟨58, by decide⟩, 27), (⟨59, by decide⟩, -13), (⟨54, by decide⟩, 27), (⟨55, by decide⟩, 16), (⟨56, by decide⟩, -28), (⟨14, by decide⟩, -24), (⟨12, by decide⟩, 2), (⟨13, by decide⟩, -17), (⟨39, by decide⟩, 2), (⟨40, by decide⟩, -24), (⟨41, by decide⟩, -18), (⟨8, by decide⟩, -18), (⟨6, by decide⟩, -17), (⟨7, by decide⟩, -25), (⟨22, by decide⟩, -17), (⟨23, by decide⟩, -18), (⟨21, by decide⟩, -13), (⟨18, by decide⟩, 2), (⟨19, by decide⟩, 11), (⟨20, by decide⟩, -25), (⟨45, by decide⟩, 11), (⟨46, by decide⟩, 2), (⟨47, by decide⟩, -3)]
  dd := ![(⟨28, by decide⟩, -13), (⟨36, by decide⟩, -28), (⟨37, by decide⟩, -13), (⟨24, by decide⟩, -25), (⟨26, by decide⟩, -3), (⟨34, by decide⟩, -25)]
  oi := ![0, 1, 2, 3, 4, 5]
  nx0 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51, 55, 56, 54, 58, 59, 57]
  fl := [⟨54, 55, 56, 57, 58, 59⟩, ⟨48, 49, 50, 51, 52, 53⟩, ⟨42, 43, 44, 45, 46, 47⟩, ⟨36, 37, 38, 39, 40, 41⟩, ⟨30, 31, 32, 33, 34, 35⟩, ⟨24, 25, 26, 27, 28, 29⟩, ⟨18, 19, 20, 21, 22, 23⟩, ⟨12, 13, 14, 15, 16, 17⟩, ⟨6, 7, 8, 9, 10, 11⟩]
  w1 := ![(36, 39), (36, 39), (48, 51), (48, 51), (54, 57), (54, 57)]
  w2 := [(18, 21), (42, 45), (12, 15), (30, 33), (24, 27), (6, 9), (0, 0), (0, 0), (0, 0)]
  wt := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  al := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]
theorem sphere_10 : Possible true 2 10 (6 * 10) :=
  Stn.poss (W := g10) (by decide +kernel) (by decide +kernel) (by decide +kernel)


end HeawoodEmpire
