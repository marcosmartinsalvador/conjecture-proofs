import conjectures.berge_fulkerson_surfaces.Defs

/-!
The nine patches of the proof, in the vertex names of `PROOF.md`. At each vertex the darts that stay inside come first; at an end the dart 2 goes out.
`S..` are the edges that are deleted: `S p = some i` if the dart `(p,i)` is deleted.
-/

namespace BFS

/-- What is used about the table of a patch and its set of deleted edges. -/
structure Patch.Ok {n : ℕ} (P : Patch n) (S : Fin n → Option (Fin 3)) : Prop where
  /-- edges go both ways -/
  symm : ∀ p i q j, P.pm p i = some (q, j) → P.pm q j = some (p, i)
  /-- no loops -/
  loop : ∀ p i q j, P.pm p i = some (q, j) → p ≠ q
  /-- no parallel edges -/
  simple : ∀ p i j q a b, P.pm p i = some (q, a) → P.pm p j = some (q, b) → i = j
  /-- deleted darts come in pairs that are inner edges -/
  del : ∀ p i, S p = some i → ∃ q j, P.pm p i = some (q, j) ∧ S q = some j

/-- The triangle 0 1 2; 3 ends: 0, 1, 2. -/
def patC3 : Patch 3 where
  pm := ![
    ![some (1, 0), some (2, 0), none],
    ![some (0, 0), some (2, 1), none],
    ![some (0, 1), some (1, 1), none]]
/-- Deleted: 0-1. -/
def delC3 : Fin 3 → Option (Fin 3) := ![some 0, some 0, none]
theorem okC3 : patC3.Ok delC3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The square 0 1 2 3; 4 ends: 0, 1, 2, 3. -/
def patC4 : Patch 4 where
  pm := ![
    ![some (1, 0), some (3, 0), none],
    ![some (0, 0), some (2, 0), none],
    ![some (1, 1), some (3, 1), none],
    ![some (0, 1), some (2, 1), none]]
/-- Deleted: 0-1. -/
def delC4 : Fin 4 → Option (Fin 3) := ![some 0, some 0, none, none]
theorem okC4 : patC4.Ok delC4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 5-cycles 0 1 2 3 4 and 0 5 6 7 1, and a vertex 8 joined to 4 and 7; 5 ends: 2, 3, 5, 6, 8. -/
def patW : Patch 9 where
  pm := ![
    ![some (1, 0), some (4, 0), some (5, 0)],
    ![some (0, 0), some (2, 0), some (7, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 1), none],
    ![some (0, 1), some (3, 1), some (8, 0)],
    ![some (0, 2), some (6, 0), none],
    ![some (5, 1), some (7, 1), none],
    ![some (1, 2), some (6, 1), some (8, 1)],
    ![some (4, 2), some (7, 2), none]]
/-- Deleted: 0-1. -/
def delW : Fin 9 → Option (Fin 3) := ![some 0, some 0, none, none, none, none, none, none, none]
theorem okW : patW.Ok delW :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 6-cycles 0 1 2 3 4 5 and 0 1 6 4 3 7; 4 ends: 2, 5, 6, 7. -/
def patZ66 : Patch 8 where
  pm := ![
    ![some (1, 0), some (5, 0), some (7, 0)],
    ![some (0, 0), some (2, 0), some (6, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 0), some (7, 1)],
    ![some (3, 1), some (5, 1), some (6, 1)],
    ![some (0, 1), some (4, 1), none],
    ![some (1, 2), some (4, 2), none],
    ![some (0, 2), some (3, 2), none]]
/-- Deleted: 0-1. -/
def delZ66 : Fin 8 → Option (Fin 3) := ![some 0, some 0, none, none, none, none, none, none]
theorem okZ66 : patZ66.Ok delZ66 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cycles 0 1 2 3 4 5 and 0 1 6 4 3 7 8; 5 ends: 2, 5, 6, 7, 8. -/
def patZ67 : Patch 9 where
  pm := ![
    ![some (1, 0), some (5, 0), some (8, 0)],
    ![some (0, 0), some (2, 0), some (6, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 0), some (7, 0)],
    ![some (3, 1), some (5, 1), some (6, 1)],
    ![some (0, 1), some (4, 1), none],
    ![some (1, 2), some (4, 2), none],
    ![some (3, 2), some (8, 1), none],
    ![some (0, 2), some (7, 1), none]]
/-- Deleted: 0-1. -/
def delZ67 : Fin 9 → Option (Fin 3) := ![some 0, some 0, none, none, none, none, none, none, none]
theorem okZ67 : patZ67.Ok delZ67 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 5-cycles 0 1 2 3 4 and 0 5 6 7 1; 6 ends: 2, 3, 4, 5, 6, 7. -/
def patP55 : Patch 8 where
  pm := ![
    ![some (1, 0), some (4, 0), some (5, 0)],
    ![some (0, 0), some (2, 0), some (7, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 1), none],
    ![some (0, 1), some (3, 1), none],
    ![some (0, 2), some (6, 0), none],
    ![some (5, 1), some (7, 1), none],
    ![some (1, 2), some (6, 1), none]]
/-- Deleted: 1-2, 3-4, 0-5, 6-7. -/
def delP55 : Fin 8 → Option (Fin 3) := ![some 2, some 1, some 0, some 1, some 1, some 0, some 1, some 1]
theorem okP55 : patP55.Ok delP55 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cycles 0 1 2 3 4; 0 5 6 7 8 1; 0 4 9 10 11 5; 8 ends: 2, 3, 6, 7, 8, 9, 10, 11. -/
def patP566 : Patch 12 where
  pm := ![
    ![some (1, 0), some (4, 0), some (5, 0)],
    ![some (0, 0), some (2, 0), some (8, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 1), none],
    ![some (0, 1), some (3, 1), some (9, 0)],
    ![some (0, 2), some (6, 0), some (11, 0)],
    ![some (5, 1), some (7, 0), none],
    ![some (6, 1), some (8, 1), none],
    ![some (1, 2), some (7, 1), none],
    ![some (4, 2), some (10, 0), none],
    ![some (9, 1), some (11, 1), none],
    ![some (5, 2), some (10, 1), none]]
/-- Deleted: 1-2, 5-11. -/
def delP566 : Fin 12 → Option (Fin 3) := ![none, some 1, some 0, none, none, some 2, none, none, none, none, none, some 0]
theorem okP566 : patP566.Ok delP566 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cycles 0 1 2 3 4 5; 0 6 7 8 9 1; 0 5 10 11 12 6; 9 ends: 2, 3, 4, 7, 8, 9, 10, 11, 12. -/
def patP666 : Patch 13 where
  pm := ![
    ![some (1, 0), some (5, 0), some (6, 0)],
    ![some (0, 0), some (2, 0), some (9, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 0), none],
    ![some (3, 1), some (5, 1), none],
    ![some (0, 1), some (4, 1), some (10, 0)],
    ![some (0, 2), some (7, 0), some (12, 0)],
    ![some (6, 1), some (8, 0), none],
    ![some (7, 1), some (9, 1), none],
    ![some (1, 2), some (8, 1), none],
    ![some (5, 2), some (11, 0), none],
    ![some (10, 1), some (12, 1), none],
    ![some (6, 2), some (11, 1), none]]
/-- Deleted: 1-2, 6-12. -/
def delP666 : Fin 13 → Option (Fin 3) := ![none, some 1, some 0, none, none, none, some 2, none, none, none, none, none, some 0]
theorem okP666 : patP666.Ok delP666 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Cycles 0 1 2 3 4; 0 5 6 7 8 1; 0 4 9 10 11 12 5; 9 ends: 2, 3, 6, 7, 8, 9, 10, 11, 12. -/
def patP567 : Patch 13 where
  pm := ![
    ![some (1, 0), some (4, 0), some (5, 0)],
    ![some (0, 0), some (2, 0), some (8, 0)],
    ![some (1, 1), some (3, 0), none],
    ![some (2, 1), some (4, 1), none],
    ![some (0, 1), some (3, 1), some (9, 0)],
    ![some (0, 2), some (6, 0), some (12, 0)],
    ![some (5, 1), some (7, 0), none],
    ![some (6, 1), some (8, 1), none],
    ![some (1, 2), some (7, 1), none],
    ![some (4, 2), some (10, 0), none],
    ![some (9, 1), some (11, 0), none],
    ![some (10, 1), some (12, 1), none],
    ![some (5, 2), some (11, 1), none]]
/-- Deleted: 0-5, 1-8. -/
def delP567 : Fin 13 → Option (Fin 3) := ![some 2, some 2, none, none, none, some 0, none, none, some 0, none, none, none, none]
theorem okP567 : patP567.Ok delP567 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end BFS
