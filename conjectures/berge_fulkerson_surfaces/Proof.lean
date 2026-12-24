import conjectures.berge_fulkerson_surfaces.RedC3
import conjectures.berge_fulkerson_surfaces.RedC4
import conjectures.berge_fulkerson_surfaces.RedW
import conjectures.berge_fulkerson_surfaces.RedZ66
import conjectures.berge_fulkerson_surfaces.RedZ67
import conjectures.berge_fulkerson_surfaces.RedP55
import conjectures.berge_fulkerson_surfaces.RedP566
import conjectures.berge_fulkerson_surfaces.RedP666
import conjectures.berge_fulkerson_surfaces.RedP567
import conjectures.berge_fulkerson_surfaces.Simple

/-!
# Cubic graphs on simple surfaces have six perfect matchings that contain every edge twice

The way through the files is in `PROOF.md`.
-/

theorem BFS.checks : BFS.Checks :=
  ⟨BFS.red_C3, BFS.red_C4, BFS.red_W, BFS.red_Z66, BFS.red_Z67, BFS.red_P55, BFS.red_P566, BFS.red_P666, BFS.red_P567⟩

theorem result : Claim := BFS.claim_of BFS.checks
