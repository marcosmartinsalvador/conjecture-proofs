-- Third-party file (see THIRD_PARTY.md in this folder).
-- Source: openai/math, https://github.com/openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
--   file lean/OAI/RepresentationTheory/KazhdanLusztig/Sheaves.lean (namespaces kept).
-- Licence: Apache License 2.0 (the repository LICENSE file). Copyright holder: the source names none
--   (no per-file header, no NOTICE file); the repository is published by OpenAI.
-- Changed: import paths; fixes for Lean 4.36.0 / Mathlib fc4f59e5: none needed;
--   declarations not needed for R-polynomials, R-tilde and Dyer's formula removed.
import Mathlib

namespace OAI

/-!
Ordered moment graphs, sheaves, flabbiness, sections and boundary images.
-/

section


/-! The finite-section extension argument required by source §4.3. No BMP
character theorem is postulated. These definitions are ordinary module-valued
sheaves on a directed ordered graph; labels enter later through which edge
modules vanish after localization. -/

namespace KLInvariance.MomentGraph

universe u v w z

structure OrderedGraph (V : Type v) [PartialOrder V] (E : Type w) where
  source : E → V
  target : E → V
  increasing : ∀ e, source e < target e

variable {R : Type u} [CommRing R] {V : Type v} [PartialOrder V] {E : Type w}

structure Sheaf (G : OrderedGraph V E) where
  vertex : V → ModuleCat.{z} R
  edge : E → ModuleCat.{z} R
  lower : ∀ e, (vertex (G.source e)) →ₗ[R] edge e
  upper : ∀ e, (vertex (G.target e)) →ₗ[R] edge e

namespace Sheaf
variable {G : OrderedGraph V E} (B : Sheaf (R := R) G)

abbrev Assignment := ∀ x, B.vertex x

/-- Exactly the usual section compatibility on edges with both endpoints in
`Ω`; coordinates outside `Ω` are ignored and can be chosen arbitrarily. -/
def CompatibleOn (Ω : Set V) (f : B.Assignment) : Prop :=
  ∀ e, G.source e ∈ Ω → G.target e ∈ Ω →
    B.lower e (f (G.source e)) = B.upper e (f (G.target e))








end Sheaf
end KLInvariance.MomentGraph

end

section

namespace KLInvariance.MomentGraph.Sheaf

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [PartialOrder V] {E : Type w}
  {G : OrderedGraph V E} (B : Sheaf.{u,v,w,z} (R := R) G)

/-- The actual module of sections on a vertex set. Coordinates outside the
set are harmless and ignored by all restriction maps. -/
def sections (Ω : Set V) : Submodule R B.Assignment where
  carrier := {f | B.CompatibleOn Ω f}
  zero_mem' := by intro e hs ht; simp
  add_mem' := by
    intro f g hf hg e hs ht
    change B.lower e (f (G.source e) + g (G.source e)) =
      B.upper e (f (G.target e) + g (G.target e))
    rw [map_add, map_add, hf e hs ht, hg e hs ht]
  smul_mem' := by
    intro r f hf e hs ht
    change B.lower e (r • f (G.source e)) = B.upper e (r • f (G.target e))
    rw [map_smul, map_smul, hf e hs ht]


abbrev Outgoing (x : V) := {e : E // G.source e = x}








end KLInvariance.MomentGraph.Sheaf


end

end OAI
