-- Third-party file (see THIRD_PARTY.md in this folder).
-- Source: openai/math, https://github.com/openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
--   file lean/OAI/RepresentationTheory/KazhdanLusztig/ModuleAlgebra.lean (namespaces kept).
-- Licence: Apache License 2.0 (the repository LICENSE file). Copyright holder: the source names none
--   (no per-file header, no NOTICE file); the repository is published by OpenAI.
-- Changed: import paths; fixes for Lean 4.36.0 / Mathlib fc4f59e5: `IsLocalRing.maximalIdeal_le_jacobson` call adapted (`Ideal.jacobson_bot`); case name `h` renamed `ind`;
--   declarations not needed for R-polynomials, R-tilde and Dyer's formula removed.
import Mathlib

namespace OAI

/-!
Height-one membership into free targets, minimal covers, graded Nakayama, reverse projectivity, saturated edge kernels and strict Hilbert detection.
-/

section


namespace KLInvariance.EdgeLattice

variable {R : Type*} [CommRing R] [klPreservedInstance2 : IsDomain R] [klPreservedInstance3 : UniqueFactorizationMonoid R]








end KLInvariance.EdgeLattice


end

section


/-! The local algebra step in `loc:decomposition`, source §4.4. The maps
are actual linear maps; neither a decomposition nor a lift is assumed. -/
namespace KLInvariance.LocalCover

variable {R B P N : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module R N]




end KLInvariance.LocalCover


namespace KLInvariance.ReverseFiltration

variable {R F E I : Type*} [CommRing R]
  [AddCommGroup F] [Module R F] [AddCommGroup E] [Module R E]
  [AddCommGroup I] [Module R I]


end KLInvariance.ReverseFiltration


namespace KLInvariance.Graded

variable {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [klPreservedInstance4 : IsScalarTower k A M]




end KLInvariance.Graded


namespace KLInvariance.EdgeImage
open scoped Pointwise

variable {A B D : Type*} [CommRing A]
  [AddCommGroup B] [Module A B] [AddCommGroup D] [Module A D]





end KLInvariance.EdgeImage

end

section

namespace KLInvariance.Graded
open scoped Pointwise
variable {A F P : Type*} [CommRing A]
  [AddCommGroup F] [Module A F] [AddCommGroup P] [Module A P]



end KLInvariance.Graded


end

section

namespace KLInvariance.Hilbert
universe uk um
variable {k : Type uk} {M : Type um} [Field k] [AddCommGroup M] [Module k M]

/-- The actual degree-n vector space of a submodule, expressed in the fixed
ambient homogeneous piece. -/
def piece (𝓜 : ℤ → Submodule k M) (S : Submodule k M) (n : ℤ) :
    Submodule k (𝓜 n) := S.comap (𝓜 n).subtype

noncomputable def term (𝓜 : ℤ → Submodule k M) (S : Submodule k M)
    (q : ℝ) (n : ℤ) : ℝ := (Module.finrank k (piece 𝓜 S n) : ℝ)*q^n

noncomputable def value (𝓜 : ℤ → Submodule k M) (S : Submodule k M)
    (q : ℝ) : ℝ := ∑' n : ℤ, term 𝓜 S q n













end KLInvariance.Hilbert

end


section

/-! Minimal homogeneous free covers, restored after the accidental filename
collision with GradedCoverUniqueness. The generator argument is the existing
homogeneous-basis proof before its projectivity-only final step. -/

end

end OAI
