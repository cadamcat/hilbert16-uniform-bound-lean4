import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
/-! # Common interpolation controls chosen before all actual samples -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Reindexing keeps the exact original datum, bump and modulus. -/
def OrdinaryInterpolationFamilyInput.reindex {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι κ : Type} (I : OrdinaryInterpolationFamilyInput S ι) (f : κ → ι) :
    OrdinaryInterpolationFamilyInput S κ where
  datum := fun j => I.datum (f j)
  bumpScale := fun j => I.bumpScale (f j)
  bump_positive := fun j => I.bump_positive (f j)
  bump_le := fun j => I.bump_le (f j)
  height_small := fun j => I.height_small (f j)
  amplitude_small := fun j => I.amplitude_small (f j)
  small := I.small
  amplitude_bound := fun j => I.amplitude_bound (f j)

/-- Retain the SAME selected interpolants and original common controls
when actual samples choose their indices in a prior universal family. -/
def ControlledOrdinaryInterpolants.reindex {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι κ : Type} {I : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants I) (f : κ → ι) :
    ControlledOrdinaryInterpolants (I.reindex f) where
  selected := fun j => U.selected (f j)
  family := U.family.reindex f
  actual_test := fun j => U.actual_test (f j)
  common_bound := U.common_bound
  no_backgrounds := U.no_backgrounds

@[simp] theorem ControlledOrdinaryInterpolants.reindex_modulus {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι κ : Type} {I : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants I) (f : κ → ι) :
    (U.reindex f).family.smallJetModulus = U.family.smallJetModulus := rfl

end Hilbert16.Blueprint
