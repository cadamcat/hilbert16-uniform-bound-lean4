import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveASlowCoefficientLibrary`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Actual radial restrictions and canonical nonprimitive jets for every
finite requested list. The same threshold and positive radii work for all
derivative orders. An arbitrary formal primitive may request smaller room;
the resulting radius is explicit and still fixed before derivative order.
Source: `06-additive.tex:285–316,666–726`. -/
structure AdditiveASlowCoefficientLibrary {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) where
  formal : AdditiveAFormalCoefficients L
  radial : ∀ (length : ℕ) (entries : Fin length → AdditiveASlowEntry) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (formal.series entries degree)) (D : ℕ) (upper : Bool),
      RadialSlowCoefficients (formal.series entries degree) B D
  threshold_identity : ∀ length entries degree B D upper,
    (radial length entries degree B D upper).threshold = L.geometry.threshold
  profile_identity : ∀ length entries degree B D upper,
    (radial length entries degree B D upper).profileRadius = min formal.profileRadius (B.profileRadius / 4)
  parameter_identity : ∀ length entries degree B D upper,
    (radial length entries degree B D upper).parameterRadius =
      min formal.parameterRadius (B.parameterRadius / 4)
  coefficient_identity : ∀ length entries degree B D upper q R e w z,
    (radial length entries degree B D upper).coefficient q R e w z =
      L.entry (entries e) upper q R ((q : ℂ), (w : ℂ), z)
  infinite : ∀ length entries degree B D upper,
    InfiniteRadialCoefficientJets (radial length entries degree B D upper)
