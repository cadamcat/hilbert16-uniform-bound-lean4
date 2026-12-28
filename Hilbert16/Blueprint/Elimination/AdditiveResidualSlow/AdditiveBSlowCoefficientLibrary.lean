import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `AdditiveBSlowCoefficientLibrary`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact radial restrictions and side-specific infinite jets of the
original residual coefficients, after ordinary state differentiation.
Source: `06-additive.tex:285–316,666–726,735–741`. -/
structure AdditiveBSlowCoefficientLibrary {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) where
  formal : AdditiveBFormalCoefficients T
  radial : ∀ (length : ℕ) (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (formal.series entries degree)) (D : ℕ) (upper : Bool),
      RadialSlowCoefficients (formal.series entries degree) B D
  threshold_identity : ∀ length entries degree B D upper,
    (radial length entries degree B D upper).threshold = T.geometry.threshold
  profile_identity : ∀ length entries degree B D upper,
    (radial length entries degree B D upper).profileRadius = min formal.profileRadius (B.profileRadius / 4)
  ordinary_identity : ∀ length entries degree B D upper,
    (radial length entries degree B D upper).parameterRadius = min formal.ordinaryRadius (B.parameterRadius / 4)
  coefficient_identity : ∀ length entries degree B D upper q R e w z,
    (radial length entries degree B D upper).coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z)
  infinite : ∀ length entries degree B D upper,
    InfiniteRadialCoefficientJets (radial length entries degree B D upper)
