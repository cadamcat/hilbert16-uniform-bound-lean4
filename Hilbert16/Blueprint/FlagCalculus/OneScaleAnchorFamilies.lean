import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorTests
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Initial affine anchor families with their original interpolation data -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The initial tests retain their SAME selected interpolants and geometry,
so the later history construction can request further finite jets without
choosing new functions. Source: 04-calculus.tex:34–42,704–794. -/
structure OneScaleAnchorFamily {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)}
    {R : PacketRequest 1 1 1 (0 : Space 1)} (T : PacketTargets C R)
    (expressions : List (RateExpression 1)) where
  tests : IndependentAnchorTests T expressions
  seed : ℕ
  geometry : AngularGeometry (singleFreePath seed)
  order : R.jetOrder + R.taylorOrder ≤ geometry.jetOrder
  weight : R.minimumSideWeight ≤ geometry.sideWeight
  epsilon : ∀ j, geometry.epsilon j ≤ R.maximumJoinEpsilon j
  strip : ∀ sign j z, z ∈ (geometry.room sign j).domain → |z.im| < 1
  background : ∀ sign j l z, z ∈ (geometry.room sign j).domain →
    (geometry.determination sign j).background z l = 0
  scheme : OrdinaryInterpolationScheme
    (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)
  inputs : OrdinaryInterpolationFamilyInput scheme ℕ
  selected : ControlledOrdinaryInterpolants inputs
  far : ∀ i, geometry.commonStart < (inputs.datum i).anchor - R.backstep
  family : tests.family = oneScaleAnchorPacketFamily seed geometry order weight epsilon strip
    background selected far

end Hilbert16.Blueprint
