import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorTree
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedTerminalCoefficients
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWeightedChildren
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.AnalyticOperations.SourceDomains.Pending.Validity
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.AffineSourceJets
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticLayers
import Hilbert16.CleanRoom.AnalyticRepresentatives
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.PaidAdjacentGap
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalNegativeJet
import Hilbert16.CleanRoom.Calculus.TerminalPaidGap
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.CompactSubstitution
import Hilbert16.CleanRoom.DeeperRequest
import Hilbert16.CleanRoom.FirstFreeSlot
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.IncrementSubstitution
import Hilbert16.CleanRoom.IndependentRemainder
import Hilbert16.CleanRoom.InputSelection
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.NegativePrefix
import Hilbert16.CleanRoom.PolynomialSmooth
import Hilbert16.CleanRoom.TargetJet
import Hilbert16.CleanRoom.TargetProduct
import Hilbert16.CleanRoom.TaylorPrecision
import Hilbert16.CleanRoom.TaylorWordBound
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawContinuedStateOnReply
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawNumericalCrossLossAt
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeed
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.TrimTransition
import Hilbert16.CleanRoom.UsableRead
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.GrowthBounds
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.RetestTaylorAnalytic
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
import Hilbert16.Separation.RateDefects
/-! # The recorded native histories and profiled analytical production -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} (Ctx : PacketData C)
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest K R)
  (growth : PacketRequest m n k b → ℝ)

/-- The measured continued state retains its actual native source
history, on the same path and at the same determinations and angles.
Its nominal growth holds for every paid working subrequest.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287;
04-calculus.tex:34–77,95–158,223–241,288–304,623–652. -/
structure AnalyticNativeHistory where
  state : PacketPathState K
  native : Ctx.availability.History
  origin : PolynomialStateOnContext state ((Ctx.availability.state native).family.test ())
    ((Ctx.availability.state native).evaluation ()).lift
  growth : ∀ R, R.Refines state.request → PacketLabelGrowth state.family state.evaluation R (growth R)

/-- The selected native profiled anchor data and the original source
histories realize one numerical anchor family exactly. -/
structure AnalyticProfiledHistories (R : PacketRequest m n k b) (T : PacketTargets K (plan R).working)
    {d : ℕ} (M : Fin d → Fin n → ℝ) where
  anchors : IndependentAnchorTests T (plan R).comparisons
  bounds : DifferentiatedPacketBounds anchors.family anchors.evaluation
  profile : OrdinaryAnchorProfileData anchors
  geometry : UniformAnchorGeometry anchors
  forward : anchors.family.UniformForwardThresholds
  rate : ∀ q j u, (anchors.family.test q).geometry.commonStart < u →
    (anchors.family.test q).path.referenceLog j u ≤ Ctx.uniform_forward_anchors.rateConstant * (anchors.family.test q).path.rate j u
  ordinary : ∀ q z, OrdinaryConstraint b M ((anchors.family.test q).ordinary.value z)
  labelGrowth : ∀ L, L.Refines (plan R).working → PacketLabelGrowth anchors.family anchors.evaluation L (growth L)
  history : ℕ → AnalyticNativeHistory (K := K) Ctx growth
  exact_state : ∀ q, (history q).state = polynomialAnchorState anchors bounds q

end Hilbert16.CleanRoom.JointGrowth
