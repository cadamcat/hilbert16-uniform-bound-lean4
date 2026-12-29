import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWordSupports
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.CleanRoom.IndependentRemainder
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Calculus.TerminalNegativeJet
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawContinuedStateOnReply
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.Blueprint.Pending.ResponseDeterminations
import Hilbert16.CleanRoom.FirstFreeSlot
import Hilbert16.CleanRoom.Tools.JointLawNumericalCrossLossAt
/-! # The recorded native histories and profiled analytical production -/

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
