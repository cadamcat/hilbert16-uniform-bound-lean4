import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Envelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Ratios
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
/-!
# Suppression and raw upgrades under a common anchor shift

The same target regions and functions are used. Forward suppression restricts
to the later anchor; a raw upgrade returns with the shift added to its margin.
Source: 03-separation.tex:909–977,1038–1058,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}
  (G : CoupledFamily A E p ell) (d : ℝ) (hd : 0 ≤ d)

variable (B : CoupledProxyFamily G)
  (hnarrow : ∀ i, (B.narrowing i).geometry.commonStart <
    (A.test i).workingAnchor + d - R.backstep)

/-- Suppression beyond the old anchor holds beyond every later anchor. -/
def shiftedBounded (bounded : BoundedSlopeSuppression G B) :
    BoundedSlopeSuppression (shiftedCoupled G d hd) (shiftedProxies G d hd B hnarrow) where
  fringe := by
    intro M hM
    obtain ⟨K, c, hK, hc, H, hbound⟩ := bounded.fringe M hM
    refine ⟨K, c, hK, hc, shiftedFar G d hd H, ?_⟩
    intro i sign hp z hz hanchor hready hslope
    have hold : (A.test i).workingAnchor ≤ z.re := by
      change (A.test i).workingAnchor + d ≤ z.re at hanchor
      linarith
    exact hbound i sign hp z hz hold hready hslope
  central := by
    intro low high hlo horder
    obtain ⟨K, c, hK, hc, H, hbound⟩ := bounded.central low high hlo horder
    refine ⟨K, c, hK, hc, shiftedFar G d hd H, ?_⟩
    intro i hp z hz hanchor hready hlow hhigh
    have hold : (A.test i).workingAnchor ≤ z.re := by
      change (A.test i).workingAnchor + d ≤ z.re at hanchor
      linarith
    exact hbound i hp z hz hold hready hlow hhigh

/-- The large-slope central estimate retains its exact exponent and threshold. -/
def shiftedCentral (central : LargeSlopeCentralSuppression G B) :
    LargeSlopeCentralSuppression (shiftedCoupled G d hd) (shiftedProxies G d hd B hnarrow) where
  slopeThreshold := central.slopeThreshold
  slopeThreshold_positive := central.slopeThreshold_positive
  precision := central.precision
  precision_positive := central.precision_positive
  far := shiftedFar G d hd central.far
  bound := by
    intro i hp z hz hanchor hready hslope
    have hold : (A.test i).workingAnchor ≤ z.re := by
      change (A.test i).workingAnchor + d ≤ z.re at hanchor
      linarith
    exact central.bound i hp z hz hold hready hslope

/-- The literal raw jet is unchanged; only the distance from the anchor grows. -/
def upgradeToOriginal
    (upgrade : PrecedingTransitionUpgrade (shiftedCoupled G d hd)
      (shiftedProxies G d hd B hnarrow)) : PrecedingTransitionUpgrade G B where
  constant := upgrade.constant
  constant_positive := upgrade.constant_positive
  precision := upgrade.precision
  precision_positive := upgrade.precision_positive
  anchorMargin := d + upgrade.anchorMargin
  anchorMargin_nonnegative := add_nonneg hd upgrade.anchorMargin_nonnegative
  far := {
    threshold := upgrade.far.threshold
    expressions := upgrade.far.expressions
    packet_ready := upgrade.far.packet_ready }
  bound := by
    intro i sign hp z hz hanchor hready
    exact upgrade.bound i sign hp z hz (by
      change ((A.test i).workingAnchor + d) + upgrade.anchorMargin ≤ z.re
      linarith) hready

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
