import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.ContinueDomains
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamilyFreeRules
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeAimedTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeContinueFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeExactGrowth
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeGrowthAt
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeProbeTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedSelectedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Same-index continuation retaining the original angular domains -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Use the continued family's actual domain inclusions when certifying its
rebase; the selected histories and the continued family are unchanged.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem retainedFrame_rebaseWithDomains (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, JointGood X (V.state h))
    (hall : ∀ s, JointGood X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (hS : SuppliedFreeCertified X R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R') :
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SuppliedFreeCertified X R'' S' ∧
        S'.GrowthAt R' X.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) := by
  obtain ⟨⟨_, R₀, hR₀⟩, _⟩ := (hV (S.history 0)).1
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst R
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hext.1
  obtain ⟨σ, hσ0, hσb, hfam⟩ :=
    retainedFrame_continueFamily_with_domains X V hV hall S R' hext hval
      (X.plan_keeps R₀ R' hext hsub hfit) hS.2
  refine ⟨(X.plan R').working, (X.plan R').refines, X.plan_later _ R' hext,
    X.plan_fits R₀ R' hext hsub hfit, X.plan_joins R', (X.plan R').collar_window, σ, hσ0, hσb,
    fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts, hdomains⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    ⟨suppliedFreeState_exactGrowth X V (fun h => (hV h).1) S' hex, hstarts⟩,
    suppliedFreeState_exactGrowthAt X V (fun h => (hV h).1) S' hex R' (X.plan R').refines, hdomains⟩

end Hilbert16.RawPackets.FrameDispersal
