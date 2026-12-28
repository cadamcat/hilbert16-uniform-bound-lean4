import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeSuccessors
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeContinueFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Chart path supply in a chart frame: `SuppliedFreeSuccessors`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets.FramePathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Successor families of every availability whose states are exactly the selected chart
states at planned requests with explicit free-node paths, at the rate constant `2`, along the
families whose members have the later-order chart controls from common starts (they keep them).
Source: 02-flags.tex:288–336,352–364; 03-separation.tex:91–105,1131–1166,1211–1299. -/
theorem suppliedFreeState_successors (X : FrameDispersal E) :
    ∀ V : PacketAvailability X.core X.plan, (∀ h, JointGood X (V.state h)) →
      (∀ s, JointGood X s → ∃ h, V.state h = s) →
        CertifiedSuccessorFamilyClause V 2 (fun _ S => ChartFamilyStarts E S.family.test) := by
  intro V hV hall R S hS R' hext _ hord hfits _
  obtain ⟨⟨_, R₀, hR₀⟩, _⟩ := (hV (S.history 0)).1
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst hR
  have hsub : R'.ordinary.larger ⊆ (X.plan R₀).working.ordinary.larger := fun x hx => by
    rw [← hord]
    exact hx
  have hfit : OrdinaryRoomFits X.core ((X.plan R₀).working.withRoom R'.ordinary) R' := by
    rw [hord]
    exact hfits
  refine ⟨(X.plan R').working, (X.plan R').refines, X.plan_later _ R' hext, ?_, X.plan_joins R',
    (X.plan R').collar_window, ?_⟩
  · have hfitP := X.plan_fits R₀ R' hext hsub hfit
    rw [hord] at hfitP
    exact hfitP
  · refine suppliedFree_continueFamily_ready X V hV hall S R' hext (fun q sign j z hz => ?_)
      (X.plan_keeps R₀ R' hext hsub hfit) ?_
    · rw [hord]
      exact ((S.family.test q).room_ordinary_range hz).2
    · exact hS

end Hilbert16.RawPackets.FrameDispersal
