import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeExactGrowth
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
/-! # Chart path supply in a chart frame: `SuppliedFreeExactGrowth`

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

/- Proof sketch. Fix `L` with `hL : L.GrowthExtension R`. Apply the chart growth
`X.growth R ℕ S.family S.evaluation L _ hL.refines` (`FamilyLabelGrowth`,
ChartDispersal.lean:106). Its premise asks every evaluation `S.evaluation q` to be a chart
background evaluation: by `hS q` the state `V.state (S.history q)` is the member state of `q`,
whose evaluation at `()` is `S.evaluation q`; that state is a `PlannedFreeStateWithRooms`
(`hV (S.history q)`), and its first component gives `ChartBackgroundEvaluation` of its
evaluation (as in `exists_pathSupply_freeRules`, PathSupplyFreeRules.lean: `hs.1.1.1.1`).
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
/-- On an availability whose states are selected chart states, every exact family of selected
histories (each state is its member) has its labels growing at the chart's request-level
constant `X.growthBound`.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
theorem suppliedFreeState_exactGrowth (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {rateConstant : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) : S.LabelGrowth X.growthBound := by
  intro L hL
  have hjet : X.growthJetOrder ≤ R.jetOrder := by
    obtain ⟨R₀, hR₀⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq, hR₀]
    exact X.plan_growthJetOrder R₀
  have hside : X.growthSideWeight ≤ R.minimumSideWeight := by
    obtain ⟨R₀, hR₀⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq, hR₀]
    exact X.plan_growthSideWeight R₀
  have hbox : R.ordinary.larger ⊆ X.coverageBox := by
    obtain ⟨R₁, hR₁⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq]
    exact X.request_in_coverageBox hR₁
  apply X.growth R ℕ S.family S.evaluation L hjet hside hbox
  · intro q
    have hrooms := (hV (S.history q)).2
    obtain ⟨B, hB⟩ := hS q
    generalize hs : V.state (S.history q) = s at hrooms
    have hstate : s =
        { request := R
          family := S.family.reindex (fun _ : Unit => q)
          evaluation := fun _ => S.evaluation q
          bounds := B } :=
      hs.symm.trans hB
    cases hstate
    exact hrooms
  · intro q
    have hbg := (hV (S.history q)).1.1.1.1
    obtain ⟨B, hB⟩ := hS q
    generalize hs : V.state (S.history q) = s at hbg
    have hstate : s =
        { request := R
          family := S.family.reindex (fun _ : Unit => q)
          evaluation := fun _ => S.evaluation q
          bounds := B } :=
      hs.symm.trans hB
    cases hstate
    exact hbg
  · exact hL.refines.growthDemand
  · exact .of_full hL.refines.growthDemand (.of_bounds S.bounds.toUniformPacketBounds)

end Hilbert16.RawPackets.FrameDispersal
