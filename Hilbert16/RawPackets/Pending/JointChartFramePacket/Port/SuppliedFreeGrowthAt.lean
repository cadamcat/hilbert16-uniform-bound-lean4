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
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeGrowthAt
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
/-! # Chart path supply in a chart frame: `SuppliedFreeGrowthAt`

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

/- Proof sketch. source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304.
idea: as `suppliedFreeState_exactGrowth` (Pending/SuppliedFreeExactGrowth.lean, proved; its
proof is the model). Fix `L` with `hL : L.GrowthExtension R₀`; `L.Refines R` is
`hL.refines.trans hR₀` (refinement is transitive: unfold the 13 components, as
`availabilityRefinesTrans`, Blueprint/PacketData.lean). Family part: `X.growth R ℕ S.family
S.evaluation L _ _` (`FamilyLabelGrowth`, ChartDispersal.lean:105), the chart background
evaluations from `hS q` and `(hV (S.history q)).1.1.1.1` exactly as in
`suppliedFreeState_exactGrowth`. State part for `q`: rewrite the state by `hS q`; its family is
`S.family.reindex (fun _ : Unit => q)` (at the request `R`), its evaluation `fun _ => S.evaluation q`;
apply `X.growth R Unit _ _ L _ _` with the same chart background evaluation.
constants: none. -/
/-- The member at `q` of an exact family of selected histories has a chart background evaluation
on its test: its state is the member state, whose evaluation is `S.evaluation q`.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
private theorem exactMember_chartBackground (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {rateConstant : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) (q : ℕ) :
    ChartFrameBackgroundEvaluation E X.regular (S.evaluation q) := by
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

/-- The member test at `q` of an exact family of selected histories carries the chart rooms: its state is the
member state, a selected state with rooms.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:46–52,128–133. -/
private theorem exactMember_chartRooms (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {rateConstant : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) (q : ℕ) : ChartTestRooms E (S.family.test q) := by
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

/-- On an availability whose states are selected chart states, every exact family of selected
histories at a request `R` has, on the family and on each member state, its labels growing at
`X.growthBound` for the extensions of every request `R₀` that `R` refines (`GrowthAt`).
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
theorem suppliedFreeState_exactGrowthAt (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan) (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    {rateConstant : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) (R₀ : PacketRequest m n k b) (hR₀ : R₀.Refines R) :
    S.GrowthAt R₀ X.growthBound := by
  intro L hL
  have hLR : L.Refines R := packetRequest_refines_trans hL.refines hR₀
  have hjet : X.growthJetOrder ≤ R.jetOrder := by
    obtain ⟨R₁, hR₁⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq, hR₁]
    exact X.plan_growthJetOrder R₁
  have hside : X.growthSideWeight ≤ R.minimumSideWeight := by
    obtain ⟨R₁, hR₁⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq, hR₁]
    exact X.plan_growthSideWeight R₁
  have hbox : R.ordinary.larger ⊆ X.coverageBox := by
    obtain ⟨R₁, hR₁⟩ := (hV (S.history 0)).1.2
    obtain ⟨B₀, hB₀⟩ := hS 0
    have hreq : (V.state (S.history 0)).request = R := congrArg PacketPathState.request hB₀
    rw [← hreq]
    exact X.request_in_coverageBox hR₁
  refine ⟨?_, ?_⟩
  · exact X.growth R ℕ S.family S.evaluation L hjet hside hbox
      (fun q => exactMember_chartRooms X V hV S hS q)
      (fun q => exactMember_chartBackground X V hV S hS q) hLR.growthDemand
      (.of_full hLR.growthDemand (.of_bounds S.bounds.toUniformPacketBounds))
  · intro q
    obtain ⟨B, hB⟩ := hS q
    rw [hB]
    exact X.growth R Unit (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q) L hjet hside hbox
      (fun _ => exactMember_chartRooms X V hV S hS q)
      (fun _ => exactMember_chartBackground X V hV S hS q) hLR.growthDemand
      (.of_full hLR.growthDemand (.of_bounds B.toUniformPacketBounds))

end Hilbert16.RawPackets.FrameDispersal
