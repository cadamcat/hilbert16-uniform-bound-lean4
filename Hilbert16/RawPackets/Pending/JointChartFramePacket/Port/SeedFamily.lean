import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.SeedFamily
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamilyFreeRules
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
/-! # Chart path supply in a chart frame: `SeedFamily`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Seed families of a chart dispersal through the anchors of every planned
request, with ordinary tests in the affine ordinary subspace of the targets
and chart rooms.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:78–112,1335–1374`;
`04-calculus.tex:34–77,90–158,704–794`; `05-elimination.tex:724–727`. -/
theorem exists_chart_seedFamily (X : FrameDispersal E) (p : ℕ)
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, ChartFrameBackgroundEvaluation E X.regular (I.evaluation q)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, FollowsFreeRules (I.family.test q).path) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) := by
  obtain ⟨P, hP, Sup, hSup⟩ := exists_chartVariationSupply X R T
  obtain ⟨I, hM, hC, hG, hF, hR, hS, hFree, hRooms, hProfile, _⟩ :=
    exists_chart_seedFamily_of_supply X p M R T hT P hP Sup hSup
  exact ⟨I, hProfile, hM, hC, hG, hF, hR, hS, hFree, hRooms⟩

/-- `exists_chart_seedFamily` with every member of the seed family ready for the members of the
frame. Source: `02-flags.tex:288–407`; `03-separation.tex:78–112`; `04-calculus.tex:46–70`. -/
theorem exists_chart_seedFamily_ready (X : FrameDispersal E) (p : ℕ)
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, ChartFrameBackgroundEvaluation E X.regular (I.evaluation q)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, FollowsFreeRules (I.family.test q).path) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) ∧ (∀ q, MemberReady X (I.family.test q)) := by
  obtain ⟨P, hP, Sup, hSup⟩ := exists_chartVariationSupply X R T
  obtain ⟨I, hM, hC, hG, hF, hR, hS, hFree, hRooms, hProfile, hReady⟩ :=
    exists_chart_seedFamily_of_supply X p M R T hT P hP Sup hSup
  exact ⟨I, hProfile, hM, hC, hG, hF, hR, hS, hFree, hRooms, hReady⟩

end Hilbert16.RawPackets.FramePathSupply
