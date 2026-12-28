import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedFamilyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Seeds
/-! # Seed families from chart variations with explicit free-node formulas -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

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
theorem exists_chart_seedFamily (X : ChartDispersal A word array E) (p : ℕ)
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (I.evaluation q)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, FollowsFreeRules (I.family.test q).path) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) := by
  obtain ⟨P, hP, Sup, hSup⟩ := exists_chartVariationSupply X R T
  obtain ⟨I, hM, hC, hG, hF, hR, hS, hFree, hRooms, hProfile⟩ :=
    exists_chart_seedFamily_of_supply X p M R T hT P hP Sup hSup
  exact ⟨I, hProfile, hM, hC, hG, hF, hR, hS, hFree, hRooms⟩

end Hilbert16.OneRateLayers.PathSupply
