import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentTests
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedControlledFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedProfiles
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedVariations
/-! # Independent anchor families carrying their scalar ordinary profiles -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A further tail of the same controlled seed family makes its scalar
profiles small enough for the fixed ordinary slack. All tests, lifts and
uniform controls are those of this selected independent family. -/
theorem profiledSeedFamily_exists (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (p : ℕ) (M : Fin p → Fin n → ℝ)
    (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (initialChartFittedPlan C E hm hV hVsub R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) := by
  let request := (initialChartFittedPlan C E hm hV hVsub R).working
  have hchart : request.ordinary.larger ⊆ E.domain :=
    initialChartFittedPlan_chart C E hm hV hVsub R
  have hroom : ∀ t : Space n, complexify t ∈ request.ordinary.larger →
      t ∈ Metric.ball b E.radius := initialChartFittedPlan_ordinary C E hm hV hVsub R
  obtain ⟨P, hP, Sup, hSup⟩ := exists_chartVariationSupply request T hchart hroom
  obtain ⟨J, hJ, W, U, UC, qbase, hbase, Tf, hspec, hkind⟩ :=
    exists_seedControlledFamily request T P hP Sup hSup
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf W).eventually_ge_atTop (2 * seedRate request))
  let Tf' := Tf.reindex (fun i : ℕ => i + q₁)
  let qbase' := q₁ + qbase
  have hspec' : ∀ i, SeedTestSpec request T UC (i + qbase') (Tf'.test i) := by
    intro i
    simpa only [Tf', ControlledPacketTests.reindex, qbase', Nat.add_assoc] using hspec (i + q₁)
  have hkind' : ∀ e ∈ Tf'.threshold.comparisons, StandardKind e.1 := hkind
  have hbase' : UC.first ≤ qbase' := by dsimp [qbase']; omega
  have hlate : ∀ i, 2 * seedRate request ≤ ((seedPaths T).path (i + qbase')).anchor := by
    intro i
    have h : 2 * seedRate request ≤ (W.path (i + qbase')).anchor := by
      simpa only [Hilbert16.FlagPaths.anchorOf] using hq₁ (i + qbase') (by dsimp [qbase']; omega)
    rwa [W.same_anchor] at h
  have hJ1 : 1 ≤ J := by omega
  let I := seedIndependentTests hchart hJ1 Tf' hspec' hkind'
  refine ⟨I, seedIndependentProfile hchart hJ1 Tf' hspec' hkind' hlate,
    ⟨seedIndependentGeometry hchart hJ1 Tf' hspec' hkind'⟩,
    seedIndependent_forwardThresholds hchart hJ1 Tf' hspec' hkind',
    seedIndependent_rate hchart hJ1 Tf' hspec' hkind' hbase',
    seedIndependent_ordinaryConstraint hchart hJ1 Tf' hspec' hkind' p M hT, ?_, ?_⟩
  · intro i
    change SuppliedTest E (Tf'.test i) (seedTestEvaluation hchart (hspec' i)).lift
    rw [seedTestEvaluation_lift]
    obtain ⟨-, -, -, -, -, -, -, hs, -⟩ := (hspec' i).1
    exact hs
  · intro i
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hr⟩ := (hspec' i).1
    exact hr

end Hilbert16.TerminalAtlas.InitialChartData
