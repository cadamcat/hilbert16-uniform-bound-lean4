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
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedVariations
/-! # Independent families for the fitted finite requests -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply InitialChartData
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

/-- Every fitted request has independent families on its prescribed chart,
with common angular controls, forward readiness and the uniform real rate
constant two. Ordinary affine constraints are retained on the full paths. -/
theorem initialChartSeedFamily_exists (p : ℕ) (M : Fin p → Fin n → ℝ)
    (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (initialChartFittedPlan C E hm hV hVsub R).comparisons,
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, FollowsFreeRules (I.family.test q).path) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) := by
  let request := (initialChartFittedPlan C E hm hV hVsub R).working
  have hchart : request.ordinary.larger ⊆ E.domain :=
    initialChartFittedPlan_chart C E hm hV hVsub R
  have hroom : ∀ t : Space n, complexify t ∈ request.ordinary.larger →
      t ∈ Metric.ball b E.radius :=
    initialChartFittedPlan_ordinary C E hm hV hVsub R
  obtain ⟨P, hP, Sup, hSup⟩ := InitialChartData.exists_chartVariationSupply request T hchart hroom
  obtain ⟨J, hJ, W, U, UC, qbase, hbase, Tf, hspec, hkind⟩ :=
    exists_seedControlledFamily request T P hP Sup hSup
  have hJ1 : 1 ≤ J := by omega
  let I := seedIndependentTests hchart hJ1 Tf hspec hkind
  refine ⟨I, ⟨seedIndependentGeometry hchart hJ1 Tf hspec hkind⟩,
    seedIndependent_forwardThresholds hchart hJ1 Tf hspec hkind,
    seedIndependent_rate hchart hJ1 Tf hspec hkind hbase,
    seedIndependent_ordinaryConstraint hchart hJ1 Tf hspec hkind p M hT, ?_, ?_, ?_⟩
  · intro q
    change SuppliedTest E (Tf.test q) (seedTestEvaluation hchart (hspec q)).lift
    rw [seedTestEvaluation_lift]
    obtain ⟨-, -, -, -, -, -, -, hsup, -⟩ := (hspec q).1
    exact hsup
  · exact Tf.free_rules
  · intro q
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hrooms⟩ := (hspec q).1
    exact hrooms

/-- The independent-test field of the full-data contract is inhabited on the
same fitted plan, without a prior packet as an input. -/
theorem initialChartIndependentTests_exists (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working) :
    Nonempty (IndependentAnchorTests T (initialChartFittedPlan C E hm hV hVsub R).comparisons) := by
  obtain ⟨I, -⟩ := initialChartSeedFamily_exists C hm E hV hVsub 0
    (fun i => Fin.elim0 i) R T (fun _ i => Fin.elim0 i)
  exact ⟨I⟩

end Hilbert16.TerminalAtlas
