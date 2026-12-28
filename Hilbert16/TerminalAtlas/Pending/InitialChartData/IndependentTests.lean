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
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorFree
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
import Hilbert16.OneRateLayers.PathSupply.Pending.KindTail
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonLogThresholds
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FlagEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedControlledFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedVariations
/-! # Independent anchor tests of the constant chart atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}
  {R : PacketRequest m n k b}
  {T : PacketTargets (initialChartCore C hm E V hV hVsub) R}
  {J : ℕ} {W : ControlledPathVariations (seedPaths T) J}
  {U : UniformPathEstimates W (R.jetOrder + R.taylorOrder)}
  {UC : UniformContourConstruction U R.minimumSideWeight 2 (seedCeiling R)}

/-- The selected seed test evaluates on the fixed atlas at its path's band lifts. -/
def seedTestEvaluation (hchart : R.ordinary.larger ⊆ E.domain)
    {q : ℕ} {t : PacketTest F n b R} (hspec : SeedTestSpec R T UC q t) :
    PacketEvaluation (initialChartCore C hm E V hV hVsub) t := by
  have hsup : SuppliedTest E t (fun _ j => flagBandLift t.path j) := by
    obtain ⟨-, -, -, -, -, -, -, hsup, -⟩ := hspec.1
    exact hsup
  let Cx := hsup.2.2.choose
  exact initialChartPathEvaluation t hchart Cx.region_open Cx.analytic Cx.smallest_free
    hsup.2.2.choose_spec hspec.2

theorem seedTestEvaluation_lift (hchart : R.ordinary.larger ⊆ E.domain)
    {q : ℕ} {t : PacketTest F n b R} (hspec : SeedTestSpec R T UC q t) :
    (seedTestEvaluation hchart hspec).lift = fun _ j => flagBandLift t.path j := rfl

/-- A controlled seed family is an independent family through its target subsequence. -/
def seedIndependentTests (hchart : R.ordinary.larger ⊆ E.domain) (hJ : 1 ≤ J)
    {qbase : ℕ} (Tf : ControlledPacketTests F b R ℕ)
    (hspec : ∀ i, SeedTestSpec R T UC (i + qbase) (Tf.test i))
    (hkind : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1) :
    IndependentAnchorTests T [] := by
  let t := Tf.test
  have ht := fun i => (hspec i).1
  have hinput : ∀ i, (t i).input (t i).workingAnchor =
      fun j => (T.point ((seedPaths T).subsequence (i + qbase)) j : ℂ) := by
    intro i
    obtain ⟨hpath, ⟨hval, -⟩, hwork, -⟩ := ht i
    have ha := W.same_anchor (i + qbase)
    funext j
    unfold PacketTest.input
    rw [hwork, hval, hpath.2.2.1, W.same_free, ha]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      unfold seedOrdinary
      rw [expInterpolant_anchor]
    | right l =>
      rw [Fin.append_right]
      exact targets_anchor_free T (seedPaths T) (i + qbase) l
  have hfar : ∀ e ∈ Tf.threshold.comparisons,
      Tendsto (fun i => e.1.eval (t i).path (t i).workingAnchor) atTop atTop := by
    intro e he
    refine tendsto_atTop.2 fun c => ?_
    obtain ⟨q₃, hq₃⟩ := standardKind_tail_large W T.flag_saturated hJ (hkind e he) c
    refine eventually_atTop.2 ⟨q₃, fun i hi => ?_⟩
    obtain ⟨hpath, -, hwork, -⟩ := ht i
    rw [rateExpression_eval_eq_of_referenceLog hpath.2.2.2.1 hpath.2.1, hwork]
    exact hq₃ (i + qbase) (by omega) _ (by
      change (W.path (i + qbase)).anchor - seedBackstep R < _
      have := seedBackstep_pos R
      linarith)
  refine
    { subsequence := fun i => (seedPaths T).subsequence (i + qbase)
      strictMono := (seedPaths T).strictMono.comp (fun x y h => Nat.add_lt_add_right h qbase)
      family := Tf
      evaluation := fun i => seedTestEvaluation hchart (hspec i)
      comparisons := fun _ he => by cases he
      coverage := ⟨⟨[]⟩, (fun _ he => by cases he),
        fun i _ hw => (seedTestEvaluation hchart (hspec i)).coverAtOfWindow hw⟩
      anchor_input := hinput
      anchor_room := ?_
      anchor_lift := ?_
      anchors_far := hfar
      threshold_clockFree := ?_ }
  · intro i sign
    obtain ⟨-, -, hwork, -, -, -, hanchor, -⟩ := ht i
    change ((t i).workingAnchor : ℂ) ∈ _
    rw [hwork]
    exact hanchor sign
  · intro i sign
    rw [seedTestEvaluation_lift]
    change flagBandLift (t i).path T.firstBand = T.lift _
    rw [T.lift_real]
    unfold flagBandLift
    rw [if_pos T.firstBand_zero]
    rfl
  · intro e he
    rcases hkind e he with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j, -, hj⟩ | ⟨i, j, -, hj⟩ <;>
      simp [hj, RateExpression.ClockFree]

/-- Every saturated target sequence in a chart room has independent anchor tests. -/
theorem independentAnchorTests_exists (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R)
    (hchart : R.ordinary.larger ⊆ E.domain)
    (hroom : ∀ t : Space n, complexify t ∈ R.ordinary.larger →
      t ∈ Metric.ball b E.radius) : Nonempty (IndependentAnchorTests T []) := by
  obtain ⟨P, hP, Sup, hSup⟩ := exists_chartVariationSupply R T hchart hroom
  obtain ⟨J, hJ, W, U, UC, qbase, hbase, Tf, hspec, hkind⟩ :=
    exists_seedControlledFamily R T P hP Sup hSup
  exact ⟨seedIndependentTests hchart (by omega) Tf hspec hkind⟩

end Hilbert16.TerminalAtlas.InitialChartData
