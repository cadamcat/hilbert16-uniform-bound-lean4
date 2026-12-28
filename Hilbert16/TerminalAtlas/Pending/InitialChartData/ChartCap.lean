import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Planning
/-! # A common compact ordinary neighborhood for the chart atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)

private theorem capRadius_exists : ∃ r : ℝ, 0 < r ∧
    Metric.closedBall (complexify b) r ⊆ E.domain := by
  obtain ⟨ε, hε, hεE⟩ := Metric.isOpen_iff.mp E.domain_open (complexify b)
    (E.ball_domain b (Metric.mem_ball_self E.radius_positive))
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz
  apply hεE
  apply Metric.mem_ball.mpr
  have hd := Metric.mem_closedBall.mp hz
  linarith

/-- The cap is fixed by the chart before any finite request is supplied. -/
def initialChartCapRadius : ℝ := (capRadius_exists E).choose

theorem initialChartCapRadius_positive : 0 < initialChartCapRadius E :=
  (capRadius_exists E).choose_spec.1

/-- All prepared ordinary rooms lie in this one neighborhood. -/
def initialChartCap : Set (ComplexSpace n) :=
  Metric.ball (complexify b) (initialChartCapRadius E)

/-- This fixed compact set bounds every prepared ordinary room. -/
def initialChartClosedCap : Set (ComplexSpace n) :=
  Metric.closedBall (complexify b) (initialChartCapRadius E)

theorem initialChartClosedCap_compact : IsCompact (initialChartClosedCap E) :=
  isCompact_closedBall _ _

theorem initialChartClosedCap_subset : initialChartClosedCap E ⊆ E.domain :=
  (capRadius_exists E).choose_spec.2

theorem initialChartCap_open : IsOpen (initialChartCap E) := Metric.isOpen_ball

theorem initialChartCap_contains : complexify b ∈ initialChartCap E :=
  Metric.mem_ball_self (initialChartCapRadius_positive E)

theorem initialChartCap_subset : initialChartCap E ⊆ initialChartClosedCap E :=
  Metric.ball_subset_closedBall

end Hilbert16.TerminalAtlas
