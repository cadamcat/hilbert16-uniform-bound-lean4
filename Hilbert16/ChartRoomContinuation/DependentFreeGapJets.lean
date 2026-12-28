import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ComparableChartGapJets
import Hilbert16.ChartRoomContinuation.DependentBlockEndLimits
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.FlagPaths.RealCalc
/-! # Real jets at a dependent block end -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
open scoped Topology

/-- If the free successor is in the uninterrupted run to the leading
child, its logarithm is eventually at most half the dependent logarithm.
Source: `02-flags.tex:470–492`. -/
theorem interpolatedPath_dependent_free_gap_comparable
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path)
    {d e j : Fin m} (child : LeadingChild F d j) (order : e ≤ j)
    (run : ∀ l, e ≤ l → l ≤ j → l ∈ range F.freeNode) :
    ∀ᶠ u in atTop, t.path.referenceLog d u / 2 ≤
      t.path.referenceLog d u - t.path.referenceLog e u := by
  let a := F.coefficient d j
  have ha : 0 < a := child.2.2.1
  have value := (interpolatedPath_dependent_limits E t I child).1
  have gap := (interpolatedPath_dependent_free_gap_limits E t I rules child order run).1
  filter_upwards [(tendsto_order.mp value).2 (3 * a / 2) (by linarith),
    (tendsto_order.mp gap).1 (3 * a / 4) (by linarith)] with u hvalue hgap
  have positive : 0 < t.path.scale j u := Real.exp_pos _
  have upper := (div_lt_iff₀ positive).mp hvalue
  have lower := (lt_div_iff₀ positive).mp hgap
  linarith

/-- On the selected path the real gap jets at the end of a dependent
block are bounded in terms of the real gap. Source: `02-flags.tex:470–501`. -/
theorem interpolatedPath_dependent_free_gap_jets
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) (N : ℕ)
    {d e j : Fin m} (child : LeadingChild F d j) (earlier : d < e) (order : e ≤ j)
    (run : ∀ l, e ≤ l → l ≤ j → l ∈ range F.freeNode) :
    ∃ B q, 0 ≤ B ∧ ∀ᶠ u in atTop,
      JetsAt N B q (fun v => t.path.referenceLog d v - t.path.referenceLog e v) u :=
  interpolatedPath_gap_jets_of_comparable E I rules N earlier
    (interpolatedPath_dependent_free_gap_comparable E I rules child order run)

#print axioms interpolatedPath_dependent_free_gap_comparable
#print axioms interpolatedPath_dependent_free_gap_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
