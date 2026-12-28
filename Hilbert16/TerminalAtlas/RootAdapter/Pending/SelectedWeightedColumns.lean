import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.WeightedCurves.WeightedBoundsAtDetuning
import Hilbert16.CleanRoom.WeightedCurves.WeightedChartCertificate
import Hilbert16.CleanRoom.WeightedCurves.WeightedCurveSweeps
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
/-! # The short windows on a selected weighted packet

The selected packet keeps the weighted lattice sweeps of the original
plan. The real backgrounds of the common chart read the same sweep
values, and the short-window bounds read the same selected core and
plan after fitting the ordinary room.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,223–241`;
`08-mixed.tex:1138–1225`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.RawPackets
open Hilbert16.LocalElimination Hilbert16.PacketCalculus JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {spec : MixedSpec} {cert : MixedCertificate kernel spec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap (.mixed spec cert) D} {word : List (Fin a)} {E : FlagChartExtension D}
  {V : Set (Space k)} {X : MixedWeightedChart word input} {Q : ChartFramePacket input word E V}

variable {K : PacketCore (FlagLift F) F n b} (chart : ServedChart K) (Z : FrameAtom K)
  (same : Z.core = Q.core) (trace : ChartFrameCohortPlanTrace (X.dispersal X.array rfl) Q)
  (columns : X.ColumnSweeps)

/-- The native sweeps over the whole selected frame, with the ordinates
and owner bands of the very weighted request. -/
def selectedWeightedSweeps (R : PacketRequest m n k b) : GoodSweeps chart.chart := by
  let room := X.boxRoom ∩ E.domain
  have actual (x : Space (n + k)) (hx : x ∈ chart.chart.realDomain)
      (here : complexify (fun i => x (Fin.castAdd k i)) ∈ room) (l : Fin m) :
      X.extension.background (complexify (fun i => x (Fin.castAdd k i))) l =
        (chart.chart.realBackgroundFunction x l : ℂ) := by
    have read : chart.chart.background true chart.chart.firstBand l =
        (flagFrameBackgroundAtlas E Q.regular l).raw true ⟨chart.chart.firstBand.castSucc, 0⟩ := by
      rw [chart.background, ← Z.background_frame, same, Q.core.background_raw_identity, Q.backgroundAtlas_frame]
    rw [← trace.shrink.inside.2.2 _ here.2, ← chart.chart.realBackground_identity x hx l]
    symm
    exact frameBackground_value read (chart.chart.realBackground x hx l).representative (complexify x)
  exact ⟨X.CurveSweepIndex X.array (E.fitChartRequest R), inferInstance,
    X.curveSweepsAt columns X.array (E.fitChartRequest R) chart.chart room
      (X.boxRoom_open.inter E.domain_open)
      ⟨X.germ_mem_boxRoom, E.ball_domain _ (Metric.mem_ball_self E.radius_positive)⟩ inter_subset_left actual⟩

/-- The good sets chosen on the selected frame are the native weighted
good sets at the original request fitted to that frame. -/
theorem selectedWeightedSweeps_sets (R : PacketRequest m n k b) (δ : ℝ) (j : Option (Fin m)) :
    (selectedWeightedSweeps chart Z same trace columns R).sets δ j =
      (X.goodSweeps columns X.array (E.fitChartRequest R)).sets δ j := by
  cases j <;> rfl

/-- Pull the native short-window bounds to the exact selected packet and
its own fitted plans. -/
theorem selectedWeightedBoundsWithin {δ : ℝ} (positive : 0 < δ)
    (width : PacketRequest m n k b → ℝ) (width_pos : ∀ R, 0 < width R) :
    PlannedBoundsWithin E Q.regular Q.core Q.data.plan
      (fun R _ => (selectedWeightedSweeps chart Z same trace columns R).sets δ) width := by
  have transfer (P : PacketCore (FlagLift F) F n b)
      (p : ∀ R : PacketRequest m n k b, PlannedPacketRequest P R)
      (core : P = trace.shrink.jet.toCore X.nodes_pos)
      (plan : HEq p ((X.dispersal X.array rfl).restrictPlan trace.shrink)) :
      PlannedBoundsWithin E Q.regular P p
        (fun R _ => (X.goodSweeps columns X.array (E.fitChartRequest R)).sets δ) width := by
    subst P
    obtain rfl := eq_of_heq plan
    exact (X.plannedBounds_atDetuning_within columns positive width width_pos).onShrink trace.shrink
  have good : (fun R (_ : Bool → Fin m → FlagLift F) => (selectedWeightedSweeps chart Z same trace columns R).sets δ) =
      fun R _ => (X.goodSweeps columns X.array (E.fitChartRequest R)).sets δ :=
    funext fun R => funext fun _ => funext (selectedWeightedSweeps_sets chart Z same trace columns R δ)
  rw [good]
  exact transfer Q.core Q.data.plan trace.core trace.plan

#print axioms selectedWeightedSweeps_sets
#print axioms selectedWeightedBoundsWithin

end Hilbert16.CleanRoom.Refinement
