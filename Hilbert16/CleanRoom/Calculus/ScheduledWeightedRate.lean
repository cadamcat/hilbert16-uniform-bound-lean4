import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.AngularMixedPlannedPrecision
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.WeightedCurves.WeightedBoundsAtDetuning
import Hilbert16.CleanRoom.WeightedCurves.WeightedChartCertificate
import Hilbert16.CleanRoom.WeightedCurves.WeightedCurveSweeps
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite source rate on weighted column windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The detuning and the safe column can be chosen after the positive
source rate for the finite working labels and word lengths.
Source: `03-separation.tex:149–205`; `04-calculus.tex:34–77,95–127`;
`08-mixed.tex:1138–1225,1428–1437`. -/
theorem MixedWeightedChart.measuredDetuning (X : MixedWeightedChart word A)
    (columns : X.ColumnSweeps) (labels : Finset (Bool × PacketLabel m)) (depth : ℕ) :
    ∃ floor : ℝ, 0 < floor ∧ ∀ R : PacketRequest m n k b,
      requestedMainLabels (X.plan X.array R).working ⊆ labels →
      (X.plan X.array R).working.derivatives.sup List.length ≤ depth →
      ∀ δ : ℝ, 0 < δ →
        PlannedBoundsWithinAtPrecision X.extension (flagChartRegular X.extension) (X.dispersal X.array rfl).core
          (X.dispersal X.array rfl).plan (fun Q _ => (X.goodSweeps columns X.array Q).sets δ)
          (fun O => O.safeIntervalLength / 3) R floor 1 := by
  obtain ⟨floor, positive, serve⟩ := X.weighted_plannedBounds_atItems columns X.array rfl labels depth
  refine ⟨floor, positive, ?_⟩
  intro R limited bounded δ hδ O refines ι A _ rooms seed
  let detune := min δ (1 / 2)
  obtain ⟨Ev, B, precision, join, lift, frame, trunc, back, cut, cross, safe⟩ :=
    serve R limited bounded O refines A rooms seed detune (lt_min hδ (by norm_num)) (min_le_right _ _)
      (O.safeIntervalLength / 3) (div_pos O.safeIntervalLength_positive (by norm_num))
  refine ⟨Ev, B, precision, join, lift, frame, trunc, back, cut, cross, fun i u start ready good => ?_⟩
  have sub (j : Option (Fin m)) : (X.goodSweeps columns X.array R).sets δ j ⊆
      (X.goodSweeps columns X.array R).sets detune j := by
    cases j <;> intro x hx c hc q <;> exact
      (mul_le_mul_of_nonneg_left (min_le_left δ (1 / 2)) (by norm_num : (0 : ℝ) ≤ 2)).trans (hx c hc q)
  exact safe i u start ready (sub none good.column)
    (fun j hj active v within window => sub (some j) (good.window j hj active v within window))

#print axioms MixedWeightedChart.measuredDetuning

end Hilbert16.MixedLayers
