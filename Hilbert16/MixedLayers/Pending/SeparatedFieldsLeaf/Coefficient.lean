import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Base
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev small_of_open := @(existing% Hilbert16.MixedLayers.mlb_smallAnalytic_of_open from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev coefficient_at := @(existing% Hilbert16.MixedLayers.sep_analyticAt_coeff from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev kernel_real := @(existing% Hilbert16.MixedLayers.mlb_kernel_point_real from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev clockOrdinary_eq := @(existing% Hilbert16.MixedLayers.mlb_clockOrdinary_eq from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev flag_congr := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_congr from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

def coefficientValue {E : FlagChartExtension D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (p : ℕ) (w : ComplexSpace n) : ℂ :=
  R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value w)).2
    ((Y.clock 0).value w) ((Y.clock 1).value w)

theorem coefficient_small (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) (p : ℕ) :
    (X.baseRooms.presentation ν hν).SmallAnalytic (fun y => coefficientValue X.baseData
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) p y.2) := by
  apply small_of_open _ (X.baseRooms.room_open ν)
    (zero_mem_room X (X.baseRooms.size ν) (X.baseRooms.radius_pos ν))
  intro y hy
  exact coefficient_at G X.ratio_pos (rates_pos X) (fast_rates X) word X.baseData
    (X.baseRooms.size ν) p y hy.1
    (box_mono hy.2.1 (by linarith [(mixedTreeSize G).amplitude_positive])
      (by linarith [(mixedTreeSize G).input_positive])
      (by linarith [(mixedTreeSize G).parameter_positive]))

theorem coefficient_flag (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (sign : Bool) (p : ℕ) :
    (X.baseRooms.presentation ν hν).flagEvaluation (fun y => coefficientValue X.baseData
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) p y.2) =
      flagConstant m (mixedTermFunction
        ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C) A sign p) := by
  obtain ⟨ρ, V, hρ, hV, hb, hcoef⟩ := coefficient_small X ν hν p
  have ha : AnalyticOnNhd ℂ (coefficientValue X.baseData
      (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) p) V := by
    intro w hw
    exact (hcoef (0, w) ⟨Metric.mem_ball_self hρ, hw⟩).comp
      (analyticAt_const.prod analyticAt_id)
  rw [FlagPresentation.flagEvaluation_ordinary _ hV hb ha]
  apply flag_congr
  filter_upwards [Metric.ball_mem_nhds b X.baseExtension.radius_positive] with t ht
  have hbnd : (fun j => (X.baseData.bounded j).value (complexify t)) =
      fun j => ((A.boundedArguments t j : ℝ) : ℂ) := by
    funext j
    exact (X.baseData.bounded j).real_agreement t ht
  simp only [coefficientValue, mixedTermFunction, MixedComplexRecipe.restrict]
  rw [hbnd, kernel_real C (A.boundedArguments t),
    (X.baseData.clock 0).real_agreement t ht, (X.baseData.clock 1).real_agreement t ht,
    clockOrdinary_eq, clockOrdinary_eq]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
