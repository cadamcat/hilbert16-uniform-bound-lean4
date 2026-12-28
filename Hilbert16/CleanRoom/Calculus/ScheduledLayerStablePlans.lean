import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.CleanRoom.Calculus.AngularLayerPlannedPrecision
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.AngularStablePlannedPrecision
import Hilbert16.CleanRoom.Calculus.LayerChartTraceBounds
import Hilbert16.CleanRoom.Calculus.ScheduledReadyChart
import Hilbert16.CleanRoom.Calculus.StableChartLeaf
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite source classes of layer and stable calls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- Only the chosen finite set of working labels is used to set
the source precision of the layer call.
Source: `04-calculus.tex:34–77,95–127`; `07-regular.tex:511–526`. -/
theorem layer_measuredReadyPlans {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    MeasuredReadyPlans (layerChartExtension A) (layerCore X C fit A word) (layerRequestPlan X C fit A word) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro labels _
  obtain ⟨precision, positive, serve⟩ := layer_plannedBounds_atLabels X C fit A word labels
  refine ⟨precision, positive, fun Rq limited _ => ⟨precision, 1, le_rfl, ?_⟩⟩
  intro O refines ι tests _ rooms seed
  obtain ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    serve Rq limited O refines tests rooms seed
  exact ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control,
    fun i u after ready _ =>
      safe i u (((tests.test i).path_backstep.trans_eq (tests.test i).geometry_backstep.symm).trans_lt after) ready⟩

/-- Stable calls keep their finite-label rate for the entire controlled
family, including the prescribed backward strip.
Source: `04-calculus.tex:34–77,95–127`; `07-regular.tex:511–641`. -/
theorem stable_measuredReadyPlans {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    MeasuredReadyPlans (stableChartExtension A) (stableCore X C fit A word) (stableRequestPlan X C fit A word) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro labels _
  obtain ⟨precision, positive, serve⟩ := stable_plannedBounds_atLabels X C fit A word labels
  refine ⟨precision, positive, fun Rq limited _ => ⟨precision, 1, le_rfl, ?_⟩⟩
  intro O refines ι tests _ rooms seed
  obtain ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    serve Rq limited O refines tests rooms seed
  exact ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control,
    fun i u after ready _ =>
      safe i u (((tests.test i).path_backstep.trans_eq (tests.test i).geometry_backstep.symm).trans_lt after) ready⟩

#print axioms layer_measuredReadyPlans
#print axioms stable_measuredReadyPlans

end Hilbert16.CleanRoom.JointGrowth
