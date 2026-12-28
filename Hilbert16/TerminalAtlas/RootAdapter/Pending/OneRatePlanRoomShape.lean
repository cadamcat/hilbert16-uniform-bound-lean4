import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Ordinary coefficient domains of one-rate plans

The working room of each one-rate plan lies in the coefficient domains
of its full initial source request.
Source: `03-separation.tex:91–112`, `04-calculus.tex:34–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The selected layer working room lies in the coefficient domains
used by the full initial source plan. -/
theorem layerRequestPlan_ordinary_inside_initialSource {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R}
    {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (request : PacketRequest m n k b) :
    ((layerRequestPlan X C fit A word) request).working.ordinary.larger ⊆
      layerPlanRoom X C fit A word (buildInitialSourcePlan (layerCore X C fit A word) request).working := by
  let P := (buildInitialSourcePlan (layerCore X C fit A word) request).toPlannedPacketRequest
  exact fitPlanRoom_inside P (layerPlanRoom X C fit A word P.working)
    (isOpen_layerPlanRoom X C fit A word P.working) (germ_mem_layerPlanRoom X C fit A word P.working)

/-- The selected stable working room lies in the coefficient domains
used by the full initial source plan. -/
theorem stableRequestPlan_ordinary_inside_initialSource {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (request : PacketRequest m n k b) :
    ((stableRequestPlan X C fit A word) request).working.ordinary.larger ⊆
      stablePlanRoom X C fit A word (buildInitialSourcePlan (stableCore X C fit A word) request).working := by
  let P := (buildInitialSourcePlan (stableCore X C fit A word) request).toPlannedPacketRequest
  exact fitPlanRoom_inside P (stablePlanRoom X C fit A word P.working)
    (isOpen_stablePlanRoom X C fit A word P.working) (germ_mem_stablePlanRoom X C fit A word P.working)

#print axioms layerRequestPlan_ordinary_inside_initialSource
#print axioms stableRequestPlan_ordinary_inside_initialSource

end Hilbert16.OneRateLayers
