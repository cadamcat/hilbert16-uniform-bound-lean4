import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
/-! # Numerical column controls in request plans -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Changing the Taylor order, backstep, safe-interval length and entering-collar window in the input
request changes the corresponding working controls, with Taylor order reserved to at least one.
The other plan choices ignore these four input controls. Record reduction and proof
irrelevance give the equality, without analytic estimates.
Source: `03-separation.tex:91–112,159–172`; `04-calculus.tex:46–77,101–127`. -/
theorem layerRequestPlan_columnControls (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) :
    (layerRequestPlan X C hC A word { R' with
      taylorOrder := O.taylorOrder
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive
      backstep := O.backstep
      backstep_positive := O.backstep_positive }).working =
    { (layerRequestPlan X C hC A word R').working with
      taylorOrder := max O.taylorOrder 1
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive
      backstep := O.backstep
      backstep_positive := O.backstep_positive } := by
  rfl

end Hilbert16.OneRateLayers
