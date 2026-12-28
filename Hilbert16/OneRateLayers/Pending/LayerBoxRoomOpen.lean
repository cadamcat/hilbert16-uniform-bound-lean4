import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The layer box room is open
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
  {E : FlagChartExtension D}

private theorem isOpen_layerBoundedBox' (S : LayerSpec) (amplitude inputRadius parameterRadius : ℝ) :
    IsOpen (layerBoundedBox S amplitude inputRadius parameterRadius) := by
  have hLeft : Continuous fun w : LayerBoundedPoint S => w.1 := continuous_fst
  have hRight : Continuous fun w : LayerBoundedPoint S => w.2.1 :=
    continuous_fst.comp continuous_snd
  have hState : Continuous fun w : LayerBoundedPoint S =>
      w.2.2.1 - (S.base.stateCenter : ℂ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  have hParameters : Continuous fun w : LayerBoundedPoint S =>
      w.2.2.2 - complexify S.base.parameterCenter :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  unfold layerBoundedBox
  exact
    (isOpen_lt (continuous_norm.comp hLeft) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hRight) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp hState) continuous_const).inter
          (isOpen_lt (continuous_norm.comp hParameters) continuous_const)))

private theorem isOpen_ordinaryDomain (Y : LayerChartData A E) : IsOpen Y.ordinaryDomain := by
  unfold LayerChartData.ordinaryDomain
  exact (E.domain_open.inter Y.clock.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

private theorem continuousOn_layerBoundedPointAt (Y : LayerChartData A E) :
    ContinuousOn (layerBoundedPointAt Y) Y.ordinaryDomain := by
  have hbounded (j : Fin a) : ContinuousOn (Y.bounded j).value Y.ordinaryDomain := by
    refine (Y.bounded j).analytic.continuousOn.mono fun w hw => ?_
    unfold LayerChartData.ordinaryDomain at hw
    exact Set.mem_iInter.mp hw.2 j
  have hlayout : ContinuousOn
      (fun w => layerComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold layerComplexLayout
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (hbounded j).smul
      (continuousOn_const : ContinuousOn
        (fun _ : ComplexSpace n => layerDirection (C.layout (Pi.single j (1 : ℝ)))) Y.ordinaryDomain)
  unfold layerBoundedPointAt
  exact continuous_snd.comp_continuousOn hlayout

/- Proof sketch. `Y.ordinaryDomain` is open (`E.domain_open`, `Y.clock.domain_open`, `(Y.bounded j).domain_open`, finite intersection). On it each `(Y.bounded j).value` is continuous (`(Y.bounded j).analytic.continuousOn`), so `layerBoundedPointAt Y` (`layerComplexLayout C` is a finite sum of scalar multiples of fixed vectors, followed by `Prod.snd`) is continuous on it; `layerBoundedBox` is open (strict inequalities of continuous norms). Conclude with `ContinuousOn.isOpen_inter_preimage`. -/
/-- The layer box room is open. -/
theorem isOpen_layerBoxRoom (B : LayerLibrarySize N) (Y : LayerChartData A E) :
    IsOpen (layerBoxRoom B Y) := by
  unfold layerBoxRoom
  refine (continuousOn_layerBoundedPointAt Y).isOpen_inter_preimage
    (isOpen_ordinaryDomain Y)
    (isOpen_layerBoundedBox' S _ _ _)

end Hilbert16.OneRateLayers
