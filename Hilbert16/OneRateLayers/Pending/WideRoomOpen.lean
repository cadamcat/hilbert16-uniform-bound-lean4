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
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
/-!
# The wide room of a layer presentation is open
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private lemma ordinaryDomain_subset_clock {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) : Y.ordinaryDomain ⊆ Y.clock.domain := by
  intro w hw
  exact mem_of_mem_inter_right (mem_of_mem_inter_left hw)

private lemma ordinaryDomain_subset_bounded {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (j : Fin a) : Y.ordinaryDomain ⊆ (Y.bounded j).domain := by
  intro w hw
  exact (mem_iInter.mp (mem_of_mem_inter_right hw)) j

private lemma layerBoundedBox_isOpen (S : LayerSpec)
    (amplitude inputRadius parameterRadius : ℝ) :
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

private lemma continuous_layerComplexLayout : Continuous (layerComplexLayout C) := by
  unfold layerComplexLayout
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).smul continuous_const

private lemma continuousOn_layerBoundedPointAt {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) : ContinuousOn (layerBoundedPointAt Y) Y.ordinaryDomain := by
  have hvalues : ContinuousOn (fun w : ComplexSpace n => fun j => (Y.bounded j).value w)
      Y.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact ((Y.bounded j).analytic.continuousOn).mono (ordinaryDomain_subset_bounded Y j)
  unfold layerBoundedPointAt
  exact continuous_snd.comp_continuousOn'
    (continuous_layerComplexLayout.comp_continuousOn' hvalues)

private lemma continuousOn_layerTheta {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) :
    ContinuousOn (layerTheta Y)
      (Prod.snd ⁻¹' Y.ordinaryDomain : Set ((Fin (m + 3) → ℂ) × ComplexSpace n)) := by
  unfold layerTheta
  refine (continuousOn_finsetSum Finset.univ fun l _ => ?_).add ?_
  · exact continuousOn_const.mul
      ((continuous_apply (layerRatioIndex l)).comp_continuousOn' continuousOn_fst)
  · exact (((Y.clock.analytic.continuousOn).comp' continuousOn_snd
        (fun _ hy => ordinaryDomain_subset_clock Y hy))).mul
      ((continuous_apply (2 : Fin (m + 3))).comp_continuousOn' continuousOn_fst)

/- Proof sketch. As `isOpen_layerRoom` (Pending/LayerRoomOpen.lean) with `1/2` in place of `1/4`: `layerWideRoom Y = {y | y.2 ∈ Y.ordinaryDomain} ∩ g ⁻¹' (box × ball 0 (1/2))` with `g y = (layerBoundedPointAt Y y.2, layerTheta Y y)` continuous on the open set `{y | y.2 ∈ Y.ordinaryDomain}` (`isOpen_layerChartData_ordinaryDomain`); the box is open; `ContinuousOn.isOpen_inter_preimage`. -/
/-- The wide room of the layer presentation is open. Source: `07-regular.tex:459–466`. -/
theorem isOpen_layerWideRoom {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    IsOpen (layerWideRoom (B := B) Y) := by
  let s : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) := Prod.snd ⁻¹' Y.ordinaryDomain
  have hs : IsOpen s :=
    continuous_snd.isOpen_preimage Y.ordinaryDomain
      (isOpen_layerChartData_ordinaryDomain Y)
  have hbp : ContinuousOn (fun y => layerBoundedPointAt Y y.2) s :=
    (continuousOn_layerBoundedPointAt Y).comp' continuousOn_snd fun _ hy => hy
  have hpair : ContinuousOn (fun y => (layerBoundedPointAt Y y.2, layerTheta Y y)) s :=
    hbp.prodMk (continuousOn_layerTheta Y)
  have htarget : IsOpen
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) ×ˢ
        {z : ℂ | ‖z‖ < 1 / 2}) :=
    (layerBoundedBox_isOpen S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)).prod (isOpen_lt continuous_norm continuous_const)
  exact hpair.isOpen_inter_preimage hs htarget

end Hilbert16.OneRateLayers
