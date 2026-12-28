import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.WideRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The wide room of a stable presentation is open

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private lemma continuous_stableComplexLayout : Continuous (stableComplexLayout C) := by
  unfold stableComplexLayout
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).smul continuous_const

private lemma continuousOn_stableBoundedPointAt {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : ContinuousOn (stableBoundedPointAt Y) Y.ordinaryDomain := by
  have hvalues : ContinuousOn (fun w : ComplexSpace n => fun j => (Y.bounded j).value w)
      Y.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact ((Y.bounded j).analytic.continuousOn).mono
      (fun w hw => (mem_iInter.mp (mem_of_mem_inter_right hw)) j)
  unfold stableBoundedPointAt
  exact continuous_snd.comp_continuousOn'
    (continuous_stableComplexLayout.comp_continuousOn' hvalues)

private lemma continuousOn_stableTheta {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) :
    ContinuousOn (stableTheta Y)
      (Prod.snd ⁻¹' Y.ordinaryDomain : Set ((Fin (m + 3) → ℂ) × ComplexSpace n)) := by
  unfold stableTheta
  refine (continuousOn_finsetSum Finset.univ fun l _ => ?_).add ?_
  · exact continuousOn_const.mul
      ((continuous_apply (stableRatioIndex l)).comp_continuousOn' continuousOn_fst)
  · exact (((Y.clock.analytic.continuousOn).comp' continuousOn_snd
        (fun _ hy => mem_of_mem_inter_right (mem_of_mem_inter_left hy)))).mul
      ((continuous_apply (2 : Fin (m + 3))).comp_continuousOn' continuousOn_fst)

private lemma isOpen_stableBoundedBox_local (S : StableSpec) (r₁ r₂ : ℝ) :
    IsOpen (stableBoundedBox S r₁ r₂) := by
  have hState : Continuous fun w : StableBoundedPoint S => w.1 := continuous_fst
  have hParameters : Continuous fun w : StableBoundedPoint S =>
      w.2 - complexify S.parameterCenter := continuous_snd.sub continuous_const
  unfold stableBoundedBox
  exact (isOpen_lt (continuous_norm.comp hState) continuous_const).inter
    (isOpen_lt (continuous_norm.comp hParameters) continuous_const)

/- Proof sketch. As `isOpen_stableRoom` (Pending/StableRoomOpen.lean) with `1/2` in place of `1/4`: `stableWideRoom Y = {y | y.2 ∈ Y.ordinaryDomain} ∩ g ⁻¹' (box × ball 0 (1/2))` with `g y = (stableBoundedPointAt Y y.2, stableTheta Y y)` continuous on the open set `{y | y.2 ∈ Y.ordinaryDomain}` (`isOpen_stableChartData_ordinaryDomain`); the box is open; `ContinuousOn.isOpen_inter_preimage`. -/
/-- The wide room of the stable presentation is open. Source: `07-regular.tex:459–466`. -/
theorem isOpen_stableWideRoom {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) :
    IsOpen (stableWideRoom (B := B) Y) := by
  let s : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) := Prod.snd ⁻¹' Y.ordinaryDomain
  have hs : IsOpen s :=
    continuous_snd.isOpen_preimage Y.ordinaryDomain (isOpen_stableChartData_ordinaryDomain Y)
  have hbp : ContinuousOn (fun y => stableBoundedPointAt Y y.2) s :=
    (continuousOn_stableBoundedPointAt Y).comp' continuousOn_snd fun _ hy => hy
  have hpair : ContinuousOn (fun y => (stableBoundedPointAt Y y.2, stableTheta Y y)) s :=
    hbp.prodMk (continuousOn_stableTheta Y)
  have htarget : IsOpen
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ×ˢ
        {z : ℂ | ‖z‖ < 1 / 2}) :=
    (isOpen_stableBoundedBox_local S (2 * B.inputRadius)
      (2 * B.parameterRadius)).prod (isOpen_lt continuous_norm continuous_const)
  exact hpair.isOpen_inter_preimage hs htarget

end Hilbert16.OneRateLayers
