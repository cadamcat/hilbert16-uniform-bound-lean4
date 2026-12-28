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
import Hilbert16.OneRateLayers.Pending.LayerRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The room of a stable presentation is open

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

private lemma ordinaryDomain_isOpen {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : IsOpen Y.ordinaryDomain :=
  (E.domain_open.inter Y.clock.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

private lemma ordinaryDomain_subset_clock {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : Y.ordinaryDomain ⊆ Y.clock.domain := by
  intro w hw
  exact mem_of_mem_inter_right (mem_of_mem_inter_left hw)

private lemma ordinaryDomain_subset_bounded {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (j : Fin a) : Y.ordinaryDomain ⊆ (Y.bounded j).domain := by
  intro w hw
  exact (mem_iInter.mp (mem_of_mem_inter_right hw)) j

private lemma continuous_stableComplexLayout : Continuous (stableComplexLayout C) := by
  unfold stableComplexLayout
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).smul continuous_const

private lemma continuousOn_stableBoundedPointAt {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : ContinuousOn (stableBoundedPointAt Y) Y.ordinaryDomain := by
  have hvalues : ContinuousOn (fun w : ComplexSpace n => fun j => (Y.bounded j).value w)
      Y.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact ((Y.bounded j).analytic.continuousOn).mono (ordinaryDomain_subset_bounded Y j)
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
        (fun _ hy => ordinaryDomain_subset_clock Y hy))).mul
      ((continuous_apply (2 : Fin (m + 3))).comp_continuousOn' continuousOn_fst)

/- Proof sketch. `stableRoom Y = {y | y.2 ∈ Y.ordinaryDomain} ∩ g ⁻¹' (box × ball 0 (1/4))` where
`g y = (stableBoundedPointAt Y y.2, stableTheta Y y)` is continuous on the open set
`{y | y.2 ∈ Y.ordinaryDomain}` (`isOpen_stableChartData_ordinaryDomain`, continuity of `Prod.snd`): the
bounded point is a linear combination (`stableComplexLayout`) of `(Y.bounded j).value`, continuous on
`(Y.bounded j).domain`; `stableTheta` is a polynomial in `y.1` and `Y.clock.value y.2`. The box
`stableBoundedBox` is open (finite intersection of strict norm inequalities). Conclude with
`ContinuousOn.isOpen_inter_preimage`. -/
/-- The room of the stable presentation is open. Source: `07-regular.tex:459–466`. -/
theorem isOpen_stableRoom {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) :
    IsOpen (stableRoom (B := B) Y) := by
  let s : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) := Prod.snd ⁻¹' Y.ordinaryDomain
  have hs : IsOpen s :=
    continuous_snd.isOpen_preimage Y.ordinaryDomain (ordinaryDomain_isOpen Y)
  have hbp : ContinuousOn (fun y => stableBoundedPointAt Y y.2) s :=
    (continuousOn_stableBoundedPointAt Y).comp' continuousOn_snd fun _ hy => hy
  have hpair : ContinuousOn (fun y => (stableBoundedPointAt Y y.2, stableTheta Y y)) s :=
    hbp.prodMk (continuousOn_stableTheta Y)
  have htarget : IsOpen
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ×ˢ
        {z : ℂ | ‖z‖ < 1 / 4}) :=
    (isOpen_stableBoundedBox S (2 * B.inputRadius)
      (2 * B.parameterRadius)).prod (isOpen_lt continuous_norm continuous_const)
  exact hpair.isOpen_inter_preimage hs htarget

end Hilbert16.OneRateLayers
