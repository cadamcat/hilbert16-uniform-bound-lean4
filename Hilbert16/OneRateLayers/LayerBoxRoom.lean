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
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The ordinary room of the layer box

Complex ordinary points of the layer chart data whose complexified bounded
arguments lie in the library box shrunk by a fixed margin. The bounded
arguments of the germ point lie strictly inside the library box, so this room is
an open neighbourhood of the germ point, and fixed Cauchy disks in the bounded
arguments about its points stay in the library box.

Source: `07-regular.tex:62–136,433–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
  {E : FlagChartExtension D}

/-- Half the distance of the bounded arguments of the germ point to the
boundary of the library box (and at most a quarter of its radii): a fixed
margin for Cauchy estimates in the bounded arguments. -/
def layerBoxMargin (B : LayerLibrarySize N) (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  let w := layerBoundedArguments C (A.boundedArguments b)
  max 0 (min (min B.amplitude (min B.inputRadius B.parameterRadius) / 2)
    (min (min (B.amplitude - ‖w.1‖) (B.amplitude - ‖w.2.1‖))
      (min (B.inputRadius - ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖)
        (B.parameterRadius - ‖w.2.2.2 - complexify S.base.parameterCenter‖))) / 2)

/-- Ordinary points of the chart data whose bounded arguments lie in the
library box shrunk by the germ margin. -/
def layerBoxRoom (B : LayerLibrarySize N) (Y : LayerChartData A E) : Set (ComplexSpace n) :=
  Y.ordinaryDomain ∩
    {w | layerBoundedPointAt Y w ∈ layerBoundedBox S (B.amplitude - layerBoxMargin B A)
      (B.inputRadius - layerBoxMargin B A) (B.parameterRadius - layerBoxMargin B A)}

/-- The minimal side weight of the layer plans: large against the ratio
coefficients of the clock, so that side dominance of the leading node makes the
real part of the clock comparable to that of `A₀ Z_i`.
Source: `07-regular.tex:449–455`; `02-flags.tex:581–634`. -/
def layerPlanSideWeight (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  2 + 4 * ∑ l, |layerRatioCoeff A l|

/-- The side weight needed by the small arguments of the layer presentation:
for each argument, large against the ratios of its shift exponent to the
exponent of its first index. Source: `07-regular.tex:449–497`;
`02-flags.tex:581–634`. -/
def layerPresentationSideWeight (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  ∑ t : Fin (m + 3), if h : flagFirstIndex (layerExponent A t) < m then
    2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (layerExponent A t), h⟩ then 0
      else layerExponent A t l / layerExponent A t ⟨flagFirstIndex (layerExponent A t), h⟩|
  else 0

theorem layerPresentationSideWeight_nonneg (A : PrimitiveFlagMap (.layer S C) D) :
    0 ≤ layerPresentationSideWeight A := by
  unfold layerPresentationSideWeight
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem le_layerPresentationSideWeight (A : PrimitiveFlagMap (.layer S C) D) (t : Fin (m + 3))
    (h : flagFirstIndex (layerExponent A t) < m) :
    2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (layerExponent A t), h⟩ then 0
      else layerExponent A t l / layerExponent A t ⟨flagFirstIndex (layerExponent A t), h⟩| ≤
      layerPresentationSideWeight A := by
  unfold layerPresentationSideWeight
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun t _ => ?_) (Finset.mem_univ t))
  · rw [dif_pos h]
  · split_ifs
    · positivity
    · exact le_rfl

theorem layerPlanSideWeight_nonneg (A : PrimitiveFlagMap (.layer S C) D) :
    0 ≤ layerPlanSideWeight A := by
  unfold layerPlanSideWeight
  positivity

end Hilbert16.OneRateLayers
