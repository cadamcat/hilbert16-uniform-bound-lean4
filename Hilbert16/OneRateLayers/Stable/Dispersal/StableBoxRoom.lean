import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The ordinary room of the stable box

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

Complex ordinary points of the stable chart data whose complexified bounded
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
  {S : StableSpec} {N : StableFormalNormalization S}
  {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
  {E : FlagChartExtension D}

/-- Half the distance of the bounded arguments of the germ point to the
boundary of the library box (and at most a quarter of its radii): a fixed
margin for Cauchy estimates in the bounded arguments. -/
def stableBoxMargin (B : StableLibrarySize N) (A : PrimitiveFlagMap (.stable S C) D) : ℝ :=
  let w := stableBoundedArguments C (A.boundedArguments b)
  max 0 (min (min B.inputRadius B.parameterRadius / 2)
    (min (B.inputRadius - ‖w.1‖) (B.parameterRadius - ‖w.2 - complexify S.parameterCenter‖)) / 2)

/-- Ordinary points of the chart data whose bounded arguments lie in the
library box shrunk by the germ margin. -/
def stableBoxRoom (B : StableLibrarySize N) (Y : StableChartData A E) : Set (ComplexSpace n) :=
  Y.ordinaryDomain ∩
    {w | stableBoundedPointAt Y w ∈ stableBoundedBox S
      (B.inputRadius - stableBoxMargin B A) (B.parameterRadius - stableBoxMargin B A)}

/-- The minimal side weight of the stable plans: large against the ratio
coefficients of the clock, so that side dominance of the leading node makes the
real part of the clock comparable to that of `A₀ Z_i`.
Source: `07-regular.tex:449–455`; `02-flags.tex:581–634`. -/
def stablePlanSideWeight (A : PrimitiveFlagMap (.stable S C) D) : ℝ :=
  2 + 4 * ∑ l, |stableRatioCoeff A l|

/-- The side weight needed by the small arguments of the stable presentation:
for each argument, large against the ratios of its shift exponent to the
exponent of its first index. Source: `07-regular.tex:449–497`;
`02-flags.tex:581–634`. -/
def stablePresentationSideWeight (A : PrimitiveFlagMap (.stable S C) D) : ℝ :=
  ∑ t : Fin (m + 3), if h : flagFirstIndex (stableExponent A t) < m then
    2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (stableExponent A t), h⟩ then 0
      else stableExponent A t l / stableExponent A t ⟨flagFirstIndex (stableExponent A t), h⟩|
  else 0

theorem stablePresentationSideWeight_nonneg (A : PrimitiveFlagMap (.stable S C) D) :
    0 ≤ stablePresentationSideWeight A := by
  unfold stablePresentationSideWeight
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem le_stablePresentationSideWeight (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3))
    (h : flagFirstIndex (stableExponent A t) < m) :
    2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (stableExponent A t), h⟩ then 0
      else stableExponent A t l / stableExponent A t ⟨flagFirstIndex (stableExponent A t), h⟩| ≤
      stablePresentationSideWeight A := by
  unfold stablePresentationSideWeight
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun t _ => ?_) (Finset.mem_univ t))
  · rw [dif_pos h]
  · split_ifs
    · positivity
    · exact le_rfl

theorem stablePlanSideWeight_nonneg (A : PrimitiveFlagMap (.stable S C) D) :
    0 ≤ stablePlanSideWeight A := by
  unfold stablePlanSideWeight
  positivity

end Hilbert16.OneRateLayers
