import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-! # Dependent flag scales are exponentials of their node logarithms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At a dependent node the complex flag scale is the exponential of its node logarithm
`∑_v c_{uv} Z_v + B_u`.

Proof sketch: `flagScales E x = flagScaleVector F (E.background (complexOrdinaryPart x))
(complexFreePart x)` (`Blueprint/FlagChartFrame.lean:142`); rewrite the left side with the fixed
point `flagScaleVector_fixed_local` (`PrefixValues.lean:2363`, `← congrFun … u`) and apply
`flagScaleStep_dependent_local` at `hu`; `nodeScaleLog` (`PrefixShifts.lean:2247`) is that
exponent (`unfold`, `rfl` or `ring_nf`). Source: `02-flags.tex:25–49`. -/
theorem flagScales_eq_exp_nodeScaleLog (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    {u : Fin m} (hu : u ∉ Set.range F.freeNode) :
    flagScales E x u = Complex.exp (nodeScaleLog E u x) := by
  have hfix := congrFun (flagScaleVector_fixed_local (F := F)
    (E.background (complexOrdinaryPart x)) (complexFreePart x)) u
  have hdep := flagScaleStep_dependent_local (F := F) (E.background (complexOrdinaryPart x))
    (complexFreePart x) (flagScaleVector F (E.background (complexOrdinaryPart x))
      (complexFreePart x)) hu
  unfold nodeScaleLog flagScales
  exact hfix.symm.trans hdep

end Hilbert16.AdditiveA
