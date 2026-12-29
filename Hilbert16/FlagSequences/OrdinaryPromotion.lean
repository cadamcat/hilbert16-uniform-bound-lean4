import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.PromotionSelection
import Hilbert16.FlagSequences.FreeExtensionSaturation
/-!
# Promotion of a vanishing ordinary coordinate

Initial scalar elimination and analytic substitution consume the original
ordinary slot. Protected saturation retains every old free scale, and finite
coordinate transport retains the exact signed exponential recovery formula.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Transport the initial logarithmic expansion through its actual saturated
retaining extension, with zero exponent on every newly introduced scale.
Source: 02-flags.tex:159–188. -/
def ordinaryPromotionOfSaturatedExtension {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {coordinate : Fin n}
    (E : InitialOrdinaryPromotion A coordinate) (D : RetainingExtension E.flag)
    (hD : Saturated D.flag.sequence)
    (hfree : ∀ j, j ∈ Set.range F.freeNode →
      D.oldNode (E.oldNode j) ∈ Set.range D.signature.freeNode)
    (hdimension : D.ordinaryCount ≤ n) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    OrdinaryPromotion A coordinate sign where
  toFlagExtension := composeFlagExtension E.toFlagExtension D.toFlagExtension
  saturated := hD
  old_free := by
    intro i hi
    exact hfree i hi
  ordinary_count := hdimension
  retainedOrdinary := E.retainedOrdinary.trans D.retainedOrdinary
  retained_values := by
    intro q i
    change D.flag.ordinary q ((E.retainedOrdinary.trans D.retainedOrdinary) i) =
      A.ordinary (E.subsequence (D.subsequence q)) i.val
    rw [Function.Embedding.trans_apply, D.retained_values, E.retained_values]
  exponent := extendScaleCoefficient D.oldNode E.exponent
  first := D.oldNode E.first
  first_positive := by
    change 0 < extendScaleCoefficient D.oldNode E.exponent (D.oldNode E.first)
    rw [extendScaleCoefficient_old]
    exact E.first_positive
  before_first := extendScaleCoefficient_before D.oldNode E.exponent E.first E.before_first
  residualLinear := E.residualLinear.comp (ordinaryCoordinateProjection D.retainedOrdinary)
  residualConstant := E.residualConstant
  recovery := by
    intro q
    change A.ordinary (E.subsequence (D.subsequence q)) coordinate =
      lateralSign sign * Real.exp
        (-(∑ j, extendScaleCoefficient D.oldNode E.exponent j * D.flag.sequence.scale q j) -
          ((E.residualLinear.comp (ordinaryCoordinateProjection D.retainedOrdinary))
            (D.flag.ordinary q) + E.residualConstant))
    rw [extension_coefficient_sum D.toFlagExtension, ContinuousLinearMap.comp_apply,
      retained_ordinary_projection]
    exact E.recovery sign hsign (D.subsequence q)

end Hilbert16.FlagSequences

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology

end Hilbert16.Blueprint.Packages
