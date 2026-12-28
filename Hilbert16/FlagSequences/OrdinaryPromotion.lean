import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.PromotionSaturation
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

/-- Promote one signed vanishing ordinary coordinate, preserving every old
free node and every other ordinary slot, without increasing ordinary dimension.
Source: 02-flags.tex:159–188. -/
theorem ordinary_promotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : Saturated A.sequence)
    (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    Nonempty (OrdinaryPromotion A coordinate sign) := by
  obtain ⟨E, D, hD, hfree, hdimension⟩ :=
    saturated_ordinary_promotion_data A hA coordinate sign hzero hsign
  exact ⟨ordinaryPromotionOfSaturatedExtension E D hD hfree hdimension sign hsign⟩

#print axioms ordinaryPromotionOfSaturatedExtension
#print axioms ordinary_promotion

end Hilbert16.FlagSequences

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology

/-- Exact ordinary promotion preserving old free scales and the selected
height invariant. Source: 02-flags.tex:17–23,159–188. -/
theorem flag_ordinary_promotion_proof {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : Saturated A.sequence)
    (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    Nonempty (OrdinaryPromotion A coordinate sign) :=
  Hilbert16.FlagSequences.ordinary_promotion A hA coordinate sign hzero hsign

#print axioms flag_ordinary_promotion_proof

end Hilbert16.Blueprint.Packages
