import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LayerCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Exact real field identities of local additive normalization

The normalized field retains the original analytic forcing, including both
signed endpoint profiles and the local implicit speed coefficient.
Source: 10-terminal.tex:521–555,936–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable (S : AdditiveBSpec)

/-- The bounded holomorphic field restricts to the exact original real
forcing, on its full independent analytic room. -/
theorem field_realValue (reference : ℝ) (x : Args S ℝ)
    (hx : complexify x ∈ (field S reference).domain) :
    (field S reference).realValue x =
      (boundedActionTime (realTimeArgument S x).1 (realTimeArgument S x).2 /
        (boundedActionTime (realTimeArgument S x).1 (realTimeArgument S x).2 + control S x 0)) *
      S.field.realValue (realSource S reference x) := by
  change (value S reference (complexify x)).re = _
  rw [value_eq S reference hx.1, rawValue, timeArgument_real,
    speed_real _ (realTimeArgument_mem S x hx.1.1).1, source_real S reference x hx.1.1]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Reordering the independent arguments preserves the exact real field. -/
theorem layerField_realValue (reference : ℝ) (x : LayerArgs S ℝ) :
    (layerField S reference).realValue x = (field S reference).realValue (toSlow S x) := by
  change ((field S reference).value (toSlow S (complexify x))).re =
    ((field S reference).value (complexify (toSlow S x))).re
  rw [toSlow_real]

/-- The ordinary parameter block retains its full independent copies in
both coordinate orders. -/
theorem toSlow_layerPack_normal (t z : ℝ) (E : Space S.left.count) (H : Space S.right.count)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ M : ℝ) :
    toSlow S (layerPack S t E H z (normalCenter S χ η δ M)) = pack S t z E H χ η δ M := by
  rw [toSlow_layerPack]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
