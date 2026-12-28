import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
/-! # The same analytic field in zero-slope mixed rate coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable (S : MixedSpec) (q ε : ℚ)
  (hl : ∀ j, 0 ≤ (mixedBoundaryRates S.left q ε).intercept j ∧
    ((mixedBoundaryRates S.left q ε).intercept j = 0 → 0 < (mixedBoundaryRates S.left q ε).slope j))
  (hr : ∀ j, 0 ≤ (mixedBoundaryRates S.right q ε).intercept j ∧
    ((mixedBoundaryRates S.right q ε).intercept j = 0 → 0 < (mixedBoundaryRates S.right q ε).slope j))
  (hfl : ∀ j ∈ S.left.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.left q ε).intercept j : ℝ))
  (hfr : ∀ j ∈ S.right.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.right q ε).intercept j : ℝ))

/-- A rational clock shear changes only the rate lists. The analytic
field, every independent profile and ordinary coefficient, state center,
working radii and designated fast subsets stay the same.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
def mixedBoundarySpec : MixedSpec where
  damped := false
  left := mixedBoundaryRates S.left q ε
  right := mixedBoundaryRates S.right q ε
  ordinaryDimension := S.ordinaryDimension
  field := S.field
  slopeLimit := 0
  slopeLimit_nonnegative := le_rfl
  fastLower := S.fastLower/2
  fastLower_positive := half_pos S.fastLower_positive
  damped_rates := by simp
  positive_limit_rates := by simp
  zero_limit_rates := fun _ _ => ⟨hl,hr⟩
  fast_rates := by
    constructor
    · intro j hj
      simpa [MixedRateList.rate] using hfl j hj
    · intro j hj
      simpa [MixedRateList.rate] using hfr j hj
  stateCenter := S.stateCenter
  damped_center := by simp
  stateRadius := S.stateRadius
  stateRadius_positive := S.stateRadius_positive
  parameterCenter := S.parameterCenter
  parameterRadius := S.parameterRadius
  parameterRadius_positive := S.parameterRadius_positive
  profileRadius := S.profileRadius
  profileRadius_positive := S.profileRadius_positive
  larger_room := S.larger_room
  fast_vanishing := S.fast_vanishing

end Hilbert16.RawPackets
