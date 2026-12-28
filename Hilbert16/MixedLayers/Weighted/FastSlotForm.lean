import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# The slot form of a mixed monomial

After the ratio transition the fast-damping presentation values are series in the shared small arguments. A mixed
monomial `e^{-r₀ L - r₁ W} L^{a₀} W^{a₁} L^{-b₀} W^{-b₁}` of the endpoint recipe (slope and detuning powers zero) is
written in them: with `j := a₀ + a₁ - b₀ - b₁`, `L^{a₀ - b₀} W^{a₁ - b₁} = L^j h^{b₁ - a₁}` (`h = L / W`, the inverse
retained ratio); `e^{-r₀ L} L^j = D^{r₀/ω - j} (L D)^j` for `j ≥ 0` and `D^{r₀/ω} (1/L)^{-j}` for `j < 0`, with
`1/L = Z_n⁻¹ / (a_n (1 + θ_L))` (the inverse leading slot of the other clock); `e^{-r₁ W}` is the charge argument,
absent at `r₁ = 0`. The flag evaluation of the slot form is the flag array of the monomial.

Source: `08-mixed.tex:105–127,1009–1022,1166–1175`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D}

/-- The power of `L` of a mixed monomial after its powers of `W` are written as powers of `h = L / W`:
`a₀ + a₁ - b₀ - b₁`. -/
def mixedMonomialClockExcess (M : MixedMonomial) : ℤ :=
  (M.clockPower 0 : ℤ) + M.clockPower 1 - M.inversePower 0 - M.inversePower 1

/-- The slot form of a mixed monomial at the small arguments `y` of the fast presentations (slope and detuning powers
are not read). Source: `08-mixed.tex:105–127,1009–1022,1166–1175`. -/
def fastMonomialSlotForm (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (M : MixedMonomial)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  (if M.rate 1 = 0 then 1 else fastSlotAt g y.1 .charge trivial) *
    fastSlotAt g y.1 .shift trivial ^
      (⌊M.rate 0 / (fastOmega S : ℝ)⌋₊ - (mixedMonomialClockExcess M).toNat) *
    fastLDValue g y.1 ^ (mixedMonomialClockExcess M).toNat *
    (fastSlotAt g y.1 (.leadInverse 0) trivial /
      ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t))) ^
        (-mixedMonomialClockExcess M).toNat *
    ((fastPoleRatio g E).value y)⁻¹ ^ (M.inversePower 1 - M.clockPower 1)

/-- The selection of the terms of the word jet of the endpoint recipe that a presentation of charge `r` truncated at
inverse-ratio degree `Q` carries: term `q` of the jet along a word of length `len` comes from the recipe term numbered
`q / 11 ^ len` (`mixedRecipeDerivative` numbers the pieces of term `p` by `11 p + k`); it is selected when that recipe index
has charge `r` and inverse-slope degree below `Q`. Source: `08-mixed.tex:1166–1183,1366–1408`. -/
def FastRecipeJetSelected (r Q len q : ℕ) : Prop :=
  ∃ t : MixedFastRecipeIndex, mixedFastRecipeNumbering t = q / 11 ^ len ∧ t.1 = r ∧ t.2.2.2 < Q

end Hilbert16.MixedLayers
