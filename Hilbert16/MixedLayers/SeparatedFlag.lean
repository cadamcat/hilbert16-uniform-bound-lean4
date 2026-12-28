import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsAnalyticOnNhdMixedSepFactor
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsMixedSepExponentPositive
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
/-!
# Rooms and presentations of separated comparable passages

The room of the charge-`ν` presentation: ordinary input in the chart data, coefficient point in the
`5/4` tree box, `|Θ_L|, |Θ_H| < 1/4` and `|δ|, |h₀|` below the inverse-clock radius; the wide room
doubles the bounds. Room data provide, for every charge, the clock slots `(B, a, τ)` that the terms of
the recipe need, the radius, holomorphy of the charge values on the rooms and their bound on the wide
rooms.

Source: `08-mixed.tex:468–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- The room of the separated charge presentation with `Q` clock slots. -/
def mixedSepRoom (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (Q : ℕ) (ρ : ℝ) : Set ((Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude) (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius) ∧
    ‖mixedSepThetaL Y Q y‖ < 1 / 4 ∧ ‖mixedSepThetaH Y c₀ Q y‖ < 1 / 4 ∧ ‖mixedSepDelta Y c₀ Q y‖ < ρ ∧
    ‖y.1 ⟨Q, by omega⟩‖ < ρ}

/-- The wide room of the separated charge presentation: doubled bounds. -/
def mixedSepWideRoom (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (c₀ : ℝ) (Q : ℕ) (ρ : ℝ) : Set ((Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧
    (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) ∧
    ‖mixedSepThetaL Y Q y‖ < 1 / 2 ∧ ‖mixedSepThetaH Y c₀ Q y‖ < 1 / 2 ∧ ‖mixedSepDelta Y c₀ Q y‖ < 2 * ρ ∧
    ‖y.1 ⟨Q, by omega⟩‖ < 2 * ρ}

/-- Room data of the separated charge presentations of a complex recipe. -/
structure MixedSepChargeRooms (G : MixedTreeCoefficients S) {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (R : MixedComplexRecipe S) (c₀ : ℝ) where
  size : ℝ → ℕ
  dec : (ν : ℝ) → Fin (size ν) → ℚ × ℕ × ℕ
  enc : (ν : ℝ) → ℚ × ℕ × ℕ → Option (Fin (size ν))
  enc_dec : ∀ ν j, enc ν (dec ν j) = some j
  dec_enc : ∀ ν x j, enc ν x = some j → dec ν j = x
  radius : ℝ → ℝ
  radius_pos : ∀ ν, 0 < radius ν
  room_open : ∀ ν, IsOpen (mixedSepRoom G Y c₀ (size ν) (radius ν))
  analytic : ∀ ν, 0 ≤ ν →
    AnalyticOnNhd ℂ (mixedSepChargeValue Y R c₀ ν (size ν) (enc ν)) (mixedSepRoom G Y c₀ (size ν) (radius ν))
  wide_open : ∀ ν, IsOpen (mixedSepWideRoom G Y c₀ (size ν) (radius ν))
  wide_analytic : ∀ ν, 0 ≤ ν →
    AnalyticOnNhd ℂ (mixedSepChargeValue Y R c₀ ν (size ν) (enc ν)) (mixedSepWideRoom G Y c₀ (size ν) (radius ν))
  wide_bounded : ∀ ν, 0 ≤ ν → ∃ M : ℝ, ∀ y ∈ mixedSepWideRoom G Y c₀ (size ν) (radius ν),
    (∀ t : Fin (size ν + 2 * m + 2), t.val < size ν → ‖y.1 t‖ ≤ 1) →
      ‖mixedSepChargeValue Y R c₀ ν (size ν) (enc ν) y‖ ≤ M
  enc_complete : ∀ ν p, R.coefficient p ≠ 0 → (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν →
    (R.monomial p).clockPower 1 = 0 → (R.monomial p).inversePower 1 = 0 →
    ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 ∧
      (enc ν (B, ((R.monomial p).clockPower 0 : ℤ) - (R.monomial p).inversePower 0 + (R.monomial p).detuningPower -
        (R.monomial p).inverseDetuningPower |>.toNat,
        (-(((R.monomial p).detuningPower : ℤ) - (R.monomial p).inverseDetuningPower)).toNat)).isSome
  /-- Every positive charge has at least one clock slot (a dummy triple when no term of the recipe
  needs one). Source: `08-mixed.tex:468–517`. -/
  size_pos : ∀ ν, 0 < ν → 0 < size ν
  /-- The detuning `c_W - c₀ c_L` leads strictly after the leading node of the first clock (the leading
  ratio of the two clocks is `c₀`), so it vanishes up to that node. Source: `08-mixed.tex:100–126,468–517`. -/
  detuning_lead : mixedLeadNode A < mixedDetuningNode A c₀

namespace MixedSepChargeRooms

variable {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D} {Y : MixedChartData A E}
  {R : MixedComplexRecipe S} {c₀ : ℝ}

/-- The separated presentation of a nonnegative charge. -/
def presentation (M : MixedSepChargeRooms G Y R c₀) (ν : ℝ) (hν : 0 ≤ ν) : FlagPresentation E where
  count := M.size ν + 2 * m + 2
  exponent := mixedSepExponent A c₀ ν (M.size ν) (M.dec ν)
  exponent_positive := mixedSepExponent_positive A c₀ M.detuning_lead hν (M.size ν) (M.dec ν)
  ordinaryDomain := Y.ordinaryDomain
  ordinaryDomain_open := isOpen_mixedChartData_ordinaryDomain Y
  ordinaryDomain_chart := fun _ hw => hw.1.1.1
  factor := mixedSepFactor Y c₀ ν (M.size ν) (M.dec ν)
  factor_analytic := analyticOnNhd_mixedSepFactor Y c₀ ν (M.size ν) (M.dec ν)
  room := mixedSepRoom G Y c₀ (M.size ν) (M.radius ν)
  room_open := M.room_open ν
  value := mixedSepChargeValue Y R c₀ ν (M.size ν) (M.enc ν)
  analytic := M.analytic ν hν

end MixedSepChargeRooms

end Hilbert16.MixedLayers
