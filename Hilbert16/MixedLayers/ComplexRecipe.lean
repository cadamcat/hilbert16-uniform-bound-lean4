import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Complex recipes and their flag values

A complex recipe has coefficients holomorphic in the complex coefficient point
and in the complex ordinary parts of the two clocks; its ambient derivatives are
taken in the complexified layout directions, and its restriction to real
arguments is a terminal recipe. At one main charge `ν` of rate `(ν, 0)` its terms
are a flag presentation value in the arguments `Q_p = Z_i^p e^{-νL}`, `h₀` and the
ratio slots: `L^c L^{-d} e^{-νL}` is `(A_L (1+Θ))^{c-d} Q_{c-d}` for `d ≤ c` and
`Q_0 (h₀ (1+Θ)⁻¹)^{d-c}` otherwise. Terms of rate `(ν₀, ν₁)` have charge `ν₀ + c₀ ν₁`
(`W = c₀ L + H`); at charge zero only inverse clock powers occur (one zero-cost gap at
most per tree, every event carrying a fast factor) and no `Q` enters.

Source: `08-mixed.tex:438–517,1366–1408`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- A countable family of terms with coefficients holomorphic in the complex
coefficient point and the complex ordinary parts of the two clocks. -/
structure MixedComplexRecipe (S : MixedSpec) where
  coefficient : ℕ → MixedCoefficientPoint S → ℂ → ℂ → ℂ
  monomial : ℕ → MixedMonomial

namespace MixedComplexRecipe

variable {S : MixedSpec}

/-- The derivative in a complexified ambient direction `((vL, vW), vp)`, numbered
as `mixedRecipeDerivative`. -/
def derivative (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) (R : MixedComplexRecipe S) :
    MixedComplexRecipe S where
  coefficient p := fun x oL oW =>
    if p % 11 = 0 then
      fderiv ℂ (fun y => R.coefficient (p / 11) y oL oW) x v.2 +
        v.1.1 * deriv (fun s => R.coefficient (p / 11) x s oW) oL +
        v.1.2 * deriv (fun s => R.coefficient (p / 11) x oL s) oW
    else mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11) * R.coefficient (p / 11) x oL oW
  monomial p := mixedMonomialShift (R.monomial (p / 11)) (p % 11)

/-- The complex recipe of an ambient derivative word (outermost letter last applied). -/
def jet {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) :
    List (Fin a) → MixedComplexRecipe S → MixedComplexRecipe S
  | [], R => R
  | j :: rest, R =>
      let v := C.layout (Pi.single j 1)
      derivative (mixedDirection v) v.1 v.2.1 (jet C rest R)

/-- The real recipe on both lateral sides: coefficients at the complexified kernel
point of the bounded arguments and the real ordinary parts of the clocks. -/
def restrict {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (R : MixedComplexRecipe S) :
    MixedTerminalRecipe a where
  coefficient _ p := fun xb oL oW => R.coefficient p (mixedKernelPoint C xb) (oL : ℂ) (oW : ℂ)
  monomial _ p := R.monomial p

end MixedComplexRecipe

/-- The comparable proportional recipe as a complex recipe: tree sums of weights times
the Taylor coefficients of the reduced cluster functions at the complex detuning
`o_W - c₀ o_L`, numbered as `mixedComparableRecipe`. -/
def mixedComparableComplexRecipe (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    MixedComplexRecipe S := by
  classical
  exact
  { coefficient := fun p =>
      if h : ∃ i, mixedComparableNumbering S c₀ i = p then
        match h.choose with
        | none => fun x _ _ => x.2.2.1
        | some ⟨ν, a, q⟩ => fun x oL oW => mixedTreeClusterSum c₀ (ν : ℝ) a q x (oW - (c₀ : ℂ) * oL)
      else fun _ _ _ => 0
    monomial := fun p =>
      if h : ∃ i, mixedComparableNumbering S c₀ i = p then mixedComparableMonomial c₀ h.choose
      else mixedComparableMonomial (S := S) c₀ none }

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- The clock part of a monomial of charge `ν` in the charge-`ν` arguments:
`(A_L (1+Θ))^{c-d} Q_{c-d}` if `d ≤ c ≤ d + P`, `Q_0 u^{d-c}` with `u = h₀ (1+Θ)⁻¹` if
`c < d`, and `0` beyond `P`; at charge zero `u^{d-c}` if `c ≤ d` and `0` otherwise. -/
def mixedClockPart {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (P : ℕ) (μ : MixedMonomial)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  if ν = 0 then
    (if μ.clockPower 0 ≤ μ.inversePower 0 then
      (y.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P y)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0)
    else 0)
  else if μ.inversePower 0 ≤ μ.clockPower 0 then
    (if h : μ.clockPower 0 - μ.inversePower 0 ≤ P then
      ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta Y P y)) ^ (μ.clockPower 0 - μ.inversePower 0) *
        y.1 ⟨μ.clockPower 0 - μ.inversePower 0, by omega⟩
    else 0)
  else y.1 ⟨0, by omega⟩ *
    (y.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P y)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0)

/-- The charge-`ν` flag value of a complex recipe: its terms of charge
`rate₀ + c₀ rate₁ = ν` without second-clock or detuning powers, with coefficients at
the complexified coefficient point and the complex clock remainders of the ordinary
input; `e^{-rate₁ W} = e^{-c₀ rate₁ L} e^{-rate₁ H}` contributes the ordinary factor
`e^{-rate₁ H}`. -/
def mixedRecipeChargeValue {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (P : ℕ) (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  exact ∑' p : ℕ, if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 ∧ (R.monomial p).detuningPower = 0 ∧
      (R.monomial p).inverseDetuningPower = 0 then
    R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2) *
      Complex.exp (-((R.monomial p).rate 1 : ℂ) * mixedDetuning Y c₀ y.2) * mixedClockPart Y ν P (R.monomial p) y
    else 0

/-- The charge-`ν` function of a complex recipe at a passage point `((L, W), x)`: its terms of
charge `ν` without second-clock or detuning powers, `coef(x, 0, H) e^{-rate₁ H} e^{-νL} L^c L^{-d}`
with `H = W - c₀ L` (the coefficients of the comparable recipe and its jets depend on the clock
remainders only through `o_W - c₀ o_L`). -/
def mixedChargeFunction (R : MixedComplexRecipe S) (c₀ ν : ℝ) (q : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ := by
  classical
  exact ∑' p : ℕ, if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 ∧ (R.monomial p).detuningPower = 0 ∧
      (R.monomial p).inverseDetuningPower = 0 then
    R.coefficient p q.2 0 (q.1.2 - (c₀ : ℂ) * q.1.1) *
      Complex.exp (-((R.monomial p).rate 1 : ℂ) * (q.1.2 - (c₀ : ℂ) * q.1.1)) *
      Complex.exp (-(ν : ℂ) * q.1.1) * q.1.1 ^ (R.monomial p).clockPower 0 * q.1.1⁻¹ ^ (R.monomial p).inversePower 0
    else 0

end Hilbert16.MixedLayers
