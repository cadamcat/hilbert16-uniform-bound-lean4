import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# Canonical terminal coefficients of fast damping

Expand the normalized endpoint formula
`phi_out + sum_m exp(-m W) exp(m beta L) t_m,out Phi_in^m`
coefficientwise in the inverse slope. The balanced exponential contributes `L^ell beta^ell / ell!`.
Regroup the endpoint fast indices by their total endpoint decay charge before forming the terminal
recipe; bounded amplitude directions are summed in the coefficient, rather than repeated at one
formal exponent. The coefficient at inverse slope zero is defined by its punctured limit.

Source: `08-mixed.tex:918–927,1009–1137,1166–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The removable value at infinite slope, with the original function away from zero.
Source: `08-mixed.tex:1073–1137`. -/
def fastInfinityExtension (f : ℂ → ℂ) (h : ℂ) : ℂ :=
  if h = 0 then Filter.limUnder (𝓝[≠] (0 : ℂ)) (fun z => f z⁻¹) else f h⁻¹

/-- A fast coefficient of a power, computed by a finite polynomial at the requested index. -/
def fastCoefficientPower {S : MixedSpec} (f : MixedFastIndex S → ℂ) (ell : ℕ)
    (μ : MixedFastIndex S) : ℂ :=
  (finiteFastPolynomial (additiveFastDegree μ) f ^ ell).coeff (Finsupp.equivFunOnFinite.symm μ)

/-- An endpoint factor of the normalized leading expansion before inverse-slope extraction.
The graph is the `m=0, ell=0` term; positive `m` uses the balanced exponential, the output fiber
and the input coordinate with formal balanced detuning substituted.
Source: `08-mixed.tex:918–927,938–940,1009–1022`. -/
def fastEndpointFactor (S : MixedSpec) (m ell : ℕ) (μout μin : MixedFastIndex S)
    (η : ComplexSpace S.ordinaryDimension) (v c : ℂ) : ℂ := by
  classical
  let x : MixedChartParameter S := (c, 0, η)
  exact if m = 0 then
    if ell = 0 ∧ μin = 0 then fastGraph S μout x else 0
  else
    (m : ℂ) ^ ell / (ell.factorial : ℂ) *
      mixedCoefficientProduct
        (fastCoefficientPower (fun ν => fastBeta S ν x) ell)
        (fun ν => mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) x ν) μout *
      fastCoefficientPower
        (fun ν => mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S) x v ν) m μin

/-- Regrouped coefficient of endpoint decay `tau`, balanced exponential degree `ell`, homogeneous
degree `m` and inverse-slope degree `q`. All endpoint amplitude monomials remain in this coefficient.
Source: `08-mixed.tex:1009–1022,1073–1137`. -/
def fastTerminalCoefficient (S : MixedSpec) (m : ℕ) (tau : ℚ) (ell q : ℕ)
    (x : MixedCoefficientPoint S) : ℂ := by
  classical
  exact ∑' μ : MixedFastIndex S × MixedFastIndex S,
    if mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2 = tau then
      fastMonomial (Fin.append x.1 x.2.1) (fun i => μ.1 i + μ.2 i) *
        iteratedDeriv q (fastInfinityExtension
          (fastEndpointFactor S m ell μ.1 μ.2 x.2.2.2 x.2.2.1)) 0 / (q.factorial : ℂ)
    else 0

/-- A countable index of the regrouped endpoint recipe. -/
abbrev MixedFastRecipeIndex := ℕ × ℚ × ℕ × ℕ

/-- Fixed injective numbering of the endpoint recipe terms. -/
def mixedFastRecipeNumbering : MixedFastRecipeIndex → ℕ :=
  (Countable.exists_injective_nat MixedFastRecipeIndex).choose

/-- The monomial `exp(-tau L - m W) L^(ell+q) W^(-q)` of an endpoint coefficient.
Source: `08-mixed.tex:921–925,1166–1174`. -/
def mixedFastRecipeMonomial (t : MixedFastRecipeIndex) : MixedMonomial :=
  ⟨![(t.2.1 : ℝ), (t.1 : ℝ)], ![t.2.2.1 + t.2.2.2, 0], ![0, t.2.2.2], 0, 0, 0⟩

/-- The canonical fast-damping recipe, independent of flag coordinates and numerical cutoffs.
Source: `08-mixed.tex:918–927,1009–1137,1166–1183`. -/
def mixedFastRecipe {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : MixedTerminalRecipe a := by
  classical
  exact
  { coefficient := fun _ p xb _ _ =>
      if ht : ∃ t, mixedFastRecipeNumbering t = p then
        fastTerminalCoefficient S ht.choose.1 ht.choose.2.1 ht.choose.2.2.1 ht.choose.2.2.2
          (mixedKernelPoint C xb)
      else 0
    monomial := fun _ p =>
      if ht : ∃ t, mixedFastRecipeNumbering t = p then mixedFastRecipeMonomial ht.choose
      else mixedFastRecipeMonomial (0, 0, 0, 0) }

end Hilbert16.MixedLayers
