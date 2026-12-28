import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# The separated recipe as a complex recipe

Source: `08-mixed.tex:468–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The separated recipe as a complex recipe: coefficients are tree sums at the complexified
coefficient point, constant in the clock remainders; numbered as `mixedSeparatedRecipe`. -/
def mixedSeparatedComplexRecipe (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    MixedComplexRecipe S := by
  classical
  exact
  { coefficient := fun p =>
      if h : ∃ i, mixedSeparatedNumbering S c₀ i = p then
        match h.choose with
        | none => fun x _ _ => x.2.2.1
        | some ⟨ν, B, l, e⟩ => fun x _ _ => mixedTreeSeparatedSum c₀ (ν : ℝ) B l e x
      else fun _ _ _ => 0
    monomial := fun p =>
      if h : ∃ i, mixedSeparatedNumbering S c₀ i = p then mixedSeparatedMonomial c₀ h.choose
      else mixedSeparatedMonomial (S := S) c₀ none }

/-- The charge-`ν` function of a complex recipe at a passage point `((L, W), x)` for separated clocks: its terms of
charge `ν` without second-clock powers, `coef(x, 0, 0) e^{-rate₀ L - rate₁ W} L^c L^{-d} H^s H^{-u}` with `H = W - c₀ L`
(the separated coefficients do not depend on the clock remainders). -/
def mixedSepChargeFunction {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ := by
  classical
  exact ∑' p : ℕ, if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 then
    R.coefficient p q.2 0 0 *
      Complex.exp (-((R.monomial p).rate 0 : ℂ) * q.1.1 - ((R.monomial p).rate 1 : ℂ) * q.1.2) *
      q.1.1 ^ (R.monomial p).clockPower 0 * q.1.1⁻¹ ^ (R.monomial p).inversePower 0 *
      (q.1.2 - (c₀ : ℂ) * q.1.1) ^ (R.monomial p).detuningPower *
      (q.1.2 - (c₀ : ℂ) * q.1.1)⁻¹ ^ (R.monomial p).inverseDetuningPower
    else 0

end Hilbert16.MixedLayers
