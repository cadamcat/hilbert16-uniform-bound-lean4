import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Independent clock factors for separated charge terms -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

abbrev AuxiliaryPoint (S : MixedSpec) := (Fin 6 → ℂ) × MixedCoefficientPoint S

def auxiliaryMonomial (z : Fin 6 → ℂ) (μ : MixedMonomial) : ℂ :=
  Complex.exp (-(μ.rate 0 : ℂ) * z 0 - (μ.rate 1 : ℂ) * z 1) *
    z 2 ^ μ.clockPower 0 * (z 3)⁻¹ ^ μ.inversePower 0 *
    z 4 ^ μ.detuningPower * (z 5)⁻¹ ^ μ.inverseDetuningPower

def auxiliaryChargeTerm {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ)
    (p : ℕ) (q : AuxiliaryPoint S) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν then
    R.coefficient p q.2 0 0 * auxiliaryMonomial q.1 (R.monomial p) else 0

def auxiliaryPoint {S : MixedSpec} (c₀ : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : AuxiliaryPoint S :=
  (![q.1.1, q.1.2, q.1.1, q.1.1, q.1.2 - (c₀ : ℂ) * q.1.1,
    q.1.2 - (c₀ : ℂ) * q.1.1], q.2)

theorem auxiliaryPoint_continuous {S : MixedSpec} (c₀ : ℝ) :
    Continuous (auxiliaryPoint (S := S) c₀) := by
  apply Continuous.prodMk _ continuous_snd
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [auxiliaryPoint] <;> fun_prop

theorem chargeTerm_eq_auxiliary {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : SecondClockSupported R) (c₀ ν : ℝ) (p : ℕ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    chargeTerm R c₀ ν p q = auxiliaryChargeTerm R c₀ ν p (auxiliaryPoint c₀ q) := by
  rw [chargeTerm_eq_bare hR]
  rfl

def auxiliaryClockDirection (c₀ vL vW : ℝ) (k : Fin 11) : Fin 6 → ℂ :=
  match (k : ℕ) with
  | 1 => Pi.single 0 (vL : ℂ)
  | 2 => Pi.single 2 (vL : ℂ)
  | 3 => Pi.single 3 (vL : ℂ)
  | 4 => Pi.single 4 (-(c₀ : ℂ) * (vL : ℂ))
  | 5 => Pi.single 5 (-(c₀ : ℂ) * (vL : ℂ))
  | 6 => Pi.single 1 (vW : ℂ)
  | 9 => Pi.single 4 (vW : ℂ)
  | 10 => Pi.single 5 (vW : ℂ)
  | _ => 0

def auxiliaryDirection {S : MixedSpec} (c₀ vL vW : ℝ) (vx : MixedCoefficientPoint S)
    (k : Fin 11) : AuxiliaryPoint S :=
  (auxiliaryClockDirection c₀ vL vW k, if (k : ℕ) = 0 then vx else 0)

end Hilbert16.MixedLayers.MixedSepExpansion
