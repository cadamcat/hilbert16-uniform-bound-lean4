import Mathlib.Algebra.GroupWithZero.Units.Basic
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
/-!
# Definable reciprocals on nonvanishing domains

The graph of the reciprocal of a nonvanishing definable scalar function
is described by the definable product relation with value one.
-/

namespace Hilbert16.Preparation

/-- The reciprocal of a nonvanishing definable scalar function is definable. -/
theorem GloballySubanalyticOn.inv_of_ne_zero {n : ℕ}
    {D : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn D f) (hD : GloballySubanalytic D)
    (hne : ∀ x ∈ D, f x ≠ 0) :
    GloballySubanalyticOn D (fun x => (f x)⁻¹) := by
  let E : Set (Space (n + 1)) := {z | Fin.init z ∈ D}
  have hE : GloballySubanalytic E := hD.coordinatePreimage Fin.castSucc
  have hflift : GloballySubanalyticOn E (fun z => f (Fin.init z)) :=
    hf.coordinatePreimage Fin.castSucc
  have hproduct := (hflift.mul
    (GloballySubanalyticOn.coordinate hE (Fin.last n)) hE).eq_const (1 : ℝ)
  change GloballySubanalytic {z : Space (n + 1) |
    Fin.init z ∈ D ∧ z (Fin.last n) = (f (Fin.init z))⁻¹}
  convert hproduct using 1
  ext z
  change (Fin.init z ∈ D ∧ z (Fin.last n) = (f (Fin.init z))⁻¹) ↔
    (Fin.init z ∈ D ∧ f (Fin.init z) * z (Fin.last n) = 1)
  apply and_congr_right
  intro hz
  rw [← mul_eq_one_iff_eq_inv₀ (hne _ hz), mul_comm]

end Hilbert16.Preparation
