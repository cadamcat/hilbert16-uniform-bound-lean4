import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Restricting actual scalar charts to open definable subregions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

theorem globallySubanalytic_lt {n : ℕ} {B : Set (Hilbert16.Preparation.Space n)}
    {f g : Hilbert16.Preparation.Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hg : GloballySubanalyticOn B g) :
    GloballySubanalytic {x | x ∈ B ∧ f x < g x} := by
  have h := globallySubanalytic_definable_preimage (globallySubanalyticOn_domain hf)
    ![f, g] (fun j => by fin_cases j <;> assumption)
    (GloballySubanalytic.polynomial (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
  convert h using 1
  ext x
  simp only [mem_setOf_eq, map_sub, MvPolynomial.eval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero, sub_pos]

def restrictScalarPiece {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (U : Set (Space (a + 2))) (hsub : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) : ScalarIdentityPiece A where
  region := U
  region_fiber_open := hopen
  region_definable := hdef
  coordinate := P.coordinate
  coordinate_analytic p z hz := P.coordinate_analytic p z (hsub hz)
  coordinate_definable j := globallySubanalyticOn_mono (P.coordinate_definable j) hdef hsub
  chart_regular p z hz := P.chart_regular p z (hsub hz)
  chart_injective p z hz w hw h := P.chart_injective p (hsub hz) (hsub hw) h
  positive_clock x hx := P.positive_clock x (hsub hx)
  scalar := P.scalar
  clockVelocity := P.clockVelocity
  clock_velocity p z hz := P.clock_velocity p z (hsub hz)
  clock_nonzero x hx := P.clock_nonzero x (hsub hx)
  field_identity p z hz := P.field_identity p z (hsub hz)

#print axioms globallySubanalytic_lt
#print axioms restrictScalarPiece

end Hilbert16.ScalarSubdivision
