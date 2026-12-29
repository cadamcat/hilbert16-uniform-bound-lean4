import Hilbert16.Blueprint.Controls
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
/-! # Definability of the actual prepared rational profile data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem preparedParameterDatum_definable {C : Set (Space (a + 1))}
    (P : ScalarIdentityPiece A) (hC : GloballySubanalytic C) {f : Space a → ℝ}
    (hf : GloballySubanalyticOn (parameterBase C) f) :
    GloballySubanalyticOn (preparedClockRegion P C) (fun x => f (fun j => x (Fin.castAdd 2 j))) := by
  have hreg : GloballySubanalytic (preparedClockRegion P C) :=
    globallySubanalytic_definable_preimage P.region_definable (clockInput P) (clockInput_definable P) hC
  have hp := globallySubanalyticOn_polynomial_preimage hf
    (fun j => MvPolynomial.X (Fin.castAdd 2 j))
  simp only [MvPolynomial.eval_X] at hp
  exact globallySubanalyticOn_mono hp hreg (fun x hx =>
    ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩)

theorem preparedRationalSplit_domain_open {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (r : Fin (s + ((M + 1) + (q + 1))) → ℚ) :
    IsOpen {z : ComplexSpace ((s + ((M + 1) + (q + 1))) + (s + ((M + 1) + (q + 1))) + 1) |
      preparedRationalUnitArguments (statePureArgumentMap r z) ∈ E.domain} := by
  have hargs : Continuous (preparedRationalUnitArguments (s := s) (M := M) (q := q)) :=
    continuous_pi (fun _ => continuous_apply _)
  exact E.domain_open.preimage (hargs.comp
    (continuous_iff_continuousAt.mpr (fun z => (statePureArgumentMap_analytic r z).continuousAt)))

end Hilbert16.ScalarSubdivision
