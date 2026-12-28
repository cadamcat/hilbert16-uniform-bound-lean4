import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
/-!
# Analyticity of a prepared factor along its state coordinate

At a fixed parameter and profile, the factor is the real value of the
bounded holomorphic field on an affine embedding of the chart state. That
reading is analytic at any state whose complexified arguments lie in the
field domain.
Source: 09-subdivision.tex:365–401; 10-terminal.tex:197–214.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {a r : ℕ}

/-- The one-coordinate state reading of a prepared factor is analytic at a
state whose complexified arguments lie in the factor domain. -/
theorem analyticAt_factor_state_slice
    (f : ScalarFactor a r) (p : Space a) (Y : Space r) (z : ℝ)
    (hmem : complexify (f.arguments p Y z) ∈ f.field.domain) :
    AnalyticAt ℝ (fun x : Space 1 => f.value p Y (x 0)) (fun _ => z) := by
  have hembed :
      AnalyticAt ℝ (fun x : Space 1 => f.arguments p Y (x 0)) (fun _ => z) := by
    apply AnalyticAt.pi
    intro j
    unfold ScalarFactor.arguments
    refine Fin.addCases (fun _i => ?_) (fun _i => ?_) j
    · simp only [Fin.append_left]
      exact analyticAt_const
    · simp only [Fin.append_right]
      let π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      exact π.analyticAt _
  have hreal := Hilbert16.ScalarSubdivision.boundedField_realValue_analytic
    f.field (f.arguments p Y z) hmem
  have hslice : (fun x : Space 1 => f.value p Y (x 0)) =
      f.field.realValue ∘ fun x : Space 1 => f.arguments p Y (x 0) := by
    funext x
    rfl
  rw [hslice]
  exact AnalyticAt.comp (g := f.field.realValue)
    (f := fun x : Space 1 => f.arguments p Y (x 0)) (x := fun _ => z) hreal hembed

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.analyticAt_factor_state_slice
