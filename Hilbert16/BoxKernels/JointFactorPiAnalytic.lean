import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
/-!
# Joint factor analyticity in endpoint coordinates

The factor is analytic in profile and state jointly on the doubled factor-ball
slice. Reading the pair through endpoint coordinates (profile slots plus
the final clock slot) keeps analyticity at every slice point. This is the
joint map the moving-root linearizer consumes for the transverse setup.
Source: 09-subdivision.tex:69–76,233–254.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The joint factor map in endpoint coordinates is analytic at slice points. -/
theorem jointFactor_pi_analytic
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (w₀ : Space (N.profiles.count + 1))
    (hmem : ((fun j => w₀ j.castSucc), w₀ (Fin.last N.profiles.count)) ∈
      powerFactorSlice N p) :
    AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc) (w (Fin.last N.profiles.count))) w₀ := by
  have harg : AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.arguments p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count))) w₀ := by
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [ScalarFactor.arguments, Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simp only [Fin.append_right]
        exact (ContinuousLinearMap.proj _ : Space (N.profiles.count + 1) →L[ℝ] ℝ).analyticAt w₀
    · simp only [ScalarFactor.arguments, Fin.append_right]
      exact (ContinuousLinearMap.proj _ : Space (N.profiles.count + 1) →L[ℝ] ℝ).analyticAt w₀
  have hdom : complexify (N.factor.arguments p (fun j => w₀ j.castSucc)
      (w₀ (Fin.last N.profiles.count))) ∈ N.factor.field.domain :=
    N.factor.larger_room (by simpa [powerFactorSlice] using hmem)
  have hreal : AnalyticAt ℝ
      (fun w : Space (N.profiles.count + 1) => N.factor.field.realValue
        (N.factor.arguments p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count)))) w₀ :=
    AnalyticAt.comp (f := fun w : Space (N.profiles.count + 1) =>
        N.factor.arguments p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) (x := w₀)
      (boundedField_realValue_analytic N.factor.field _ hdom) harg
  simpa [ScalarFactor.value] using hreal

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.jointFactor_pi_analytic
