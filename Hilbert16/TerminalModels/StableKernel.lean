import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableFlow
import Hilbert16.TerminalModels.StableMargins
import Hilbert16.TerminalModels.StableRealField
/-! # Actual stable kernels with finite margins and a uniform state tube -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def stableKernel (S : StableSpec) : ScalarKernel (S.ordinaryDimension + 1 + 1) where
  kind := .oneRate
  role := fun j => Fin.lastCases .inputState (Fin.cases .clock (fun _ => .fieldParameter)) j
  domain := (stableAnalyticFlow S).domain
  domain_open := (stableAnalyticFlow S).domain_open
  marginCount := 2 + S.ordinaryDimension
  margin := fun j x => stableMargins S x j
  margin_analytic := analyticOnNhd_stableMargin S
  margin_positive := fun x hx => (stableInputDomain_iff_margins S x).mp hx
  positive_margin_complete := fun x b _ hlim hmargin => stable_positive_margin_complete S x b hlim hmargin
  stateDomain := (stableAnalyticFlow S).stateDomain
  stateDomain_open := (stableAnalyticFlow S).stateDomain_open
  field := (stableAnalyticFlow S).field
  field_analytic := (stableAnalyticFlow S).field_analytic
  input := (stableAnalyticFlow S).input
  input_analytic := (stableAnalyticFlow S).input_analytic
  solution := (stableAnalyticFlow S).solution
  solution_initial := (stableAnalyticFlow S).initial
  solution_room := (stableAnalyticFlow S).room
  solution_derivative := (stableAnalyticFlow S).derivative
  transfer := fun x => (stableAnalyticFlow S).solution x 1
  transfer_identity := fun _ _ => rfl
  transfer_analytic := (stableAnalyticFlow S).endpoint_analytic

theorem stableSlowArgument_nested {p : ℕ} (η : Space p) (t v : ℝ) :
    stableSlowArgument η t v =
      Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> rfl
  · simp [stableSlowArgument]

/-- The certificate describes the exact original stable field on its full
independent product domain, with one threshold and one fixed input disk.
Source: 07-regular.tex:41–45,119–129. -/
def stableCertificate (S : StableSpec) : StableCertificate (stableKernel S) S where
  kind_eq := rfl
  layout := stableLayout S.ordinaryDimension
  threshold := stableThreshold S
  threshold_positive := stableThreshold_positive S
  amplitude := S.stateRadius / 4
  amplitude_positive := div_pos S.stateRadius_positive (by norm_num)
  amplitude_small := by linarith only [S.stateRadius_positive]
  parameterSlack := S.parameterRadius / 2
  parameterSlack_positive := half_pos S.parameterRadius_positive
  parameterSlack_small := by linarith only [S.parameterRadius_positive]
  admitted := fun _ => Iff.rfl
  input_identity := fun _ _ => rfl
  trajectory_room := by
    intro x hx t ht
    have hbound := ((stableSolution_spec S x hx).2 t ht).2.2
    change |stableSolution S x t| < S.stateRadius
    linarith only [hbound, S.stateRadius_positive]
  field_identity := by
    intro x t v _ _
    change -Fin.init x 0 * v + S.field.realValue (stableSlowArgument (Fin.tail (Fin.init x)) t v) =
      -Fin.init x 0 * v + S.field.realValue
        (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) (Fin.tail (Fin.init x)))
    rw [stableSlowArgument_nested]

/-- A fixed vertical tube about every admitted actual trajectory remains
inside the original analytic state domain, uniformly in the unbounded
damping parameter. Source: 10-terminal.tex:964–1036. -/
theorem stableKernel_state_room (S : StableSpec) : UniformKernelStateRoom (stableKernel S) := by
  refine ⟨S.stateRadius / 4, div_pos S.stateRadius_positive (by norm_num), ?_⟩
  intro x hx t ht z hz
  have hbound := ((stableSolution_spec S x hx).2 t ht).2.2
  change |z - stableSolution S x t| < S.stateRadius / 4 at hz
  have hzstate : |z| < S.stateRadius := by
    have htriangle := abs_add_le (z - stableSolution S x t) (stableSolution S x t)
    have heq : z - stableSolution S x t + stableSolution S x t = z := by ring
    rw [heq] at htriangle
    linarith only [htriangle, hz, hbound, S.stateRadius_positive]
  change (Fin.init x, t, fun _ : Fin 1 => z) ∈ stableVectorDomain S
  have hη : ‖Fin.tail (Fin.init x) - S.parameterCenter‖ < S.parameterRadius := by
    change stableThreshold S < Fin.init x 0 ∧
      |x (Fin.last (S.ordinaryDimension + 1))| < S.stateRadius / 4 ∧
      ‖Fin.tail (Fin.init x) - S.parameterCenter‖ < S.parameterRadius / 2 at hx
    linarith only [hx.2.2, S.parameterRadius_positive]
  exact ⟨stableSlowArgument_room S _ hη t z ht hzstate, hzstate⟩

theorem stable_kernel (S : StableSpec) :
    ∃ K : ScalarKernel (S.ordinaryDimension + 1 + 1),
      Nonempty (StableCertificate K S) ∧ UniformKernelStateRoom K :=
  ⟨stableKernel S, ⟨stableCertificate S⟩, stableKernel_state_room S⟩

#print axioms stableKernel
#print axioms stableCertificate
#print axioms stableKernel_state_room
#print axioms stable_kernel

end Hilbert16.TerminalModels
