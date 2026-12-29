import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableKernel
/-! # Stable action kernels retaining the full original independent field -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

theorem slowRealActionArgument_product {a n : ℕ} (reverse : Bool)
    (p : Space a) (amplitude : Space n) (delta M s v : ℝ) :
    slowRealActionArgument reverse
      (stableSlowArgument (slowActionParameter p amplitude delta M) s v) =
      ((delta, M), actionClock reverse s) := by
  simp [slowRealActionArgument, stableSlowArgument, slowActionParameter,
    slowActionControl, slowActionTime]

theorem slowRealActionProfiles_product {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (p : Space a) (amplitude : Space n) (delta M S s v : ℝ) :
    slowRealActionProfiles reverse r
      (stableSlowArgument (slowActionParameter p amplitude delta M) s v) =
      actionProfiles reverse r (actionParameter p amplitude delta M S, s, fun _ : Fin 1 => v) := by
  ext j
  simp only [slowRealActionProfiles, slowRealActionArgument_product]
  simp [slowActionAmplitude,
    stableSlowArgument, slowActionParameter, actionProfiles, actionTimeArgument]

/-- Splitting off the damping term recovers exactly the preceding normalized
independent action field, with no endpoint matching assumption. -/
theorem actionNormalizedField_forcing {a n : ℕ} (sigma : ℝ) (reverse : Bool)
    (r : Fin n → ℝ) (g : BoundedAnalyticField (a + n + 1))
    (p : Space a) (amplitude : Space n) (delta M S s v : ℝ) :
    actionNormalizedField sigma reverse r
      (fun w => g.realValue (Fin.append (Fin.append w.1 w.2.1) (fun _ : Fin 1 => w.2.2)))
      (actionParameter p amplitude delta M S, s, fun _ : Fin 1 => v) 0 =
      actionOrientation reverse * sigma * S * v + slowRealActionForcing reverse r g
        (stableSlowArgument (slowActionParameter p amplitude delta M) s v) := by
  have hord : slowActionOrdinary
      (stableSlowArgument (slowActionParameter p amplitude delta M) s v) = p := by
    ext j
    simp [slowActionOrdinary, stableSlowArgument, slowActionParameter]
  have hstate : slowActionState
      (stableSlowArgument (slowActionParameter p amplitude delta M) s v) = v := by
    simp [slowActionState, stableSlowArgument]
  simp only [actionNormalizedField, actionControl_parameter, Matrix.cons_val_two,
    Matrix.cons_val_zero, slowRealActionForcing, slowRealActionArgument_product,
    slowRealSourceArgument, hord, hstate,
    slowRealActionProfiles_product reverse r p amplitude delta M S s v,
    actionTimeArgument, actionControl_parameter, Matrix.cons_val_one,
    actionProfileArgument, actionOrdinary_parameter, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Matrix.cons_val_succ]
  ring

end Hilbert16.TerminalModels
