import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionStableField
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableRealField
/-! # Stable action kernels retaining the full original independent field -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

theorem BoundedActionStableField.realValue {a n : ℕ} {reverse : Bool} {r : Fin n → ℝ}
    {g : BoundedAnalyticField (a + n + 1)} {p : Space a} {delta M : ℝ}
    (b : BoundedActionStableField reverse r g p delta M)
    (x : Space (2 + (a + n + 2))) (hx : complexify x ∈ b.field.domain) :
    b.field.realValue x = slowRealActionForcing reverse r g x := by
  change (b.field.value (complexify x)).re = _
  rw [b.value, slowComplexActionForcing_real reverse r g x (b.source_domain hx), Complex.ofReal_re]

/-- The actual stable kernel uses the same full bounded-action forcing on
its entire admitted state domain, with damping independent and unbounded.
Source: 10-terminal.tex:333–347. -/
theorem BoundedActionStableField.kernel_field {a n : ℕ} {reverse : Bool} {r : Fin n → ℝ}
    {g : BoundedAnalyticField (a + n + 1)} {p : Space a} {delta M : ℝ}
    (b : BoundedActionStableField reverse r g p delta M)
    (x : Space (a + n + 2 + 1 + 1)) (s v : ℝ)
    (hx : (x, s, v) ∈ (stableKernel b.stableSpec).stateDomain) :
    (stableKernel b.stableSpec).field (x, s, v) =
      -Fin.init x 0 * v + slowRealActionForcing reverse r g
        (stableSlowArgument (Fin.tail (Fin.init x)) s v) := by
  have hroom : complexify (stableSlowArgument (Fin.tail (Fin.init x)) s v) ∈ b.field.domain := hx.1
  change -Fin.init x 0 * v + b.field.realValue
    (stableSlowArgument (Fin.tail (Fin.init x)) s v) = _
  rw [b.realValue _ hroom]

/-- Every supplied holomorphic source gives actual full-interval solutions,
an exact stable certificate and a fixed positive vertical state tube. -/
theorem bounded_action_stable_kernel {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (p : Space a)
    (hbase : complexify (Fin.append (Fin.append p (0 : Space n)) (fun _ : Fin 1 => 0)) ∈ g.domain)
    (delta M : ℝ) (hd : |delta| < 1 / 4) (hM : 0 ≤ M) :
    ∃ b : BoundedActionStableField reverse r g p delta M,
      Nonempty (StableCertificate (stableKernel b.stableSpec) b.stableSpec) ∧
        UniformKernelStateRoom (stableKernel b.stableSpec) := by
  obtain ⟨b⟩ := bounded_action_stable_field reverse r g p hbase delta M hd hM
  exact ⟨b, ⟨stableCertificate b.stableSpec⟩, stableKernel_state_room b.stableSpec⟩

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

theorem BoundedActionStableField.normalized_field {a n : ℕ} {reverse : Bool} {r : Fin n → ℝ}
    {g : BoundedAnalyticField (a + n + 1)} {p : Space a} {delta M : ℝ}
    (b : BoundedActionStableField reverse r g p delta M) (sigma : ℝ)
    (hdamping : actionOrientation reverse * sigma = -1)
    (p' : Space a) (amplitude : Space n) (delta' M' S s v : ℝ)
    (hx : complexify (stableSlowArgument (slowActionParameter p' amplitude delta' M') s v) ∈
      b.field.domain) :
    actionNormalizedField sigma reverse r
      (fun w => g.realValue (Fin.append (Fin.append w.1 w.2.1) (fun _ : Fin 1 => w.2.2)))
      (actionParameter p' amplitude delta' M' S, s, fun _ : Fin 1 => v) 0 =
      -S * v + b.field.realValue
        (stableSlowArgument (slowActionParameter p' amplitude delta' M') s v) := by
  rw [actionNormalizedField_forcing, hdamping, b.realValue _ hx]
  ring

#print axioms BoundedActionStableField.realValue
#print axioms BoundedActionStableField.kernel_field
#print axioms bounded_action_stable_kernel
#print axioms actionNormalizedField_forcing
#print axioms BoundedActionStableField.normalized_field

end Hilbert16.TerminalModels
