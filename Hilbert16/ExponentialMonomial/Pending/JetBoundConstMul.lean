import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.PacketCalculus.LiftedDerivatives
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

private theorem complexIndependentJet_const_mul_on
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => c * f y) x =
      c * complexIndependentJet word f x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => c * f y) =ᶠ[nhds x]
          (fun y => c * complexIndependentJet rest f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdf : DifferentiableAt ℝ (complexIndependentJet rest f) x :=
        ((independentJet_smooth hU hf rest).contDiffAt (hU.mem_nhds hx)).differentiableAt
          (by simp)
      change fderiv ℝ (complexIndependentJet rest (fun y => c * f y)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
        c * fderiv ℝ (complexIndependentJet rest f) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      rw [hlocal.fderiv_eq, fderiv_const_mul hdf c]
      simp only [smul_apply, smul_eq_mul]

/-- Constant multiples.
Sketch: by induction on the word, `complexIndependentJet w (fun y => c * f y) x =
c * complexIndependentJet w f x` on the open set (`fderiv_const_mul` after
`Filter.EventuallyEq.fderiv_eq`, smoothness from `independentJet_smooth`); then
`norm_mul`. -/
theorem jetBound_const_mul {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    {N : ℕ} {A : ℝ} (hfA : JetBound f x N A) :
    JetBound (fun y => c * f y) x N (‖c‖ * A) := by
  intro w hw
  rw [complexIndependentJet_const_mul_on hU hf c w hx]
  calc
    ‖c * complexIndependentJet w f x‖ =
        ‖c‖ * ‖complexIndependentJet w f x‖ := norm_mul _ _
    _ ≤ ‖c‖ * A := mul_le_mul_of_nonneg_left (hfA w hw) (norm_nonneg c)

end Hilbert16.ExponentialMonomial
