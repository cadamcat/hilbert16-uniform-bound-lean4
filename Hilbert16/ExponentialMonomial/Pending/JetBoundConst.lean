import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

private theorem complexIndependentJet_const_cons {d : ℕ} (c : ℂ)
    (slot : ComplexDerivativeSlot d) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet (slot :: word) (fun _ : ComplexSpace d => c) = 0 := by
  induction word generalizing slot with
  | nil =>
    funext x
    change fderiv ℝ (fun _ : ComplexSpace d => c) x _ = 0
    rw [fderiv_const_apply]
    rfl
  | cons next tail ih =>
    funext x
    change fderiv ℝ (complexIndependentJet (next :: tail) (fun _ : ComplexSpace d => c)) x _ = 0
    rw [ih next]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- Constants: the empty jet is the value and every longer jet vanishes.
Sketch: `w = []` gives `‖c‖`; otherwise the first derivative of a constant is
zero (`fderiv_const`), and every further jet of the zero function is zero. -/
theorem jetBound_const (c : ℂ) (x : ComplexSpace d) (N : ℕ) :
    JetBound (fun _ => c) x N ‖c‖ := by
  intro w _hw
  cases w with
  | nil =>
    simp only [complexIndependentJet]
    exact le_rfl
  | cons slot rest =>
    rw [complexIndependentJet_const_cons c slot rest]
    simp only [Pi.zero_apply, norm_zero]
    exact norm_nonneg c

end Hilbert16.ExponentialMonomial
