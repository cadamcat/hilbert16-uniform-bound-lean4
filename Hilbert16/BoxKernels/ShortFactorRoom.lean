import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.BoundedLogPassage
/-!
# Spare room for the initial factor read

A scale-free passage argument stores the ordinary factor coordinates, the
profile at the initial clock, the logarithmic length, the slope, and the
input state. The factor reads only the ordinary coordinates, that profile,
and the state. On a terminal box every region point lies in the open factor
ball of radius `radius`, while the factor is analytic on the ball of radius
`2 * radius`. The initial read is 1-Lipschitz, so every scale-free argument
within distance `radius` of a subarc's packed argument has its initial read
inside the analytic domain.
Source: 09-subdivision.tex:69–76,384–401 and 10-terminal.tex:160–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric
open scoped Topology

variable {n r : ℕ}

/-- Drop the logarithmic length and the slope, leaving the factor argument. -/
def packedPassageBody (x : Space ((n + (r + 2)) + 1)) : Space (n + (r + 2)) :=
  fun j => x j.castSucc

@[simp] theorem packedPassageBody_snoc (body : Space (n + (r + 2))) (z : ℝ) :
    packedPassageBody (Fin.snoc body z) = body := by
  funext j
  simp [packedPassageBody, Fin.snoc_castSucc]

theorem castSucc_eq_castAdd_one {m : ℕ} (i : Fin m) : i.castSucc = Fin.castAdd 1 i :=
  Fin.ext rfl

theorem dist_complexify {m : ℕ} (p q : Space m) :
    dist (complexify p) (complexify q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ j, ‖(complexify p - complexify q) j‖ = ‖(p - q) j‖ := by
    intro j
    simp only [Pi.sub_apply, complexify, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [hcoord]
    exact norm_le_pi_norm (p - q) j
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [← hcoord]
    exact norm_le_pi_norm (complexify p - complexify q) j

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.BoxKernels
