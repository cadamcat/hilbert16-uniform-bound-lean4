import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.TerminalModels.ConstantStateFlows
import Hilbert16.TerminalModels.EndpointFirstIntegral
import Hilbert16.TerminalModels.AnalyticInverse
import Hilbert16.TerminalModels.StateCoordinateLinear
import Hilbert16.BoxKernels.NozeroGapLetter
/-!
# Local scale-free letter at one endpoint pair

On a small ball of proposed endpoints, the scale-free packing and the right
chart state are analytic. Each coordinate is a bounded analytic operation of
those four endpoints, and the kernel transfer is a bounded analytic operation
on a ball about the packed center. The resulting ordinary letter has the
scale-free kernel, and its mismatch is the chart gap. At a mismatch zero that
gap is a nonvanishing analytic multiple of the physical flow mismatch.
Source: 10-terminal.tex:160–173,764–844; 11-counting.tex:315–434.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems
open Hilbert16.TerminalModels.Literal
open Set Metric Filter
open scoped Topology

variable {a : ℕ}

/-- The half-radius presentation of one local scale-free branch. -/
def localScaleFreePresentation (K : ScalarKernel a) (center : Space a) (ρK : ℝ) (hρK : 0 < ρK)
    (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ) (hρ : 0 < ρ)
    (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ))) (φ : Space 4 → ℝ)
    (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)))
    (himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball center (ρK / 2)) :
    TerminalPresentation 4 a where
  kernel := K
  arguments := explicitArgumentGraph (ball e ρ) isOpen_ball β
    (hβ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)))
  argument_admissible := by
    intro x hx
    exact hsub (ball_subset_ball (by linarith : ρK / 2 ≤ ρK)
      (himage x (ball_subset_ball (by linarith : ρ ≤ 2 * ρ) hx)))
  outputCoordinate := φ
  output_analytic := hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))
  physicalMismatch := fun x => φ x - K.transfer (β x)
  mismatch_analytic := by
    have hhalfsub : ball center (ρK / 2) ⊆ K.domain :=
      (ball_subset_ball (by linarith : ρK / 2 ≤ ρK)).trans hsub
    have htr : AnalyticOnNhd ℝ K.transfer (ball center (ρK / 2)) :=
      K.transfer_analytic.mono hhalfsub
    have hbranch : AnalyticOnNhd ℝ β (ball e ρ) :=
      hβ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))
    have hcomp : AnalyticOnNhd ℝ (fun x => K.transfer (β x)) (ball e ρ) := by
      simpa only [Function.comp_def] using htr.comp hbranch fun x hx =>
        himage x (ball_subset_ball (by linarith : ρ ≤ 2 * ρ) hx)
    exact (hφ.mono (ball_subset_ball (by linarith : ρ ≤ 2 * ρ))).sub hcomp
  tied_identity := by
    intro _ _
    rfl

@[simp] theorem localScaleFreePresentation_mismatch (K : ScalarKernel a) (center : Space a)
    (ρK : ℝ) (hρK : 0 < ρK) (hsub : ball center ρK ⊆ K.domain) (e : Space 4) (ρ : ℝ)
    (hρ : 0 < ρ) (β : Space 4 → Space a) (hβ : AnalyticOnNhd ℝ β (ball e (2 * ρ)))
    (φ : Space 4 → ℝ) (hφ : AnalyticOnNhd ℝ φ (ball e (2 * ρ)))
    (himage : ∀ y ∈ ball e (2 * ρ), β y ∈ ball center (ρK / 2)) (x : Space 4) :
    (localScaleFreePresentation K center ρK hρK hsub e ρ hρ β hβ φ hφ himage).physicalMismatch
        x = φ x - K.transfer (β x) := rfl

variable {d aF : ℕ} {A : PolynomialFieldFamily d aF}

end Hilbert16.BoxKernels
