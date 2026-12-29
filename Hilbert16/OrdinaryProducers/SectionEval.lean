import Mathlib.Analysis.Calculus.ContDiff.Comp
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.FlagPaths.DerivBounds
/-!
# Lifted evaluations along the ordinary zero section

A raw representative is smooth on its own open domain. On any open set
whose image under the zero section stays in that domain, each lower
independent jet equals the old jet of the embedded word. A lifted
evaluation of the old function along the thickened input therefore pulls
back to an evaluation of the pulled function along the lower input.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n k : ℕ}

/-- Every independent jet of a function smooth at one point stays smooth there. -/
theorem complexIndependentJet_contDiffAt {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (complexIndependentJet word f) x := by
  induction word with
  | nil =>
    simpa [complexIndependentJet] using hf
  | cons s rest ih =>
    obtain ⟨j, imag⟩ := s
    simpa [complexIndependentJet] using
      ((ih.fderiv_right (by simp)).clm_apply
        (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun _ : ComplexSpace d =>
            Pi.single j (if imag then Complex.I else (1 : ℂ))) x))

end Hilbert16.OrdinaryProducers
