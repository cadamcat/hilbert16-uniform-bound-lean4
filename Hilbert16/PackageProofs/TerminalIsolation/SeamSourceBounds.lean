import Hilbert16.Blueprint.PacketBounds
/-!
# Exponential decay of a seam's derivative defect

An exponentially small adjacent-value difference absorbs the logarithmic
derivative loss of the seam, retaining half of its original precision.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

theorem norm_le_exp_logPlusNorm (z : ℂ) :
    ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  unfold logPlusNorm
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right _ _

end Hilbert16.PackageProofs.TerminalIsolation
