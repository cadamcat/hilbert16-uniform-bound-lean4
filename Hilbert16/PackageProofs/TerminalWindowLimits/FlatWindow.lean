import Hilbert16.PackageProofs.TerminalWindowLimits.RealWindow
import Hilbert16.PackageProofs.TerminalWindowLimits.WindowBarrier
/-!
# Constant lateral data on a logarithmic window

Equal bounds on both lateral sides remove the angular interpolation term.
The remaining end barriers depend only on the distance from the two ends,
so the same bound holds at every height on the central vertical.
Source: 03-separation.tex:1198–1209,1410–1427.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalWindowLimits

/-- Equal lateral bounds give the same central majorant at every height.
Source: 03-separation.tex:1198–1209,1410–1427. -/
theorem flat_window_majorant (δ κ η M d : ℝ) (w : ℂ) :
    windowMajorant δ κ η η M (w.re - d) (w.re + d) w =
      Real.log η + 2 * max 0 ((Real.log M - Real.log η) /
        Real.cos (κ * (Real.pi / 2 + δ))) * Real.exp (-(κ * d)) := by
  have havg : (Real.log η + Real.log η) / 2 = Real.log η := by ring
  simp only [windowMajorant, sub_self, zero_div, abs_zero, zero_mul,
    add_zero, sub_zero, havg, sub_sub_cancel, add_sub_cancel_left]
  rw [show -κ * d = -(κ * d) by ring]
  ring

end Hilbert16.PackageProofs.TerminalWindowLimits
