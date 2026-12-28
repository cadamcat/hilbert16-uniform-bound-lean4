import Hilbert16.TerminalAnnuli.L2Cancelled
/-!
# Cancelled amplitudes over short passages with capped displacement

A cancelled amplitude over a short passage is the underlying profile
times `exp(-βz)`. With the profile below `ε` and `|z| ≤ Z`, rooms covering
`ε·exp(βmax·Z)` admit it. The profile bound comes from path facts (trim
passages) or region bounds (outer passages) at the call sites.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

/-- Cancelled short-passage amplitudes are covered by large rooms. -/
theorem trim_cancelled_lt (χj aR β vL vR A0 L z Z ε βmax Mamp : ℝ)
    (hz : vR - vL - A0 * L = z) (hZ : |z| ≤ Z)
    (hβ : |β| ≤ βmax) (hβnn : 0 ≤ βmax) (hε : 0 ≤ ε)
    (hprof : |χj * Real.exp (aR + β * vR)| ≤ ε)
    (hcap : ε * Real.exp (βmax * Z) < Mamp) :
    |χj * Real.exp (aR + β * vL + β * (A0 * L))| < Mamp := by
  have hle := l2_cancelled_amp_le χj aR β vL vR A0 L z hz βmax hβ ε hprof
  have hexp : Real.exp (βmax * |z|) ≤ Real.exp (βmax * Z) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hZ hβnn
  have hleZ : ε * Real.exp (βmax * |z|) ≤ ε * Real.exp (βmax * Z) :=
    mul_le_mul_of_nonneg_left hexp hε
  exact lt_of_le_of_lt (hle.trans hleZ) hcap

#print axioms trim_cancelled_lt

end Hilbert16.TerminalAnnuli
