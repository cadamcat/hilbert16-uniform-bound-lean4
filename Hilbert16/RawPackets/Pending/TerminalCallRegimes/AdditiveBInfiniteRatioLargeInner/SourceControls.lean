import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
/-! # A source kernel and its fixed original-data control scale

The source library is selected from the recentered independent field before
the scale is chosen. Its own amplitude bound controls every old slow and
logarithmic input simultaneously.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

/-- The selected old state and ordinary limit produce one actual source
kernel and one scale satisfying its slow and logarithmic budgets throughout
the original admitted domain.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778. -/
theorem recentered_source_controls {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη),
      ∃ c : ℝ, 8 < c ∧ ∀ x ∈ K.domain,
        ‖multiplicativeSlow S.slow c (C.layout x).2.2.2.1‖ < Q.room.amp / 2 ∧
        |(C.layout x).2.2.1 / c| < Q.room.amp / 2 := by
  obtain ⟨Q⟩ := largeInnerResidualSourceKernel_exists (recenterResidualSpec S w η hw hη)
  obtain ⟨c, hc, hcontrols⟩ := actual_multiplicative_control_scale C
    (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  exact ⟨Q, c, hc, hcontrols⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
