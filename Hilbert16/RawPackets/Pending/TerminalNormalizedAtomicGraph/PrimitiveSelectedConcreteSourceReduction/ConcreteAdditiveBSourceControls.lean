import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBInnerKernel
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Concrete plan on the recentered additive source

The source kernel is chosen before the scale. Its concrete plan stays
with the library while the slow and logarithmic budgets are checked.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

theorem recentered_source_controls_with_forwardPlan {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη),
      PrimitiveLibraryForwardPlanSources Q.library ∧
      ∃ c : ℝ, 8 < c ∧ ∀ x ∈ K.domain,
        ‖multiplicativeSlow S.slow c (C.layout x).2.2.2.1‖ < Q.room.amp / 2 ∧
        |(C.layout x).2.2.1 / c| < Q.room.amp / 2 := by
  obtain ⟨Q, hQ⟩ := largeInnerResidualSourceKernel_with_forwardPlan
    (recenterResidualSpec S w η hw hη)
  obtain ⟨c, hc, hcontrols⟩ := actual_multiplicative_control_scale C
    (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  exact ⟨Q, hQ, c, hc, hcontrols⟩

theorem recentered_source_controls_with_concretePlan {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη),
      PrimitiveLibraryConcretePlanSources Q.library ∧
      ∃ c : ℝ, 8 < c ∧ ∀ x ∈ K.domain,
        ‖multiplicativeSlow S.slow c (C.layout x).2.2.2.1‖ < Q.room.amp / 2 ∧
        |(C.layout x).2.2.1 / c| < Q.room.amp / 2 := by
  obtain ⟨Q, hQ, hcontrol⟩ := recentered_source_controls_with_forwardPlan C w η hw hη
  exact ⟨Q, hQ.concretePlans, hcontrol⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
