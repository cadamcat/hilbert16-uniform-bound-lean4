import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Uniform identification of the central source transfer

The selected original middle estimate controls the whole physical segment
once both cuts are far from the old endpoints. The same admitted source
then returns the actual original state at the right cut.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual source admission and the uniform old middle estimate give
one eventual transfer identity on the entire selected sequence. -/
theorem multiplicative_source_transfer_eventually
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)
    (had : ∀ᶠ n in atTop, multiplicativeArgument (S := S) C c (x n) ∈ Q.kernel.domain)
    (hleft : Tendsto (fun n => multiplicativeLeftCut (C.layout (x n)).1
      (C.layout (x n)).2.2.1 c) atTop atTop)
    (hright : Tendsto (fun n => additiveBActionLength C (x n) -
      multiplicativeRightCut (C.layout (x n)).1 (C.layout (x n)).2.1
        (C.layout (x n)).2.2.1 c) atTop atTop)
    (hmiddle : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop,
      ∀ u ∈ Icc T (additiveBActionLength C (x n) - T),
        |additiveBActionState C (x n) u - w| < ε) :
    ∀ᶠ n in atTop, Q.kernel.transfer (multiplicativeArgument (S := S) C c (x n)) =
      additiveBActionState C (x n) (multiplicativeRightCut (C.layout (x n)).1
        (C.layout (x n)).2.1 (C.layout (x n)).2.2.1 c) := by
  obtain ⟨T, hT, hm⟩ := hmiddle (recenterResidualSpec S w η hw hη).stateRadius
    (recenterResidualSpec S w η hw hη).stateRadius_positive
  filter_upwards [had, hleft.eventually_gt_atTop T, hright.eventually_gt_atTop T, hm]
    with n hn hnl hnr hnm
  apply multiplicative_source_transfer C (hx n) w η hw hη Q c hc hn
  · linarith only [hnr, hT]
  · intro u hu
    exact hnm u ⟨hnl.le.trans hu.1, hu.2.trans (by linarith only [hnr])⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
