import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FastAmplitudeLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ResidualLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ResidualRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The actual central source has an independent infinite-ratio room

The already chosen numerical source budget bounds both ordinary controls
on the original admitted domain. Exact native arguments then supply all
remaining limits before any graph equation is imposed.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

/-- Original data supply a central large-call room for the same previously
chosen source kernel, certificate and library, on a further common map. -/
theorem multiplicative_source_subsequence_room
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1)
      atTop atTop) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)
    (hcontrols : ∀ y ∈ K.domain,
      ‖multiplicativeSlow S.slow c (C.layout y).2.2.2.1‖ < Q.room.amp / 2 ∧
      |(C.layout y).2.2.1 / c| < Q.room.amp / 2)
    (hinput : Tendsto (fun n => additiveBActionState C (x n)
      (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c)) atTop (𝓝 w))
    (hparameter : Tendsto (fun n => (C.layout (x n)).2.2.2.2.2.2.2) atTop (𝓝 η)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (LargeTerminalCallRoom Q.call
        (fun n => multiplicativeArgument (S := S) C c (x (σ n)))) := by
  have hclocks := multiplicative_primary_clocks_large
    (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1) hq hratio c
    (zero_lt_one.trans hc)
  have hfast := multiplicative_fast_amplitudes_tendsto C x hx hq hratio c hc
  have hl (n : ℕ) : Q.certificate.layout (multiplicativeArgument (S := S) C c (x n)) =
      (c * (C.layout (x n)).1, (C.layout (x n)).2.1 / c, (C.layout (x n)).2.2.1 / c,
        multiplicativeSlow S.slow c (C.layout (x n)).2.2.2.1,
        multiplicativeLeft S.left S.leftPower (C.layout (x n)).1 (C.layout (x n)).2.2.1 c
          (C.layout (x n)).2.2.2.2.1,
        multiplicativeRight S.right S.rightPower (C.layout (x n)).1 (C.layout (x n)).2.1
          (C.layout (x n)).2.2.1 c (C.layout (x n)).2.2.2.2.2.1,
        additiveBActionState C (x n)
          (multiplicativeLeftCut (C.layout (x n)).1 (C.layout (x n)).2.2.1 c),
        (C.layout (x n)).2.2.2.2.2.2.2) := by
    rw [Q.layout_eq]
    exact (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).apply_symm_apply _
  apply Q.subsequence_room (fun n => multiplicativeArgument (S := S) C c (x n))
  · apply hclocks.1.congr'
    exact Eventually.of_forall fun n => (congrArg (fun v => v.1) (hl n)).symm
  · apply hclocks.2.congr'
    exact Eventually.of_forall fun n => (congrArg (fun v => v.2.1 / v.1) (hl n)).symm
  · apply hfast.1.congr'
    exact Eventually.of_forall fun n => (congrArg (fun v => v.2.2.2.2.1) (hl n)).symm
  · apply hfast.2.congr'
    exact Eventually.of_forall fun n => (congrArg (fun v => v.2.2.2.2.2.1) (hl n)).symm
  · apply hinput.congr'
    exact Eventually.of_forall fun n => (congrArg (fun v => v.2.2.2.2.2.2.1) (hl n)).symm
  · apply hparameter.congr'
    exact Eventually.of_forall fun n => (congrArg (fun v => v.2.2.2.2.2.2.2) (hl n)).symm
  · exact Eventually.of_forall fun n => by
      have hh := hcontrols (x n) (hx n)
      have hhδ := congrArg (fun v => |v.2.2.1|) (hl n)
      have hhχ := congrArg (fun v => ‖v.2.2.2.1‖) (hl n)
      exact ⟨hhδ.trans_le hh.2.le, hhχ.trans_le hh.1.le⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
