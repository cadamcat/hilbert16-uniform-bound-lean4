import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FastAmplitudeLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Admission of the multiplicative central additive argument

The numerical source room is fixed before checking the actual old sequence.
Its independent clock and amplitude inequalities use the original bounds
and the selected state and ordinary limits, before any new graph equations.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

/-- The original data at the central multiplicative clocks, with the actual
old state at its left action cut as input. -/
def multiplicativeArgument {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (c : ℝ) (x : Space a) : Space (bDim S) :=
  (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).symm
    (c * (C.layout x).1, (C.layout x).2.1 / c, (C.layout x).2.2.1 / c,
      multiplicativeSlow S.slow c (C.layout x).2.2.2.1,
      multiplicativeLeft S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1 c
        (C.layout x).2.2.2.2.1,
      multiplicativeRight S.right S.rightPower (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 c (C.layout x).2.2.2.2.2.1,
      additiveBActionState C x (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c),
      (C.layout x).2.2.2.2.2.2.2)

/-- The numerical box tests each transformed coordinate independently.
Source: 10-terminal.tex:973–1029. -/
theorem multiplicativeArgument_mem_admitBox
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (c : ℝ) (x : Space a) (θ A i p w : ℝ) (η : Space S.ordinaryDimension) :
    multiplicativeArgument C c x ∈ admitBox S.slow.count S.left.count S.right.count
        S.ordinaryDimension θ A i p w η ↔
      θ < c * (C.layout x).1 ∧ 4 * (c * (C.layout x).1) < (C.layout x).2.1 / c ∧
        |(C.layout x).2.2.1 / c| < A ∧
        ‖multiplicativeSlow S.slow c (C.layout x).2.2.2.1‖ < A ∧
        ‖multiplicativeLeft S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1 c
          (C.layout x).2.2.2.2.1‖ < A ∧
        ‖multiplicativeRight S.right S.rightPower (C.layout x).1 (C.layout x).2.1
          (C.layout x).2.2.1 c (C.layout x).2.2.2.2.2.1‖ < A ∧
        |additiveBActionState C x (multiplicativeLeftCut (C.layout x).1
          (C.layout x).2.2.1 c) - w| < i ∧
        ‖(C.layout x).2.2.2.2.2.2.2 - η‖ < p := by
  simp only [admitBox, mem_inter_iff, mem_setOf_eq, ← additiveLayout_clock,
    ← additiveLayout_outer, ← additiveLayout_action, ← additiveLayout_slow,
    ← additiveLayout_left, ← additiveLayout_right, ← additiveLayout_state,
    ← additiveLayout_param, multiplicativeArgument, ContinuousLinearEquiv.apply_symm_apply]

/-- The constructed source kernel admits the actual multiplicative central
argument eventually. Every supplied limit and budget is on the original
sequence; no new graph equation is used in the admission test.
Source: 10-terminal.tex:517–555,973–1029; 11-counting.tex:734–778. -/
theorem multiplicative_source_admitted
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
    ∀ᶠ n in atTop, multiplicativeArgument C c (x n) ∈ Q.kernel.domain := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hclocks := multiplicative_primary_clocks_large
    (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1) hq hratio c hcpos
  have hfast := multiplicative_fast_amplitudes_tendsto C x hx hq hratio c hc
  have he := (Metric.tendsto_nhds.mp hfast.1) Q.room.amp Q.room.amp_pos
  have hd := (Metric.tendsto_nhds.mp hfast.2) Q.room.amp Q.room.amp_pos
  have hz := (Metric.tendsto_nhds.mp hinput) Q.room.inRad Q.room.inRad_pos
  have hparam := (Metric.tendsto_nhds.mp hparameter) Q.room.pSlack Q.room.pSlack_pos
  filter_upwards [hclocks.1.eventually_gt_atTop Q.room.thr,
    hclocks.2.eventually_gt_atTop 4, he, hd, hz, hparam]
    with n hnq hnr hne hnd hnz hnp
  rw [Q.domain_eq]
  change multiplicativeArgument C c (x n) ∈ admitBox S.slow.count S.left.count
    S.right.count S.ordinaryDimension Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack w η
  rw [multiplicativeArgument_mem_admitBox]
  have hqpos : 0 < c * (C.layout (x n)).1 :=
    mul_pos hcpos (additiveB_admitted_action_ratio C (hx n)).1
  have hh := hcontrols (x n) (hx n)
  have hhalf : Q.room.amp / 2 < Q.room.amp := half_lt_self Q.room.amp_pos
  refine ⟨hnq, (lt_div_iff₀ hqpos).mp hnr, hh.2.trans hhalf, hh.1.trans hhalf, ?_, ?_, ?_, ?_⟩
  · simpa only [dist_zero_right] using hne
  · simpa only [dist_zero_right] using hnd
  · simpa only [Real.dist_eq] using hnz
  · simpa only [dist_eq_norm] using hnp

end Hilbert16.RawPackets.AdditiveBActionNormalization
