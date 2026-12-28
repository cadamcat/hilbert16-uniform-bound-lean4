import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact physical endpoints of the multiplicative central passage

The original positive action inverse identifies the initial physical clock.
Its segment formula then identifies the canonical final point, and hence
the final point of the admitted source certificate.
Source: 06-additive.tex:146–168; 10-terminal.tex:530–555,890–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels
open scoped Topology

/-- The two action cuts differ by the new independent clock gap. -/
theorem multiplicative_cut_gap (q Q δ c : ℝ) :
    multiplicativeRightCut q Q δ c - multiplicativeLeftCut q δ c = Q / c - c * q := by
  unfold multiplicativeRightCut multiplicativeLeftCut
  ring

/-- The left action cut is exactly the prescribed multiple of the original
physical clock, for either sign of the logarithmic correction.
Source: 06-additive.tex:146–168; 10-terminal.tex:530–555. -/
theorem multiplicative_left_point {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) {x : Space a} (hx : x ∈ K.domain)
    (c : ℝ) (hc : 1 < c) :
    additiveBActionPoint C x (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c) =
      c * (C.layout x).1 := by
  have hm := additiveB_admitted_action_ratio C hx
  have hu : 0 ≤ multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hc).le) hm.1.le).trans
      (multiplicative_left_cut_lower _ _ c hm.1.le hm.2.1.le hc)
  have hp := additiveB_action_point_spec _ _ _ hm.1 hm.2.1 hu
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ (C.layout x).1 / 2 := by
    rw [abs_mul, abs_of_pos hm.1]
    nlinarith only [hm.1, hm.2.1]
  have hmono : StrictMonoOn (action (C.layout x).1 (C.layout x).2.2.1)
      (Ici (C.layout x).1) := strictMonoOn_additiveAction _ _ hm.1 hγ
  have hscale : (C.layout x).1 ≤ c * (C.layout x).1 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.le hm.1.le
  apply hmono.injOn hp.1 hscale
  calc
    _ = (C.layout x).1 + multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c := hp.2
    _ = _ := by
      unfold action multiplicativeLeftCut
      rw [mul_div_cancel_right₀ c hm.1.ne']
      ring

/-- The canonical source endpoint is the same original right action point;
only the independent clock order is required for this identity.
Source: 10-terminal.tex:530–555,890–945. -/
theorem multiplicative_canonical_endpoint
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    {x : Space a} (hx : x ∈ K.domain) (c : ℝ) (hc : 1 < c)
    (hclock : c * (C.layout x).1 ≤ (C.layout x).2.1 / c) :
    addBEnd S (multiplicativeArgument (S := S) C c x) =
      additiveBActionPoint C x (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 c) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hs : 0 ≤ multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hc).le) hm.1.le).trans
      (multiplicative_left_cut_lower _ _ c hm.1.le hm.2.1.le hc)
  have hh : 0 ≤ multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c -
      multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c := by
    rw [multiplicative_cut_gap]
    exact sub_nonneg.mpr hclock
  have hf := action_point_fraction C hx hs hh zero_le_one
  dsimp only at hf
  rw [mul_one, add_sub_cancel, multiplicative_left_point C hx c hc,
    mul_div_cancel_right₀ c hm.1.ne', multiplicative_cut_gap] at hf
  simpa only [addBEnd, certOuterEndpoint, ← additiveLayout_clock, ← additiveLayout_outer,
    ← additiveLayout_action, multiplicativeArgument, ContinuousLinearEquiv.apply_symm_apply] using hf.symm

/-- The same endpoint identity holds for the actual admitted source
certificate, with its retained canonical layout and numerical room.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem multiplicative_source_endpoint
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    {x : Space a} (hx : x ∈ K.domain) (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)
    (had : multiplicativeArgument (S := S) C c x ∈ Q.kernel.domain) :
    Q.certificate.outerEndpoint (multiplicativeArgument (S := S) C c x) =
      additiveBActionPoint C x (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 c) := by
  have hq : 0 < c * (C.layout x).1 :=
    mul_pos (zero_lt_one.trans hc) (additiveB_admitted_action_ratio C hx).1
  have hbox := had
  rw [Q.domain_eq] at hbox
  change multiplicativeArgument (S := S) C c x ∈ admitBox S.slow.count S.left.count
    S.right.count S.ordinaryDimension Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack w η at hbox
  have hguard := ((multiplicativeArgument_mem_admitBox C c x Q.room.thr Q.room.amp
    Q.room.inRad Q.room.pSlack w η).mp hbox).2.1
  have hcan : Q.certificate.outerEndpoint (multiplicativeArgument (S := S) C c x) =
      addBEnd S (multiplicativeArgument (S := S) C c x) := by
    rw [← action_point_end Q.certificate had]
    simp only [additiveBActionPoint, additiveBActionLength, Q.layout_eq]
    rfl
  rw [hcan]
  exact multiplicative_canonical_endpoint C hx c hc (by linarith only [hq, hguard])

end Hilbert16.RawPackets.AdditiveBActionNormalization
