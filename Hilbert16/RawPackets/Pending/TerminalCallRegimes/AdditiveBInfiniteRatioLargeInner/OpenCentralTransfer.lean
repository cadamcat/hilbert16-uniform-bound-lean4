import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OpenSegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceActionPoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceSegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Multiplicative central transfers on the original independent domain

Analytic uniqueness compares the two action solutions in the original
endpoint field. The original trajectory supplies the analytic-domain path;
admission of the independent source suffices for its second solution.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (w : ℝ) (η : Space S.ordinaryDimension)
  (hw : |w - S.stateCenter| < S.stateRadius)
  (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
  (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)

include hc in
/-- Both solutions agree on the whole segment for every admitted original
argument with admitted multiplicative source arguments. -/
theorem multiplicative_source_open_identity
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain)
    (had : multiplicativeArgument (S := S) C c x ∈ Q.kernel.domain)
    (hend : multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c ≤
      additiveBActionLength C x) :
    let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
    let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
    EqOn (fun t => additiveBActionState Q.certificate
        (multiplicativeArgument (S := S) C c x) ((r - s) * t))
      (fun t => additiveBActionState C x (s + (r - s) * t)) (Icc (0 : ℝ) 1) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hbox := had
  rw [Q.domain_eq] at hbox
  change multiplicativeArgument (S := S) C c x ∈ admitBox S.slow.count S.left.count
    S.right.count S.ordinaryDimension Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack w η at hbox
  have hguard := ((multiplicativeArgument_mem_admitBox C c x Q.room.thr Q.room.amp
    Q.room.inRad Q.room.pSlack w η).mp hbox).2.1
  have hclock : c * (C.layout x).1 ≤ (C.layout x).2.1 / c := by
    have hq := mul_pos (zero_lt_one.trans hc) hm.1
    linarith only [hguard, hq]
  have ho := multiplicative_cut_order _ _ _ c hm.1.le hm.2.1.le hc hclock
  let y := multiplicativeArgument (S := S) C c x
  let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
  let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
  let h := r - s
  have hh : 0 ≤ h := sub_nonneg.mpr ho.2
  have hend' : s + h ≤ additiveBActionLength C x := by
    dsimp only [h]
    linarith only [hend]
  let p := segmentPoint C x 0 s h
  let γ := fun t => additiveBActionState C x (s + h * t)
  let ζ := fun t => additiveBActionState Q.certificate y (h * t)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (endpointField S (p, t, γ t)) t :=
    fun t ht => endpoint_working_derivative C working hx ho.1 hh hend' ht
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ζ (endpointField S (p, t, ζ t)) t := by
    intro t ht
    have hfit : 0 + h ≤ additiveBActionLength Q.certificate y := by
      rw [multiplicative_source_action_length C w η hw hη Q c]
      exact (zero_add h).le
    have hd := endpoint_working_derivative Q.certificate Q.workingRoom (x := y) had
      (le_refl (0 : ℝ)) hh hfit ht
    simp only [zero_add] at hd
    have hf := congrArg (fun v : Space (segmentCount S) => endpointField S (v, t, ζ t))
      (multiplicative_source_segment_point C w η hw hη Q c hc hx hclock had)
    exact hd.congr_deriv hf
  have hinit : γ 0 = ζ 0 := by
    simp only [γ, ζ, mul_zero, add_zero, original_action_input Q.certificate (x := y) had]
    rw [multiplicative_source_layout C w η hw hη Q c]
  have hi : EqOn γ ζ (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (endpointField_analytic S) p)
    · exact HasDerivAt.continuousOn hγ
    · exact fun t ht => endpoint_original_mem C working hx ho.1 hh hend' ht
    · exact fun t ht => (hγ t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hζ
    · exact fun t ht => (hζ t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact hinit
  exact fun t ht => (hi ht).symm

include hc in
/-- The exact central transfer holds on the original admitted domain,
without a new tube condition on its intermediate states. -/
theorem multiplicative_source_open_transfer
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain)
    (had : multiplicativeArgument (S := S) C c x ∈ Q.kernel.domain)
    (hend : multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c ≤
      additiveBActionLength C x) :
    Q.kernel.transfer (multiplicativeArgument (S := S) C c x) =
      additiveBActionState C x
        (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) := by
  have hi := multiplicative_source_open_identity C w η hw hη Q c hc working hx had hend
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  dsimp only at hi
  simp only [mul_one, add_sub_cancel] at hi
  have ho := original_action_output Q.certificate had
  rw [multiplicative_source_action_length C w η hw hη Q c] at ho
  exact ho.symm.trans hi

end Hilbert16.RawPackets.AdditiveBActionNormalization
