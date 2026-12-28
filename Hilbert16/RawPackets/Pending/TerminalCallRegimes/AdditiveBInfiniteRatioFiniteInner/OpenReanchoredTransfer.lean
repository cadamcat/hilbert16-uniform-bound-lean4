import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OpenSegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceActionPoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceSegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Reanchored transfers on the original independent domain

Analytic uniqueness compares both action-parametrized solutions in the
original endpoint field. Admission of the source tuple suffices; no new
state-tube condition on the original trajectory is imposed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {xseq : ℕ → Space a} (D : InfiniteRatioCenterData C xseq) (Q : ResidualSourceKernel D.spec)

/-- The source solution agrees on the whole segment, uniformly for every
old independent tuple whose exact reanchored arguments are admitted. -/
theorem reanchored_source_open_identity
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : reanchoredPoint (S := S) C x s h ∈ Q.kernel.domain) :
    EqOn (fun t => additiveBActionState Q.certificate (reanchoredPoint (S := S) C x s h) (h * t))
      (fun t => additiveBActionState C x (s + h * t)) (Icc (0 : ℝ) 1) := by
  let y : Space (bDim D.spec) := reanchoredPoint (S := S) C x s h
  let p := segmentPoint C x 0 s h
  let γ := fun t => additiveBActionState C x (s + h * t)
  let ζ := fun t => additiveBActionState Q.certificate y (h * t)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (endpointField S (p, t, γ t)) t :=
    fun t ht => endpoint_working_derivative C working hx hs hh hend ht
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ζ (endpointField S (p, t, ζ t)) t := by
    intro t ht
    have hw : (PrimitiveCertificate.additiveB D.spec Q.certificate).WorkingRoom :=
      (additiveB_workingRoom_iff_source Q.certificate).mpr Q.sourceRoom
    have hfit : 0 + h ≤ additiveBActionLength Q.certificate y := by
      rw [reanchored_source_action_length C D Q]
      exact le_of_eq (zero_add h)
    have hd := endpoint_working_derivative Q.certificate hw (x := y) had
      (le_refl (0 : ℝ)) hh hfit ht
    simp only [zero_add] at hd
    have hf := congrArg
      (fun v : Space (segmentCount D.spec) => endpointField D.spec (v, t, ζ t))
      (reanchored_source_segment_point C D Q hx hs hh had)
    exact hd.congr_deriv hf
  have hinit : γ 0 = ζ 0 := by
    simp only [γ, ζ, mul_zero, add_zero, original_action_input Q.certificate (x := y) had]
    have hl : Q.certificate.layout y = reanchoredLayout C x s h := by
      rw [Q.layout]
      exact reanchoredPoint_layout (S := S) C x s h
    rw [hl]
    rfl
  have hi : EqOn γ ζ (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (endpointField_analytic S) p)
    · exact HasDerivAt.continuousOn hγ
    · exact fun t ht => endpoint_original_mem C working hx hs hh hend ht
    · exact fun t ht => (hγ t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hζ
    · exact fun t ht => (hζ t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact hinit
  exact fun t ht => (hi ht).symm

/-- The exact transfer identity holds throughout the admitted original
domain, without a small-state condition on the original subtrajectory. -/
theorem reanchored_source_open_transfer
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hend : s + h ≤ additiveBActionLength C x)
    (had : reanchoredPoint (S := S) C x s h ∈ Q.kernel.domain) :
    Q.kernel.transfer (reanchoredPoint (S := S) C x s h) = additiveBActionState C x (s + h) := by
  have hi := reanchored_source_open_identity C D Q working hx hs hh hend had
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simp only [mul_one] at hi
  have ho := original_action_output Q.certificate had
  rw [reanchored_source_action_length C D Q] at ho
  exact ho.symm.trans hi

end Hilbert16.RawPackets.AdditiveBActionNormalization
