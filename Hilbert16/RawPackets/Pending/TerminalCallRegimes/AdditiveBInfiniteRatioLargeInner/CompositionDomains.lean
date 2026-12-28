import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ArgumentAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Open successive admission for the five additive pieces

Each new argument receives the preceding actual transfer value. Strict
admission of that full independent argument defines the next open domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Kl : ScalarKernel (segmentCount S)) (Kc : ScalarKernel (bDim S))
  (Kr : ScalarKernel (segmentCount S))

def fivePieceEntryDomain : Set (Space a) :=
  fivePieceClockDomain C c T ∩ (fivePieceFirstArguments C T) ⁻¹' Metric.ball A.center A.radius

def fivePieceLeftDomain : Set (Space a) :=
  fivePieceEntryDomain C c T A ∩ (fivePieceLeftArguments C c T w A) ⁻¹' Kl.domain

def fivePieceCentralDomain : Set (Space a) :=
  fivePieceLeftDomain C c T w A Kl ∩
    (fivePieceCentralArguments C c T w A Kl.transfer) ⁻¹' Kc.domain

def fivePieceRightDomain : Set (Space a) :=
  fivePieceCentralDomain C c T w A Kl Kc ∩
    (fivePieceRightArguments C c T w A Kl.transfer Kc.transfer) ⁻¹' Kr.domain

def fivePieceDomain : Set (Space a) :=
  fivePieceRightDomain C c T w A Kl Kc Kr ∩
    (fivePieceLastArguments C c T w A Kl.transfer Kc.transfer Kr.transfer) ⁻¹'
      Metric.ball B.center B.radius

theorem fivePieceFirstArguments_analytic (hT : 0 ≤ T) {x : Space a} (hx : x ∈ K.domain) :
    AnalyticAt ℝ (fivePieceFirstArguments C T) x :=
  segmentStatePoint_analytic C hx 0 analyticAt_const analyticAt_const
    ((inputMap C).analyticAt x) le_rfl hT

theorem fivePieceEntryDomain_open (hT : 0 ≤ T) : IsOpen (fivePieceEntryDomain C c T A) :=
  (show AnalyticOnNhd ℝ (fivePieceFirstArguments C T) (fivePieceClockDomain C c T) from
    fun _ hx => fivePieceFirstArguments_analytic C T hT hx.1).continuousOn.isOpen_inter_preimage
      (fivePieceClockDomain_open C c T) Metric.isOpen_ball

theorem fivePieceLeftArguments_analytic (hT : 0 ≤ T) :
    AnalyticOnNhd ℝ (fivePieceLeftArguments C c T w A) (fivePieceEntryDomain C c T A) := by
  intro x hx
  have hi := (A.analytic _ (Metric.ball_subset_ball (by linarith [A.radius_positive]) hx.2)).comp
    (fivePieceFirstArguments_analytic C T hT hx.1.1)
  exact segmentStatePoint_analytic C hx.1.1 w analyticAt_const
    ((multiplicativeLeftCut_analytic C c x).sub analyticAt_const) hi hT
    (sub_nonneg.mpr hx.1.2.1.le)

theorem fivePieceLeftDomain_open (hT : 0 ≤ T) : IsOpen (fivePieceLeftDomain C c T w A Kl) :=
  (fivePieceLeftArguments_analytic C c T w A hT).continuousOn.isOpen_inter_preimage
    (fivePieceEntryDomain_open C c T A hT) Kl.domain_open

theorem fivePieceCentralArguments_analytic (hT : 0 ≤ T) :
    AnalyticOnNhd ℝ (fivePieceCentralArguments C c T w A Kl.transfer)
      (fivePieceLeftDomain C c T w A Kl) := by
  intro x hx
  have hF := (Kl.transfer_analytic _ hx.2).comp (fivePieceLeftArguments_analytic C c T w A hT x hx.1)
  exact multiplicativeStateArgument_analytic C c (analyticAt_const.add hF)

theorem fivePieceCentralDomain_open (hT : 0 ≤ T) :
    IsOpen (fivePieceCentralDomain C c T w A Kl Kc) :=
  (fivePieceCentralArguments_analytic C c T w A Kl hT).continuousOn.isOpen_inter_preimage
    (fivePieceLeftDomain_open C c T w A Kl hT) Kc.domain_open

theorem fivePieceRightArguments_analytic (hT : 0 ≤ T) :
    AnalyticOnNhd ℝ (fivePieceRightArguments C c T w A Kl.transfer Kc.transfer)
      (fivePieceCentralDomain C c T w A Kl Kc) := by
  intro x hx
  have hclock := hx.1.1.1
  have hG := (Kc.transfer_analytic _ hx.2).comp
    (fivePieceCentralArguments_analytic C c T w A Kl hT x hx.1)
  have hs₀ := (hT.trans hclock.2.1.le).trans hclock.2.2.1.le
  exact segmentStatePoint_analytic C hclock.1 w (multiplicativeRightCut_analytic C c x)
    (((largeInnerActionLength_analytic C x).sub analyticAt_const).sub (multiplicativeRightCut_analytic C c x))
    hG hs₀ (sub_nonneg.mpr hclock.2.2.2.le)

theorem fivePieceRightDomain_open (hT : 0 ≤ T) :
    IsOpen (fivePieceRightDomain C c T w A Kl Kc Kr) :=
  (fivePieceRightArguments_analytic C c T w A Kl Kc hT).continuousOn.isOpen_inter_preimage
    (fivePieceCentralDomain_open C c T w A Kl Kc hT) Kr.domain_open

theorem fivePieceLastArguments_analytic (hT : 0 ≤ T) :
    AnalyticOnNhd ℝ (fivePieceLastArguments C c T w A Kl.transfer Kc.transfer Kr.transfer)
      (fivePieceRightDomain C c T w A Kl Kc Kr) := by
  intro x hx
  have hclock := hx.1.1.1.1
  have hH := (Kr.transfer_analytic _ hx.2).comp
    (fivePieceRightArguments_analytic C c T w A Kl Kc hT x hx.1)
  have hs₀ := ((hT.trans hclock.2.1.le).trans hclock.2.2.1.le).trans hclock.2.2.2.le
  exact segmentStatePoint_analytic C hclock.1 0 ((largeInnerActionLength_analytic C x).sub analyticAt_const)
    analyticAt_const (analyticAt_const.add hH) hs₀ hT

theorem fivePieceDomain_open (hT : 0 ≤ T) : IsOpen (fivePieceDomain C c T w A B Kl Kc Kr) :=
  (fivePieceLastArguments_analytic C c T w A Kl Kc Kr hT).continuousOn.isOpen_inter_preimage
    (fivePieceRightDomain_open C c T w A Kl Kc Kr hT) Metric.isOpen_ball

/-- The explicit composite is analytic on its complete open admission domain. -/
theorem fivePieceTransfer_analytic (hT : 0 ≤ T) :
    AnalyticOnNhd ℝ (fivePieceTransfer C c T w A B Kl.transfer Kc.transfer Kr.transfer)
      (fivePieceDomain C c T w A B Kl Kc Kr) := by
  intro x hx
  exact (B.analytic _ (Metric.ball_subset_ball (by linarith [B.radius_positive]) hx.2)).comp
    (fivePieceLastArguments_analytic C c T w A Kl Kc Kr hT x hx.1)

end Hilbert16.RawPackets.AdditiveBActionNormalization
