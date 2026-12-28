import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Open independent domains for the three-stage endpoint composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)

def mixedIntegerSeriesCutDomain (A : ℝ) : Set (Space a) :=
  {x | 0 < N.clock (C.layout x).1 ∧ 2*A < N.clock (C.layout x).1}

def mixedIntegerSeriesEntryDomain (A : ℝ) (L : BoundedAnalyticOperation a) : Set (Space a) :=
  mixedIntegerSeriesCutDomain C N A ∩ (mixedIntegerSeriesLeft C N A) ⁻¹' ball L.center L.radius

def mixedIntegerSeriesSourceDomain (A : ℝ) (L : BoundedAnalyticOperation a) : Set (Space a) :=
  mixedIntegerSeriesEntryDomain C N A L ∩
    (mixedIntegerSeriesArguments C R N A L) ⁻¹' Q.room.kernel.domain

def mixedIntegerSeriesDomain (A : ℝ) (op : Bool → BoundedAnalyticOperation a) : Set (Space a) :=
  mixedIntegerSeriesSourceDomain C R N Q A (op true) ∩
    (mixedIntegerSeriesRight C R N Q A (op true)) ⁻¹' ball (op false).center (op false).radius

theorem mixedIntegerSeriesCutDomain_length (A : ℝ) {x : Space a}
    (hx : x ∈ mixedIntegerSeriesCutDomain C N A) : 0 < (C.layout x).1 := by
  rw [← N.scale_mul_clock (C.layout x).1]
  exact mul_pos (Nat.cast_pos.mpr N.scale_positive) hx.1

theorem mixedIntegerSeriesCutDomain_open (A : ℝ) : IsOpen (mixedIntegerSeriesCutDomain C N A) :=
  (isOpen_lt continuous_const (C.layout.continuous.fst.div_const _)).inter
    (isOpen_lt continuous_const (C.layout.continuous.fst.div_const _))

theorem mixedIntegerSeriesLeft_analytic (A : ℝ) {x : Space a}
    (hx : x ∈ mixedIntegerSeriesCutDomain C N A) : AnalyticAt ℝ (mixedIntegerSeriesLeft C N A) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  exact mixed_endpoint_state_arguments_analytic C true x
    (analyticAt_const.div ((analyticAt_fst.comp hl).div_const (c := (N.scale : ℝ))) hx.1.ne')
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_snd)))).comp hl)

theorem mixedIntegerSeriesEntryDomain_open (A : ℝ) (L : BoundedAnalyticOperation a) :
    IsOpen (mixedIntegerSeriesEntryDomain C N A L) :=
  (show AnalyticOnNhd ℝ (mixedIntegerSeriesLeft C N A) (mixedIntegerSeriesCutDomain C N A) from
    fun _ hx => mixedIntegerSeriesLeft_analytic C N A hx).continuousOn.isOpen_inter_preimage
      (mixedIntegerSeriesCutDomain_open C N A) isOpen_ball

theorem mixedIntegerSeriesArguments_analytic (A : ℝ) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedIntegerSeriesEntryDomain C N A L) :
    AnalyticAt ℝ (mixedIntegerSeriesArguments C R N A L) x :=
  mixedIntegerStateArguments_analytic C R N A x (mixedIntegerSeriesCutDomain_length C N A hx.1).ne'
    ((L.analytic _ (ball_subset_ball (by linarith [L.radius_positive]) hx.2)).comp
      (mixedIntegerSeriesLeft_analytic C N A hx.1))

theorem mixedIntegerSeriesSourceDomain_open (A : ℝ) (L : BoundedAnalyticOperation a) :
    IsOpen (mixedIntegerSeriesSourceDomain C R N Q A L) :=
  (show AnalyticOnNhd ℝ (mixedIntegerSeriesArguments C R N A L) (mixedIntegerSeriesEntryDomain C N A L) from
    fun _ hx => mixedIntegerSeriesArguments_analytic C R N A L hx).continuousOn.isOpen_inter_preimage
      (mixedIntegerSeriesEntryDomain_open C N A L) Q.room.kernel.domain_open

theorem mixedIntegerSeriesMiddle_analytic (A : ℝ) (L : BoundedAnalyticOperation a) :
    AnalyticOnNhd ℝ (mixedIntegerSeriesMiddle C R N Q A L) (mixedIntegerSeriesSourceDomain C R N Q A L) := by
  intro x hx
  exact ((Q.room.kernel.transfer_analytic _ hx.2).comp
    (mixedIntegerSeriesArguments_analytic C R N A L hx.1)).add analyticAt_const

theorem mixedIntegerSeriesRight_analytic (A : ℝ) (L : BoundedAnalyticOperation a) :
    AnalyticOnNhd ℝ (mixedIntegerSeriesRight C R N Q A L) (mixedIntegerSeriesSourceDomain C R N Q A L) := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  exact mixed_endpoint_state_arguments_analytic C false x
    (analyticAt_const.div ((analyticAt_fst.comp hl).div_const (c := (N.scale : ℝ))) hx.1.1.1.ne')
    (mixedIntegerSeriesMiddle_analytic C R N Q A L x hx)

theorem mixedIntegerSeriesDomain_open (A : ℝ) (op : Bool → BoundedAnalyticOperation a) :
    IsOpen (mixedIntegerSeriesDomain C R N Q A op) :=
  (mixedIntegerSeriesRight_analytic C R N Q A (op true)).continuousOn.isOpen_inter_preimage
    (mixedIntegerSeriesSourceDomain_open C R N Q A (op true)) isOpen_ball

theorem mixedIntegerSeriesTransfer_analytic (A : ℝ) (op : Bool → BoundedAnalyticOperation a) :
    AnalyticOnNhd ℝ (mixedIntegerSeriesTransfer C R N Q A op) (mixedIntegerSeriesDomain C R N Q A op) := by
  intro x hx
  exact ((op false).analytic _ (ball_subset_ball (by linarith [(op false).radius_positive]) hx.2)).comp
    (mixedIntegerSeriesRight_analytic C R N Q A (op true) x hx.1)

end Hilbert16.RawPackets
