import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleDecayEnvelope
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleFixedScale
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # Actual original middle inputs inside a prescribed source radius -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleInput (A : ℝ) (x : Space a) : ℝ :=
  additiveAPhysicalState C x (if S.sign = -1 then additiveMiddleInner A (C.layout x).1
    else additiveAMiddlePhysicalOuter C A x)

/-- Both orientations give an actually small old middle state. The
forward bound is paid for by the one fixed cut; in the reverse direction
the old right endpoint has divergent physical position.
Source: 10-terminal.tex:316–330,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_original_middle_input_small
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop)
    (A : ℝ) (hA : 8 ≤ A) (ε : ℝ) (hε : 0 < ε)
    (hforward : additiveADecayEnvelope S (A * C.threshold / 2) < ε)
    (hmiddle : ∀ᶠ n in atTop, additiveMiddleInner A (C.layout (sequence n)).1 <
      additiveMiddleOuter A (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
        (C.layout (sequence n)).2.2.1) :
    ∀ᶠ n in atTop, |additiveAMiddleInput C A (sequence n)| < ε := by
  rcases S.sign_choice with hs | hs
  · filter_upwards [hmiddle] with n hn
    have hp := additiveAMiddlePhysicalOuter_spec C (admitted n) A (by linarith only [hA]) hn
    have hb := additiveA_forward_middle_input_bound C working hs (admitted n) A
      (by linarith only [hA]) (hp.1.trans hp.2.1).le
    exact (by simpa only [additiveAMiddleInput, hs, ite_true, additiveMiddleInner] using hb.trans_lt hforward)
  · have hlarge := additiveAMiddlePhysicalOuter_tendsto_atTop C sequence admitted ratio A hA hmiddle
    have hsmall := (additiveADecayEnvelope_tendsto_zero S).comp hlarge
    filter_upwards [hmiddle, hsmall.eventually (Iio_mem_nhds hε)] with n hn hsmalln
    have hp := additiveAMiddlePhysicalOuter_spec C (admitted n) A (by linarith only [hA]) hn
    have hq := (additiveAAction_admitted C (admitted n)).1
    have hqcut : (C.layout (sequence n)).1 < additiveMiddleInner A (C.layout (sequence n)).1 := by
      dsimp only [additiveMiddleInner]
      nlinarith only [hA, hq]
    have hb := additiveA_reverse_middle_input_bound C working hs (admitted n)
      (additiveAMiddlePhysicalOuter C A (sequence n)) (hqcut.trans hp.1).le
      (additiveAMiddlePhysicalOuter_bounds C (admitted n) A hA hn).2
    simpa only [additiveAMiddleInput, hs, show (1 : ℝ) ≠ -1 by norm_num, ite_false]
      using hb.trans_lt hsmalln

/-- The single scale can be taken above any prescribed lower bound after
the actual source threshold and amplitude have been fixed. -/
theorem additiveMiddle_fixed_scale_above (L : SlowProfileList) (χ : Space L.count)
    (threshold sourceThreshold bound amplitude lower : ℝ) (hthreshold : 0 < threshold)
    (hamplitude : 0 < amplitude) :
    ∃ A : ℝ, 1 < A ∧ lower < A ∧ sourceThreshold < A * threshold ∧
      bound / A < amplitude / 2 ∧ ‖additiveMiddleSlowLimit L A χ‖ < amplitude / 2 := by
  obtain ⟨A, hA, hthr, hδ, hχ⟩ := additiveMiddle_fixed_scale L χ threshold
    (max sourceThreshold (lower * threshold)) bound amplitude hthreshold hamplitude
  refine ⟨A, hA, ?_, (le_max_left _ _).trans_lt hthr, hδ, hχ⟩
  have hl := (le_max_right sourceThreshold (lower * threshold)).trans_lt hthr
  nlinarith only [hl, hthreshold]

end Hilbert16.RawPackets
