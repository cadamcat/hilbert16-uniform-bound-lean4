import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.AdditiveActionCoordinate
/-! # Finite action-ratio coordinates for both actual endpoint pieces -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointInner (A : ℝ) (right : Bool) (x : Space a) : ℝ :=
  if right then additiveAMiddlePhysicalOuter C A x else (C.layout x).1

def additiveAEndpointOuter (A : ℝ) (right : Bool) (x : Space a) : ℝ :=
  if right then C.outerEndpoint x else additiveMiddleInner A (C.layout x).1

def additiveAEndpointActionParameters (A : ℝ) (right : Bool) (x : Space a) :=
  additiveASegmentActionParameters C (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) x

def additiveAEndpointActionState (A : ℝ) (right : Bool) (x : Space a) : ℝ → ℝ :=
  additiveASegmentActionState C (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) x

theorem additiveAEndpoint_interval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (C.layout x).1 ≤ additiveAEndpointInner C A right x ∧
      additiveAEndpointInner C A right x < additiveAEndpointOuter C A right x ∧
      additiveAEndpointOuter C A right x ≤ C.outerEndpoint x := by
  have hp := additiveAMiddleCutDomain_endpoints C A hA hx
  cases right
  · exact ⟨le_rfl, hp.1, (hp.2.1.trans hp.2.2).le⟩
  · exact ⟨(hp.1.trans hp.2.1).le, hp.2.2, le_rfl⟩

/-- The actual action ratios of BOTH endpoint pieces stay in one fixed
finite interval determined by the cut. The right proof uses the actual
action-Q/A endpoint, not an assumed physical fraction.
Source: 10-terminal.tex:319–347,890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpoint_action_ratio_bound (A : ℝ) (hA : 8 ≤ A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    0 < additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1
        (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) /
          additiveAEndpointInner C A right x ∧
      additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1
        (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) /
          additiveAEndpointInner C A right x ≤ 5 * A := by
  have hAone : 1 < A := by linarith only [hA]
  have hApos := zero_lt_one.trans hAone
  have h := additiveAAction_admitted C hx.1
  have hp := additiveAEndpoint_interval C A hAone right hx
  have hd := additiveASegmentAction_data _ _ _ _ h.1 h.2.1 hp.1 hp.2.1
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ additiveAEndpointInner C A right x / 2 := by
    have hb : |(C.layout x).2.2.1 * (C.layout x).1| < additiveAEndpointInner C A right x / 4 := by
      have ha := (div_lt_iff₀ hd.1).mp (show |(C.layout x).2.2.1 * (C.layout x).1| /
        additiveAEndpointInner C A right x < 1 / 4 by
          simpa only [abs_div, abs_of_pos hd.1] using hd.2.1)
      linarith only [ha]
    linarith only [hb, hd.1]
  have hb := (additive_action_length_bounds _ _ _ hd.1 hp.2.1.le hγ).2
  refine ⟨div_pos hd.2.2 hd.1, (div_le_iff₀ hd.1).mpr ?_⟩
  change additiveAction _ _ _ - _ ≤ _
  cases right
  · change additiveAction (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
        (A * (C.layout x).1) - (C.layout x).1 ≤ 5 * A * (C.layout x).1
    change additiveAction (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
        (A * (C.layout x).1) - (C.layout x).1 ≤ (3 / 2 : ℝ) * (A * (C.layout x).1 - (C.layout x).1) at hb
    nlinarith only [hb, h.1, hA]
  · change additiveAction (additiveAMiddlePhysicalOuter C A x) ((C.layout x).2.2.1 * (C.layout x).1)
        (C.outerEndpoint x) - additiveAMiddlePhysicalOuter C A x ≤ 5 * A * additiveAMiddlePhysicalOuter C A x
    change additiveAction (additiveAMiddlePhysicalOuter C A x) ((C.layout x).2.2.1 * (C.layout x).1)
        (C.outerEndpoint x) - additiveAMiddlePhysicalOuter C A x ≤
          (3 / 2 : ℝ) * (C.outerEndpoint x - additiveAMiddlePhysicalOuter C A x) at hb
    have hmiddle : additiveMiddleInner A (C.layout x).1 <
        additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
      have hq' : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos hApos h.1
      linarith only [hx.2, hq']
    have hlow := (additiveAMiddlePhysicalOuter_bounds C hx.1 A hA hmiddle).1
    have hlow' : (C.layout x).2.1 / A ≤ (3 / 2 : ℝ) * additiveAMiddlePhysicalOuter C A x := by
      linarith only [hlow]
    have hscale := (div_le_iff₀ hApos).mp hlow'
    have houter := (additiveA_original_action_bounds C hx.1 (C.endpoint x hx.1).1).1
    have he : action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) = (C.layout x).2.1 :=
      (C.endpoint x hx.1).2
    rw [he] at houter
    have hw : 0 < additiveAMiddlePhysicalOuter C A x := hd.1
    nlinarith only [hb, hscale, houter, hw, hA]

end Hilbert16.RawPackets
