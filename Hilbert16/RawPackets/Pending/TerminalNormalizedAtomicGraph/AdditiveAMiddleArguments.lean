import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleFixedScale
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # The actual middle argument and its identical physical endpoint -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleTuple (A : ℝ) (x : Space a) (v : ℝ) :
    AdditiveAArguments S.slow.count S.ordinaryDimension :=
  (additiveMiddleInner A (C.layout x).1,
    additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1,
    additiveMiddleDelta A (C.layout x).2.2.1,
    additiveReanchoredSlow S.slow (C.layout x).1 (C.layout x).2.1
      (additiveMiddleInner A (C.layout x).1)
      (additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1)
      (C.layout x).2.2.2.1, v, (C.layout x).2.2.2.2.2)

variable {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

def additiveAMiddleArguments (A : ℝ) (x : Space a) (v : ℝ) :=
  Q.room.certificate.layout.symm (additiveAMiddleTuple (S := S) C A x v)

theorem additiveAMiddleArguments_layout (A : ℝ) (x : Space a) (v : ℝ) :
    Q.room.certificate.layout (additiveAMiddleArguments C Q A x v) = additiveAMiddleTuple C A x v :=
  Q.room.certificate.layout.apply_symm_apply _

/-- The canonical middle source and the physical middle have exactly the
same right endpoint on every admitted old independent argument.
Source: 10-terminal.tex:316–330,890–945. -/
theorem additiveAMiddleArguments_endpoint {x : Space a} (hx : x ∈ K.domain)
    (A : ℝ) (hA : 1 < A) (v : ℝ)
    (hy : additiveAMiddleArguments C Q A x v ∈ Q.room.kernel.domain) :
    Q.room.certificate.outerEndpoint (additiveAMiddleArguments C Q A x v) =
      additiveAMiddlePhysicalOuter C A x := by
  let y := additiveAMiddleArguments C Q A x v
  have hq : 0 < (C.layout x).1 := (additiveAAction_admitted C hx).1
  have hApos := zero_lt_one.trans hA
  have hq' : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos hApos hq
  have hb := (Q.admitted_layout _ _ _ _ _ _).mp hy
  have hmiddle : additiveMiddleInner A (C.layout x).1 <
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
    have hh : 4 * additiveMiddleInner A (C.layout x).1 <
        additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := hb.2.1
    linarith only [hh, hq']
  have hp := additiveAMiddlePhysicalOuter_spec C hx A hA hmiddle
  have he : (Q.room.certificate.layout y).1 < Q.room.certificate.outerEndpoint y ∧
      action (Q.room.certificate.layout y).1 (Q.room.certificate.layout y).2.2.1
        (Q.room.certificate.outerEndpoint y) = (Q.room.certificate.layout y).2.1 :=
    Q.room.certificate.endpoint y hy
  have hl : Q.room.certificate.layout y = additiveAMiddleTuple C A x v :=
    additiveAMiddleArguments_layout C Q A x v
  rw [hl] at he
  dsimp only [additiveAMiddleTuple] at he
  have hqq' : (C.layout x).1 < additiveMiddleInner A (C.layout x).1 := by
    dsimp only [additiveMiddleInner]
    nlinarith only [hA, hq]
  have hnewpos : 0 < Q.room.certificate.outerEndpoint y := hq'.trans he.1
  have haction : action (C.layout x).1 (C.layout x).2.2.1 (Q.room.certificate.outerEndpoint y) =
      (C.layout x).2.1 / A := by
    rw [additiveMiddleAction_identity A _ _ _ hApos hq hnewpos] at he
    dsimp only [additiveMiddleOuter] at he
    linarith only [he.2]
  exact (additiveA_original_action_monotone C hx).injOn
    (hqq'.trans he.1).le (hqq'.trans hp.1).le (haction.trans hp.2.2.1.symm)

end Hilbert16.RawPackets
